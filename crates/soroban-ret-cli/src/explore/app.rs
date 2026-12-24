//! What the explorer shows and how input changes it. Drawing is in `ui`.

use super::link::{Links, Target};
use super::rust_doc::RustDoc;
use super::wat_doc::WatDoc;
use ratatui::crossterm::event::{
    KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
};
use ratatui::layout::Rect;
use soroban_ret::{FnRecovery, RecoveryReport};
use std::ops::Range;
use std::sync::Arc;
use std::time::Instant;

pub enum Update {
    /// Types and signatures, ready long before the bodies of a large contract.
    Signatures(RustDoc),
    Done {
        rust: RustDoc,
        links: Links,
        recovery: Option<RecoveryReport>,
    },
    Failed(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Focus {
    Functions,
    Rust,
    Wat,
}

pub enum State {
    Loading { since: Instant },
    Ready,
    Failed(String),
}

/// A scrollable list of lines with a cursor. `height` and `area` are what the
/// last drawing gave it.
#[derive(Debug, Default)]
pub struct Pane {
    pub cursor: usize,
    pub top: usize,
    pub left: usize,
    pub area: Rect,
}

impl Pane {
    fn height(&self) -> usize {
        usize::from(self.area.height).max(1)
    }

    fn move_to(&mut self, line: usize, len: usize) {
        self.cursor = line.min(len.saturating_sub(1));
        self.keep_cursor_visible();
    }

    pub fn keep_cursor_visible(&mut self) {
        self.top = self
            .top
            .clamp((self.cursor + 1).saturating_sub(self.height()), self.cursor);
    }

    /// Put the cursor on `line` and, unless it is on screen already, scroll so
    /// that it is a third of the way down.
    fn show(&mut self, line: usize) {
        self.cursor = line;
        if !(self.top..self.top + self.height()).contains(&line) {
            self.top = line.saturating_sub(self.height() / 3);
        }
    }
}

pub struct FnItem {
    pub name: String,
    pub recovery: Option<FnRecovery>,
}

#[derive(Default)]
pub struct Search {
    pub query: String,
    pub typing: bool,
}

pub struct App {
    pub name: String,
    pub state: State,
    pub wat_doc: Arc<WatDoc>,
    pub rust_doc: RustDoc,
    pub links: Links,
    pub items: Vec<FnItem>,
    pub summary: Option<String>,
    pub focus: Focus,
    pub functions: Pane,
    pub rust: Pane,
    pub wat: Pane,
    pub search: Search,
    /// Shown in place of the link description until the next key.
    pub message: Option<String>,
    pub help: bool,
    pub quit: bool,
}

impl App {
    pub fn new(name: String, wat_doc: Arc<WatDoc>) -> Self {
        let mut items: Vec<FnItem> = wat_doc
            .exports
            .iter()
            // The SDK exports an empty `_` as a build marker.
            .filter(|e| e.name != "_")
            .map(|e| FnItem {
                name: e.name.clone(),
                recovery: None,
            })
            .collect();
        items.sort_by(|a, b| a.name.cmp(&b.name));
        let mut app = App {
            name,
            state: State::Loading {
                since: Instant::now(),
            },
            wat_doc,
            rust_doc: RustDoc::new(String::new()),
            links: Links::default(),
            items,
            summary: None,
            focus: Focus::Functions,
            functions: Pane::default(),
            rust: Pane::default(),
            wat: Pane::default(),
            search: Search::default(),
            message: None,
            help: false,
            quit: false,
        };
        app.show_function();
        app
    }

    pub fn is_loading(&self) -> bool {
        matches!(self.state, State::Loading { .. })
    }

    pub fn update(&mut self, update: Update) {
        // Bodies move every line, so go back to the function being read rather
        // than to the line number.
        let reading = self
            .rust_doc
            .function_at(self.rust.cursor)
            .map(|f| (f.name.clone(), self.rust.cursor - f.lines.start));
        match update {
            Update::Signatures(rust) => self.rust_doc = rust,
            Update::Done {
                rust,
                links,
                recovery,
            } => {
                self.rust_doc = rust;
                self.links = links;
                if let Some(recovery) = recovery {
                    self.summary = Some(recovery.summary());
                    for f in recovery.functions {
                        match self.items.iter_mut().find(|i| i.name == f.name) {
                            Some(item) => item.recovery = Some(f),
                            None => self.items.push(FnItem {
                                name: f.name.clone(),
                                recovery: Some(f),
                            }),
                        }
                    }
                }
                self.state = State::Ready;
            }
            Update::Failed(error) => self.state = State::Failed(error),
        }
        match reading.filter(|_| self.focus == Focus::Rust) {
            Some((name, offset)) => {
                if let Some(lines) = self.rust_lines(&name) {
                    self.rust.show((lines.start + offset).min(lines.end - 1));
                }
            }
            None if self.focus == Focus::Functions => self.show_function(),
            None => {}
        }
        let last = self.rust_doc.lines.len().saturating_sub(1);
        self.rust.cursor = self.rust.cursor.min(last);
        self.rust.keep_cursor_visible();
    }

    fn rust_lines(&self, function: &str) -> Option<Range<usize>> {
        let f = self.rust_doc.functions.iter().find(|f| f.name == function);
        f.map(|f| f.lines.clone())
    }

    /// Bring the function selected in the list up on both sides.
    fn show_function(&mut self) {
        let Some(item) = self.items.get(self.functions.cursor) else {
            return;
        };
        let name = item.name.clone();
        if let Some(lines) = self.rust_lines(&name) {
            self.rust.cursor = lines.start;
            self.rust.top = lines.start.saturating_sub(1);
        }
        self.show_export(&name);
    }

    fn show_export(&mut self, name: &str) {
        if let Some(export) = self.wat_doc.exports.iter().find(|e| e.name == name) {
            self.wat.cursor = export.line;
            self.wat.top = export.line;
        }
    }

    /// Where the focused line's code is on the other side.
    pub fn target(&self) -> Option<&Target> {
        match self.focus {
            Focus::Functions => None,
            Focus::Rust => self.links.from_rust.get(&self.rust.cursor),
            Focus::Wat => self.links.from_wat.get(&self.wat.cursor),
        }
    }

    /// Scroll the other side to match the focused one.
    fn follow(&mut self) {
        match self.focus {
            Focus::Functions => self.show_function(),
            Focus::Rust => {
                let first = self.target().and_then(|t| t.lines.first().copied());
                let function = self
                    .rust_doc
                    .function_at(self.rust.cursor)
                    .map(|f| f.name.clone());
                let selected = self.items.get(self.functions.cursor).map(|i| &i.name);
                let entered = function.as_ref() != selected;
                if let Some(name) = &function {
                    self.select(name);
                }
                match (first, function) {
                    (Some(line), _) => self.wat.show(line),
                    (None, Some(name)) if entered => self.show_export(&name),
                    _ => {}
                }
            }
            Focus::Wat => {
                if let Some(line) = self.target().and_then(|t| t.lines.first().copied()) {
                    self.rust.show(line);
                }
            }
        }
    }

    fn select(&mut self, name: &str) {
        if let Some(i) = self.items.iter().position(|i| i.name == name) {
            self.functions.move_to(i, self.items.len());
        }
    }

    fn pane(&mut self) -> (&mut Pane, usize) {
        match self.focus {
            Focus::Functions => (&mut self.functions, self.items.len()),
            Focus::Rust => (&mut self.rust, self.rust_doc.lines.len()),
            Focus::Wat => (&mut self.wat, self.wat_doc.lines.len()),
        }
    }

    fn move_cursor(&mut self, to: impl Fn(&Pane) -> usize) {
        let (pane, len) = self.pane();
        pane.move_to(to(pane), len);
        self.follow();
    }

    pub fn key(&mut self, key: KeyEvent) {
        self.message = None;
        if key.modifiers.contains(KeyModifiers::CONTROL) {
            match key.code {
                KeyCode::Char('c') => self.quit = true,
                KeyCode::Char('d') => self.move_cursor(|p| p.cursor + p.height() / 2),
                KeyCode::Char('u') => {
                    self.move_cursor(|p| p.cursor.saturating_sub(p.height() / 2));
                }
                _ => {}
            }
            return;
        }
        if self.search.typing {
            return self.search_key(key.code);
        }
        if self.help {
            self.help = false;
            return;
        }
        match key.code {
            KeyCode::Char('q') => self.quit = true,
            KeyCode::Char('?') => self.help = true,
            KeyCode::Tab => self.cycle_focus(1),
            KeyCode::BackTab => self.cycle_focus(2),
            KeyCode::Down | KeyCode::Char('j') => self.move_cursor(|p| p.cursor + 1),
            KeyCode::Up | KeyCode::Char('k') => self.move_cursor(|p| p.cursor.saturating_sub(1)),
            KeyCode::PageDown => self.move_cursor(|p| p.cursor + p.height()),
            KeyCode::PageUp => self.move_cursor(|p| p.cursor.saturating_sub(p.height())),
            KeyCode::Home | KeyCode::Char('g') => self.move_cursor(|_| 0),
            KeyCode::End | KeyCode::Char('G') => self.move_cursor(|_| usize::MAX),
            KeyCode::Left | KeyCode::Char('h') => {
                let (pane, _) = self.pane();
                pane.left = pane.left.saturating_sub(8);
            }
            KeyCode::Right | KeyCode::Char('l') => self.pane().0.left += 8,
            KeyCode::Enter => self.jump(),
            KeyCode::Char('m') => self.next_candidate(),
            KeyCode::Char(']') => self.go_to_hole(true),
            KeyCode::Char('[') => self.go_to_hole(false),
            KeyCode::Char('/') => {
                self.search = Search {
                    query: String::new(),
                    typing: true,
                };
            }
            KeyCode::Char('n') => self.find(true),
            KeyCode::Char('N') => self.find(false),
            _ => {}
        }
    }

    fn cycle_focus(&mut self, by: usize) {
        const ORDER: [Focus; 3] = [Focus::Functions, Focus::Rust, Focus::Wat];
        let at = ORDER.iter().position(|f| *f == self.focus).unwrap_or(0);
        self.focus = ORDER[(at + by) % ORDER.len()];
    }

    /// From the list, start reading the function. From code, move to the
    /// matching line on the other side.
    fn jump(&mut self) {
        match self.focus {
            Focus::Functions => self.focus = Focus::Rust,
            _ if self.target().is_none() => {
                self.message = Some("Nothing on the other side is matched to this line".into());
            }
            Focus::Rust => self.focus = Focus::Wat,
            Focus::Wat => self.focus = Focus::Rust,
        }
    }

    /// Scroll the other side to the next place this line is linked to.
    fn next_candidate(&mut self) {
        let Some(lines) = self.target().map(|t| t.lines.clone()) else {
            return;
        };
        let other = match self.focus {
            Focus::Wat => &mut self.rust,
            _ => &mut self.wat,
        };
        let next = lines.range(other.cursor + 1..).next().or(lines.first());
        if let Some(line) = next {
            other.show(*line);
        }
    }

    fn go_to_hole(&mut self, forward: bool) {
        if self.is_loading() {
            // The signatures shown meanwhile have placeholder bodies.
            self.message = Some("Still decompiling".into());
            return;
        }
        let holes = &self.rust_doc.holes;
        let at = self.rust.cursor;
        let next = if forward {
            holes.iter().find(|l| **l > at).or(holes.first())
        } else {
            holes.iter().rev().find(|l| **l < at).or(holes.last())
        };
        match next.copied() {
            Some(line) => {
                self.focus = Focus::Rust;
                self.rust.show(line);
                self.follow();
            }
            None => self.message = Some("This contract has no unresolved holes".into()),
        }
    }

    fn search_key(&mut self, code: KeyCode) {
        match code {
            KeyCode::Esc => self.search = Search::default(),
            KeyCode::Enter => {
                self.search.typing = false;
                self.find(true);
            }
            KeyCode::Backspace => {
                self.search.query.pop();
            }
            KeyCode::Char(c) => self.search.query.push(c),
            _ => {}
        }
    }

    /// Search the focused pane, wrapping around. Case counts only if the query
    /// has an upper-case letter.
    fn find(&mut self, forward: bool) {
        let query = self.search.query.clone();
        if query.is_empty() {
            return;
        }
        let exact = query.chars().any(char::is_uppercase);
        let matches = |line: &str| {
            if exact {
                line.contains(&query)
            } else {
                line.to_lowercase().contains(&query)
            }
        };
        let (at, len) = match self.pane() {
            (_, 0) => return,
            (pane, len) => (pane.cursor, len),
        };
        let found = (1..=len)
            .map(|n| (if forward { at + n } else { at + len - n }) % len)
            .find(|&line| match self.focus {
                Focus::Functions => matches(&self.items[line].name),
                Focus::Rust => matches(self.rust_doc.line(line)),
                Focus::Wat => matches(&self.wat_doc.lines[line]),
            });
        match found {
            Some(line) => {
                self.pane().0.show(line);
                self.follow();
            }
            None => self.message = Some(format!("\"{query}\" not found in this pane")),
        }
    }

    pub fn mouse(&mut self, mouse: MouseEvent) {
        let at = (mouse.column, mouse.row).into();
        let focus = if self.functions.area.contains(at) {
            Focus::Functions
        } else if self.rust.area.contains(at) {
            Focus::Rust
        } else if self.wat.area.contains(at) {
            Focus::Wat
        } else {
            return;
        };
        let step: isize = match mouse.kind {
            MouseEventKind::Down(MouseButton::Left) => 0,
            MouseEventKind::ScrollDown => 3,
            MouseEventKind::ScrollUp => -3,
            _ => return,
        };
        self.message = None;
        self.help = false;
        self.focus = focus;
        if step == 0 {
            self.move_cursor(|p| p.top + usize::from(mouse.row - p.area.y));
        } else {
            self.move_cursor(|p| p.cursor.saturating_add_signed(step));
        }
    }

    /// One line on what the focused line is linked to, and how sure that is.
    pub fn describe(&self) -> String {
        let place = |line: usize| match self.wat_doc.function_at(line) {
            Some(f) => format!("bytecode function {}", f.index),
            None => "the bytecode".to_string(),
        };
        match self.focus {
            Focus::Functions => match self.items.get(self.functions.cursor) {
                Some(FnItem {
                    recovery: Some(r), ..
                }) => {
                    let mut text = r.status.label().to_string();
                    if r.unknown_nodes > 0 {
                        text += &format!(", {} unresolved", r.unknown_nodes);
                    }
                    for reason in &r.incomplete {
                        text += &format!("; {reason}");
                    }
                    text
                }
                _ => String::new(),
            },
            Focus::Rust => match self.target() {
                Some(t) if t.certain => {
                    let first = t.lines.first().map_or(String::new(), |l| place(*l));
                    match t.lines.len() {
                        1 => format!("● Matched to a host call in {first}"),
                        n => format!("● Matched to {n} host calls, first in {first} (m: next)"),
                    }
                }
                Some(t) => format!("○ Could be any of {} (m: next)", places(t.lines.len())),
                None if self.is_loading() => "Links appear when decompiling is done".into(),
                None => "No reliable match for this line".into(),
            },
            Focus::Wat => match self.target() {
                Some(t) if t.certain => match t.lines.len() {
                    1 => "● Matched to one Rust statement".into(),
                    n => format!("● Matched to {n} Rust statements that share this code (m: next)"),
                },
                Some(t) => format!("○ Could be any of {} (m: next)", places(t.lines.len())),
                None => match self.wat_doc.function_at(self.wat.cursor) {
                    Some(f) if f.used_by.is_empty() => {
                        format!("Function {}: not reached by a direct call", f.index)
                    }
                    Some(f) => format!("Function {}, used by {}", f.index, f.used_by.join(", ")),
                    None => String::new(),
                },
            },
        }
    }
}

fn places(n: usize) -> String {
    format!("{n} place{}", if n == 1 { "" } else { "s" })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::ui;
    use ratatui::Terminal;
    use ratatui::backend::TestBackend;

    /// An app showing a fixture, already decompiled.
    fn explore(fixture: &str) -> (App, Terminal<TestBackend>) {
        let path = format!(
            "{}/../../tests/fixtures/{fixture}.wasm",
            env!("CARGO_MANIFEST_DIR")
        );
        let wasm = std::fs::read(path).unwrap();
        let wat = Arc::new(WatDoc::new(&wasm).unwrap());
        let options = soroban_ret::DecompileOptions::default();
        let result = soroban_ret::decompile_with_options(&wasm, &options).unwrap();
        let rust = RustDoc::new(result.source);
        let mut app = App::new(fixture.into(), wat.clone());
        app.update(Update::Done {
            links: Links::new(&rust, &wat),
            rust,
            recovery: result.recovery,
        });
        let terminal = Terminal::new(TestBackend::new(140, 30)).unwrap();
        (app, terminal)
    }

    fn press(app: &mut App, terminal: &mut Terminal<TestBackend>, keys: &str) -> String {
        for c in keys.chars() {
            terminal.draw(|frame| ui::draw(frame, app)).unwrap();
            let code = match c {
                '\n' => KeyCode::Enter,
                '\t' => KeyCode::Tab,
                c => KeyCode::Char(c),
            };
            app.key(code.into());
        }
        terminal.draw(|frame| ui::draw(frame, app)).unwrap();
        terminal.backend().to_string()
    }

    #[test]
    fn a_rust_line_and_its_bytecode_lead_to_each_other() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "\n/for_args\n");
        assert!(app.rust_doc.line(app.rust.cursor).contains("for_args"));
        let bytecode = app.wat_doc.lines[app.wat.cursor].clone();
        assert!(bytecode.ends_with(";; require_auth_for_args"), "{bytecode}");
        assert!(screen.contains("Matched to a host call"), "{screen}");

        let rust = app.rust.cursor;
        app.rust.cursor = 0;
        press(&mut app, &mut terminal, "\t");
        assert_eq!(app.focus, Focus::Wat);
        app.follow();
        assert_eq!(app.rust.cursor, rust);
    }

    #[test]
    fn a_line_without_a_match_says_so() {
        let (mut app, mut terminal) = explore("test_add_u64");
        let screen = press(&mut app, &mut terminal, "\nj");
        assert!(screen.contains("No reliable match"), "{screen}");
    }

    #[test]
    fn holes_are_visited_in_turn_and_wrap() {
        let (mut app, mut terminal) = explore("test_events");
        let first = app.rust_doc.holes[0];
        press(&mut app, &mut terminal, "]");
        assert_eq!(app.rust.cursor, first);
        for _ in 0..app.rust_doc.holes.len() {
            press(&mut app, &mut terminal, "]");
        }
        assert_eq!(app.rust.cursor, first);
    }

    #[test]
    fn it_draws_at_any_size() {
        let (mut app, _) = explore("test_auth");
        app.help = true;
        for (width, height) in [(1, 1), (10, 3), (60, 12), (99, 20), (300, 90)] {
            for focus in [Focus::Functions, Focus::Rust, Focus::Wat] {
                app.focus = focus;
                let mut terminal = Terminal::new(TestBackend::new(width, height)).unwrap();
                terminal.draw(|frame| ui::draw(frame, &mut app)).unwrap();
            }
        }
    }
}
