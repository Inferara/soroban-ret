//! What the explorer shows and how input changes it. Drawing is in `ui`.

use super::command::{self, Command};
use super::link::{Links, Target};
use super::rust_doc::RustDoc;
use super::wat_doc::WatDoc;
use ratatui::crossterm::event::{
    KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
};
use ratatui::layout::Rect;
use soroban_ret::{FnRecovery, RecoveryReport};
use std::io::{ErrorKind, Write};
use std::ops::Range;
use std::sync::Arc;
use std::time::Instant;

/// A contract's Rust, and everything that is known once it is there.
pub struct Decompiled {
    pub rust: RustDoc,
    pub links: Links,
    pub recovery: Option<RecoveryReport>,
    pub sdk_version: Option<String>,
    pub interfaces: Vec<String>,
}

pub enum Update {
    /// Types and signatures, ready long before the bodies of a large contract.
    Signatures(RustDoc),
    Done(Box<Decompiled>),
    Failed(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Focus {
    Functions,
    Rust,
    Wat,
}

const ORDER: [Focus; 3] = [Focus::Functions, Focus::Rust, Focus::Wat];

pub enum State {
    Loading { since: Instant },
    Ready,
    Failed(String),
}

/// A scrollable list of lines with a cursor. `area` and `rows` are what the
/// last drawing gave it.
#[derive(Debug, Default)]
pub struct Pane {
    pub cursor: usize,
    pub top: usize,
    pub left: usize,
    pub area: Rect,
    /// The line drawn on each screen row: a wrapped line takes several.
    pub rows: Vec<usize>,
}

impl Pane {
    fn height(&self) -> usize {
        usize::from(self.area.height).max(1)
    }

    /// How many lines the last drawing had room for.
    fn page(&self) -> usize {
        match (self.rows.first(), self.rows.last()) {
            (Some(first), Some(last)) => last - first + 1,
            _ => self.height(),
        }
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
        if !self.rows.contains(&line) {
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

/// The `:` command line.
#[derive(Default)]
pub struct Prompt {
    /// What is typed so far, while it is open.
    pub line: Option<String>,
    history: Vec<String>,
    /// Which past command is recalled; the history's length for none.
    recalled: usize,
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
    pub prompt: Prompt,
    /// Shown in place of the link description until the next key.
    pub message: Option<String>,
    pub help: bool,
    /// Wrap long lines of code instead of cutting them off.
    pub wrap: bool,
    /// Whether each pane is shown, in the order of `Focus`.
    pub shown: [bool; 3],
    pub quit: bool,
    /// Where `:w` saves when given no name.
    pub rust_file: String,
    /// The file last saved in this session. It is ours to replace.
    pub saved: Option<String>,
}

impl App {
    pub fn new(name: String, rust_file: String, wat_doc: Arc<WatDoc>) -> Self {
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
            prompt: Prompt::default(),
            message: None,
            help: false,
            wrap: true,
            shown: [true; 3],
            quit: false,
            rust_file,
            saved: None,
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
            Update::Done(done) => {
                self.rust_doc = done.rust;
                self.links = done.links;
                if let Some(recovery) = done.recovery {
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
                KeyCode::Char('c') if self.search.typing => self.search = Search::default(),
                KeyCode::Char('c') if self.prompt.line.is_some() => self.prompt.line = None,
                KeyCode::Char('c') => self.quit = true,
                _ if self.search.typing || self.prompt.line.is_some() => {}
                KeyCode::Char('d') => self.move_cursor(|p| p.cursor + p.page() / 2),
                KeyCode::Char('u') => {
                    self.move_cursor(|p| p.cursor.saturating_sub(p.page() / 2));
                }
                _ => {}
            }
            return;
        }
        if self.search.typing {
            return self.search_key(key.code);
        }
        if let Some(line) = self.prompt.line.take() {
            return self.prompt_key(key.code, line);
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
            KeyCode::PageDown => self.move_cursor(|p| p.cursor + p.page()),
            KeyCode::PageUp => self.move_cursor(|p| p.cursor.saturating_sub(p.page())),
            KeyCode::Home | KeyCode::Char('g') => self.move_cursor(|_| 0),
            KeyCode::End | KeyCode::Char('G') => self.move_cursor(|_| usize::MAX),
            KeyCode::Left | KeyCode::Char('h') => self.scroll_sideways(-8),
            KeyCode::Right | KeyCode::Char('l') => self.scroll_sideways(8),
            KeyCode::Char('w') => self.set_wrap(!self.wrap),
            KeyCode::Char(':') => {
                self.prompt.line = Some(String::new());
                self.prompt.recalled = self.prompt.history.len();
            }
            KeyCode::Char('1') => self.toggle(Focus::Functions),
            KeyCode::Char('2') => self.toggle(Focus::Rust),
            KeyCode::Char('3') => self.toggle(Focus::Wat),
            KeyCode::Esc => self.search = Search::default(),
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

    pub fn is_shown(&self, pane: Focus) -> bool {
        self.shown[pane as usize]
    }

    /// Focus the next shown pane, `by` steps on in screen order.
    fn cycle_focus(&mut self, by: usize) {
        for _ in 0..ORDER.len() {
            self.focus = ORDER[(self.focus as usize + by) % ORDER.len()];
            if self.is_shown(self.focus) {
                break;
            }
        }
    }

    /// Focus a pane, which brings it back if it is hidden.
    fn go_to(&mut self, pane: Focus) {
        self.shown[pane as usize] = true;
        self.focus = pane;
    }

    fn toggle(&mut self, pane: Focus) {
        let shown = self.shown.iter().filter(|s| **s).count();
        if self.is_shown(pane) && shown == 1 {
            self.message = Some("This is the only pane left, so it stays".into());
            return;
        }
        self.shown[pane as usize] = !self.is_shown(pane);
        if !self.is_shown(self.focus) {
            self.cycle_focus(1);
        }
    }

    fn scroll_sideways(&mut self, by: isize) {
        if self.wrap && self.focus != Focus::Functions {
            self.message = Some("Lines are wrapped: press w to scroll sideways instead".into());
            return;
        }
        let (pane, _) = self.pane();
        pane.left = pane.left.saturating_add_signed(by);
    }

    /// From the list, start reading the function. From code, move to the
    /// matching line on the other side.
    fn jump(&mut self) {
        match self.focus {
            Focus::Functions => self.go_to(Focus::Rust),
            _ if self.target().is_none() => {
                self.message = Some("Nothing on the other side is matched to this line".into());
            }
            Focus::Rust => self.go_to(Focus::Wat),
            Focus::Wat => self.go_to(Focus::Rust),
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
                self.go_to(Focus::Rust);
                self.rust.show(line);
                self.follow();
            }
            None => self.message = Some("This contract has no unresolved holes".into()),
        }
    }

    fn set_wrap(&mut self, wrap: bool) {
        self.wrap = wrap;
        self.rust.left = 0;
        self.wat.left = 0;
        let state = if wrap { "on" } else { "off" };
        self.message = Some(format!("Line wrap {state}"));
    }

    /// `line` was taken out of the prompt, which closes unless it is put back.
    fn prompt_key(&mut self, code: KeyCode, mut line: String) {
        match code {
            KeyCode::Esc => return,
            KeyCode::Enter => {
                if !line.trim().is_empty() && self.prompt.history.last() != Some(&line) {
                    self.prompt.history.push(line.clone());
                }
                match command::parse(&line) {
                    Ok(Some(command)) => self.run(command),
                    Ok(None) => {}
                    Err(error) => self.message = Some(error),
                }
                return;
            }
            KeyCode::Backspace if line.pop().is_none() => return,
            KeyCode::Tab => {
                if let Some(completed) = command::complete(&line, &self.candidates(&line)) {
                    line = completed;
                }
            }
            KeyCode::Up | KeyCode::Down => {
                let last = self.prompt.history.len();
                let to = match code {
                    KeyCode::Up => self.prompt.recalled.saturating_sub(1),
                    _ => (self.prompt.recalled + 1).min(last),
                };
                self.prompt.recalled = to;
                line = self.prompt.history.get(to).cloned().unwrap_or_default();
            }
            KeyCode::Char(c) => line.push(c),
            _ => {}
        }
        self.prompt.line = Some(line);
    }

    pub fn candidates(&self, line: &str) -> Vec<String> {
        command::candidates(line, self.items.iter().map(|i| i.name.as_str()))
    }

    fn run(&mut self, command: Command) {
        match command {
            Command::Quit => self.quit = true,
            Command::Help => self.help = true,
            Command::Line(line) => {
                let (_, len) = self.pane();
                let line = line.saturating_sub(1).min(len.saturating_sub(1));
                self.pane().0.show(line);
                self.follow();
            }
            Command::Function(name) => {
                // A whole name wins over the start of a longer one.
                let found = (self.items.iter().position(|i| i.name == name))
                    .or_else(|| self.items.iter().position(|i| i.name.starts_with(&name)));
                let Some(i) = found else {
                    self.message = Some(format!("No function starts with \"{name}\""));
                    return;
                };
                self.functions.move_to(i, self.items.len());
                self.show_function();
                if self.focus == Focus::Functions {
                    self.go_to(Focus::Rust);
                }
            }
            Command::Hole => self.go_to_hole(true),
            Command::Wrap(wrap) => self.set_wrap(wrap),
            Command::Show(pane) => self.shown[pane as usize] = true,
            Command::Hide(pane) => {
                if self.is_shown(pane) {
                    self.toggle(pane);
                }
            }
            Command::Only(pane) => {
                self.shown = [false; 3];
                self.go_to(pane);
            }
            Command::ClearSearch => self.search = Search::default(),
            Command::Write {
                path,
                overwrite,
                quit,
            } => {
                let path = path.unwrap_or_else(|| self.rust_file.clone());
                match self.write(&path, overwrite) {
                    Ok(()) => {
                        self.message = Some(format!("Saved the Rust to {path}"));
                        self.rust_file = path.clone();
                        self.saved = Some(path);
                        self.quit = quit;
                    }
                    // Stay open, so that the reason can be read.
                    Err(error) => self.message = Some(error),
                }
            }
        }
    }

    /// Save the decompiled Rust. A file this session did not write is only
    /// replaced with `overwrite`.
    fn write(&self, path: &str, overwrite: bool) -> Result<(), String> {
        if !matches!(self.state, State::Ready) {
            return Err("There is no decompiled Rust to save yet (:q quits)".into());
        }
        let overwrite = overwrite || self.saved.as_deref() == Some(path);
        std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .create_new(!overwrite)
            .open(path)
            .and_then(|mut file| file.write_all(self.rust_doc.text.as_bytes()))
            .map_err(|e| match e.kind() {
                ErrorKind::AlreadyExists => format!("{path} exists: add ! to replace it"),
                _ => format!("Could not save {path}: {e}"),
            })
    }

    fn search_key(&mut self, code: KeyCode) {
        match code {
            KeyCode::Esc => self.search = Search::default(),
            KeyCode::Enter => {
                self.search.typing = false;
                self.find(true);
            }
            // Deleting past the start leaves the search, as in vim and less.
            KeyCode::Backspace if self.search.query.pop().is_none() => {
                self.search = Search::default();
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
            self.move_cursor(|p| {
                let row = usize::from(mouse.row - p.area.y);
                p.rows.get(row).copied().unwrap_or(p.cursor)
            });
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
        let mut app = App::new(fixture.into(), "out.rs".into(), wat.clone());
        app.update(Update::Done(Box::new(Decompiled {
            links: Links::new(&rust, &wat),
            rust,
            recovery: result.recovery,
            sdk_version: result.sdk_version,
            interfaces: result.standard_interfaces,
        })));
        let terminal = Terminal::new(TestBackend::new(140, 30)).unwrap();
        (app, terminal)
    }

    fn press(app: &mut App, terminal: &mut Terminal<TestBackend>, keys: &str) -> String {
        for c in keys.chars() {
            terminal.draw(|frame| ui::draw(frame, app)).unwrap();
            let code = match c {
                '\n' => KeyCode::Enter,
                '\t' => KeyCode::Tab,
                '\x1b' => KeyCode::Esc,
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
    fn long_lines_wrap_until_told_not_to() {
        let (mut app, _) = explore("test_auth");
        let mut terminal = Terminal::new(TestBackend::new(100, 40)).unwrap();
        // The end of a line that is wider than the pane.
        let end = "a.into_val(&env)])";
        let screen = press(&mut app, &mut terminal, "\n");
        assert!(screen.contains(end), "{screen}");
        let screen = press(&mut app, &mut terminal, "w");
        assert!(!screen.contains(end), "{screen}");
    }

    #[test]
    fn the_cursor_stays_on_screen_among_wrapped_lines() {
        let (mut app, _) = explore("test_liquidity_pool");
        let mut terminal = Terminal::new(TestBackend::new(50, 16)).unwrap();
        press(&mut app, &mut terminal, "\ng");
        while app.rust.cursor + 1 < app.rust_doc.lines.len() {
            press(&mut app, &mut terminal, "j");
            assert!(app.rust.rows.contains(&app.rust.cursor));
            assert!(app.wat.rows.contains(&app.wat.cursor));
        }
    }

    #[test]
    fn escape_leaves_a_search_being_typed_and_clears_a_finished_one() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "\n/auth");
        assert!(screen.contains("Esc cancel"), "{screen}");
        let at = app.rust.cursor;
        press(&mut app, &mut terminal, "\x1b");
        assert!(!app.search.typing && app.search.query.is_empty());
        assert_eq!(app.rust.cursor, at);

        let screen = press(&mut app, &mut terminal, "/auth\n");
        assert!(screen.contains("Esc clear"), "{screen}");
        let at = app.rust.cursor;
        let screen = press(&mut app, &mut terminal, "\x1bn");
        assert!(!screen.contains("Esc clear"), "{screen}");
        assert_eq!(app.rust.cursor, at);

        // Ctrl+C leaves the search, not the explorer.
        press(&mut app, &mut terminal, "/x");
        app.key(KeyEvent::new(KeyCode::Char('c'), KeyModifiers::CONTROL));
        assert!(!app.search.typing && !app.quit);
    }

    #[test]
    fn commands_run_from_the_prompt() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, ":fn fn");
        assert!(
            screen.contains(":fn fn") && screen.contains("fn1  fn2"),
            "{screen}"
        );
        press(&mut app, &mut terminal, "2\n");
        let at = app.rust_doc.function_at(app.rust.cursor).unwrap();
        assert_eq!((at.name.as_str(), app.focus), ("fn2", Focus::Rust));
        press(&mut app, &mut terminal, ":3\n");
        assert_eq!(app.rust.cursor, 2);
        press(&mut app, &mut terminal, ":only rust\n:nowrap\n");
        assert_eq!((app.shown, app.wrap), ([false, true, false], false));
        let screen = press(&mut app, &mut terminal, ":nope\n");
        assert!(screen.contains("Not a command: nope"), "{screen}");
        // Keys typed into the prompt are text, and Esc leaves it.
        press(&mut app, &mut terminal, ":q\x1b");
        assert!(!app.quit && app.prompt.line.is_none());
        press(&mut app, &mut terminal, ":");
        app.key(KeyCode::Up.into());
        assert_eq!(app.prompt.line.as_deref(), Some("nope"));
        press(&mut app, &mut terminal, "\x1b:q\n");
        assert!(app.quit);
    }

    #[test]
    fn writing_does_not_replace_a_file_unless_told_to() {
        let (mut app, _) = explore("test_auth");
        let mut terminal = Terminal::new(TestBackend::new(300, 30)).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.rs");
        std::fs::write(&path, "mine").unwrap();
        let path = path.to_str().unwrap();
        app.rust_file = path.into();

        // `:wq` that cannot save does not quit either.
        let screen = press(&mut app, &mut terminal, ":wq\n");
        assert!(screen.contains("add ! to replace it") && !app.quit);
        assert_eq!(std::fs::read_to_string(path).unwrap(), "mine");
        press(&mut app, &mut terminal, ":w!\n");
        assert_eq!(std::fs::read_to_string(path).unwrap(), app.rust_doc.text);
        // Now it is this session's own file.
        press(&mut app, &mut terminal, ":wq\n");
        assert!(app.quit);

        app.state = State::Failed(String::new());
        assert!(app.write(path, true).is_err());
    }

    #[test]
    fn panes_hide_and_come_back() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "13");
        assert!(!screen.contains("Functions") && !screen.contains("Bytecode"));
        assert_eq!(app.focus, Focus::Rust);
        // The last pane stays, and Tab has nowhere else to go.
        press(&mut app, &mut terminal, "2\t");
        assert!(app.is_shown(Focus::Rust) && app.focus == Focus::Rust);
        // Crossing to a hidden pane brings it back.
        let screen = press(&mut app, &mut terminal, "/for_args\n\n");
        assert!(screen.contains("Bytecode"));
        assert_eq!(app.focus, Focus::Wat);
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
