//! What the explorer shows and how input changes it. Drawing is in `ui`.

use super::agent::{self, Agent, Running, Turn};
use super::chat::{Action, Chat};
use super::command::{self, Command};
use super::facts::Facts;
use super::link::{Durability, Links, Target};
use super::mention::Mention;
use super::names::{self, Names, Symbol};
use super::overview;
use super::page::{self, Page};
use super::rust_doc::RustDoc;
use super::storage::{self, Access};
use super::storage_map::{self, Outcome};
use super::theme::{self, Theme};
use super::ui;
use super::view::{Place, Spot};
use super::wat_doc::{WatAnchor, WatDoc};
use super::wat_words;
use crate::input::Network;
use crate::rex::Source;
use crate::{docs, portal};
use ratatui::crossterm::event::{
    KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind,
};
use ratatui::layout::Rect;
use ratatui::style::Stylize;
use ratatui::text::{Line, Span};
use soroban_ret::{FnRecovery, RecoveryReport};
use std::cell::OnceCell;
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

/// The same in a file, for the tools of an agent that reads the contract too.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Known {
    /// SHA-256 of the contract's code, in hexadecimal.
    pub hash: String,
    pub rust: String,
    pub recovery: Option<RecoveryReport>,
    pub sdk_version: Option<String>,
    pub interfaces: Vec<String>,
}

impl Known {
    pub fn into_decompiled(self, wat: &WatDoc) -> Decompiled {
        let rust = RustDoc::new(self.rust);
        Decompiled {
            links: Links::new(&rust, wat),
            rust,
            recovery: self.recovery,
            sdk_version: self.sdk_version,
            interfaces: self.interfaces,
        }
    }
}

pub enum Update {
    /// Types and signatures, ready long before the bodies of a large contract.
    Signatures(RustDoc),
    Done(Box<Decompiled>),
    Failed(String),
    /// The agent that would answer, and what it is signed in with.
    Account(Option<(Agent, agent::Account)>),
    /// Whether the network has newer code than the saved copy shown.
    Upgraded(Result<bool, String>),
    Portal {
        /// Which `PortalRequest` this answers.
        number: usize,
        answer: Result<PortalAnswer, String>,
    },
    /// What an agent does about the question with this number.
    Chat {
        turn: usize,
        event: agent::Event,
    },
}

pub enum PortalQuestion {
    Search(String),
    Finding(u32),
}

pub enum PortalAnswer {
    Findings { query: String, page: portal::Page },
    Finding(Box<portal::Finding>),
}

/// A lookup to run in the background.
pub struct PortalRequest {
    pub number: usize,
    pub question: PortalQuestion,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Focus {
    Functions,
    Rust,
    Wat,
}

/// The title of the box that says what the contract is.
const ABOUT: &str = "About this contract";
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
    /// For each of these rows, the column that its text starts at and the
    /// character of the line that stands there.
    pub starts: Vec<(usize, usize)>,
    /// The name chosen on a line, counted from the left.
    pub name: Option<(usize, usize)>,
}

impl Pane {
    fn height(&self) -> usize {
        usize::from(self.area.height).max(1)
    }

    /// Columns for code in a pane of `len` lines: a mark, the line number and
    /// a space come before it.
    pub fn text_width(&self, len: usize) -> usize {
        let digits = len.max(1).to_string().len();
        usize::from(self.area.width).saturating_sub(digits + 2)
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

/// Whether a key is pressed with Ctrl. Windows reports AltGr, which types
/// characters such as `@` on many keyboards, as both Ctrl and Alt.
pub fn is_control(key: &KeyEvent) -> bool {
    key.modifiers.contains(KeyModifiers::CONTROL) && !key.modifiers.contains(KeyModifiers::ALT)
}

/// A box of text over the panes.
pub struct Popup {
    pub title: String,
    pub page: Page,
    pub scroll: u16,
    /// Findings to choose from, shown in place of the text.
    pub findings: Vec<portal::Finding>,
    /// The finding that is shown, in place of the text.
    pub finding: Option<portal::Finding>,
    /// Places in the code to choose from.
    pub places: Vec<(Focus, names::Place)>,
    /// How each choice is shown; findings are laid out when drawn.
    pub rows: Vec<Line<'static>>,
    /// Contracts to choose from, one for each row.
    pub sources: Vec<Source>,
    pub selected: usize,
    /// The help, whose keys are drawn as keys.
    pub help: bool,
    /// Where it was drawn, border included, and its first row.
    pub area: Rect,
    pub top: usize,
}

/// A question to put to an agent in the background.
pub struct ChatRequest {
    pub number: usize,
    pub turn: Turn,
    pub running: Running,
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
    /// What the names in the code refer to, once it is needed.
    rust_names: OnceCell<Names>,
    /// Where the Rust uses storage, found when first asked for.
    storage: OnceCell<Vec<storage::Use>>,
    wat_names: OnceCell<Names>,
    /// `g` was pressed: the next key says what for.
    going: bool,
    /// Where the user jumped from, the latest last.
    came_from: Vec<Position>,
    pub search: Search,
    pub prompt: Prompt,
    /// Shown in place of the link description until the next key.
    pub message: Option<String>,
    pub popup: Option<Popup>,
    /// The storage map, while it is open.
    pub storage_map: Option<storage_map::Map>,
    /// Wrap long lines of code instead of cutting them off.
    pub wrap: bool,
    pub colors: theme::Choice,
    /// The theme that suits the terminal.
    pub detected: Theme,
    /// Whether each pane is shown, in the order of `Focus`.
    pub shown: [bool; 3],
    /// The window is too narrow to keep the function list open beside the
    /// code, so it is on screen only while it has the focus.
    pub list_folded: bool,
    pub quit: bool,
    /// Where `:w` saves when given no name.
    pub rust_file: String,
    /// The file last saved in this session. It is ours to replace.
    pub saved: Option<String>,
    /// How an agent's tools name this contract.
    pub reference: String,
    /// Names the contract's code.
    pub hash: String,
    /// What was decompiled, until it is written down for an agent.
    pub known: Option<Known>,
    pub chat: Chat,
    pub agent_setup: agent::Setup,
    pub chat_request: Option<ChatRequest>,
    /// Text for the clipboard.
    pub copy_request: Option<String>,
    /// A conversation to go on with in the agent's own interface, once drawing
    /// is out of its way.
    pub full_request: Option<(Agent, String)>,
    pub portal_request: Option<PortalRequest>,
    /// The Security Portal's API key is to be saved, or forgotten.
    pub portal_key_request: Option<Option<String>>,
    /// The API key as typed so far, while it is asked for. It is not shown.
    pub secret: Option<String>,
    /// Raven is to be turned on, with a sign-in, or off.
    pub raven_request: Option<bool>,
    /// Another contract to show in place of this one.
    pub load_request: Option<Source>,
    /// The contract that is being looked for, as the user named it.
    pub opening: Option<String>,
    /// It was found, and waits until the user is done here.
    pub is_found: bool,
    /// Number of the lookup being waited for. A late answer to another one, or
    /// to one the user gave up on, is dropped.
    waiting: Option<usize>,
    /// The network is being asked whether this code is still current.
    pub checking: bool,
    /// Shown beside the contract's name.
    pub notice: Option<&'static str>,
    lookups: usize,
    /// The findings to go back to from one of them.
    findings: Option<Popup>,
    /// Where the user was last time, and the position it gave. It is applied
    /// again when the Rust arrives, unless the user has moved on by then.
    resuming: Option<(Place, Position)>,
}

/// The focused pane and every pane's cursor.
type Position = (Focus, [usize; 3]);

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
            rust_names: OnceCell::new(),
            storage: OnceCell::new(),
            wat_names: OnceCell::new(),
            going: false,
            came_from: Vec::new(),
            search: Search::default(),
            prompt: Prompt::default(),
            message: None,
            popup: None,
            storage_map: None,
            wrap: true,
            colors: theme::Choice::Auto,
            detected: Theme::Terminal,
            shown: [true; 3],
            list_folded: false,
            quit: false,
            rust_file,
            saved: None,
            reference: String::new(),
            hash: String::new(),
            known: None,
            chat: Chat::default(),
            agent_setup: agent::Setup::default(),
            chat_request: None,
            copy_request: None,
            full_request: None,
            portal_request: None,
            raven_request: None,
            portal_key_request: None,
            secret: None,
            load_request: None,
            opening: None,
            is_found: false,
            waiting: None,
            checking: false,
            notice: None,
            lookups: 0,
            findings: None,
            resuming: None,
        };
        app.name_functions();
        app.show_function();
        app
    }

    pub fn is_loading(&self) -> bool {
        matches!(self.state, State::Loading { .. })
    }

    /// Whether something typed is not finished, which must not be lost.
    pub fn is_typing(&self) -> bool {
        self.secret.is_some()
            || self.search.typing
            || self.prompt.line.is_some()
            || (self.chat.focused && !self.chat.input.text.is_empty())
    }

    /// Whether the user is in the middle of something that opening another
    /// contract would end: typing, an answer, or a box that is read.
    pub fn is_busy(&self) -> bool {
        self.is_typing()
            || self.chat.running.is_some()
            || self.chat.queued.is_some()
            || self.waiting.is_some()
            || self.popup.is_some()
            || self.storage_map.is_some()
    }

    pub fn not_opened(&mut self, error: &str) {
        self.opening = None;
        self.message = Some(format!("Not opened: {error}"));
    }

    /// Whether something in the background will change the screen.
    pub fn is_waiting(&self) -> bool {
        self.is_loading()
            || self.checking
            || self.waiting.is_some()
            || self.opening.is_some()
            || self.chat.running.is_some()
            || self.chat.account_pending
    }

    fn position(&self) -> Position {
        let cursors = [&self.functions, &self.rust, &self.wat].map(|pane| pane.cursor);
        (self.focus, cursors)
    }

    /// Where the user is, to return to next time.
    pub fn place(&self) -> Place {
        if let Some((place, position)) = &self.resuming
            && *position == self.position()
        {
            return place.clone();
        }
        let spot = |pane: &Pane, start: usize| Spot {
            line: pane.cursor - start,
            above: pane.cursor.saturating_sub(pane.top),
            left: pane.left,
        };
        let function = self.rust_doc.function_at(self.rust.cursor);
        let selected = self.items.get(self.functions.cursor);
        Place {
            focus: self.focus,
            function: selected.map_or(String::new(), |i| i.name.clone()),
            rust_function: function.map(|f| f.name.clone()),
            rust: spot(&self.rust, function.map_or(0, |f| f.lines.start)),
            wat: spot(&self.wat, 0),
        }
    }

    pub fn resume(&mut self, place: Place) {
        self.focus = place.focus;
        if !self.is_shown(self.focus) {
            self.cycle_focus(1);
        }
        self.select(&place.function);
        // Scrolled to the cursor once the height of the list is known.
        self.functions.top = 0;
        let wrap = self.wrap;
        let put = |pane: &mut Pane, spot: &Spot, lines: Range<usize>| {
            let last = lines.end.saturating_sub(1);
            pane.cursor = lines.start.saturating_add(spot.line).min(last);
            pane.top = pane.cursor.saturating_sub(spot.above);
            pane.left = if wrap { 0 } else { spot.left };
        };
        let rust = match &place.rust_function {
            Some(name) => self.rust_lines(name),
            None => Some(0..self.rust_doc.lines.len()),
        };
        if let Some(lines) = rust {
            put(&mut self.rust, &place.rust, lines);
        }
        put(&mut self.wat, &place.wat, 0..self.wat_doc.lines.len());
        self.resuming = self.is_loading().then(|| (place, self.position()));
    }

    pub fn update(&mut self, update: Update) {
        let update = match update {
            Update::Portal { number, answer } => {
                if self.waiting == Some(number) {
                    self.waiting = None;
                    self.message = None;
                    self.show_answer(answer);
                }
                return;
            }
            Update::Chat { turn, event } => {
                let was_running = self.chat.running.is_some();
                self.chat.update(turn, event);
                if was_running && self.chat.running.is_none() {
                    self.answered();
                }
                return;
            }
            Update::Account(found) => return self.chat.signed_in(found),
            Update::Upgraded(answer) => {
                self.checking = false;
                self.notice = match answer {
                    Ok(false) => None,
                    Ok(true) => Some("OLD CODE: upgraded since, reopen to see the new code"),
                    Err(_) => Some("saved copy, could not check for newer code"),
                };
                return;
            }
            update => update,
        };
        let resuming = self.resuming.take();
        let resuming = resuming.filter(|(_, position)| *position == self.position());
        // Bodies move every line, so go back to the function being read rather
        // than to the line number.
        let reading = self
            .rust_doc
            .function_at(self.rust.cursor)
            .map(|f| (f.name.clone(), self.rust.cursor - f.lines.start));
        self.storage_map = None;
        match update {
            Update::Signatures(rust) => {
                self.rust_doc = rust;
                self.rust_names = OnceCell::new();
                self.storage = OnceCell::new();
            }
            Update::Done(done) => {
                self.known = Some(Known {
                    hash: self.hash.clone(),
                    rust: done.rust.text.clone(),
                    recovery: done.recovery.clone(),
                    sdk_version: done.sdk_version.clone(),
                    interfaces: done.interfaces.clone(),
                });
                self.rust_doc = done.rust;
                self.rust_names = OnceCell::new();
                self.storage = OnceCell::new();
                // Lines have moved.
                self.rust.name = None;
                self.came_from.clear();
                let listed = |popup: &Popup| popup.places.iter().any(|(p, _)| *p == Focus::Rust);
                if self.popup.as_ref().is_some_and(listed) {
                    self.popup = None;
                    self.message =
                        Some("The function bodies are here now: press gr to list again".into());
                }
                self.links = done.links;
                if let Some(recovery) = done.recovery {
                    let holes = recovery.holes();
                    self.summary = Some(format!(
                        "{} of {} functions fully recovered, {holes} missing part{}",
                        recovery.fully_recovered(),
                        recovery.spec_functions(),
                        if holes == 1 { "" } else { "s" }
                    ));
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
                self.name_functions();
                self.state = State::Ready;
            }
            Update::Failed(error) => self.state = State::Failed(error),
            Update::Account(..)
            | Update::Upgraded(_)
            | Update::Portal { .. }
            | Update::Chat { .. } => {}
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
        if let Some((place, _)) = resuming {
            self.resume(place);
        }
    }

    /// Tell the chat which names are links.
    fn name_functions(&mut self) {
        let names = self.items.iter().map(|item| item.name.clone()).collect();
        self.chat.transcript.set_functions(names);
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
        // A `g` waits for the very next key only.
        let going = std::mem::take(&mut self.going);
        if let Some(secret) = self.secret.take() {
            return self.secret_key(key, secret);
        }
        let typing = self.search.typing || self.prompt.line.is_some();
        if key.code == KeyCode::F(1) && self.popup.is_none() && !typing {
            return self.show_help();
        }
        if key.code == KeyCode::Esc && !typing && self.waiting.take().is_some() {
            return;
        }
        // Esc is for what is in front first.
        let covered = typing || self.popup.is_some() || self.storage_map.is_some();
        let asking =
            self.chat.focused && (self.chat.running.is_some() || !self.chat.input.text.is_empty());
        if key.code == KeyCode::Esc && !covered && !asking && self.opening.take().is_some() {
            self.message = Some("Stopped: this contract stays open".into());
            return;
        }
        let elsewhere = self.search.typing
            || self.prompt.line.is_some()
            || self.popup.is_some()
            || self.storage_map.is_some();
        if self.chat.focused && !elsewhere {
            return self.chat_key(key);
        }
        if is_control(&key) {
            match key.code {
                KeyCode::Char('c') if self.search.typing => self.search = Search::default(),
                KeyCode::Char('c') if self.prompt.line.is_some() => self.prompt.line = None,
                KeyCode::Char('c') => self.quit = true,
                _ if typing || self.popup.is_some() || self.storage_map.is_some() => {}
                KeyCode::Char('d') => self.move_cursor(|p| p.cursor + p.page() / 2),
                KeyCode::Char('u') => {
                    self.move_cursor(|p| p.cursor.saturating_sub(p.page() / 2));
                }
                KeyCode::Char('o') => self.go_back(),
                // Most terminals send Ctrl+] as Ctrl+5.
                KeyCode::Char(']' | '5') => self.go_to_definition(),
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
        if let Some(popup) = self.popup.take() {
            return self.popup_key(key.code, popup);
        }
        if let Some(map) = &mut self.storage_map {
            let outcome = map.key(key.code);
            return self.storage_map_did(outcome);
        }
        if going {
            match key.code {
                KeyCode::Char('g') => return self.move_cursor(|_| 0),
                KeyCode::Char('d') => return self.go_to_definition(),
                KeyCode::Char('r') => return self.list_references(),
                KeyCode::Esc => return,
                _ => {}
            }
        }
        match key.code {
            KeyCode::Char('g') => {
                self.going = true;
                self.message = Some("g: first line   d: definition   r: references".into());
            }
            KeyCode::F(12) if key.modifiers.contains(KeyModifiers::SHIFT) => {
                self.list_references();
            }
            KeyCode::F(12) => self.go_to_definition(),
            KeyCode::Backspace => self.go_back(),
            // Too easy to hit by accident to quit on.
            KeyCode::Char('q') => {
                self.message = Some("To quit, type :q and press Enter".into());
            }
            KeyCode::Char('?') => self.show_help(),
            KeyCode::Char('o') => self.show_overview(),
            KeyCode::Char('s') => self.show_storage(),
            KeyCode::Char('K') => self.explain(None),
            // Not sent at once: a stray key must not start a conversation.
            KeyCode::Char('p') => self.open_prompt("findings "),
            KeyCode::Char('a') => self.open_chat(),
            KeyCode::Tab if self.chat.shown && self.is_last_pane() => self.open_chat(),
            KeyCode::Tab => self.cycle_focus(1),
            KeyCode::BackTab if self.chat.shown && self.is_first_pane() => self.open_chat(),
            KeyCode::BackTab => self.cycle_focus(2),
            KeyCode::Down | KeyCode::Char('j') => self.move_cursor(|p| p.cursor + 1),
            KeyCode::Up | KeyCode::Char('k') => self.move_cursor(|p| p.cursor.saturating_sub(1)),
            KeyCode::PageDown => self.move_cursor(|p| p.cursor + p.page()),
            KeyCode::PageUp => self.move_cursor(|p| p.cursor.saturating_sub(p.page())),
            KeyCode::Home => self.move_cursor(|_| 0),
            KeyCode::End | KeyCode::Char('G') => self.move_cursor(|_| usize::MAX),
            KeyCode::Left | KeyCode::Char('h') => self.step_sideways(false),
            KeyCode::Right | KeyCode::Char('l') => self.step_sideways(true),
            KeyCode::Char('w') => self.set_wrap(!self.wrap),
            KeyCode::Char(':') => self.open_prompt(""),
            KeyCode::Char('1') => self.toggle(Focus::Functions),
            KeyCode::Char('2') => self.toggle(Focus::Rust),
            KeyCode::Char('3') => self.toggle(Focus::Wat),
            KeyCode::Char('4') if self.chat.shown => self.close_chat(),
            KeyCode::Char('4') => self.open_chat(),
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

    /// Whether a pane is on the screen now.
    fn is_visible(&self, pane: Focus) -> bool {
        let folded = pane == Focus::Functions && self.list_folded && self.focus != pane;
        self.is_shown(pane) && !folded
    }

    fn is_first_pane(&self) -> bool {
        ORDER.iter().find(|p| self.is_visible(**p)) == Some(&self.focus)
    }

    fn is_last_pane(&self) -> bool {
        ORDER.iter().rfind(|p| self.is_visible(**p)) == Some(&self.focus)
    }

    fn open_chat(&mut self) {
        self.chat.shown = true;
        self.chat.focused = true;
    }

    /// Hide the conversation. An answer goes on in the background.
    fn close_chat(&mut self) {
        self.chat.shown = false;
        self.leave_chat();
    }

    /// Back to the code, which must then be on the screen.
    fn leave_chat(&mut self) {
        self.chat.focused = false;
        self.chat.large = false;
    }

    fn chat_key(&mut self, key: KeyEvent) {
        match self.chat.key(key) {
            Action::Send(question) => self.ask(None, &question),
            Action::Leave => self.leave_chat(),
            // On from the last pane to the first, or back from the first to
            // the last: the chat stands between them.
            Action::Next => {
                self.leave_chat();
                self.focus = Focus::Wat;
                self.cycle_focus(1);
            }
            Action::Previous => {
                self.leave_chat();
                self.focus = Focus::Functions;
                self.cycle_focus(2);
            }
            Action::Command => self.open_prompt(""),
            Action::Open(mention) => self.open_mention(mention),
            Action::Recall(by) => self.recall(by),
            Action::Copy => self.copy_answer(),
            Action::Nothing => {}
        }
    }

    /// Show what the chat names. The keys stay with the chat.
    fn open_mention(&mut self, mention: Mention) {
        let rust = |line: usize| (Focus::Rust, line);
        let found = match &mention {
            Mention::Steps => {
                self.chat.show_all_steps(!self.chat.all_steps);
                return;
            }
            Mention::Question(question) => {
                self.chat.input.set(question.clone());
                return;
            }
            Mention::Rust(_) if self.is_loading() => {
                self.message = Some("Still decompiling".into());
                return;
            }
            Mention::Rust(line) => (*line < self.rust_doc.lines.len()).then_some(rust(*line)),
            Mention::Wat(line) => (*line < self.wat_doc.lines.len()).then_some((Focus::Wat, *line)),
            Mention::Function(name) => {
                let lines = self.rust_lines(name).map(|lines| rust(lines.start));
                lines.or_else(|| {
                    let export = self.wat_doc.exports.iter().find(|e| e.name == *name);
                    export.map(|e| (Focus::Wat, e.line))
                })
            }
            Mention::WatFunction(index) => {
                let function = self.wat_doc.functions.iter().find(|f| f.index == *index);
                function.map(|f| (Focus::Wat, f.lines.start))
            }
        };
        let Some((pane, line)) = found else {
            self.message = Some(match mention {
                Mention::WatFunction(index) => {
                    format!("Function {index} has no code here: it may be a host function")
                }
                _ => "There is no such line in this contract".into(),
            });
            return;
        };
        self.leave_from_here();
        self.shown[pane as usize] = true;
        self.focus = pane;
        self.chat.large = false;
        self.pane().0.show(line);
        self.follow();
    }

    /// Questions that suit where the user is.
    pub fn suggestions(&self) -> Vec<String> {
        let subject = self.subject();
        let mut questions = Vec::new();
        if subject != "this contract" {
            questions.extend([
                format!("Explain {subject} step by step"),
                format!("Who can call {subject}, and what does it check?"),
                format!("What could go wrong in {subject}?"),
            ]);
        }
        let function = match self.focus {
            Focus::Wat => None,
            _ if self.is_loading() => None,
            _ => self.rust_doc.function_at(self.rust.cursor),
        };
        let holes = |lines: &Range<usize>| {
            let mut holes = self.rust_doc.holes.iter();
            holes.any(|hole| lines.contains(hole))
        };
        if function.is_some_and(|f| holes(&f.lines)) {
            questions.push(format!(
                "Work out the missing parts of {subject} from its bytecode"
            ));
        }
        questions.extend([
            "What does this contract do?".into(),
            "Which functions change balances or permissions, and who may call them?".into(),
        ]);
        questions
    }

    /// Put an earlier question in the input, or on the other side of what was
    /// typed, a suggested one.
    fn recall(&mut self, by: isize) {
        let questions = self.chat.questions();
        let suggestions = self.suggestions();
        let (typed, at) = match &self.chat.recalled {
            Some((typed, at)) => (typed.clone(), *at),
            None => (self.chat.input.text.clone(), 0),
        };
        let to = (at + by).clamp(-(questions.len() as isize), suggestions.len() as isize);
        let text = match to {
            0 => typed.clone(),
            1.. => suggestions[to as usize - 1].clone(),
            _ => questions[questions.len() - to.unsigned_abs()].to_string(),
        };
        self.chat.input.set(text);
        self.chat.recalled = (to != 0).then_some((typed, to));
    }

    fn copy_answer(&mut self) {
        self.copy_request = self.chat.answer();
        self.message = Some(match self.copy_request {
            Some(_) => "Copied the last answer".into(),
            None => "There is no answer to copy yet".into(),
        });
    }

    /// The agent is done: ask what was typed meanwhile, or tell a user who is
    /// not looking at the chat.
    fn answered(&mut self) {
        if let Some(question) = self.chat.queued.take() {
            self.ask(None, &question);
        } else if !self.chat.shown {
            let agent = self.chat.said.agent.map_or("The agent", Agent::name);
            self.message = Some(format!("{agent} is done: press a to read the answer"));
        }
    }

    /// Text pasted into the terminal, which can have several lines.
    pub fn paste(&mut self, text: &str) {
        let text = text.replace("\r\n", "\n").replace('\r', "\n");
        let line = text.lines().next().unwrap_or_default();
        if let Some(secret) = &mut self.secret {
            *secret += line;
        } else if self.search.typing {
            self.search.query += line;
        } else if let Some(typed) = &mut self.prompt.line {
            *typed += line;
        } else if self.chat.focused {
            self.chat.input.insert(&text);
        }
    }

    /// Focus the next pane on the screen, `by` steps on in screen order.
    fn cycle_focus(&mut self, by: usize) {
        let mut next = self.focus;
        for _ in 0..ORDER.len() {
            next = ORDER[(next as usize + by) % ORDER.len()];
            // A folded list is not on the screen, so only its key opens it.
            let folded = next == Focus::Functions && self.list_folded;
            if self.is_shown(next) && !folded {
                self.focus = next;
                return;
            }
        }
        // Nothing else is on the screen: a hidden focus still has to move.
        if !self.is_shown(self.focus) {
            self.focus = Focus::Functions;
        }
    }

    /// Focus a pane, which brings it back if it is hidden.
    fn go_to(&mut self, pane: Focus) {
        self.shown[pane as usize] = true;
        self.focus = pane;
        self.leave_chat();
    }

    fn toggle(&mut self, pane: Focus) {
        match self.is_visible(pane) {
            true => self.hide(pane),
            false => self.show_pane(pane),
        }
    }

    fn show_pane(&mut self, pane: Focus) {
        self.shown[pane as usize] = true;
        // A folded list is only on the screen while it has the focus, so
        // showing it means going to it.
        if pane == Focus::Functions && self.list_folded && !self.is_visible(pane) {
            self.go_to(pane);
            self.message = Some(
                "The window is too narrow to keep the function list open: it closes when you \
                 leave it"
                    .into(),
            );
        }
    }

    fn hide(&mut self, pane: Focus) {
        let shown = self.shown.iter().filter(|s| **s).count();
        if self.is_shown(pane) && shown == 1 {
            self.message = Some("This is the only pane left, so it stays".into());
            return;
        }
        self.shown[pane as usize] = false;
        if !self.is_shown(self.focus) {
            self.cycle_focus(1);
        }
    }

    fn names(&self, pane: Focus) -> Option<&Names> {
        match pane {
            Focus::Functions => None,
            Focus::Rust => Some(
                self.rust_names
                    .get_or_init(|| Names::of_rust(&self.rust_doc)),
            ),
            Focus::Wat => Some(self.wat_names.get_or_init(|| Names::of_wat(&self.wat_doc))),
        }
    }

    fn code_pane(&self, pane: Focus) -> &Pane {
        match pane {
            Focus::Functions => &self.functions,
            Focus::Rust => &self.rust,
            Focus::Wat => &self.wat,
        }
    }

    /// The name that the user has chosen on the focused line.
    fn chosen_name(&self) -> Option<&names::Name> {
        let pane = self.code_pane(self.focus);
        let (_, n) = pane.name.filter(|(line, _)| *line == pane.cursor)?;
        self.names(self.focus)?.on(pane.cursor).get(n)
    }

    /// The name that keys act on: the chosen one, or else the first on the
    /// line that is defined elsewhere.
    fn current_name(&self) -> Option<(usize, &names::Name)> {
        let pane = self.code_pane(self.focus);
        let names = self.names(self.focus)?;
        let on = names.on(pane.cursor);
        let chosen = pane.name.filter(|(line, _)| *line == pane.cursor);
        let elsewhere = |n: &names::Name| names.symbols[n.symbol].place.line != pane.cursor;
        let n = match chosen {
            Some((_, n)) => n,
            None => on.iter().position(elsewhere).unwrap_or(0),
        };
        on.get(n).map(|name| (n, name))
    }

    fn current_symbol(&self) -> Option<&Symbol> {
        let (_, name) = self.current_name()?;
        Some(&self.names(self.focus)?.symbols[name.symbol])
    }

    /// What to mark in a line of the focused pane: the characters of the name
    /// that keys act on, and of other uses of a chosen one.
    pub fn marks(&self, pane: Focus, line: usize) -> (Option<Range<usize>>, Vec<Range<usize>>) {
        if pane != self.focus || self.names(pane).is_none() {
            return (None, Vec::new());
        }
        let current = (line == self.code_pane(pane).cursor)
            .then(|| self.current_name())
            .flatten()
            .map(|(_, name)| name.columns.clone());
        let others = self.chosen_name().map_or(Vec::new(), |chosen| {
            let on = self.names(pane).map_or(&[][..], |names| names.on(line));
            let same = on.iter().filter(|n| n.symbol == chosen.symbol);
            let same = same.map(|n| n.columns.clone());
            same.filter(|c| Some(c) != current.as_ref()).collect()
        });
        (current, others)
    }

    /// Choose the next name on the line, or scroll when there is none.
    fn step_sideways(&mut self, right: bool) {
        let line = self.code_pane(self.focus).cursor;
        let count = self.names(self.focus).map_or(0, |n| n.on(line).len());
        let next = self.current_name().and_then(|(n, _)| match right {
            true => Some(n + 1).filter(|n| *n < count),
            false => n.checked_sub(1),
        });
        match next {
            Some(n) => self.choose_name(line, n),
            None if self.wrap && count > 0 => {
                self.message = Some("There are no more names on this line to go to".into());
            }
            None => self.scroll_sideways(if right { 8 } else { -8 }),
        }
    }

    /// Choose a name, and scroll so that it can be seen.
    fn choose_name(&mut self, line: usize, n: usize) {
        let columns =
            (self.names(self.focus)).and_then(|names| Some(names.on(line).get(n)?.columns.clone()));
        let wrap = self.wrap;
        let (pane, len) = self.pane();
        pane.name = Some((line, n));
        if let (false, Some(columns)) = (wrap, columns) {
            let width = pane.text_width(len);
            if columns.start < pane.left {
                pane.left = columns.start.saturating_sub(width / 4);
            } else if columns.end > pane.left + width {
                pane.left = (columns.end + width / 4)
                    .saturating_sub(width)
                    .min(columns.start);
            }
        }
    }

    /// Remember where the user is, to come back to.
    fn leave_from_here(&mut self) {
        const MAX_JUMPS: usize = 100;
        let here = self.position();
        if self.came_from.last() != Some(&here) {
            self.came_from.push(here);
        }
        if self.came_from.len() > MAX_JUMPS {
            self.came_from.remove(0);
        }
    }

    fn go_back(&mut self) {
        let here = self.position();
        while let Some((focus, [function, rust, wat])) = self.came_from.pop() {
            if (focus, [function, rust, wat]) == here {
                continue;
            }
            self.go_to(focus);
            self.functions.move_to(function, self.items.len());
            self.rust
                .show(rust.min(self.rust_doc.lines.len().saturating_sub(1)));
            self.wat.show(wat);
            return;
        }
        self.message = Some("You have not jumped from anywhere yet".into());
    }

    fn go_to_place(&mut self, pane: Focus, place: &names::Place) {
        self.leave_from_here();
        self.go_to(pane);
        self.pane().0.show(place.line);
        let on = self
            .names(pane)
            .map_or(&[][..], |names| names.on(place.line));
        if let Some(n) = on.iter().position(|n| n.columns == place.columns) {
            self.choose_name(place.line, n);
        }
        self.follow();
    }

    fn no_name(&self) -> String {
        match self.focus {
            Focus::Functions => "Open the function first, with Enter".into(),
            _ => "There is no name on this line that is defined in this contract".into(),
        }
    }

    fn go_to_definition(&mut self) {
        if self.focus == Focus::Functions {
            return self.jump();
        }
        let Some(symbol) = self.current_symbol() else {
            self.message = Some(self.no_name());
            return;
        };
        let place = symbol.place.clone();
        if self.current_name().is_some_and(|(_, n)| {
            n.columns == place.columns && self.code_pane(self.focus).cursor == place.line
        }) {
            self.message = Some(format!(
                "{} is defined here: gr lists where it is used",
                symbol.name
            ));
            return;
        }
        self.go_to_place(self.focus, &place);
    }

    fn list_references(&mut self) {
        match self.current_symbol() {
            Some(symbol) => {
                let (title, places) = references(symbol);
                self.show_places(self.focus, &title, places);
            }
            None => self.message = Some(self.no_name()),
        }
    }

    fn show_places(&mut self, pane: Focus, title: &str, places: Vec<names::Place>) {
        let function = |place: &names::Place| match pane {
            Focus::Wat => {
                let function = self.wat_doc.function_at(place.line);
                function.map(|f| format!("function {}", f.index))
            }
            _ => (self.rust_doc.function_at(place.line)).map(|f| f.name.clone()),
        };
        let functions: Vec<String> = (places.iter())
            .map(|place| function(place).unwrap_or_default())
            .collect();
        let longest = functions.iter().map(|name| name.chars().count()).max();
        let width = longest.unwrap_or(0).min(40);
        let row = |(i, place): (usize, &names::Place)| {
            let line = place.line;
            let (text, code) = match pane {
                Focus::Wat => {
                    let text = self.wat_doc.lines[line].as_str();
                    (text, ui::wat_spans(text))
                }
                _ => (
                    self.rust_doc.line(line),
                    ui::rust_spans(&self.rust_doc, line),
                ),
            };
            let name = Span::from(format!("{:<width$}  ", functions[i]));
            // A function is named in color once, where its uses begin.
            let repeated = i > 0 && functions[i] == functions[i - 1];
            let mut spans = vec![
                Span::from(format!("{:>5}  ", line + 1)).dim(),
                if repeated {
                    name.dim()
                } else {
                    name.fg(theme::CALL)
                },
            ];
            let code = ui::restyle(code, place.columns.clone(), |s| s.underlined().bold());
            // Embedded data can be thousands of characters long.
            let from = text.len() - text.trim_start().len();
            ui::slice(&code, from..from + 200, &mut spans);
            Line::from(page::owned(spans))
        };
        let rows: Vec<Line> = places.iter().enumerate().map(row).collect();
        let here = self.code_pane(pane).cursor;
        let selected = places.iter().position(|p| p.line >= here).unwrap_or(0);
        self.findings = None;
        self.show_popup(title, Page::default());
        if let Some(popup) = &mut self.popup {
            popup.places = places.into_iter().map(|place| (pane, place)).collect();
            popup.rows = rows;
            popup.selected = selected;
        }
    }

    /// Find a type, function or other name by itself, in the focused code
    /// first.
    fn find_symbol(&self, name: &str) -> Option<(Focus, &Symbol)> {
        let panes = match self.focus {
            Focus::Wat => [Focus::Wat, Focus::Rust],
            _ => [Focus::Rust, Focus::Wat],
        };
        let all = || {
            let both = panes
                .into_iter()
                .filter_map(|pane| Some((pane, self.names(pane)?)));
            both.flat_map(|(pane, names)| names.global().map(move |(_, s)| (pane, s)))
        };
        // A whole name wins over the start of a longer one.
        (all().find(|(_, s)| s.name == name))
            .or_else(|| all().find(|(_, s)| s.name.starts_with(name)))
    }

    /// Scroll the code sideways, as far as the longest line on the screen goes.
    fn scroll_sideways(&mut self, by: isize) {
        if self.focus == Focus::Functions {
            return;
        }
        if self.wrap {
            self.message = Some("Lines are wrapped: press w to scroll sideways instead".into());
            return;
        }
        let longest = match self.focus {
            Focus::Wat => (self.wat.rows.iter())
                .map(|n| self.wat_doc.lines[*n].chars().count())
                .max(),
            _ => (self.rust.rows.iter())
                .map(|n| self.rust_doc.line(*n).chars().count())
                .max(),
        };
        let (pane, len) = self.pane();
        let limit = longest.unwrap_or(0).saturating_sub(pane.text_width(len));
        pane.left = pane
            .left
            .saturating_add_signed(by)
            .min(limit.max(pane.left));
    }

    /// Go from the list to the selected function.
    fn open_function(&mut self) {
        let bytecode_only = self.selected_without_rust().is_some();
        self.go_to(if bytecode_only {
            Focus::Wat
        } else {
            Focus::Rust
        });
    }

    /// The selected function's name, if it is known to have no Rust. The
    /// decompiler leaves out what the contract's specification does not list.
    fn selected_without_rust(&self) -> Option<&str> {
        let name = &self.items.get(self.functions.cursor)?.name;
        (!self.is_loading() && self.rust_lines(name).is_none()).then_some(name)
    }

    /// From the list, start reading the function. From code, move to the
    /// matching line on the other side.
    fn jump(&mut self) {
        match self.focus {
            Focus::Functions => self.open_function(),
            _ if self.target().is_none() => {
                self.message = Some("Nothing on the other side is matched to this line".into());
            }
            from => {
                // The other side may have been moved since it last followed.
                let lines = self.target().map(|t| t.lines.clone()).unwrap_or_default();
                self.leave_from_here();
                let (to, other) = match from {
                    Focus::Rust => (Focus::Wat, &mut self.wat),
                    _ => (Focus::Rust, &mut self.rust),
                };
                if let (false, Some(first)) = (lines.contains(&other.cursor), lines.first()) {
                    other.show(*first);
                }
                self.go_to(to);
            }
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
            None if matches!(self.state, State::Failed(_)) => {
                self.message = Some("Decompiling failed, so there are no bodies to look in".into());
            }
            None => self.message = Some("Nothing is missing: this contract has no todo!()".into()),
        }
    }

    fn open_prompt(&mut self, line: &str) {
        self.prompt.line = Some(line.into());
        self.prompt.recalled = self.prompt.history.len();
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
                if to != self.prompt.recalled {
                    self.prompt.recalled = to;
                    line = self.prompt.history.get(to).cloned().unwrap_or_default();
                }
            }
            KeyCode::Char(c) => line.push(c),
            _ => {}
        }
        self.prompt.line = Some(line);
    }

    pub fn candidates(&self, line: &str) -> Vec<String> {
        // Only for the commands that need them.
        let names = command::takes_symbol(line)
            .then(|| self.names(Focus::Rust))
            .flatten();
        let symbols = names.into_iter().flat_map(|names| names.global());
        let symbols = symbols.map(|(_, symbol)| symbol.name.as_str());
        command::candidates(line, self.items.iter().map(|i| i.name.as_str()), symbols)
    }

    fn run(&mut self, command: Command) {
        match command {
            Command::Quit => self.quit = true,
            Command::Help => self.show_help(),
            Command::Overview => self.show_overview(),
            Command::Storage => self.show_storage(),
            Command::Load(Some(named)) => self.load_request = Some(source(&named)),
            Command::Load(None) => self.show_contracts(),
            Command::PortalKey(false) => self.portal_key_request = Some(None),
            Command::PortalKey(true) => self.ask_for_key(),
            // Without words and without a key, the key is what is missing.
            Command::Portal(query) if query.is_empty() && crate::config::portal_key().is_none() => {
                self.ask_for_key();
            }
            Command::Portal(query) => self.look_up(PortalQuestion::Search(query)),
            Command::Raven(_) if self.chat.running.is_some() => {
                self.message = Some("Wait for the answer, or press Esc in the chat".into());
            }
            Command::Raven(on) => self.raven_request = Some(on),
            Command::Tools => {
                let (portal, raven) = (
                    crate::config::portal_key().is_some(),
                    crate::config::raven_on(),
                );
                self.show_popup(
                    "Tools the chat can use",
                    tools(portal, raven, &self.chat.servers),
                );
            }
            Command::Doc(name) => self.explain(name.as_deref()),
            Command::Ask { agent, question } => {
                self.open_chat();
                self.ask(agent, &question);
            }
            Command::New => {
                self.chat.clear();
                self.open_chat();
            }
            Command::Copy => self.copy_answer(),
            Command::Chat(true) => self.open_chat(),
            Command::Chat(false) => self.close_chat(),
            Command::OnlyChat => {
                self.open_chat();
                self.chat.large = true;
            }
            Command::Full => match (self.chat.said.agent, &self.chat.said.session) {
                _ if self.chat.running.is_some() => {
                    self.message = Some("Wait for the answer, or press Esc in the chat".into());
                }
                (Some(agent), Some(session)) => {
                    self.full_request = Some((agent, session.clone()));
                }
                _ => self.message = Some("Ask something first: press a".into()),
            },
            Command::Back => self.go_back(),
            Command::Definition(None) => self.go_to_definition(),
            Command::References(None) => self.list_references(),
            Command::Definition(Some(name)) => match self.find_symbol(&name) {
                Some((pane, symbol)) => {
                    let place = symbol.place.clone();
                    self.go_to_place(pane, &place);
                }
                None => self.message = Some(format!("Nothing here is called \"{name}\"")),
            },
            Command::References(Some(name)) => match self.find_symbol(&name) {
                Some((pane, symbol)) => {
                    let (title, places) = references(symbol);
                    self.show_places(pane, &title, places);
                }
                None => self.message = Some(format!("Nothing here is called \"{name}\"")),
            },
            Command::Line(line) => {
                self.leave_from_here();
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
                self.leave_from_here();
                self.functions.move_to(i, self.items.len());
                self.show_function();
                let only_bytecode = self.selected_without_rust().is_some();
                if self.focus == Focus::Functions || (self.focus == Focus::Rust && only_bytecode) {
                    self.open_function();
                }
            }
            Command::Hole => self.go_to_hole(true),
            Command::Wrap(wrap) => self.set_wrap(wrap),
            Command::Colors(choice) => self.colors = choice,
            Command::Show(pane) => self.show_pane(pane),
            Command::Hide(pane) => {
                if self.is_shown(pane) {
                    self.hide(pane);
                }
            }
            Command::Only(pane) => {
                self.shown = [false; 3];
                self.chat.shown = false;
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

    fn show_overview(&mut self) {
        self.findings = None;
        self.show_popup(ABOUT, overview::page(self));
    }

    /// Show the map of the contract's storage: each entry, with the places in
    /// the Rust that write and read it.
    fn show_storage(&mut self) {
        if self.is_loading() {
            self.message = Some("Still decompiling: storage is listed once that is done".into());
            return;
        }
        let uses = self.storage();
        if uses.is_empty() {
            self.message = Some(match self.state {
                State::Failed(_) => "Decompiling failed, so storage cannot be listed".into(),
                _ => "The decompiled Rust does not use storage".into(),
            });
            return;
        }
        self.storage_map = Some(storage_map::Map::new(uses));
        (self.popup, self.findings) = (None, None);
    }

    fn storage_map_did(&mut self, outcome: Outcome) {
        match outcome {
            Outcome::Stay => {}
            Outcome::Close => self.storage_map = None,
            Outcome::Open(line) => {
                self.storage_map = None;
                let place = names::Place {
                    line,
                    columns: 0..0,
                };
                self.go_to_place(Focus::Rust, &place);
            }
        }
    }

    /// List the contracts built here and those opened before, to open one.
    fn show_contracts(&mut self) {
        let offered = crate::rex::offered();
        if offered.is_empty() {
            self.message = Some(
                "Name a contract: :load and a .wasm file, a contract address (C...) or a link \
                 to it on stellar.expert"
                    .into(),
            );
            return;
        }
        self.findings = None;
        self.show_popup("Open a contract", Page::default());
        let titles = offered.iter().map(|(_, title, _)| title.chars().count());
        let width = titles.max().unwrap_or(0).min(56);
        if let Some(popup) = &mut self.popup {
            for (source, title, subtitle) in offered {
                popup.sources.push(source);
                popup.rows.push(Line::from(vec![
                    Span::from(format!("{title:<width$}  ")),
                    Span::from(subtitle).cyan(),
                ]));
            }
        }
    }

    /// A function's name with its arguments and what it returns, as far as
    /// the Rust has it.
    pub fn signature(&self, name: &str) -> String {
        let Some(lines) = self.rust_lines(name) else {
            return name.into();
        };
        let (first, last) = (
            self.rust_doc.lines[lines.start].start,
            self.rust_doc.lines[lines.end - 1].end,
        );
        let code = &self.rust_doc.text[first..last];
        let head = code.split_once('{').map_or(code, |(head, _)| head);
        let head: String = head.split_whitespace().collect::<Vec<_>>().join(" ");
        let head = head
            .replace("( ", "(")
            .replace(", )", ")")
            .replace(" )", ")");
        // Every function can have the environment, which says nothing.
        let head = head.replace("(env: Env, ", "(").replace("(env: Env)", "()");
        match head.split_once("fn ") {
            Some((_, signature)) if signature.starts_with(name) => signature.into(),
            _ => name.into(),
        }
    }

    /// What a function does, as far as its host calls show.
    pub fn facts(&self, name: &str) -> Option<Facts> {
        let export = self.wat_doc.exports.iter().find(|e| e.name == name)?;
        let mut facts = Facts::of(export)?;
        // A helper that is given the kind hides it in the bytecode, where the
        // Rust may have it.
        let written: Vec<Durability> = self.written(name).collect();
        if facts.writes.contains(&None) {
            // Only where the Rust has every write is none of them left hidden.
            let writes = |a: &&WatAnchor| {
                matches!(&*a.anchor.call, "put_contract_data" | "del_contract_data")
            };
            let in_bytecode = (export.anchors.iter().flatten()).filter(writes).count();
            let hidden_in_table = (export.via_table.iter()).any(|a| {
                a.durability.is_none()
                    && matches!(&*a.call, "put_contract_data" | "del_contract_data")
            });
            if written.len() >= in_bytecode && !hidden_in_table {
                facts.writes.remove(&None);
            }
            facts.writes.extend(written.into_iter().map(Some));
        }
        Some(facts)
    }

    pub fn storage(&self) -> &[storage::Use] {
        self.storage.get_or_init(|| storage::uses(&self.rust_doc))
    }

    /// The kinds of storage that the Rust shows a function writing.
    pub fn written<'a>(&'a self, function: &'a str) -> impl Iterator<Item = Durability> + 'a {
        (self.storage().iter())
            .filter(move |u| u.function == function && u.access != Access::Read)
            .map(|u| u.kind)
    }

    /// Ask for the Security Portal's API key on the status line.
    fn ask_for_key(&mut self) {
        if crate::config::portal_key_is_set() {
            // A saved key would never be used.
            self.message = Some(format!(
                "The key comes from the variable {}: change or unset it",
                crate::config::PORTAL_KEY_VARIABLE
            ));
        } else {
            self.secret = Some(String::new());
        }
    }

    fn secret_key(&mut self, key: KeyEvent, mut secret: String) {
        match key.code {
            KeyCode::Esc => {}
            KeyCode::Char('c') if is_control(&key) => {}
            KeyCode::Enter if secret.trim().is_empty() => {}
            KeyCode::Enter => self.portal_key_request = Some(Some(secret)),
            KeyCode::Backspace => {
                secret.pop();
                self.secret = Some(secret);
            }
            KeyCode::Char(c) if !is_control(&key) => {
                secret.push(c);
                self.secret = Some(secret);
            }
            _ => self.secret = Some(secret),
        }
    }

    /// After `:portal key` or `:portal off`: what was done, or why not.
    pub fn portal_key_done(&mut self, on: bool, result: Result<bool, String>) {
        // What the last answer had no longer holds for the portal.
        self.chat
            .servers
            .retain(|(name, _)| name != agent::PORTAL_NAME);
        self.message = Some(match (on, result) {
            (_, Err(error)) => error,
            (true, _) => {
                "The Security Portal is on: press p to search it, and the chat has it too".into()
            }
            (false, Ok(true)) => "The Security Portal is off: the saved key was removed".into(),
            (false, Ok(false)) => "No Security Portal key was saved".into(),
        });
    }

    /// After `:raven`: what was done, or why not.
    pub fn raven_done(&mut self, on: bool, result: Result<Agent, String>) {
        // Its state is not known again until the next answer.
        self.chat.servers.clear();
        self.chat.raven_noted = false;
        self.message = Some(match (on, result) {
            (_, Err(error)) => error,
            (false, _) => "Raven is off for the chat".into(),
            (true, Ok(agent)) => format!(
                "Raven is on for the chat. Back from {}: :mcp shows whether it is connected, once you have asked something",
                agent.name()
            ),
        });
    }

    fn show_popup(&mut self, title: &str, page: Page) {
        self.popup = Some(Popup {
            title: title.into(),
            page,
            scroll: 0,
            findings: Vec::new(),
            finding: None,
            places: Vec::new(),
            rows: Vec::new(),
            sources: Vec::new(),
            selected: 0,
            help: false,
            area: Rect::default(),
            top: 0,
        });
    }

    /// `popup` was taken off the screen, and closes unless it is put back.
    fn popup_key(&mut self, code: KeyCode, mut popup: Popup) {
        let last = popup.rows.len().saturating_sub(1);
        match code {
            KeyCode::Down | KeyCode::Char('j') => {
                popup.scroll = popup.scroll.saturating_add(1);
                popup.selected = (popup.selected + 1).min(last);
            }
            KeyCode::Up | KeyCode::Char('k') => {
                popup.scroll = popup.scroll.saturating_sub(1);
                popup.selected = popup.selected.saturating_sub(1);
            }
            KeyCode::PageDown | KeyCode::Char(' ') => {
                popup.scroll = popup.scroll.saturating_add(10);
                popup.selected = (popup.selected + 10).min(last);
            }
            KeyCode::PageUp => {
                popup.scroll = popup.scroll.saturating_sub(10);
                popup.selected = popup.selected.saturating_sub(10);
            }
            KeyCode::Enter if !popup.sources.is_empty() => {
                self.load_request = Some(popup.sources[popup.selected].clone());
                return;
            }
            KeyCode::Enter if !popup.places.is_empty() => {
                let (pane, place) = popup.places[popup.selected].clone();
                self.go_to_place(pane, &place);
                return;
            }
            KeyCode::Enter if !popup.findings.is_empty() => {
                let id = popup.findings[popup.selected].id;
                self.look_up(PortalQuestion::Finding(id));
            }
            // The box offers the map, which takes its place.
            KeyCode::Char('s') if popup.title == ABOUT => {
                self.show_storage();
                return;
            }
            _ => {
                // From a finding, back to the list it was opened from.
                self.popup = self.findings.take();
                return;
            }
        }
        self.popup = Some(popup);
    }

    /// The wheel scrolls, a click on a row opens it, and one outside closes.
    fn popup_mouse(&mut self, mouse: MouseEvent) {
        let Some(mut popup) = self.popup.take() else {
            return;
        };
        let inside = popup.area.contains((mouse.column, mouse.row).into());
        let (key, times) = match mouse.kind {
            MouseEventKind::ScrollDown => (KeyCode::Down, 3),
            MouseEventKind::ScrollUp => (KeyCode::Up, 3),
            MouseEventKind::Down(MouseButton::Left) if !inside => (KeyCode::Esc, 1),
            MouseEventKind::Down(MouseButton::Left) => {
                let row = usize::from(mouse.row - popup.area.y);
                let on_border = row == 0 || mouse.row + 1 == popup.area.bottom();
                let row = popup.top + row.saturating_sub(1);
                if on_border || row >= popup.rows.len() {
                    (KeyCode::Null, 0)
                } else {
                    popup.selected = row;
                    (KeyCode::Enter, 1)
                }
            }
            _ => (KeyCode::Null, 0),
        };
        self.popup = Some(popup);
        for _ in 0..times {
            if let Some(popup) = self.popup.take() {
                self.popup_key(key, popup);
            }
        }
    }

    fn look_up(&mut self, question: PortalQuestion) {
        self.lookups += 1;
        self.waiting = Some(self.lookups);
        self.message = Some("Asking the Security Portal... (Esc to stop waiting)".into());
        self.portal_request = Some(PortalRequest {
            number: self.lookups,
            question,
        });
    }

    fn show_answer(&mut self, answer: Result<PortalAnswer, String>) {
        match answer {
            Ok(PortalAnswer::Findings { query, page }) => {
                let findings = page.items.unwrap_or_default();
                if findings.is_empty() {
                    self.message = Some(format!("No findings for \"{query}\""));
                    return;
                }
                let title = match query.as_str() {
                    "" => "Newest findings".to_string(),
                    query => format!("Findings for \"{query}\""),
                };
                let title = format!("{title}: {} of {}", findings.len(), page.total);
                self.findings = None;
                self.show_popup(&title, Page::default());
                if let Some(popup) = &mut self.popup {
                    popup.rows = vec![Line::default(); findings.len()];
                    popup.findings = findings;
                }
            }
            Ok(PortalAnswer::Finding(finding)) => {
                self.findings = self.popup.take();
                // It is drawn from the finding itself, not from a text.
                self.show_popup("Finding, from the Stellar Security Portal", Page::default());
                if let Some(popup) = &mut self.popup {
                    popup.finding = Some(*finding);
                }
            }
            Err(error) => self.message = Some(error),
        }
    }

    fn show_help(&mut self) {
        self.show_popup("Help", Page::default());
        if let Some(popup) = &mut self.popup {
            popup.help = true;
        }
    }

    /// Names of the host functions called on the focused line.
    fn host_calls(&self) -> Vec<&str> {
        let mut names: Vec<&str> = match self.focus {
            Focus::Functions => Vec::new(),
            Focus::Rust => {
                let line = self.rust.cursor;
                let anchors = self.rust_doc.function_at(line).map(|f| &f.anchors);
                (anchors.into_iter().flatten())
                    .filter(|a| a.lines.contains(&line))
                    .map(|a| a.anchor.call.as_str())
                    .collect()
            }
            Focus::Wat => (self.wat_doc.lines.get(self.wat.cursor))
                .and_then(|l| l.split_once("  ;; "))
                .map(|(_, name)| vec![name])
                .unwrap_or_default(),
        };
        names.dedup();
        names
    }

    /// What the current name is, with the code that defines it.
    fn explain_symbol(&self) -> Option<Page> {
        const MAX_LINES: usize = 20;
        let symbol = self.current_symbol()?;
        let line = |n: usize| match self.focus {
            Focus::Wat => self.wat_doc.lines[n].as_str(),
            _ => self.rust_doc.line(n),
        };
        let shown = symbol.lines.clone().take(MAX_LINES);
        let indent = |n: usize| line(n).len() - line(n).trim_start().len();
        let least = shown.clone().filter(|n| !line(*n).trim().is_empty());
        let least = least.map(indent).min().unwrap_or(0);
        let mut page = Page::default();
        let described = symbol.describe();
        let rest = described.strip_prefix(&symbol.name).unwrap_or_default();
        page.row(
            0,
            vec![
                Span::from(symbol.name.clone()).fg(theme::CALL).bold(),
                Span::from(rest.to_string()).dim(),
            ],
        );
        page.blank();
        for n in shown {
            let code = match self.focus {
                Focus::Wat => ui::wat_spans(line(n)),
                _ => ui::rust_spans(&self.rust_doc, n),
            };
            let mut row = vec![Span::from(format!("{:>5}  ", n + 1)).dim()];
            ui::slice(&code, least..least + 200, &mut row);
            let deeper = indent(n).saturating_sub(least);
            page.row(7 + deeper + 2, page::owned(row));
        }
        if symbol.lines.len() > MAX_LINES {
            let more = format!("       ... {} more lines", symbol.lines.len() - MAX_LINES);
            page.row(0, vec![Span::from(more).dim()]);
        }
        Some(page)
    }

    fn explain(&mut self, name: Option<&str>) {
        let names = name.map_or_else(|| self.host_calls(), |name| vec![name]);
        let symbol = name.is_none().then(|| self.explain_symbol()).flatten();
        // A name that was chosen is what the user asks about.
        let chosen = self.chosen_name().is_some();
        // In the bytecode the line is explained whole, its host call included.
        let names = if symbol.is_some() && chosen && self.focus != Focus::Wat {
            Vec::new()
        } else {
            names
        };
        // In the bytecode, first what the line itself does.
        let line = (name.is_none() && self.focus == Focus::Wat)
            .then(|| wat_words::explain(&self.wat_doc, self.wat.cursor))
            .flatten();
        let explained = line.as_ref().map(|line| {
            let mut page = Page::default();
            page.prose(line);
            page
        });
        let documented = |doc: &docs::HostFunctionDoc| {
            let mut page = Page::default();
            page.row(
                doc.name.chars().count() + 1,
                page::signature(&doc.signature()),
            );
            page.row(
                0,
                vec![Span::from(format!("Host module: {}", doc.module)).dim()],
            );
            page.blank();
            page.prose(&doc.docs);
            page
        };
        let found: Vec<Page> = (explained.into_iter())
            .chain(
                names
                    .iter()
                    .filter_map(|name| docs::find(name))
                    .map(documented),
            )
            .chain(symbol)
            .collect();
        if found.is_empty() {
            self.message = Some(match name {
                Some(name) => format!("No host function is called {name}"),
                None => "No host function is recognized on this line (:doc NAME for any)".into(),
            });
            return;
        }
        let title = match (names.is_empty(), name) {
            _ if line.is_some() => "This line",
            (true, _) => "Name",
            (false, None) if found.len() > names.len() => "This line",
            (false, _) => "Host function",
        };
        let mut page = Page::default();
        for part in found {
            if !page.is_empty() {
                page.rule();
            }
            page.extend(part);
        }
        self.show_popup(title, page);
    }

    /// The function being read, by name, or by index in the bytecode.
    pub fn subject(&self) -> String {
        match self.focus {
            Focus::Wat => match self.wat_doc.function_at(self.wat.cursor) {
                Some(f) => format!("bytecode function {}", f.index),
                None => "this contract".into(),
            },
            Focus::Rust => match self.rust_doc.function_at(self.rust.cursor) {
                Some(f) => format!("`{}`", f.name),
                None => "this contract".into(),
            },
            Focus::Functions => match self.items.get(self.functions.cursor) {
                Some(item) => format!("`{}`", item.name),
                None => "this contract".into(),
            },
        }
    }

    /// Where the user is, in words for an agent.
    pub fn whereabouts(&self) -> String {
        let subject = self.subject();
        match self.focus {
            Focus::Functions => format!("at {subject} in the list of functions"),
            Focus::Rust if self.is_loading() => format!("at {subject}"),
            Focus::Rust => format!("at Rust line {}, in {subject}", self.rust.cursor + 1),
            Focus::Wat => format!("at bytecode line {}, in {subject}", self.wat.cursor + 1),
        }
    }

    /// Put a question about what is being read to an agent.
    fn ask(&mut self, agent: Option<Agent>, question: &str) {
        if self.chat.running.is_some() {
            self.message = Some("Still answering: press Esc in the chat to stop it".into());
            return;
        }
        // Another agent does not know what was said to this one. This one's
        // conversation is kept until the other has started.
        let same = agent.is_none() || agent == self.chat.said.agent;
        let session = self.chat.said.session.clone().filter(|_| same);
        let agent = agent.or(self.chat.said.agent);
        if session.is_none() {
            self.chat.given = None;
        }

        let question = match question.trim() {
            "" => format!("Explain {}", self.subject()),
            question => question.to_string(),
        };
        let mut prompt = String::new();
        if session.is_none() {
            prompt += &agent::introduction(&self.name, &self.reference);
            prompt += &self.overview();
        }
        prompt += &format!("I am {}.\n", self.whereabouts());
        if let Some((name, code)) = self.function_code() {
            if self.chat.given.as_ref() != Some(&name) {
                prompt += &format!("Its code, with line numbers:\n```\n{code}```\n");
            }
            self.chat.given = Some(name);
        }
        prompt += &format!("\n{question}");

        let (number, running) = self.chat.begin(question);
        self.chat_request = Some(ChatRequest {
            number,
            turn: Turn {
                agent,
                session,
                prompt,
                setup: self.agent_setup.clone(),
            },
            running,
        });
    }

    /// What an agent would otherwise have to look up first.
    fn overview(&self) -> String {
        /// Of a contract with more, the agent can ask for the list.
        const MAX_FUNCTIONS: usize = 100;
        if !matches!(self.state, State::Ready) || self.items.len() > MAX_FUNCTIONS {
            return String::new();
        }
        let mut text = String::from(
            "The contract's functions, with their Rust lines and what the host calls they reach \
             show:\n",
        );
        for item in &self.items {
            text += &format!("- {}", item.name);
            if let Some(lines) = self.rust_lines(&item.name) {
                text += &format!(", {}-{}", lines.start + 1, lines.end);
            }
            if let Some(recovery) = &item.recovery {
                text += &format!(", {}", recovery.status.label());
            }
            if let Some(facts) = self.facts(&item.name) {
                text += &format!("; {}", facts.phrases().join(", "));
            }
            text.push('\n');
        }
        text + "\n"
    }

    /// The function being read, unless it is too long to pass on whole.
    fn function_code(&self) -> Option<(String, String)> {
        const MAX_LINES: usize = 300;
        let wat = &self.wat_doc;
        let bytecode_at = match self.focus {
            Focus::Wat => Some(self.wat.cursor),
            Focus::Functions => self.selected_without_rust().and_then(|name| {
                let export = wat.exports.iter().find(|e| e.name == name)?;
                Some(export.line)
            }),
            Focus::Rust => None,
        };
        let (name, lines) = match bytecode_at {
            Some(line) => {
                let f = wat.function_at(line)?;
                (format!("bytecode function {}", f.index), f.lines.clone())
            }
            None if self.is_loading() => return None,
            None if self.focus == Focus::Functions => {
                let name = &self.items.get(self.functions.cursor)?.name;
                (name.clone(), self.rust_lines(name)?)
            }
            None => {
                let f = self.rust_doc.function_at(self.rust.cursor)?;
                (f.name.clone(), f.lines.clone())
            }
        };
        let line = |n: usize| match bytecode_at {
            Some(_) => wat.lines[n].as_str(),
            None => self.rust_doc.line(n),
        };
        (lines.len() <= MAX_LINES).then(|| {
            let numbered = lines.clone().map(|n| format!("{} {}\n", n + 1, line(n)));
            (name, numbered.collect())
        })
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
        if self.popup.is_some() {
            return self.popup_mouse(mouse);
        }
        if let Some(map) = &mut self.storage_map {
            let outcome = match mouse.kind {
                MouseEventKind::ScrollDown => map.key(KeyCode::Down),
                MouseEventKind::ScrollUp => map.key(KeyCode::Up),
                MouseEventKind::Down(MouseButton::Left) => map.click(at),
                _ => Outcome::Stay,
            };
            return self.storage_map_did(outcome);
        }
        if self.chat.area.contains(at) {
            match mouse.kind {
                MouseEventKind::Down(MouseButton::Left) => {
                    self.open_chat();
                    if let Some(mention) = self.chat.click(mouse.column, mouse.row) {
                        self.message = None;
                        self.open_mention(mention);
                    }
                }
                MouseEventKind::ScrollDown => self.chat.scroll_by(-3),
                MouseEventKind::ScrollUp => self.chat.scroll_by(3),
                _ => {}
            }
            return;
        }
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
        self.focus = focus;
        self.leave_chat();
        if step == 0 {
            let before = self.chosen_name().map(|n| n.columns.clone());
            let from = self.code_pane(focus).cursor;
            self.move_cursor(|p| {
                let row = usize::from(mouse.row - p.area.y);
                p.rows.get(row).copied().unwrap_or(p.cursor)
            });
            if let Some(n) = self.name_at(focus, mouse) {
                let line = self.code_pane(focus).cursor;
                self.choose_name(line, n);
                let same =
                    before.is_some() && before == self.chosen_name().map(|n| n.columns.clone());
                if from == line && same {
                    self.go_to_definition();
                }
            }
        } else {
            self.move_cursor(|p| p.cursor.saturating_add_signed(step));
        }
    }

    /// The name in the code under the mouse, counted from the left.
    fn name_at(&self, focus: Focus, mouse: MouseEvent) -> Option<usize> {
        let pane = self.code_pane(focus);
        let row = usize::from(mouse.row - pane.area.y);
        let (margin, first) = *pane.starts.get(row)?;
        let column = usize::from(mouse.column - pane.area.x).checked_sub(margin)? + first;
        let on = self.names(focus)?.on(*pane.rows.get(row)?);
        on.iter().position(|n| n.columns.contains(&column))
    }

    /// One line on what the focused line is linked to, and how sure that is.
    pub fn describe(&self) -> String {
        if self.chosen_name().is_some()
            && let Some(symbol) = self.current_symbol()
        {
            return symbol.describe();
        }
        let place = |line: usize| match self.wat_doc.function_at(line) {
            Some(f) => format!("bytecode function {}", f.index),
            None => "the bytecode".to_string(),
        };
        if self.focus == Focus::Functions
            && let Some(name) = self.selected_without_rust()
        {
            return format!(
                "{name}: only bytecode, because the contract's specification does not list it"
            );
        }
        match self.focus {
            Focus::Functions => match self.items.get(self.functions.cursor) {
                Some(FnItem {
                    recovery: Some(r), ..
                }) => {
                    let name = &self.items[self.functions.cursor].name;
                    let mut text = format!("{}: {}", self.signature(name), r.status.label());
                    if r.unknown_nodes > 0 {
                        let plural = if r.unknown_nodes == 1 { "" } else { "s" };
                        text += &format!(", {} missing part{plural}", r.unknown_nodes);
                    }
                    for reason in &r.incomplete {
                        text += &format!("; {reason}");
                    }
                    if let Some(facts) = self.facts(name) {
                        text += &format!(" · {}", facts.phrases().join(", "));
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
                        n => format!(
                            "● Matched to {n} host calls, the first in {first} (press m for the next)"
                        ),
                    }
                }
                Some(t) => uncertain(t.lines.len()),
                None if self.is_loading() => "Links appear when decompiling is done".into(),
                None => "No reliable match for this line".into(),
            },
            Focus::Wat => match self.target() {
                Some(t) if t.certain => match t.lines.len() {
                    1 => "● Matched to one Rust statement".into(),
                    n => format!(
                        "● Matched to {n} Rust statements that share this code (press m for the next)"
                    ),
                },
                Some(t) => uncertain(t.lines.len()),
                None => match self.wat_doc.function_at(self.wat.cursor) {
                    Some(f) => format!("Function {}, {}", f.index, self.wat_doc.users(f)),
                    None => String::new(),
                },
            },
        }
    }
}

/// A title for the places where something is named, and those places with the
/// definition first.
fn references(symbol: &Symbol) -> (String, Vec<names::Place>) {
    let places = [symbol.place.clone()]
        .into_iter()
        .chain(symbol.uses.clone());
    let title = match symbol.uses.len() {
        0 => format!("{}: not used elsewhere", symbol.name),
        1 => format!("{}: definition and one use", symbol.name),
        n => format!("{}: definition and {n} uses", symbol.name),
    };
    (title, places.collect())
}

fn uncertain(places: usize) -> String {
    match places {
        1 => "○ May match the marked line, but this is not certain".into(),
        n => format!("○ Could be any of {n} places (press m for the next)"),
    }
}

/// The contract that `:load` names: a file, an address or a link, and for an
/// address the network after it, if the user gives one.
fn source(named: &str) -> Source {
    let network = named
        .rsplit_once(char::is_whitespace)
        .and_then(|(input, last)| {
            let network = match last {
                "public" | "pubnet" => "mainnet",
                other => other,
            };
            Network::named(network).map(|network| (input.trim_end(), network.name()))
        });
    // The shell is not there to do it.
    let home = |input: &str| match (input.strip_prefix("~/"), dirs::home_dir()) {
        (Some(rest), Some(home)) => home.join(rest).display().to_string(),
        _ => input.to_string(),
    };
    // A link can name the network, which the one typed after it overrides.
    let linked = || {
        let (_, network) = crate::input::linked(named)?;
        Some(network?.name().to_string())
    };
    match network {
        Some((input, network)) => Source {
            input: home(input),
            network: Some(network.into()),
        },
        None => Source {
            input: home(named),
            network: linked(),
        },
    }
}

/// The tool servers of the chat, whether each is on, and how to turn it on.
/// `servers` are those that the agent reported with its last answer.
fn tools(portal: bool, raven: bool, servers: &[(String, String)]) -> Page {
    let mut page = Page::default();
    page.prose("The agent in the chat looks things up with these tools.");
    let on = || Span::from("● on").green();
    page.heading("THIS CONTRACT", vec![on()]);
    page.prose(
        "Its Rust and bytecode, what was not recovered, and the documentation of host \
         functions. It is always on.",
    );
    let mut tool = |title: &str, about: &str, name: &str, set: bool, turn_on: &str, off: &str| {
        let found = servers.iter().find(|(n, _)| n == name);
        let (state, says) = match found.map(|(_, state)| state.as_str()) {
            // Also when the user added it to the agent themselves.
            Some("connected") => (on(), "It was connected for the last answer."),
            _ if !set => (Span::from("○ off").dim(), ""),
            Some("needs-auth") => (Span::from("○ on, but not signed in").yellow(), ""),
            Some(_) => (
                Span::from("○ on, but could not be reached").yellow(),
                "The last answer had to do without it.",
            ),
            None => (on(), ""),
        };
        let works = state.content == on().content;
        page.heading(title, vec![state]);
        page.prose(about);
        page.prose(says);
        page.prose(if works { off } else { turn_on });
    };
    tool(
        "STELLAR SECURITY PORTAL",
        "Audit findings and known vulnerabilities in Stellar contracts.",
        agent::PORTAL_NAME,
        portal,
        "Type `:portal key` to turn it on. It asks for an API key, which you create on your \
         profile at stellarsecurityportal.com.",
        "Type `:portal off` to turn it off.",
    );
    tool(
        "STELLAR RAVEN",
        "Stellar's own assistant: the documentation, and live data from the network.",
        agent::RAVEN_NAME,
        raven,
        "Type `:raven` to turn it on and sign in through the browser.",
        "Type `:raven off` to turn it off.",
    );
    page.blank();
    page.prose(
        "What you have added to Claude Code for all your projects, or to Codex, is there too.",
    );
    page
}

#[cfg(test)]
mod tests {
    use super::*;
    use ratatui::Terminal;
    use ratatui::backend::TestBackend;
    use ratatui::style::Modifier;

    /// An app showing a fixture, already decompiled.
    fn explore(fixture: &str) -> (App, Terminal<TestBackend>) {
        let path = format!(
            "{}/../../tests/fixtures/{fixture}.wasm",
            env!("CARGO_MANIFEST_DIR")
        );
        explore_code(fixture, &std::fs::read(path).unwrap())
    }

    fn explore_code(name: &str, wasm: &[u8]) -> (App, Terminal<TestBackend>) {
        let wat = Arc::new(WatDoc::new(wasm).unwrap());
        let options = soroban_ret::DecompileOptions::default();
        let result = soroban_ret::decompile_with_options(wasm, &options).unwrap();
        let rust = RustDoc::new(result.source);
        let mut app = App::new(name.into(), "out.rs".into(), wat.clone());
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
        assert!(screen.contains("Esc  cancel"), "{screen}");
        let at = app.rust.cursor;
        press(&mut app, &mut terminal, "\x1b");
        assert!(!app.search.typing && app.search.query.is_empty());
        assert_eq!(app.rust.cursor, at);

        let screen = press(&mut app, &mut terminal, "/auth\n");
        assert!(screen.contains("Esc  end search"), "{screen}");
        let at = app.rust.cursor;
        let screen = press(&mut app, &mut terminal, "\x1bn");
        assert!(!screen.contains("Esc  end search"), "{screen}");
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
        let screen = press(&mut app, &mut terminal, "q");
        assert!(!app.quit && screen.contains("type :q"), "{screen}");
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
    fn host_functions_are_explained_from_either_side() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "\n/for_args\nK");
        assert!(screen.contains("require_auth_for_args(address"), "{screen}");
        // Any key but the scrolling ones closes it and does nothing else.
        press(&mut app, &mut terminal, "q");
        assert!(app.popup.is_none() && !app.quit);
        let screen = press(&mut app, &mut terminal, "\nK");
        assert!(screen.contains("require_auth_for_args(address"), "{screen}");
        press(&mut app, &mut terminal, "q:doc put_c");
        app.key(KeyCode::Tab.into());
        let screen = press(&mut app, &mut terminal, "\n");
        assert!(screen.contains("put_contract_data(k: Val"), "{screen}");
        // Every line of bytecode is put in words, with or without a call.
        let screen = press(&mut app, &mut terminal, "q1ggK");
        assert!(screen.contains("The contract starts here."), "{screen}");
        let screen = press(&mut app, &mut terminal, "q/require_auth_for\nK");
        assert!(screen.contains("This line"), "{screen}");
        assert!(
            screen.contains("a function of the Soroban host"),
            "{screen}"
        );
        assert!(screen.contains("require_auth_for_args(address"), "{screen}");
        // With the function's number chosen, what is promised below is there.
        press(&mut app, &mut terminal, "q");
        app.choose_name(app.wat.cursor, 0);
        let screen = press(&mut app, &mut terminal, "K");
        assert!(
            screen.contains("which is explained") && screen.contains(" below. Its arguments"),
            "{screen}"
        );
        assert!(screen.contains("require_auth_for_args(address"), "{screen}");
        // The Rust is words already.
        app.focus = Focus::Rust;
        app.rust.cursor = 0;
        let screen = press(&mut app, &mut terminal, "qK");
        assert!(
            screen.contains("No host function is recognized"),
            "{screen}"
        );
    }

    #[test]
    fn a_conversation_goes_on_beside_the_code() {
        use agent::Event;
        let (mut app, mut terminal) = explore("test_auth");
        app.reference = "contract \"/x.wasm\"".into();
        let screen = press(&mut app, &mut terminal, "ja");
        assert!(
            screen.contains("4 Chat") && screen.contains("explain `fn2`"),
            "{screen}"
        );
        press(&mut app, &mut terminal, "\n");
        let request = app.chat_request.take().unwrap();
        let prompt = &request.turn.prompt;
        assert_eq!(request.turn.agent, None);
        assert!(
            prompt.contains("/x.wasm") && prompt.contains("pub fn fn2"),
            "{prompt}"
        );
        assert!(prompt.ends_with("Explain `fn2`"), "{prompt}");
        for event in [
            Event::Started(Agent::Codex),
            Event::Session("s".into()),
            Event::Text("It checks **auth**.".into()),
        ] {
            app.update(Update::Chat {
                turn: request.number,
                event,
            });
        }
        // Sent once the answer is there.
        let screen = press(&mut app, &mut terminal, "q?\n");
        assert!(screen.contains("It checks auth."), "{screen}");
        assert!(
            app.chat_request.is_none() && screen.contains("Asked next: q?"),
            "{screen}"
        );
        app.update(Update::Chat {
            turn: request.number,
            event: Event::Done,
        });

        // The code is given once, and the conversation is kept.
        let turn = app.chat_request.take().unwrap().turn;
        assert_eq!(
            (turn.agent, turn.session.as_deref()),
            (Some(Agent::Codex), Some("s"))
        );
        assert!(!turn.prompt.contains("pub fn") && turn.prompt.ends_with("q?"));
        app.chat.running = None;
        // One that is not installed leaves the conversation as it was.
        press(&mut app, &mut terminal, ":claude is it safe?\n");
        let request = app.chat_request.take().unwrap();
        for event in [Event::Failed("not installed".into()), Event::Done] {
            let turn = request.number;
            app.update(Update::Chat { turn, event });
        }
        let said = &app.chat.said;
        assert_eq!(
            (said.agent, said.session.as_deref()),
            (Some(Agent::Codex), Some("s"))
        );
        // Another agent starts from nothing.
        press(&mut app, &mut terminal, ":claude is it safe?\n");
        let turn = app.chat_request.take().unwrap().turn;
        assert_eq!((turn.agent, turn.session), (Some(Agent::Claude), None));
        assert!(turn.prompt.contains("/x.wasm"));
        app.chat.running = None;

        // Tab goes past the chat, and Esc leaves it for the code.
        press(&mut app, &mut terminal, "\t");
        assert!(!app.chat.focused && app.focus == Focus::Rust);
        press(&mut app, &mut terminal, "\t\t");
        assert!(app.chat.focused);
        press(&mut app, &mut terminal, "\x1b4");
        assert!(!app.chat.shown && app.focus == Focus::Wat);
    }

    #[test]
    fn places_in_an_answer_open_in_the_code() {
        use agent::Event;
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, "a\n");
        let request = app.chat_request.take().unwrap();
        assert!(request.turn.prompt.contains("\n- fn2, "));
        let index = app.wat_doc.functions[0].index;
        let answer = format!(
            "Rust line 3 calls `fn2`, function {index}, but not function 0 or bytecode line 9999."
        );
        for event in [Event::Text(answer), Event::Done] {
            let turn = request.number;
            app.update(Update::Chat { turn, event });
        }
        let control = |app: &mut App, c| {
            app.key(KeyEvent::new(KeyCode::Char(c), KeyModifiers::CONTROL));
        };
        let mut next = |app: &mut App| {
            press(app, &mut terminal, "");
            control(app, 'n');
            assert!(app.chat.focused);
            (app.focus, app.message.take())
        };
        assert_eq!(next(&mut app), (Focus::Rust, None));
        assert_eq!(app.rust.cursor, 2);
        assert_eq!(next(&mut app), (Focus::Rust, None));
        assert_eq!(app.subject(), "`fn2`");
        assert_eq!(next(&mut app), (Focus::Wat, None));
        assert_eq!(app.wat.cursor, app.wat_doc.functions[0].lines.start);
        assert!(next(&mut app).1.unwrap().contains("host function"));
        assert!(next(&mut app).1.unwrap().contains("no such line"));
        assert_eq!(next(&mut app).1, None);

        // The same with the mouse, in the large chat.
        control(&mut app, 'f');
        press(&mut app, &mut terminal, "");
        assert!(app.rust.area.is_empty());
        let area = app.chat.transcript.area;
        let (row, columns, _) = app.chat.transcript.places().next().unwrap();
        app.mouse(MouseEvent {
            kind: MouseEventKind::Down(MouseButton::Left),
            column: area.x + columns.start as u16,
            row: area.y + row as u16,
            modifiers: KeyModifiers::NONE,
        });
        assert!((app.focus, app.rust.cursor, app.chat.large) == (Focus::Rust, 2, false));
        control(&mut app, 'y');
        assert!(app.copy_request.take().unwrap().starts_with("Rust line 3"));
    }

    #[test]
    fn questions_are_recalled_and_suggested() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "a");
        assert!(screen.contains("› What does this contract do?"), "{screen}");
        for question in ["one\n", "two\n"] {
            press(&mut app, &mut terminal, question);
            app.chat.running = None;
        }
        press(&mut app, &mut terminal, "dra");
        let mut go = |code: KeyCode| {
            app.key(code.into());
            app.chat.input.text.clone()
        };
        assert_eq!(go(KeyCode::Up), "two");
        assert_eq!(go(KeyCode::Up), "one");
        assert_eq!(go(KeyCode::Up), "one");
        assert_eq!(go(KeyCode::Down), "two");
        assert_eq!(go(KeyCode::Down), "dra");
        assert!(go(KeyCode::Down).starts_with("Explain"));
        assert_eq!(go(KeyCode::Up), "dra");
    }

    #[test]
    fn what_is_being_read_stays_put_while_an_answer_grows() {
        use agent::Event;
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, "a\n");
        let turn = app.chat_request.take().unwrap().number;
        let mut say = |app: &mut App, lines: Range<usize>| {
            let text = lines.map(|n| format!("row {n}.\n\n")).collect();
            let event = Event::Text(text);
            app.update(Update::Chat { turn, event });
            press(app, &mut terminal, "")
        };
        assert!(say(&mut app, 0..40).contains("row 39."));
        app.chat.scroll_by(30);
        let before = say(&mut app, 40..40);
        let after = say(&mut app, 40..60);
        let first = |screen: &str| {
            let at = screen.find("row ").unwrap();
            screen[at..at + 7].to_string()
        };
        assert_eq!(first(&before), first(&after));
        assert!(!after.contains("row 59."));
    }

    #[test]
    fn portal_findings_open_and_close_back_to_the_list() {
        use crate::portal::tests::{DETAIL, PAGE};
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, "pauth\n");
        let request = app.portal_request.take().unwrap();
        assert!(matches!(&request.question, PortalQuestion::Search(q) if q == "auth"));
        let findings = |number| Update::Portal {
            number,
            answer: Ok(PortalAnswer::Findings {
                query: "auth".into(),
                page: serde_json::from_str(PAGE).unwrap(),
            }),
        };
        // An answer to a lookup that was given up on is dropped.
        press(&mut app, &mut terminal, "\x1b");
        app.update(findings(request.number));
        assert!(app.popup.is_none());

        press(&mut app, &mut terminal, "pauth\n");
        let request = app.portal_request.take().unwrap();
        app.update(findings(request.number));
        let screen = press(&mut app, &mut terminal, "\n");
        assert!(screen.contains(" high      Anyone can drain"), "{screen}");
        assert!(
            screen
                .lines()
                .any(|l| l.contains("Anyone can drain") && l.contains("Pool"))
        );
        let request = app.portal_request.take().unwrap();
        assert!(matches!(request.question, PortalQuestion::Finding(7)));
        app.update(Update::Portal {
            number: request.number,
            answer: Ok(PortalAnswer::Finding(serde_json::from_str(DETAIL).unwrap())),
        });
        let screen = press(&mut app, &mut terminal, "j");
        assert!(screen.contains("No auth check."), "{screen}");
        assert!(screen.contains("found by Firm"), "{screen}");
        let screen = press(&mut app, &mut terminal, "\x1b");
        assert!(screen.contains("Findings for \"auth\""), "{screen}");
        press(&mut app, &mut terminal, "\x1b");
        assert!(app.popup.is_none());
    }

    #[test]
    fn key_hints_follow_the_pane_and_fit_the_width() {
        let (mut app, _) = explore("test_auth");
        let hints = |app: &mut App, width| {
            let mut terminal = Terminal::new(TestBackend::new(width, 24)).unwrap();
            let screen = press(app, &mut terminal, "");
            screen.lines().last().unwrap().to_string()
        };
        assert!(hints(&mut app, 80).contains(" Enter  open function"));
        app.go_to(Focus::Rust);
        for width in [60, 80, 200] {
            let line = hints(&mut app, width);
            assert!(line.contains(" Enter  go to bytecode"), "{line}");
            assert!(line.contains(" ?  help"), "{line}");
        }
    }

    #[test]
    fn a_name_leads_to_its_definition_and_back() {
        let (mut app, mut terminal) = explore("test_udt");
        press(&mut app, &mut terminal, "\n/pub fn add\n\x1b");
        let from = app.rust.cursor;
        assert!(app.rust_doc.line(from).contains("UdtEnum"));
        // `UdtEnum` is one of several names on the line.
        let mut screen = String::new();
        for _ in 0..9 {
            screen = press(&mut app, &mut terminal, "l");
            if screen.contains("UdtEnum, enum") {
                break;
            }
        }
        assert!(screen.contains("UdtEnum, enum, line"), "{screen}");
        let screen = press(&mut app, &mut terminal, "gd");
        assert!(screen.contains("UdtEnum, enum"), "{screen}");
        let definition = app.rust.cursor;
        assert!(app.rust_doc.line(definition).contains("pub enum UdtEnum"));
        let screen = press(&mut app, &mut terminal, "gd");
        assert!(screen.contains("UdtEnum is defined here"), "{screen}");

        // The list has the definition first, and ends where the user was.
        let screen = press(&mut app, &mut terminal, "gr");
        assert!(screen.contains("UdtEnum: definition and"), "{screen}");
        assert!(screen.contains("pub enum UdtEnum"), "{screen}");
        press(&mut app, &mut terminal, "j\n");
        assert!(app.popup.is_none() && app.rust.cursor > definition);

        let back = KeyEvent::new(KeyCode::Char('o'), KeyModifiers::CONTROL);
        app.key(back);
        assert_eq!(app.rust.cursor, definition);
        app.key(back);
        assert_eq!(app.rust.cursor, from);

        let screen = press(&mut app, &mut terminal, ":def UdtEnum\nK");
        assert_eq!(app.rust.cursor, definition);
        assert!(screen.contains("UdtEnum, enum") && screen.contains("UdtA"));
        press(&mut app, &mut terminal, "\x1b");
        let screen = press(&mut app, &mut terminal, ":def nothing_like_it\n");
        assert!(screen.contains("Nothing here is called"), "{screen}");
    }

    #[test]
    fn a_list_of_uses_does_not_outlive_its_lines() {
        let (mut app, mut terminal) = explore("test_udt");
        let options = soroban_ret::DecompileOptions::default();
        let wasm = std::fs::read("../../tests/fixtures/test_udt.wasm").unwrap();
        let mut result = soroban_ret::decompile_with_options(&wasm, &options).unwrap();
        press(&mut app, &mut terminal, ":refs UdtEnum\n");
        assert!(app.popup.is_some());
        result.source.insert_str(0, "// One more line.\n");
        let rust = RustDoc::new(result.source);
        app.update(Update::Done(Box::new(Decompiled {
            links: Links::new(&rust, &app.wat_doc),
            rust,
            recovery: None,
            sdk_version: None,
            interfaces: result.standard_interfaces,
        })));
        assert!(app.popup.is_none());
    }

    #[test]
    fn a_box_stands_out_from_the_code_around_it() {
        let (mut app, mut terminal) = explore("test_udt");
        press(&mut app, &mut terminal, ":colors dark\n");
        let colors = |terminal: &Terminal<TestBackend>, inside: Rect| {
            let buffer = terminal.backend().buffer();
            let outside = buffer.area.rows().filter(|r| r.y < inside.y).skip(1);
            let cells = outside.flat_map(Rect::columns).map(|c| &buffer[(c.x, c.y)]);
            cells
                .map(|c| c.fg)
                .collect::<std::collections::HashSet<_>>()
        };
        let top = Rect::new(0, 8, 1, 1);
        assert!(colors(&terminal, top).len() > 3);
        press(&mut app, &mut terminal, ":refs UdtEnum\n");
        let popup = app.popup.as_ref().unwrap();
        assert!(popup.area.y > 2);
        assert_eq!(colors(&terminal, popup.area).len(), 1);
        // The code of each use is in color, with the name underlined.
        for row in &popup.rows {
            let marked = |s: &&Span| s.style.add_modifier.contains(Modifier::UNDERLINED);
            let marked: Vec<&str> = (row.iter().filter(marked)).map(|s| &*s.content).collect();
            assert_eq!(marked, ["UdtEnum"], "{row}");
        }
    }

    #[test]
    fn the_mouse_stays_in_an_open_popup() {
        let (mut app, mut terminal) = explore("test_udt");
        press(&mut app, &mut terminal, "\n:refs UdtEnum\n");
        let before = app.position();
        let popup = app.popup.as_ref().unwrap();
        let (area, from) = (popup.area, popup.selected);
        let mouse = |kind, row| MouseEvent {
            kind,
            column: area.x + 3,
            row,
            modifiers: KeyModifiers::NONE,
        };
        app.mouse(mouse(MouseEventKind::ScrollUp, area.y + 1));
        app.mouse(mouse(MouseEventKind::ScrollDown, area.y + 1));
        assert!(app.popup.as_ref().unwrap().selected > 0 || from > 0);
        let click = MouseEventKind::Down(MouseButton::Left);
        // The border does nothing.
        app.mouse(mouse(click, area.y));
        assert!(app.popup.is_some() && app.position() == before);
        app.mouse(mouse(click, area.y + 1));
        assert!(app.popup.is_none());
        let line = app.rust_doc.line(app.rust.cursor);
        assert!(line.contains("pub enum UdtEnum"), "{line}");

        // Help scrolls, and a click outside closes it without moving.
        press(&mut app, &mut terminal, "?");
        let before = app.position();
        app.mouse(mouse(MouseEventKind::ScrollDown, area.y));
        assert_eq!(app.popup.as_ref().unwrap().scroll, 3);
        let mut outside = mouse(click, 5);
        outside.column = 0;
        app.mouse(outside);
        assert!(app.popup.is_none() && app.position() == before);
    }

    #[test]
    fn a_called_bytecode_function_can_be_opened() {
        let (mut app, mut terminal) = explore("test_udt");
        let call = (app.wat_doc.lines.iter())
            .position(|line| line.trim_start().starts_with("call "))
            .unwrap();
        press(&mut app, &mut terminal, &format!("\t\t:{}\n", call + 1));
        let called = app.wat_doc.lines[call].split_whitespace().nth(1).unwrap();
        let (called, call_column) = (
            format!("(func (;{called};)"),
            app.wat_doc.lines[call].find("call ").unwrap() + 5,
        );
        // A click on the number chooses it, and another one follows it.
        let row = app.wat.rows.iter().position(|n| *n == call).unwrap();
        let (margin, first) = app.wat.starts[row];
        let click = MouseEvent {
            kind: MouseEventKind::Down(MouseButton::Left),
            column: app.wat.area.x + (margin + call_column - first) as u16,
            row: app.wat.area.y + row as u16,
            modifiers: KeyModifiers::NONE,
        };
        app.mouse(click);
        assert_eq!(app.wat.cursor, call);
        app.mouse(click);
        let line = &app.wat_doc.lines[app.wat.cursor];
        assert!(line.contains(&called), "{line}");
    }

    #[test]
    fn scrolling_sideways_never_hides_everything() {
        let (mut app, mut terminal) = explore("test_auth");
        // Function names stay whole.
        let screen = press(&mut app, &mut terminal, "llllll");
        assert!(screen.contains("✓ fn1"), "{screen}");

        press(&mut app, &mut terminal, ":nowrap\n\n");
        let screen = press(&mut app, &mut terminal, &"l".repeat(50));
        let scrolled = app.rust.left;
        let longest = |app: &App| {
            let lengths = app.rust.rows.iter().map(|n| app.rust_doc.line(*n).len());
            lengths.max().unwrap()
        };
        assert!(scrolled < longest(&app));
        assert_eq!(scrolled > 0, screen.contains("h scrolls back"), "{screen}");
        let screen = press(&mut app, &mut terminal, &"h".repeat(50));
        assert!(app.rust.left == 0 && !screen.contains("h scrolls back"));
    }

    #[test]
    fn long_function_names_wrap() {
        let (mut app, _) = explore("test_auth");
        app.items[0].name = "withdraw_liquidity_and_claim_every_pending_reward".into();
        let mut terminal = Terminal::new(TestBackend::new(140, 8)).unwrap();
        let screen = press(&mut app, &mut terminal, "");
        assert!(
            screen.contains("✓ withdraw_liquidity_and_claim_every_"),
            "{screen}"
        );
        assert!(screen.contains("    pending_reward "), "{screen}");
        assert_eq!(app.functions.rows, [0, 0, 1]);
        // The cursor's line is shown even where the rows run out.
        let mut terminal = Terminal::new(TestBackend::new(140, 6)).unwrap();
        press(&mut app, &mut terminal, "j");
        assert!(app.functions.rows.contains(&1));
    }

    #[test]
    fn the_place_is_kept_for_the_next_time() {
        let done = |app: &App| {
            let rust = RustDoc::new(app.rust_doc.text.clone());
            Update::Done(Box::new(Decompiled {
                links: Links::new(&rust, &app.wat_doc),
                rust,
                recovery: None,
                sdk_version: None,
                interfaces: Vec::new(),
            }))
        };
        let (mut before, mut terminal) = explore("test_auth");
        press(&mut before, &mut terminal, "j\njj");
        let place = before.place();
        assert_eq!(place.rust_function.as_deref(), Some("fn2"));

        let open = || App::new("x".into(), "x.rs".into(), before.wat_doc.clone());
        let mut app = open();
        app.resume(place.clone());
        press(&mut app, &mut terminal, "");
        // Closed again before the Rust arrived, the place is still the same.
        assert_eq!(app.place(), place);
        app.update(done(&before));
        assert_eq!(app.position(), before.position());
        assert_eq!(app.place(), place);

        // Whoever has moved on while it was decompiling is left alone.
        let mut app = open();
        app.resume(place);
        press(&mut app, &mut terminal, "\tG");
        let position = app.position();
        app.update(done(&before));
        assert_eq!((app.focus, app.wat.cursor), (position.0, position.1[2]));
    }

    /// Like `explore`, with `from` replaced by `to` in the contract.
    fn explore_changed(from: &[u8], to: &[u8]) -> (App, Terminal<TestBackend>) {
        let mut wasm = std::fs::read("../../tests/fixtures/test_auth.wasm").unwrap();
        let at = wasm.windows(from.len()).position(|w| w == from).unwrap();
        wasm[at..at + to.len()].copy_from_slice(to);
        // Where a second one is, it is changed too.
        if let Some(at) = wasm.windows(from.len()).position(|w| w == from) {
            wasm[at..at + to.len()].copy_from_slice(to);
        }
        explore_code("test_auth", &wasm)
    }

    #[test]
    fn a_function_named_like_a_keyword_is_found() {
        let (mut app, mut terminal) = explore_changed(b"\x03fn2", b"\x03try");
        press(&mut app, &mut terminal, ":fn try\n");
        let line = app.rust_doc.line(app.rust.cursor);
        assert!(line.contains("pub fn r#try("), "{line}");
        assert_eq!(app.subject(), "`try`");
    }

    #[test]
    fn a_function_without_rust_opens_in_the_bytecode() {
        // Only its export is renamed, so the specification does not list it.
        let (mut app, mut terminal) = explore_changed(b"\x03fn2\x00\x08", b"\x03fnX\x00\x08");
        let at = app.items.iter().position(|i| i.name == "fnX").unwrap();
        let screen = press(&mut app, &mut terminal, &"j".repeat(at));
        assert!(screen.contains("fnX: only bytecode"), "{screen}");
        assert_eq!(app.subject(), "`fnX`");
        let (name, code) = app.function_code().unwrap();
        assert!(name.starts_with("bytecode function"), "{name}");
        assert!(code.contains("(func") && !code.contains("pub fn"), "{code}");
        press(&mut app, &mut terminal, "\n");
        assert_eq!(app.focus, Focus::Wat);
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
    fn a_list_that_does_not_fit_opens_only_with_its_key() {
        let (mut app, mut terminal) = explore("test_auth");
        // The chat leaves too little room for three panes.
        let screen = press(&mut app, &mut terminal, "\n4");
        assert!(
            app.chat.shown && !screen.contains("1 Functions"),
            "{screen}"
        );
        press(&mut app, &mut terminal, "\x1b");
        assert_eq!(app.focus, Focus::Rust);
        // Tab goes around what is on the screen: Rust, bytecode, chat.
        press(&mut app, &mut terminal, "\t");
        assert_eq!(app.focus, Focus::Wat);
        press(&mut app, &mut terminal, "\t");
        assert!(app.chat.focused);
        let screen = press(&mut app, &mut terminal, "\t");
        assert!(!app.chat.focused && app.focus == Focus::Rust);
        assert!(!screen.contains("1 Functions"), "{screen}");
        app.key(KeyCode::BackTab.into());
        assert!(app.chat.focused);
        // Its key opens it, Tab leaves it, and the key hides it for good.
        let screen = press(&mut app, &mut terminal, "\x1b1");
        assert!(app.focus == Focus::Functions && screen.contains("1 Functions"));
        let screen = press(&mut app, &mut terminal, "\t");
        assert!(app.focus == Focus::Rust && !screen.contains("1 Functions"));
        press(&mut app, &mut terminal, "11");
        assert!(!app.is_shown(Focus::Functions) && app.focus == Focus::Rust);
        // And once more brings it back at once.
        let screen = press(&mut app, &mut terminal, "1");
        assert!(app.focus == Focus::Functions && screen.contains("1 Functions"));
    }

    #[test]
    fn commands_show_and_hide_a_list_that_does_not_fit() {
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, "\n4\x1b:hide functions\n");
        assert!(!app.is_shown(Focus::Functions) && app.focus == Focus::Rust);
        let screen = press(&mut app, &mut terminal, ":show functions\n");
        assert!(app.focus == Focus::Functions && screen.contains("1 Functions"));
        assert!(screen.contains("too narrow"), "{screen}");
    }

    #[test]
    fn tab_from_an_enlarged_chat_finds_the_list_in_a_wide_window() {
        let (mut app, mut terminal) = explore("test_auth");
        terminal.backend_mut().resize(220, 30);
        press(&mut app, &mut terminal, "4");
        app.key(KeyEvent::new(KeyCode::Char('f'), KeyModifiers::CONTROL));
        assert!(app.chat.large);
        let screen = press(&mut app, &mut terminal, "\t");
        assert!(!app.chat.focused && app.focus == Focus::Functions);
        assert!(screen.contains("1 Functions"), "{screen}");
    }

    #[test]
    fn the_contract_and_its_functions_are_summed_up() {
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, "");
        assert!(
            screen.contains("fn1(a: Address) -> u64: recovered · requires authorization"),
            "{screen}"
        );
        for keys in ["o", "\x1b:about\n"] {
            let screen = press(&mut app, &mut terminal, keys);
            assert!(screen.contains("About this contract"), "{screen}");
            assert!(screen.contains("Code hash"), "{screen}");
            assert!(
                screen.contains("   fn2(a: Address, sub: Address) -> u64 "),
                "{screen}"
            );
            assert!(
                screen.contains("       requires authorization · calls other contracts"),
                "{screen}"
            );
        }
        // What stands out is listed by itself, and the words are explained.
        let (mut app, mut terminal) = explore("test_contract_data");
        let about = overview::page(&app).words();
        let after = about.split("code without requiring authorization ").nth(1);
        assert!(after.unwrap().starts_with("del, put Often"), "{about}");
        assert!(
            about.contains("writes persistent storage · requires no authorization"),
            "{about}"
        );
        assert!(
            about.contains("FUNCTIONS THAT CHANGE NOTHING 1 "),
            "{about}"
        );
        assert!(about.contains("the argument `key` persistent"), "{about}");
        assert!(about.contains("HOW FAR TO TRUST THIS"), "{about}");
        assert!(about.contains("persistent storage kept until"), "{about}");
        // The storage map takes its place, as the box says.
        let screen = press(&mut app, &mut terminal, "os");
        assert!(app.popup.is_none(), "{screen}");
        assert!(screen.contains("Storage map"), "{screen}");
    }

    #[test]
    fn an_export_without_a_printable_name_is_listed() {
        // `(module (func) (export "" (func 0)) (export "a\nb" (func 0)))`
        let wasm = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x03\x02\x01\0\
                     \x07\x0a\x02\0\0\0\x03a\nb\0\0\x0a\x04\x01\x02\0\x0b";
        let (mut app, mut terminal) = explore_code("odd", wasm);
        let screen = press(&mut app, &mut terminal, "o");
        assert!(screen.contains("   \"\" "), "{screen}");
        assert!(screen.contains(r#"   "a\nb" "#), "{screen}");
    }

    /// A contract from the mainnet set that the benchmark uses.
    fn explore_mainnet(name: &str) -> App {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../benchmark-data/mainnet");
        explore_code(
            name,
            &std::fs::read(format!("{folder}/{name}.wasm")).unwrap(),
        )
        .0
    }

    #[test]
    fn the_overview_says_where_it_falls_short() {
        // The Rust lacks the write that records a deployed pool.
        let about = overview::page(&explore_mainnet("blend-pool-factory-CDSYOAVX")).words();
        let missing = about.split("because the Rust lacks them: ").nth(1);
        assert!(
            missing.unwrap().starts_with("deploy (persistent) "),
            "{about}"
        );
        // Only deploying runs the constructor, so it does not stand out.
        assert!(
            !about.contains("without requiring authorization")
                && !about.contains("requires no authorization"),
            "{about}"
        );

        // A function chosen while running is one of those in the table. Here
        // none of them reaches the host, so nothing more can happen.
        let app = explore_mainnet("phoenix-amm-CCLZRD4E");
        let simulate = app.facts("simulate_swap").unwrap();
        assert_eq!(simulate.phrases(), ["calls other contracts"]);
        let about = overview::page(&app).words();
        let only_call = about.split("Only call other contracts").nth(1);
        assert!(only_call.unwrap().contains("simulate_swap"), "{about}");

        // Where the Rust lacks writes, one of a hidden kind stays said.
        let app = explore_mainnet("aqua-rewards-CCY2PXGM");
        let phrases = app.facts("get_unused_reward").unwrap().phrases();
        assert!(
            phrases.iter().any(|p| p.ends_with("of a kind not shown")),
            "{phrases:?}"
        );
        let short = overview::page(&app).words();
        assert!(short.contains("get_unused_reward (kind not shown)"));

        // The admin's key is text, and is listed as that.
        assert!(about.contains("▌ \"p_admin\" instance written"), "{about}");

        // Where a helper hides the kind of storage, the Rust has it.
        let (app, _) = explore("test_liquidity_pool");
        let phrases = app.facts("deposit").unwrap().phrases();
        assert!(
            phrases.contains(&"writes persistent and instance storage".to_string()),
            "{phrases:?}"
        );
    }

    #[test]
    fn another_contract_is_asked_for_by_name_or_from_the_list() {
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, ":load CABC testnet\n");
        let asked = app.load_request.take().unwrap();
        assert_eq!(asked.input, "CABC");
        assert_eq!(asked.network.as_deref(), Some("testnet"));
        // A network is only read after the contract, and a path keeps its spaces.
        assert_eq!(source("my contract.wasm").input, "my contract.wasm");
        assert_eq!(source("C1 public").network.as_deref(), Some("mainnet"));
        assert_eq!(source("testnet").network, None);
        // A link's network holds against the one the explorer was started with.
        let link = "https://stellar.expert/explorer/public/contract/\
                    CCQXWMZVM3KRTXTUPTN53YHL272QGKF32L7XEDNZ2S6OSUFK3NFBGG5M";
        assert_eq!(source(link).network.as_deref(), Some("mainnet"));
        let typed = source(&format!("{link} testnet"));
        assert_eq!(typed.network.as_deref(), Some("testnet"));

        // From the list, Enter opens the one chosen.
        let listed = Source {
            input: "a.wasm".into(),
            network: None,
        };
        app.show_popup("Open a contract", Page::default());
        let popup = app.popup.as_mut().unwrap();
        (popup.sources, popup.rows) = (vec![listed.clone()], vec!["a.wasm".into()]);
        press(&mut app, &mut terminal, "\n");
        assert_eq!(app.load_request, Some(listed));
        assert!(app.popup.is_none());
    }

    #[test]
    fn the_chats_tools_say_how_to_turn_each_on() {
        let tools = |portal, raven, servers: &[(String, String)]| {
            super::tools(portal, raven, servers).words()
        };
        let off = tools(false, false, &[]);
        assert!(off.contains("STELLAR RAVEN ○ off"), "{off}");
        assert!(
            off.contains("Type :portal key to turn it on")
                && off.contains("Type :raven to turn it on and sign in"),
            "{off}"
        );
        let state = |state: &str| vec![(agent::RAVEN_NAME.to_string(), state.to_string())];
        let on = tools(true, true, &state("connected"));
        assert!(
            on.contains("STELLAR RAVEN ● on")
                && on.contains("It was connected for the last answer"),
            "{on}"
        );
        assert!(!on.contains(":portal key"), "{on}");
        // One that the user added to the agent is on without `:raven`.
        let own = tools(false, false, &state("connected"));
        assert!(
            own.contains("STELLAR RAVEN ● on") && own.contains("PORTAL ○ off"),
            "{own}"
        );
        let unsigned = tools(true, true, &state("needs-auth"));
        assert!(
            unsigned.contains("RAVEN ○ on, but not signed in")
                && unsigned.contains("Type :raven to"),
            "{unsigned}"
        );

        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, ":mcp\n");
        assert!(screen.contains("STELLAR RAVEN") && screen.contains("STELLAR SECURITY PORTAL"));
        // Turning Raven on leaves the screen, so it is asked for and not done here.
        press(&mut app, &mut terminal, "\x1b:raven\n");
        assert_eq!(app.raven_request.take(), Some(true));
        // The key is typed on the status line, where it is not shown.
        let screen = press(&mut app, &mut terminal, ":portal key\nq:w");
        assert!(screen.contains("API key (not shown): •••█"), "{screen}");
        assert!(!app.quit && app.secret.as_deref() == Some("q:w"));
        app.paste("-pasted\nmore");
        press(&mut app, &mut terminal, "\n");
        assert_eq!(
            app.portal_key_request.take(),
            Some(Some("q:w-pasted".into()))
        );
        // Esc and Ctrl+C give it up without ending the explorer.
        press(&mut app, &mut terminal, ":portal key\nabc\x1b");
        assert!(app.secret.is_none() && app.portal_key_request.is_none());
        press(&mut app, &mut terminal, ":portal key\nabc");
        app.key(KeyEvent::new(KeyCode::Char('c'), KeyModifiers::CONTROL));
        assert!(app.secret.is_none() && !app.quit && app.portal_key_request.is_none());
        press(&mut app, &mut terminal, ":portal off\n");
        assert_eq!(app.portal_key_request.take(), Some(None));
        // Turning it off drops what the last answer said of it, and of it only.
        let connected = |name: &str| (name.to_string(), "connected".to_string());
        app.chat.servers = vec![connected(agent::PORTAL_NAME), connected(agent::RAVEN_NAME)];
        app.portal_key_done(false, Ok(true));
        assert!(app.message.as_deref().unwrap().contains("key was removed"));
        assert_eq!(app.chat.servers, [connected(agent::RAVEN_NAME)]);
        // `p` searches for any words, also those that are commands after `:portal`.
        press(&mut app, &mut terminal, "poff\n");
        assert!(app.portal_key_request.is_none());
        let request = app.portal_request.take().unwrap();
        assert!(matches!(&request.question, PortalQuestion::Search(q) if q == "off"));
        press(&mut app, &mut terminal, ":raven off\n");
        assert_eq!(app.raven_request.take(), Some(false));
        let screen = press(&mut app, &mut terminal, ":raven maybe\n");
        assert!(screen.contains(":raven off"), "{screen}");
        app.raven_done(true, Err("Claude Code is not installed".into()));
        assert_eq!(app.message.as_deref(), Some("Claude Code is not installed"));
    }

    #[test]
    fn help_is_in_two_columns_where_they_fit() {
        let (mut app, _) = explore("test_auth");
        let mut wide = Terminal::new(TestBackend::new(180, 50)).unwrap();
        let screen = press(&mut app, &mut wide, "?");
        // Both the first and the last section are in view at once.
        assert!(screen.contains("MOVING AROUND") && screen.contains("WHAT THE MARKS MEAN"));
        let row = screen
            .lines()
            .find(|l| l.contains("MOVING AROUND"))
            .unwrap();
        assert!(row.contains("go through your earlier questions"), "{row}");
        // On a narrow screen it is one column, wrapped, and scrolls to its end.
        press(&mut app, &mut wide, "\x1b");
        let mut narrow = Terminal::new(TestBackend::new(60, 20)).unwrap();
        let screen = press(&mut app, &mut narrow, "?");
        assert!(screen.contains("MOVING AROUND") && !screen.contains("IN THE CHAT"));
        assert!(screen.contains("match in"), "{screen}");
        let keys = "j".repeat(400);
        let screen = press(&mut app, &mut narrow, &keys);
        assert!(screen.contains("not as proof"), "{screen}");
    }

    #[test]
    fn storage_is_listed_and_leads_to_the_code() {
        let (mut app, mut terminal) = explore("test_liquidity_pool");
        let about = overview::page(&app).words();
        assert!(about.contains("STORAGE press s for the map"), "{about}");
        let screen = press(&mut app, &mut terminal, "s");
        assert!(screen.contains("Storage map"), "{screen}");
        assert!(
            screen.contains("WRITTEN BY") && screen.contains("READ BY"),
            "{screen}"
        );
        assert!(
            screen.contains("INSTANCE") && screen.contains("▶"),
            "{screen}"
        );
        let line = app.storage_map.as_ref().unwrap().entries[0].writers[0].lines[0];
        // The keys go to the map and not to the code under it.
        let before = app.rust.cursor;
        press(&mut app, &mut terminal, "jk");
        assert_eq!(app.rust.cursor, before);
        press(&mut app, &mut terminal, "\n");
        assert!(app.storage_map.is_none() && app.focus == Focus::Rust);
        assert_eq!(app.rust.cursor, line);
        assert!(app.rust_doc.line(line).contains("storage()"));
        // A click on a reader goes to its line, and one outside closes.
        press(&mut app, &mut terminal, "s");
        app.mouse(MouseEvent {
            kind: MouseEventKind::Down(MouseButton::Left),
            column: 0,
            row: 0,
            modifiers: KeyModifiers::NONE,
        });
        assert!(app.storage_map.is_none());
        // It fits a small screen without going over its edges.
        let mut small = Terminal::new(TestBackend::new(50, 12)).unwrap();
        let screen = press(&mut app, &mut small, "sjjlh\t\x1b");
        assert!(app.storage_map.is_none(), "{screen}");
        // A contract without storage says so.
        let (mut app, mut terminal) = explore("test_auth");
        let screen = press(&mut app, &mut terminal, ":storage\n");
        assert!(screen.contains("does not use storage"), "{screen}");
    }

    #[test]
    fn a_saved_copy_says_when_it_is_out_of_date() {
        let (mut app, mut terminal) = explore("test_auth");
        app.checking = true;
        assert!(app.is_waiting());
        app.update(Update::Upgraded(Ok(true)));
        assert!(!app.is_waiting());
        assert!(press(&mut app, &mut terminal, "").contains("OLD CODE"));
        app.update(Update::Upgraded(Ok(false)));
        assert!(!press(&mut app, &mut terminal, "").contains("OLD CODE"));
        app.update(Update::Upgraded(Err("offline".into())));
        assert!(press(&mut app, &mut terminal, "").contains("could not check"));
    }

    #[test]
    fn it_draws_at_any_size() {
        let (mut app, _) = explore("test_auth");
        app.show_help();
        for (width, height) in [(1, 1), (10, 3), (60, 12), (99, 20), (300, 90)] {
            for focus in [Focus::Functions, Focus::Rust, Focus::Wat] {
                app.focus = focus;
                let mut terminal = Terminal::new(TestBackend::new(width, height)).unwrap();
                terminal.draw(|frame| ui::draw(frame, &mut app)).unwrap();
            }
        }
    }

    #[test]
    fn enter_lands_on_the_match_wherever_the_other_side_was_left() {
        let (mut app, mut terminal) = explore("test_auth");
        press(&mut app, &mut terminal, "\n/for_args\n");
        let matched = app.wat.cursor;
        // The bytecode is moved away without the Rust following it.
        app.wat.cursor = 0;
        press(&mut app, &mut terminal, "\n");
        assert_eq!((app.focus, app.wat.cursor), (Focus::Wat, matched));
    }

    #[test]
    fn keys_meant_for_one_thing_do_not_reach_another() {
        let (mut app, mut terminal) = explore("test_auth");
        let control = |c| KeyEvent::new(KeyCode::Char(c), KeyModifiers::CONTROL);
        // Help does not open over a command being typed, and an arrow with
        // nothing to recall leaves the command as it is.
        press(&mut app, &mut terminal, ":fn");
        app.key(KeyCode::F(1).into());
        app.key(KeyCode::Up.into());
        app.key(KeyCode::Down.into());
        assert!(app.popup.is_none());
        assert_eq!(app.prompt.line.as_deref(), Some("fn"));
        press(&mut app, &mut terminal, "\x1b\n");
        // Nothing moves behind a box that is open.
        let at = (app.focus, app.rust.cursor);
        press(&mut app, &mut terminal, "?");
        app.key(control('d'));
        app.key(control('o'));
        assert!(app.popup.is_some());
        assert_eq!((app.focus, app.rust.cursor), at);
        press(&mut app, &mut terminal, "\x1b");
        // A `g` waits for the next key only.
        press(&mut app, &mut terminal, "g");
        app.key(control('d'));
        press(&mut app, &mut terminal, "r");
        assert!(app.popup.is_none());
    }

    #[test]
    fn a_contract_is_read_on_while_another_is_looked_for() {
        let (mut app, mut terminal) = explore("test_auth");
        app.opening = Some("CABC".into());
        assert!(app.is_waiting() && !app.is_busy());
        let screen = press(&mut app, &mut terminal, "\nj");
        assert!(screen.contains("Opening CABC... (Esc to stop)"), "{screen}");
        // What is being typed is finished first, and Esc is for that.
        press(&mut app, &mut terminal, ":f");
        assert!(app.is_typing());
        press(&mut app, &mut terminal, "\x1b?");
        // Nor does another contract take the place of a box that is read, of a
        // lookup, or of an answer.
        assert!(app.is_busy() && !app.is_typing());
        press(&mut app, &mut terminal, "\x1b");
        assert!(app.opening.is_some() && app.popup.is_none() && !app.is_typing());
        app.waiting = Some(1);
        assert!(app.is_busy());
        app.waiting = None;
        app.chat.begin("why?".into());
        assert!(app.is_busy());
        app.is_found = true;
        let screen = press(&mut app, &mut terminal, "j");
        assert!(
            screen.contains("CABC is ready: it opens after the answer"),
            "{screen}"
        );
        let screen = press(&mut app, &mut terminal, "\x1b");
        assert!(app.opening.is_none());
        assert!(screen.contains("this contract stays open"), "{screen}");
    }
}
