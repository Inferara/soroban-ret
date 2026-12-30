//! The conversation with an agent beside the code: what was said, and the
//! question being typed.

use super::agent::{self, Account, Agent, Event, Model, RAVEN_NAME, Running};
use super::app::is_control;
use super::chat_ui::Transcript;
use super::mention::Mention;
use ratatui::crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
use ratatui::layout::Rect;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Entry {
    /// Who answers from here on.
    Agent(Agent),
    Question(String),
    /// Markdown.
    Answer(String),
    /// What it did in a row.
    #[serde(alias = "Tools")]
    Steps(Vec<Step>),
    Note(String),
    /// How the answer before came about.
    Took(Took),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "SavedTook")]
pub struct Took {
    pub seconds: u64,
    pub model: Option<Model>,
    /// What the agent was signed in with.
    pub account: Option<String>,
}

/// Conversations used to hold only the time.
#[derive(Deserialize)]
#[serde(untagged)]
enum SavedTook {
    Seconds(u64),
    Took {
        seconds: u64,
        model: Option<Model>,
        account: Option<String>,
    },
}

impl From<SavedTook> for Took {
    fn from(saved: SavedTook) -> Self {
        let (seconds, model, account) = match saved {
            SavedTook::Seconds(seconds) => (seconds, None, None),
            SavedTook::Took {
                seconds,
                model,
                account,
            } => (seconds, model, account),
        };
        Took {
            seconds,
            model,
            account,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "SavedStep")]
pub struct Step {
    /// Markdown.
    pub text: String,
    pub state: StepState,
    /// The agent's name for it.
    #[serde(skip)]
    pub id: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StepState {
    /// Or it never ended, because the answer was stopped.
    Running,
    Done,
    Failed,
}

/// Conversations used to hold only the names of the tools.
#[derive(Deserialize)]
#[serde(untagged)]
enum SavedStep {
    Tool(String),
    Step { text: String, state: StepState },
}

impl From<SavedStep> for Step {
    fn from(saved: SavedStep) -> Self {
        let (text, state) = match saved {
            SavedStep::Tool(tool) => (
                agent::step(&tool, &Value::Null).unwrap_or(tool),
                StepState::Done,
            ),
            SavedStep::Step { text, state } => (text, state),
        };
        Step {
            text,
            state,
            id: String::new(),
        }
    }
}

/// The part that is kept for the next time the contract is opened.
#[derive(Default, Serialize, Deserialize)]
pub struct Conversation {
    pub agent: Option<Agent>,
    pub session: Option<String>,
    /// What gave the last answer, or gives the current one.
    #[serde(default)]
    pub model: Option<Model>,
    pub entries: Vec<Entry>,
}

#[derive(Default)]
pub struct Chat {
    pub shown: bool,
    /// Keys go to the question being typed.
    pub focused: bool,
    /// The code makes room for the chat.
    pub large: bool,
    pub said: Conversation,
    pub input: Input,
    /// Rows scrolled up from the end.
    pub scroll: usize,
    /// Rows that there are to scroll, as last drawn.
    pub hidden: usize,
    pub area: Rect,
    /// What was said, as last drawn.
    pub transcript: Transcript,
    /// Which of the places named in it was opened last.
    pub picked: Option<usize>,
    /// Show every step an agent took, not only how many.
    pub all_steps: bool,
    /// The question being answered, and since when.
    pub running: Option<(Running, Instant)>,
    /// The user has asked for that answer to stop.
    pub stopping: bool,
    /// What the agent is doing, in a word.
    pub doing: &'static str,
    failed: bool,
    /// What the agent is signed in with.
    pub account: Option<(Agent, Account)>,
    /// That has been asked for, also if there was no answer.
    pub account_asked: bool,
    pub account_pending: bool,
    /// The tool servers of the last answer, each with its state.
    pub servers: Vec<(String, String)>,
    /// Whether the chat already said that Raven is not connected.
    pub raven_noted: bool,
    /// Whether the current answer is known to use an API key, or not to.
    key: Option<bool>,
    /// Sent once the answer is there.
    pub queued: Option<String>,
    /// What was typed before going through earlier questions or suggestions,
    /// and how far from it: back is negative.
    pub recalled: Option<(String, isize)>,
    /// Counts questions, so that what an agent still says after it was given
    /// up on is dropped.
    pub turn: usize,
    /// The function whose code the agent was last given.
    pub given: Option<String>,
}

/// What a key in the chat asks the explorer to do.
#[derive(Debug, PartialEq, Eq)]
pub enum Action {
    Send(String),
    /// Back to the code.
    Leave,
    /// On to the next pane, or the one before.
    Next,
    Previous,
    /// Open the `:` command line.
    Command,
    /// Open a place that was named.
    Open(Mention),
    /// Put a suggested question in the input, or an earlier one if negative.
    Recall(isize),
    /// The last answer goes to the clipboard.
    Copy,
    Nothing,
}

impl Chat {
    /// The next question's number, with the program that will answer it.
    pub fn begin(&mut self, question: String) -> (usize, Running) {
        let running = Running::default();
        self.said.entries.push(Entry::Question(question));
        self.scroll = 0;
        self.stopping = false;
        self.failed = false;
        self.key = None;
        self.account_asked = true;
        self.doing = "Starting";
        self.picked = None;
        self.recalled = None;
        self.turn += 1;
        self.running = Some((running.clone(), Instant::now()));
        (self.turn, running)
    }

    /// Show every step, or fold them. The places are then counted anew.
    pub fn show_all_steps(&mut self, all: bool) {
        self.all_steps = all;
        self.picked = None;
    }

    /// Forget the conversation.
    pub fn clear(&mut self) {
        // What it says from here on is not shown, so it must not go on.
        if let Some((running, _)) = self.running.take() {
            running.stop_soon();
        }
        self.turn += 1;
        self.said = Conversation {
            agent: self.said.agent,
            ..Conversation::default()
        };
        self.given = None;
        self.scroll = 0;
        self.picked = None;
        self.queued = None;
    }

    /// Leave no program behind.
    pub fn end(&mut self) {
        if let Some((running, _)) = self.running.take() {
            running.stop();
        }
    }

    /// What was found before any question was asked.
    pub fn signed_in(&mut self, found: Option<(Agent, Account)>) {
        self.account_pending = false;
        let mine = |(agent, _): &(Agent, Account)| self.said.agent.is_none_or(|a| a == *agent);
        if self.running.is_none() && self.account.is_none() {
            self.account = found.filter(mine);
        }
    }

    pub fn update(&mut self, turn: usize, event: Event) {
        if turn != self.turn {
            return;
        }
        let entries = &mut self.said.entries;
        match event {
            Event::Started(agent) => {
                if self.said.agent != Some(agent) || !entries.iter().any(is_agent) {
                    let question = entries.len().saturating_sub(1);
                    entries.insert(question, Entry::Agent(agent));
                }
                if self.said.agent != Some(agent) {
                    // It does not know what was said to the other one.
                    self.said.session = None;
                    self.said.model = None;
                }
                if self.account.as_ref().is_some_and(|(a, _)| *a != agent) {
                    self.account = None;
                }
                // What the last answer had says nothing about this one.
                self.servers.clear();
                self.said.agent = Some(agent);
            }
            Event::Key(used) => {
                self.key = Some(used);
                let agent = self.said.agent.unwrap_or(Agent::Claude);
                let key = Account::api_key();
                if used {
                    self.account = Some((agent, key));
                } else if self.account.as_ref().is_some_and(|(_, a)| *a == key) {
                    self.account = None;
                }
            }
            Event::Account(account) => {
                let is_key = account == Account::api_key();
                if let Some(agent) = self.said.agent
                    && self.key.is_none_or(|used| !used && !is_key)
                {
                    self.account = Some((agent, account));
                }
            }
            Event::Model(mut model) => {
                // Until the effort is known, it is most likely the same.
                if let Some(last) = &self.said.model
                    && model.effort.is_none()
                    && self.running.is_some()
                    && last.name == model.name
                {
                    model.effort = last.effort.clone();
                }
                self.said.model = Some(model);
            }
            Event::Session(session) => {
                self.said.session = Some(session);
                self.doing = "Thinking";
            }
            Event::Thinking => self.doing = "Thinking",
            Event::NewText => {
                self.doing = "Writing";
                entries.push(Entry::Answer(String::new()));
            }
            Event::Text(text) => match entries.last_mut() {
                Some(Entry::Answer(answer)) => *answer += &text,
                _ => entries.push(Entry::Answer(text)),
            },
            Event::Step { id, text } => {
                self.doing = "Looking things up";
                if let Some(step) = find_step(entries, &id) {
                    step.text = text;
                    return;
                }
                let step = Step {
                    text,
                    state: StepState::Running,
                    id,
                };
                match entries.last_mut() {
                    Some(Entry::Steps(steps)) => steps.push(step),
                    _ => entries.push(Entry::Steps(vec![step])),
                }
            }
            Event::StepDone { id, ok } => {
                self.doing = "Thinking";
                if let Some(step) = find_step(entries, &id) {
                    step.state = if ok {
                        StepState::Done
                    } else {
                        StepState::Failed
                    };
                }
            }
            Event::Servers(servers) => {
                // Said once, and again only after it had worked meanwhile.
                let off = |servers: &[(String, String)]| {
                    (servers.iter()).any(|(name, state)| name == RAVEN_NAME && state != "connected")
                };
                let off = off(&servers);
                if off && !self.raven_noted {
                    entries.push(Entry::Note(
                        "Raven is on but not connected: type :raven to sign in, or :raven off"
                            .into(),
                    ));
                }
                (self.servers, self.raven_noted) = (servers, off);
            }
            Event::Refused(tool) => entries.push(Entry::Note(format!(
                "Not allowed to use {tool} from here (:full opens the whole agent)"
            ))),
            // What an agent makes of being stopped is of no interest.
            Event::Failed(_) if self.stopping => {}
            Event::Failed(error) => {
                self.failed = true;
                // Agents forget old conversations after some time.
                let gone = ["No conversation found", "no rollout found"];
                if gone.iter().any(|g| error.contains(g)) {
                    self.said.session = None;
                    self.given = None;
                    entries.push(Entry::Note(
                        "The agent no longer has this conversation: ask again to start anew".into(),
                    ));
                } else if error.contains("/login") {
                    // A command of Claude Code's own interface.
                    entries.push(Entry::Note(
                        "Claude Code is not signed in: run `claude` in a terminal once".into(),
                    ));
                } else {
                    entries.push(Entry::Note(error));
                }
            }
            Event::Done => {
                let since = self.running.take().map(|(_, since)| since);
                let took = since.map_or(0, |since| since.elapsed().as_secs());
                if self.stopping {
                    entries.push(Entry::Note("Stopped".into()));
                } else if took > 0 && matches!(entries.last(), Some(Entry::Answer(_))) {
                    entries.push(Entry::Took(Took {
                        seconds: took,
                        model: self.said.model.clone(),
                        account: self.account.as_ref().map(|(_, a)| a.label.clone()),
                    }));
                }
                if self.stopping || self.failed {
                    // It may not have got that far.
                    self.given = None;
                }
                // The next question may have rested on this answer.
                if (self.stopping || self.failed)
                    && let Some(queued) = self.queued.take()
                {
                    self.input.put_back(&queued);
                }
            }
        }
    }

    /// The text of the last answer.
    pub fn answer(&self) -> Option<String> {
        let last = (self.said.entries.iter())
            .rposition(|e| matches!(e, Entry::Answer(text) if !text.trim().is_empty()))?;
        let turn = self.said.entries[..last]
            .iter()
            .rposition(|e| matches!(e, Entry::Question(_)));
        let entries = self.said.entries[turn.unwrap_or(0)..=last].iter();
        let texts = entries.filter_map(|e| match e {
            Entry::Answer(text) => Some(text.trim()),
            _ => None,
        });
        Some(texts.collect::<Vec<_>>().join("\n\n"))
    }

    /// Questions asked so far, without repeating one in a row.
    pub fn questions(&self) -> Vec<&str> {
        let mut questions: Vec<&str> = (self.said.entries.iter())
            .filter_map(|e| match e {
                Entry::Question(text) => Some(text.as_str()),
                _ => None,
            })
            .collect();
        questions.dedup();
        questions
    }

    /// Go to the next place in the code that was named, or the one before,
    /// starting from the last answer, or from what the user has scrolled to.
    fn pick(&mut self, forward: bool) -> Action {
        let places = self.transcript.places();
        let named: Vec<(usize, &Mention)> = places.map(|(row, _, to)| (row, to)).collect();
        let top = self.hidden - self.scroll.min(self.hidden);
        let height = usize::from(self.transcript.area.height);
        let next = match (self.picked, forward) {
            (Some(at), true) => Some(at + 1),
            (Some(at), false) => at.checked_sub(1),
            (None, true) => {
                let from = match self.scroll {
                    0 => self.transcript.last_answer(),
                    _ => top,
                };
                named.iter().position(|(row, _)| *row >= from)
            }
            (None, false) => named.iter().rposition(|(row, _)| *row < top + height),
        };
        let Some((row, mention)) = next.and_then(|n| named.get(n)) else {
            return Action::Nothing;
        };
        let (row, mention) = (*row, (*mention).clone());
        self.picked = next;
        if !(top..top + height).contains(&row) {
            self.scroll = self.hidden - row.saturating_sub(height / 2).min(self.hidden);
        }
        Action::Open(mention)
    }

    /// What is under the mouse.
    pub fn click(&mut self, column: u16, row: u16) -> Option<Mention> {
        let area = self.transcript.area;
        if !area.contains((column, row).into()) {
            return None;
        }
        let row = usize::from(row - area.y) + self.hidden - self.scroll.min(self.hidden);
        let (mention, number) = self.transcript.at(row, usize::from(column - area.x))?;
        if number.is_some() {
            self.picked = number;
        }
        Some(mention)
    }

    pub fn scroll_by(&mut self, rows: isize) {
        self.scroll = self.scroll.saturating_add_signed(rows).min(self.hidden);
    }

    pub fn key(&mut self, key: KeyEvent) -> Action {
        let page = isize::try_from(self.area.height / 2).unwrap_or(1);
        let control = is_control(&key);
        let newline = key
            .modifiers
            .intersects(KeyModifiers::ALT | KeyModifiers::SHIFT);
        match key.code {
            KeyCode::Esc => return self.back(),
            // Never leaves: pressed once too often, it would then quit.
            KeyCode::Char('c') if control => {
                if self.running.is_some() || !self.input.text.is_empty() {
                    self.back();
                }
            }
            KeyCode::Char('j') if control => self.input.insert("\n"),
            KeyCode::Char('u') if control => {
                self.input = Input::default();
                self.recalled = None;
            }
            KeyCode::Char('w') if control => self.input.delete_word(),
            KeyCode::Char('a') if control => self.input.cursor = 0,
            KeyCode::Char('e') if control => self.input.cursor = usize::MAX,
            KeyCode::Char('n') if control => return self.pick(true),
            KeyCode::Char('p') if control => return self.pick(false),
            KeyCode::Char('o') if control => self.show_all_steps(!self.all_steps),
            KeyCode::Char('f') if control => self.large = !self.large,
            KeyCode::Char('y') if control => return Action::Copy,
            KeyCode::Char(_) if control => {}
            KeyCode::Enter if newline => self.input.insert("\n"),
            KeyCode::Enter if self.running.is_some() => {
                let text = std::mem::take(&mut self.input).text;
                self.recalled = None;
                if !text.trim().is_empty() {
                    self.queued = Some(match self.queued.take() {
                        Some(queued) => format!("{queued}\n{text}"),
                        None => text,
                    });
                }
            }
            KeyCode::Enter => return Action::Send(std::mem::take(&mut self.input).text),
            KeyCode::Tab => return Action::Next,
            KeyCode::BackTab => return Action::Previous,
            KeyCode::Char(':') if self.input.text.is_empty() => return Action::Command,
            KeyCode::Char(c) => self.input.insert(c.encode_utf8(&mut [0; 4])),
            KeyCode::Backspace => self.input.backspace(),
            KeyCode::Left => self.input.step(false),
            KeyCode::Right => self.input.step(true),
            KeyCode::Home => self.input.cursor = 0,
            KeyCode::End => self.input.cursor = usize::MAX,
            KeyCode::Up if newline => self.scroll_by(1),
            KeyCode::Down if newline => self.scroll_by(-1),
            KeyCode::Up if !self.input.step_line(false) => return Action::Recall(-1),
            KeyCode::Down if !self.input.step_line(true) => return Action::Recall(1),
            KeyCode::PageUp => self.scroll_by(page),
            KeyCode::PageDown => self.scroll_by(-page),
            _ => {}
        }
        self.input.cursor = self.input.cursor.min(self.input.text.len());
        Action::Nothing
    }

    /// Stop the answer, or drop what is typed, or else leave.
    fn back(&mut self) -> Action {
        if let Some((running, _)) = &self.running {
            running.stop_soon();
            self.stopping = true;
        } else if self.input.text.is_empty() {
            return Action::Leave;
        } else {
            self.input = Input::default();
            self.recalled = None;
        }
        Action::Nothing
    }
}

/// Find a step of the current answer: agents use the same names in the next.
fn find_step<'a>(entries: &'a mut [Entry], id: &str) -> Option<&'a mut Step> {
    let answer = (entries.iter_mut().rev()).take_while(|e| !matches!(e, Entry::Question(_)));
    let steps = answer.filter_map(|entry| match entry {
        Entry::Steps(steps) => Some(steps),
        _ => None,
    });
    steps.flatten().find(|step| step.id == id)
}

fn is_agent(entry: &Entry) -> bool {
    matches!(entry, Entry::Agent(_))
}

#[derive(Default)]
pub struct Input {
    pub text: String,
    /// In bytes, always between two characters.
    pub cursor: usize,
}

impl Input {
    pub fn insert(&mut self, text: &str) {
        self.text.insert_str(self.cursor, text);
        self.cursor += text.len();
    }

    /// Text to edit, with the cursor after it.
    pub fn set(&mut self, text: String) {
        self.cursor = text.len();
        self.text = text;
    }

    /// Put text that was sent already before what is typed.
    fn put_back(&mut self, text: &str) {
        let typed = std::mem::take(&mut self.text);
        let joint = if typed.is_empty() { "" } else { "\n" };
        self.set(format!("{text}{joint}{typed}"));
    }

    /// Move to the line below or above, if there is one.
    fn step_line(&mut self, down: bool) -> bool {
        let start = self.before().rfind('\n').map_or(0, |at| at + 1);
        let column = self.text[start..self.cursor].chars().count();
        let line = if down {
            let Some(end) = self.text[self.cursor..].find('\n') else {
                return false;
            };
            self.cursor + end + 1
        } else {
            let Some(end) = start.checked_sub(1) else {
                return false;
            };
            self.text[..end].rfind('\n').map_or(0, |at| at + 1)
        };
        let text = self.text[line..].split('\n').next().unwrap_or_default();
        let to = text
            .char_indices()
            .nth(column)
            .map_or(text.len(), |(at, _)| at);
        self.cursor = line + to;
        true
    }

    fn before(&self) -> &str {
        &self.text[..self.cursor]
    }

    fn backspace(&mut self) {
        let end = self.cursor;
        self.step(false);
        self.text.replace_range(self.cursor..end, "");
    }

    fn delete_word(&mut self) {
        let end = self.cursor;
        let kept = self.before().trim_end();
        let start = kept.rfind(char::is_whitespace);
        self.cursor = start.map_or(0, |s| {
            s + kept[s..].chars().next().map_or(1, char::len_utf8)
        });
        self.text.replace_range(self.cursor..end, "");
    }

    fn step(&mut self, forward: bool) {
        self.cursor = if forward {
            let next = self.text[self.cursor..].chars().next();
            self.cursor + next.map_or(0, char::len_utf8)
        } else {
            let last = self.before().chars().next_back();
            self.cursor - last.map_or(0, char::len_utf8)
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn begun(id: &str, text: &str) -> Event {
        Event::Step {
            id: id.into(),
            text: text.into(),
        }
    }

    #[test]
    fn older_conversations_still_open() {
        let saved =
            r#"[{"Tools":["read_rust"]},{"Steps":[{"text":"Ran","state":"Failed"}]},{"Took":7}]"#;
        let entries: Vec<Entry> = serde_json::from_str(saved).unwrap();
        let step = |text: &str, state| Step {
            text: text.into(),
            state,
            id: String::new(),
        };
        assert_eq!(
            entries,
            [
                Entry::Steps(vec![step("Read the Rust", StepState::Done)]),
                Entry::Steps(vec![step("Ran", StepState::Failed)]),
                Entry::Took(Took {
                    seconds: 7,
                    model: None,
                    account: None,
                }),
            ]
        );
    }

    #[test]
    fn a_key_in_use_counts_more_than_the_login() {
        let plan = Account {
            label: "Max subscription".into(),
            extra: false,
        };
        let shown = |events: &[Event]| {
            let mut chat = Chat::default();
            chat.signed_in(Some((Agent::Codex, plan.clone())));
            let (turn, _) = chat.begin("Why?".into());
            chat.update(turn, Event::Started(Agent::Claude));
            // That was about Codex.
            assert_eq!(chat.account, None);
            for event in events {
                chat.update(turn, event.clone());
            }
            chat.account.map(|(_, account)| account.label)
        };
        let login = || Event::Account(plan.clone());
        let key = || Event::Account(Account::api_key());
        let is = |label: &str| Some(label.to_string());
        assert_eq!(shown(&[login()]), is("Max subscription"));
        assert_eq!(shown(&[login(), Event::Key(true)]), is("API key"));
        assert_eq!(shown(&[Event::Key(true), login()]), is("API key"));
        assert_eq!(shown(&[Event::Key(false), login()]), is("Max subscription"));
        // The run says otherwise, so it is not known.
        assert_eq!(shown(&[key(), Event::Key(false)]), None);
        assert_eq!(shown(&[Event::Key(false), key()]), None);
    }

    #[test]
    fn the_cursor_moves_between_lines() {
        let mut input = Input::default();
        input.set("aé3\n\nlonger".into());
        assert!(!input.step_line(true));
        assert!(input.step_line(false) && input.cursor == 5);
        assert!(input.step_line(false) && input.cursor == 0);
        assert!(!input.step_line(false));
        input.cursor = 4;
        assert!(input.step_line(true) && input.cursor == 5);
        assert!(input.step_line(true) && input.cursor == 6);
    }

    #[test]
    fn raven_that_is_not_connected_is_said_once() {
        let mut chat = Chat::default();
        let state = |state: &str| Event::Servers(vec![(RAVEN_NAME.into(), state.into())]);
        let notes = |chat: &Chat| {
            let note = |e: &&Entry| matches!(e, Entry::Note(n) if n.contains(":raven"));
            chat.said.entries.iter().filter(note).count()
        };
        for (states, expected) in [
            (["needs-auth", "needs-auth"], 1),
            (["connected", "connected"], 1),
            (["failed", "failed"], 2),
        ] {
            for state_now in states {
                let (turn, _) = chat.begin("Why?".into());
                chat.update(turn, state(state_now));
                chat.update(turn, Event::Done);
            }
            assert_eq!(notes(&chat), expected);
        }
        // An answer from an agent that does not report its servers leaves
        // nothing known, and the note is not repeated for it.
        let (turn, _) = chat.begin("Why?".into());
        chat.update(turn, Event::Started(Agent::Codex));
        assert!(chat.servers.is_empty() && chat.raven_noted);
        chat.update(turn, Event::Done);
        let (turn, _) = chat.begin("Why?".into());
        chat.update(turn, Event::Started(Agent::Claude));
        chat.update(turn, state("failed"));
        assert_eq!(notes(&chat), 2);
    }

    #[test]
    fn an_answer_is_put_together_from_its_events() {
        let mut chat = Chat::default();
        let (turn, _) = chat.begin("Why?".into());
        for event in [
            Event::Started(Agent::Codex),
            Event::Session("s".into()),
            begun("1", "Read"),
            begun("2", "List"),
            begun("1", "Read `f`"),
            Event::StepDone {
                id: "1".into(),
                ok: true,
            },
            Event::NewText,
            Event::Text("Because".into()),
            Event::Text(" so".into()),
            Event::Done,
        ] {
            chat.update(turn, event);
        }
        let expected = [
            Entry::Agent(Agent::Codex),
            Entry::Question("Why?".into()),
            Entry::Steps(vec![
                Step {
                    text: "Read `f`".into(),
                    state: StepState::Done,
                    id: "1".into(),
                },
                Step {
                    text: "List".into(),
                    state: StepState::Running,
                    id: "2".into(),
                },
            ]),
            Entry::Answer("Because so".into()),
        ];
        assert_eq!(chat.said.entries, expected);
        assert!(chat.running.is_none());
        assert_eq!(chat.answer().as_deref(), Some("Because so"));

        let (turn, _) = chat.begin("Really?".into());
        chat.update(turn, begun("1", "Again"));
        assert!(matches!(chat.said.entries.last(), Some(Entry::Steps(s)) if s.len() == 1));
        // The question typed meanwhile rests on an answer that never came.
        chat.input.insert("And then?");
        chat.key(KeyCode::Enter.into());
        assert_eq!(chat.queued.as_deref(), Some("And then?"));
        chat.key(KeyCode::Esc.into());
        chat.update(turn, Event::Failed("interrupted".into()));
        chat.update(turn, Event::Done);
        assert_eq!(
            chat.said.entries.last(),
            Some(&Entry::Note("Stopped".into()))
        );
        assert_eq!(
            (chat.input.text.as_str(), chat.queued.take()),
            ("And then?", None)
        );

        // What comes after the conversation was cleared belongs to no one.
        let (turn, _) = chat.begin("And?".into());
        chat.clear();
        chat.update(turn, Event::Text("late".into()));
        assert!(chat.said.entries.is_empty() && chat.said.session.is_none());
    }

    #[test]
    fn a_question_is_edited_and_sent() {
        let mut chat = Chat::default();
        let mut press = |code: KeyCode, modifiers| chat.key(KeyEvent::new(code, modifiers));
        let none = KeyModifiers::NONE;
        for c in "wër :x bad".chars() {
            press(KeyCode::Char(c), none);
        }
        press(KeyCode::Char('w'), KeyModifiers::CONTROL);
        press(KeyCode::Home, none);
        press(KeyCode::Right, none);
        press(KeyCode::Right, none);
        press(KeyCode::Backspace, none);
        press(KeyCode::Char('e'), none);
        // AltGr on Windows, as `@` is typed on a German keyboard.
        press(
            KeyCode::Char('@'),
            KeyModifiers::CONTROL | KeyModifiers::ALT,
        );
        press(KeyCode::End, none);
        press(KeyCode::Enter, KeyModifiers::ALT);
        let sent = press(KeyCode::Enter, none);
        assert_eq!(sent, Action::Send("we@r :x \n".into()));
        assert_eq!(press(KeyCode::Char(':'), none), Action::Command);
        assert_eq!(press(KeyCode::Esc, none), Action::Leave);
    }
}
