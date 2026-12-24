//! The conversation with an agent beside the code: what was said, and the
//! question being typed.

use super::agent::{Agent, Event, Running};
use super::chat_ui::Transcript;
use ratatui::crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
use ratatui::layout::Rect;
use serde::{Deserialize, Serialize};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Entry {
    /// Who answers from here on.
    Agent(Agent),
    Question(String),
    /// Markdown.
    Answer(String),
    /// Tools used in a row.
    Tools(Vec<String>),
    Note(String),
}

/// The part that is kept for the next time the contract is opened.
#[derive(Default, Serialize, Deserialize)]
pub struct Conversation {
    pub agent: Option<Agent>,
    pub session: Option<String>,
    pub entries: Vec<Entry>,
}

#[derive(Default)]
pub struct Chat {
    pub shown: bool,
    /// Keys go to the question being typed.
    pub focused: bool,
    pub said: Conversation,
    pub input: Input,
    /// Rows scrolled up from the end.
    pub scroll: usize,
    /// Rows that there are to scroll, as last drawn.
    pub hidden: usize,
    pub area: Rect,
    /// What was said, as last drawn.
    pub transcript: Transcript,
    /// The question being answered, and since when.
    pub running: Option<(Running, Instant)>,
    /// The user has asked for that answer to stop.
    pub stopping: bool,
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
    Nothing,
}

impl Chat {
    /// The next question's number, with the program that will answer it.
    pub fn begin(&mut self, question: String) -> (usize, Running) {
        let running = Running::default();
        self.said.entries.push(Entry::Question(question));
        self.scroll = 0;
        self.stopping = false;
        self.turn += 1;
        self.running = Some((running.clone(), Instant::now()));
        (self.turn, running)
    }

    /// Forget the conversation.
    pub fn clear(&mut self) {
        self.end();
        self.turn += 1;
        self.said = Conversation {
            agent: self.said.agent,
            ..Conversation::default()
        };
        self.given = None;
        self.scroll = 0;
    }

    /// Leave no program behind.
    pub fn end(&mut self) {
        if let Some((running, _)) = self.running.take() {
            running.stop();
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
                self.said.agent = Some(agent);
            }
            Event::Session(session) => self.said.session = Some(session),
            Event::NewText => entries.push(Entry::Answer(String::new())),
            Event::Text(text) => match entries.last_mut() {
                Some(Entry::Answer(answer)) => *answer += &text,
                _ => entries.push(Entry::Answer(text)),
            },
            Event::Tool(tool) => match entries.last_mut() {
                Some(Entry::Tools(tools)) => tools.push(tool),
                _ => entries.push(Entry::Tools(vec![tool])),
            },
            Event::Refused(tool) => entries.push(Entry::Note(format!(
                "Not allowed to use {tool} from here (:full opens the whole agent)"
            ))),
            // What an agent makes of being stopped is of no interest.
            Event::Failed(_) if self.stopping => {}
            Event::Failed(error) => {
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
                self.running = None;
                if self.stopping {
                    entries.push(Entry::Note("Stopped".into()));
                }
            }
        }
    }

    pub fn scroll_by(&mut self, rows: isize) {
        self.scroll = self.scroll.saturating_add_signed(rows).min(self.hidden);
    }

    pub fn key(&mut self, key: KeyEvent) -> Action {
        let page = isize::try_from(self.area.height / 2).unwrap_or(1);
        let control = key.modifiers.contains(KeyModifiers::CONTROL);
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
            KeyCode::Char('u') if control => self.input = Input::default(),
            KeyCode::Char('w') if control => self.input.delete_word(),
            KeyCode::Char('a') if control => self.input.cursor = 0,
            KeyCode::Char('e') if control => self.input.cursor = usize::MAX,
            KeyCode::Char(_) if control => {}
            KeyCode::Enter if newline => self.input.insert("\n"),
            KeyCode::Enter if self.running.is_some() => {}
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
            KeyCode::Up => self.scroll_by(1),
            KeyCode::Down => self.scroll_by(-1),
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
        }
        Action::Nothing
    }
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

    #[test]
    fn an_answer_is_put_together_from_its_events() {
        let mut chat = Chat::default();
        let (turn, _) = chat.begin("Why?".into());
        for event in [
            Event::Started(Agent::Codex),
            Event::Session("s".into()),
            Event::Tool("read_rust".into()),
            Event::Tool("list_holes".into()),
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
            Entry::Tools(vec!["read_rust".into(), "list_holes".into()]),
            Entry::Answer("Because so".into()),
        ];
        assert_eq!(chat.said.entries, expected);
        assert!(chat.running.is_none());

        let (turn, _) = chat.begin("Really?".into());
        chat.key(KeyCode::Esc.into());
        chat.update(turn, Event::Failed("interrupted".into()));
        chat.update(turn, Event::Done);
        assert_eq!(
            chat.said.entries.last(),
            Some(&Entry::Note("Stopped".into()))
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
        press(KeyCode::End, none);
        press(KeyCode::Enter, KeyModifiers::ALT);
        let sent = press(KeyCode::Enter, none);
        assert_eq!(sent, Action::Send("wer :x \n".into()));
        assert_eq!(press(KeyCode::Char(':'), none), Action::Command);
        assert_eq!(press(KeyCode::Esc, none), Action::Leave);
    }
}
