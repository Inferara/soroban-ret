//! Draws the conversation with an agent.

use super::chat::{Chat, Entry, Input, Step, StepState, Took};
use super::markdown::{self, Row};
use super::mention::Mention;
use super::theme;
use super::ui::spinner;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Position, Rect};
use ratatui::style::{Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, Paragraph};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

/// Most rows that the question being typed takes up.
const MAX_INPUT: usize = 6;
/// Steps shown while an agent works; of more, only the latest.
const LIVE_STEPS: usize = 6;
/// As few steps as this are not worth folding.
const FEW_STEPS: usize = 2;

/// What the explorer says about the code, for the chat to show.
pub struct About {
    /// What an empty question is about.
    pub subject: String,
    /// Where the user is, which an agent is told.
    pub place: String,
    pub suggestions: Vec<String>,
}

/// Draw inside the pane's border.
pub fn draw(frame: &mut Frame, chat: &mut Chat, area: Rect, about: &About) {
    chat.area = area;
    if area.is_empty() {
        chat.transcript.area = area;
        return;
    }
    let width = usize::from(area.width);
    let (typed, cursor) = lay_out(&chat.input, width.saturating_sub(2).max(1));
    let rows = typed.len().min(MAX_INPUT) as u16;
    let [transcript, input] =
        Layout::vertical([Constraint::Fill(1), Constraint::Length(rows + 1)]).areas(area);

    chat.transcript.area = transcript;
    let running = chat.running.is_some();
    (chat.transcript).update(&chat.said.entries, width, running, chat.all_steps);
    chat.transcript.last = last_rows(chat, about, width);

    let height = usize::from(transcript.height);
    let hidden = chat.transcript.rows().count().saturating_sub(height);
    if chat.scroll > 0 {
        // What the user reads stays in place while an answer grows below.
        chat.scroll = (chat.scroll + hidden).saturating_sub(chat.hidden).max(1);
    }
    chat.hidden = hidden;
    chat.scroll = chat.scroll.min(hidden);
    let top = hidden - chat.scroll;
    let mut shown: Vec<Line> = (chat.transcript.rows().skip(top).take(height))
        .map(|row| row.line.clone())
        .collect();
    let picked = chat.picked.and_then(|n| chat.transcript.places().nth(n));
    frame.render_widget(Paragraph::new(std::mem::take(&mut shown)), transcript);
    if let Some((row, columns, _)) = picked
        && (top..top + height).contains(&row)
    {
        let area = Rect {
            x: transcript.x + columns.start as u16,
            y: transcript.y + (row - top) as u16,
            width: columns.len() as u16,
            height: 1,
        };
        let style = Style::new().bg(theme::KEY).bold();
        frame.buffer_mut().set_style(area, style);
    }

    let title = match chat.scroll {
        0 => format!(" You are {} ", about.place),
        rows => format!(" {rows} more rows below "),
    };
    let rule = Block::new()
        .borders(Borders::TOP)
        .border_style(theme::BORDER)
        .title(Line::from(title).reset().dim());
    let box_area = rule.inner(input);
    frame.render_widget(rule, input);
    let first = (cursor.0 + 1).saturating_sub(MAX_INPUT);
    let typed: Vec<Line> = if chat.input.text.is_empty() {
        let hint = if running {
            "Type the next question".to_string()
        } else {
            let subject = &about.subject;
            let hints = [
                format!("Type a question, or press Enter: explain {subject}"),
                format!("Ask, or Enter: explain {subject}"),
            ];
            let mut hints = hints.into_iter();
            hints
                .find(|hint| hint.width() + 2 <= width)
                .unwrap_or_else(|| "Type a question".into())
        };
        vec![Line::from(vec![Span::from("> "), Span::from(hint).dim()])]
    } else {
        let rows = typed.iter().enumerate().skip(first).take(MAX_INPUT);
        rows.map(|(i, row)| Line::from(format!("{}{row}", if i == 0 { "> " } else { "  " })))
            .collect()
    };
    frame.render_widget(Paragraph::new(typed), box_area);
    if chat.focused {
        frame.set_cursor_position(Position {
            x: box_area.x + 2 + cursor.1 as u16,
            y: box_area.y + (cursor.0 - first) as u16,
        });
    }
}

/// What stands below the conversation: what the agent is doing, or where to
/// start.
fn last_rows(chat: &Chat, about: &About, width: usize) -> Vec<Row> {
    let layout = markdown::Layout {
        width,
        functions: &[],
        places: true,
    };
    let mut rows = Vec::new();
    if let Some((_, since)) = &chat.running {
        let doing = if chat.stopping {
            "Stopping"
        } else {
            chat.doing
        };
        let working = vec![
            Span::from(format!("{} ", spinner(since.elapsed()))).cyan(),
            Span::from(doing),
            Span::from(format!(", {}", duration(since.elapsed().as_secs()))).dim(),
        ];
        rows.push(Line::from(working).into());
        if let Some(queued) = &chat.queued {
            let next = format!("Asked next: {queued}");
            rows.push(Row::default());
            rows.extend(layout.plain(&next, Style::new().dim()));
        }
    } else if chat.said.entries.is_empty() {
        let help = "Ask Claude Code or Codex about the code you are reading. It sees the \
                    contract and where you are in it, and can look at the rest by itself.";
        rows = layout.prose(help, Style::new().dim());
        rows.push(Row::default());
        rows.push(Line::from("Click one, or press Down:").dim().into());
        for question in &about.suggestions {
            for row in layout.narrower(2).plain(question, Style::new()) {
                let mark = if rows.last().is_some_and(|r| opens(r, question)) {
                    "  "
                } else {
                    "› "
                };
                let columns = 0..row.line.width() + 2;
                let mut line = Line::from(Span::from(mark).cyan());
                line.spans.extend(row.line.spans);
                rows.push(Row {
                    line,
                    links: vec![(columns, Mention::Question(question.clone()))],
                });
            }
        }
    }
    rows
}

/// Who answers and who pays, for the pane's border: as much as fits in `width`.
pub fn status_line(chat: &Chat, width: usize) -> Option<Line<'static>> {
    let mut account = Vec::new();
    if let Some((agent, found)) = &chat.account {
        // The conversation names the agent once there is one.
        if chat.said.agent.is_none() {
            account.push(Span::from(format!("{}, ", agent.name())));
        }
        let label = Span::from(found.label.clone());
        account.push(if found.extra { label.yellow() } else { label });
    }
    let mut name = Vec::new();
    let mut effort = Vec::new();
    if let Some(model) = &chat.said.model {
        name.push(Span::from(model.name.clone()));
        effort.extend(
            model
                .effort
                .as_deref()
                .map(effort_spans)
                .unwrap_or_default(),
        );
    }
    // The effort belongs to the model before it.
    let model: Vec<Span> = match (name.is_empty(), effort.is_empty()) {
        (false, false) => name
            .into_iter()
            .chain([" ".into()])
            .chain(effort.clone())
            .collect(),
        _ => name.into_iter().chain(effort.clone()).collect(),
    };
    let choices = [
        [&account[..], &model[..]],
        [&account[..], &effort[..]],
        [&account[..], &[]],
        [&[], &effort[..]],
    ];
    choices.into_iter().find_map(|parts| {
        let mut line = Line::default();
        for part in parts.into_iter().filter(|part| !part.is_empty()) {
            line.push_span(if line.spans.is_empty() { " " } else { " · " });
            line.spans.extend(part.iter().cloned());
        }
        line.push_span(" ");
        (line.width() <= width && line.width() > 1).then_some(line)
    })
}

fn effort_spans(effort: &str) -> Vec<Span<'static>> {
    const LEVELS: [&str; 5] = ["low", "medium", "high", "xhigh", "max"];
    let mut spans = Vec::new();
    if let Some(level) = LEVELS.iter().position(|level| *level == effort) {
        let (on, off) = (level + 1, LEVELS.len() - level - 1);
        spans.push(Span::from("▰".repeat(on)).cyan());
        spans.push(Span::from("▱".repeat(off)).dim());
        spans.push(Span::from(" "));
    }
    spans.push(Span::from(effort.to_string()));
    spans
}

fn opens(row: &Row, question: &str) -> bool {
    matches!(row.links.first(), Some((_, Mention::Question(q))) if q == question)
}

fn duration(seconds: u64) -> String {
    match seconds / 60 {
        0 => format!("{seconds}s"),
        minutes => format!("{minutes}m {}s", seconds % 60),
    }
}

/// The rows of what is typed, and the cursor's row and column in them.
fn lay_out(input: &Input, width: usize) -> (Vec<String>, (usize, usize)) {
    let mut rows = vec![String::new()];
    let mut column = 0;
    let mut cursor = (0, 0);
    for (at, c) in input.text.char_indices() {
        let wide = c.width().unwrap_or(0);
        if column + wide > width {
            rows.push(String::new());
            column = 0;
        }
        if at == input.cursor {
            cursor = (rows.len() - 1, column);
        }
        if c == '\n' {
            rows.push(String::new());
            column = 0;
        } else if let Some(row) = rows.last_mut() {
            row.push(c);
            column += wide;
        }
    }
    if input.cursor >= input.text.len() {
        if column >= width {
            rows.push(String::new());
            column = 0;
        }
        cursor = (rows.len() - 1, column);
    }
    (rows, cursor)
}

/// How an entry is shown, besides its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Look {
    /// The agent is still at it.
    live: bool,
    all_steps: bool,
}

/// The rows of each entry. They are kept, so that while an answer comes in,
/// only that answer is laid out again.
#[derive(Default)]
pub struct Transcript {
    pub area: Rect,
    width: usize,
    /// The contract's functions.
    pub functions: Vec<String>,
    entries: Vec<(Entry, Look, Vec<Row>)>,
    last: Vec<Row>,
}

impl Transcript {
    /// Forget the rows, for when what they depend on has changed.
    pub fn set_functions(&mut self, functions: Vec<String>) {
        if self.functions != functions {
            self.functions = functions;
            self.entries.clear();
        }
    }

    fn update(&mut self, entries: &[Entry], width: usize, running: bool, all_steps: bool) {
        if self.width != width {
            self.width = width;
            self.entries.clear();
        }
        self.entries.truncate(entries.len());
        let layout = markdown::Layout {
            width,
            functions: &self.functions,
            places: true,
        };
        for (i, entry) in entries.iter().enumerate() {
            let steps = matches!(entry, Entry::Steps(_));
            let look = Look {
                live: steps && running && i + 1 == entries.len(),
                all_steps: steps && all_steps,
            };
            match self.entries.get_mut(i) {
                Some((kept, as_shown, _)) if kept == entry && *as_shown == look => {}
                Some(kept) => *kept = (entry.clone(), look, lay_out_entry(entry, look, layout)),
                None => {
                    let rows = lay_out_entry(entry, look, layout);
                    self.entries.push((entry.clone(), look, rows));
                }
            }
        }
    }

    fn rows(&self) -> impl Iterator<Item = &Row> {
        let said = self.entries.iter().flat_map(|(_, _, rows)| rows);
        said.chain(&self.last)
    }

    /// The row after the last question.
    pub fn last_answer(&self) -> usize {
        let question = |(entry, ..): &(Entry, Look, Vec<Row>)| matches!(entry, Entry::Question(_));
        let from = self.entries.iter().rposition(question);
        let before = self.entries.iter().take(from.map_or(0, |at| at + 1));
        before.map(|(_, _, rows)| rows.len()).sum()
    }

    /// Every place in the code that is named, with its row and columns.
    pub fn places(&self) -> impl Iterator<Item = (usize, std::ops::Range<usize>, &Mention)> {
        self.rows().enumerate().flat_map(|(n, row)| {
            let places = row.links.iter().filter(|(_, mention)| mention.is_code());
            places.map(move |(columns, mention)| (n, columns.clone(), mention))
        })
    }

    /// What stands at a row and column, and its number if it is a place.
    pub fn at(&self, row: usize, column: usize) -> Option<(Mention, Option<usize>)> {
        let links = &self.rows().nth(row)?.links;
        let (columns, mention) = links
            .iter()
            .find(|(columns, _)| columns.contains(&column))?;
        let number = self
            .places()
            .position(|(n, c, _)| n == row && c == *columns);
        Some((mention.clone(), number))
    }
}

fn lay_out_entry(entry: &Entry, look: Look, layout: markdown::Layout) -> Vec<Row> {
    let mut rows = match entry {
        Entry::Agent(agent) => vec![Line::from(agent.name()).bold().magenta().into()],
        Entry::Question(text) => layout.plain(&format!("> {text}"), Style::new().bold().cyan()),
        Entry::Answer(text) => layout.markdown(text.trim()),
        Entry::Steps(steps) => lay_out_steps(steps, look, layout),
        Entry::Note(text) => layout.plain(text, Style::new().yellow()),
        Entry::Took(Took {
            seconds,
            model,
            account,
        }) => {
            let mut took = format!("Answered in {}", duration(*seconds));
            if let Some(model) = model {
                took += &format!(" by {}", model.name);
                if let Some(effort) = &model.effort {
                    took += &format!(", {effort} effort");
                }
            }
            if let Some(account) = account {
                took += &format!(", {account}");
            }
            layout.plain(&took, Style::new().dim())
        }
    };
    if !rows.is_empty() {
        rows.push(Row::default());
    }
    rows
}

fn lay_out_steps(steps: &[Step], look: Look, layout: markdown::Layout) -> Vec<Row> {
    let few = steps.len() <= if look.live { LIVE_STEPS } else { FEW_STEPS };
    let folded = match (few || look.all_steps, look.live) {
        (true, _) => 0,
        (false, true) => steps.len() + 1 - LIVE_STEPS,
        (false, false) => steps.len(),
    };
    let mut rows = Vec::new();
    if !few {
        let failed = steps.iter().filter(|s| s.state == StepState::Failed);
        let failed = match failed.count() {
            0 => String::new(),
            n => format!(", {n} failed"),
        };
        let title = match (look.all_steps, look.live) {
            (true, _) => format!("▾ {} steps{failed}", steps.len()),
            (false, true) => format!("▸ {folded} earlier steps"),
            (false, false) => format!("▸ {} steps{failed}", steps.len()),
        };
        let title: Line = Line::from(title).dim();
        let links = vec![(0..title.width(), Mention::Steps)];
        rows.push(Row { line: title, links });
    }
    for step in &steps[folded..] {
        let mark = match step.state {
            StepState::Running => Span::from("· "),
            StepState::Done => Span::from("✓ ").green(),
            StepState::Failed => Span::from("✗ ").red(),
        };
        let text = layout.narrower(2).prose(&step.text, Style::new().dim());
        for (i, row) in text.into_iter().enumerate() {
            let mark = if i == 0 { mark.clone() } else { "  ".into() };
            rows.push(row.after(mark));
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::agent::{Account, Agent, Model};

    const DONE: Look = Look {
        live: false,
        all_steps: false,
    };

    #[test]
    fn the_border_says_who_answers_as_far_as_it_fits() {
        let line = |account: Option<&str>, effort: Option<&str>, width| {
            let mut chat = Chat::default();
            chat.account = account.map(|label| {
                let label = label.into();
                (Agent::Claude, Account { label, extra: true })
            });
            if let Some(effort) = effort {
                chat.said.agent = Some(Agent::Claude);
                chat.said.model = Some(Model {
                    name: "opus".into(),
                    effort: Some(effort.into()),
                });
            }
            status_line(&chat, width).map(|line| line.to_string())
        };
        let key = Some("API key");
        assert_eq!(line(key, None, 40).unwrap(), " Claude Code, API key ");
        let all = line(key, Some("high"), 40).unwrap();
        assert_eq!(all, " API key · opus ▰▰▰▱▱ high ");
        let some = line(key, Some("high"), 23).unwrap();
        assert_eq!(some, " API key · ▰▰▰▱▱ high ");
        assert_eq!(line(key, Some("high"), 9).unwrap(), " API key ");
        assert_eq!(line(key, Some("high"), 5), None);
        assert_eq!(line(None, Some("odd"), 30).unwrap(), " opus odd ");
        assert_eq!(line(None, None, 30), None);
    }

    #[test]
    fn steps_are_folded_once_there_are_many() {
        let steps = |count: usize| -> Vec<Step> {
            let step = |n| Step {
                text: format!("Read line {n}"),
                state: if n == 2 {
                    StepState::Failed
                } else {
                    StepState::Done
                },
                id: String::new(),
            };
            (1..=count).map(step).collect()
        };
        let shown = |count, live, all_steps| -> Vec<String> {
            let layout = markdown::Layout {
                width: 30,
                functions: &[],
                places: true,
            };
            let rows = lay_out_steps(&steps(count), Look { live, all_steps }, layout);
            rows.iter().map(|r| r.line.to_string()).collect()
        };
        assert_eq!(shown(2, false, false), ["✓ Read line 1", "✗ Read line 2"]);
        assert_eq!(shown(9, false, false), ["▸ 9 steps, 1 failed"]);
        assert_eq!(shown(6, true, false).len(), 6);
        let live = shown(9, true, false);
        assert_eq!((live.len(), live[0].as_str()), (6, "▸ 4 earlier steps"));
        assert_eq!(live[5], "✓ Read line 9");
        assert_eq!(shown(9, true, true).len(), 10);
    }

    #[test]
    fn kept_rows_follow_what_was_said_and_the_width() {
        let answer = |text: &str| Entry::Answer(text.into());
        let question = Entry::Question("why is this here?".into());
        let mut kept = Transcript::default();
        for (entries, width) in [
            (vec![question.clone(), answer("Because")], 40),
            (vec![question.clone(), answer("Because it `must`")], 40),
            (
                vec![Entry::Note("Stopped".into()), question, answer("No")],
                40,
            ),
            (vec![answer("Because it must be there")], 40),
            (vec![answer("Because it must be there")], 9),
            (vec![], 9),
        ] {
            kept.update(&entries, width, false, false);
            let mut fresh = Transcript::default();
            fresh.update(&entries, width, false, false);
            assert_eq!(kept.entries, fresh.entries);
            assert_eq!(kept.entries.len(), entries.len());
            assert!(kept.entries.iter().all(|(_, look, _)| *look == DONE));
        }
    }

    #[test]
    fn the_cursor_is_where_the_next_letter_goes() {
        let at = |text: &str, cursor| {
            let text = text.to_string();
            lay_out(&Input { text, cursor }, 4)
        };
        assert_eq!(at("", 0), (vec![String::new()], (0, 0)));
        assert_eq!(at("abcdef", 4).1, (1, 0));
        assert_eq!(at("abcd", 4), (vec!["abcd".into(), String::new()], (1, 0)));
        assert_eq!(at("a\nb", 1).1, (0, 1));
        assert_eq!(at("a\nb", 3).1, (1, 1));
    }
}
