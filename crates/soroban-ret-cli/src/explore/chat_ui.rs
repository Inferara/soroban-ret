//! Draws the conversation with an agent.

use super::agent::Agent;
use super::chat::{Chat, Entry, Input};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Position, Rect};
use ratatui::style::{Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, Paragraph};
use unicode_width::UnicodeWidthChar;

/// Most rows that the question being typed takes up.
const MAX_INPUT: usize = 6;

/// Draw inside the pane's border. `subject` is what an empty question is about.
pub fn draw(frame: &mut Frame, chat: &mut Chat, area: Rect, subject: &str) {
    chat.area = area;
    if area.is_empty() {
        return;
    }
    let width = usize::from(area.width);
    let (typed, cursor) = lay_out(&chat.input, width.saturating_sub(2).max(1));
    let rows = typed.len().min(MAX_INPUT) as u16;
    let [transcript, input] =
        Layout::vertical([Constraint::Fill(1), Constraint::Length(rows + 1)]).areas(area);

    chat.transcript.update(&chat.said.entries, width);
    let said = || chat.transcript.entries.iter().flat_map(|(_, rows)| rows);
    let mut rows = said().count();
    let mut last = Vec::new();
    if let Some((_, since)) = &chat.running {
        let agent = chat.said.agent.map_or("Agent", Agent::name);
        let working = if chat.stopping {
            format!("Stopping {agent}")
        } else {
            format!("{agent} is working, {}s", since.elapsed().as_secs())
        };
        last.push(Line::from(working).dim());
    } else if rows == 0 {
        let help = "Ask Claude Code or Codex about the code you are reading. It sees the \
                    contract and where you are in it, and can look at the rest by itself.";
        last = prose(help, width, Style::new().dim());
    }
    let height = usize::from(transcript.height);
    rows += last.len();
    chat.hidden = rows.saturating_sub(height);
    chat.scroll = chat.scroll.min(chat.hidden);
    let top = chat.hidden - chat.scroll;
    let shown: Vec<Line> = (said().chain(&last).skip(top).take(height))
        .cloned()
        .collect();
    frame.render_widget(Paragraph::new(shown), transcript);

    let mut rule = Block::new().borders(Borders::TOP).dim();
    if chat.scroll > 0 {
        rule = rule.title(format!(" {} more rows below ", chat.scroll));
    }
    let box_area = rule.inner(input);
    frame.render_widget(rule, input);
    let first = (cursor.0 + 1).saturating_sub(MAX_INPUT);
    let typed: Vec<Line> = if chat.input.text.is_empty() {
        let hint = format!("Type a question, or press Enter: explain {subject}");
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

/// The rows of each entry. They are kept, so that while an answer comes in,
/// only that answer is laid out again.
#[derive(Default)]
pub struct Transcript {
    width: usize,
    entries: Vec<(Entry, Vec<Line<'static>>)>,
}

impl Transcript {
    fn update(&mut self, entries: &[Entry], width: usize) {
        if self.width != width {
            self.width = width;
            self.entries.clear();
        }
        self.entries.truncate(entries.len());
        for (i, entry) in entries.iter().enumerate() {
            match self.entries.get_mut(i) {
                Some((kept, _)) if kept == entry => {}
                Some(kept) => *kept = (entry.clone(), lay_out_entry(entry, width)),
                None => (self.entries).push((entry.clone(), lay_out_entry(entry, width))),
            }
        }
    }
}

fn lay_out_entry(entry: &Entry, width: usize) -> Vec<Line<'static>> {
    let mut rows = match entry {
        Entry::Agent(agent) => vec![Line::from(agent.name()).bold().magenta()],
        Entry::Question(text) => prose(&format!("> {text}"), width, Style::new().bold().cyan()),
        Entry::Answer(text) => markdown(text.trim(), width),
        Entry::Tools(tools) => {
            let used = format!("Looked at the contract with {}", counted(tools));
            prose(&used, width, Style::new().dim())
        }
        Entry::Note(text) => prose(text, width, Style::new().yellow()),
    };
    if !rows.is_empty() {
        rows.push(Line::default());
    }
    rows
}

/// Each tool once, with how often it was used.
fn counted(tools: &[String]) -> String {
    let mut counts: Vec<(&str, usize)> = Vec::new();
    for tool in tools {
        match counts.iter_mut().find(|(name, _)| name == tool) {
            Some((_, count)) => *count += 1,
            None => counts.push((tool, 1)),
        }
    }
    let named = counts.iter().map(|(name, count)| match count {
        1 => name.to_string(),
        _ => format!("{name} ({count} times)"),
    });
    named.collect::<Vec<_>>().join(", ")
}

fn prose(text: &str, width: usize, style: Style) -> Vec<Line<'static>> {
    (text.lines())
        .flat_map(|line| wrap(vec![Span::styled(clean(line), style)], width, 0))
        .collect()
}

fn clean(text: &str) -> String {
    text.replace('\t', "    ")
}

/// The parts of Markdown that agents use in short answers. Anything else is
/// shown as it was written.
fn markdown(text: &str, width: usize) -> Vec<Line<'static>> {
    let mut lines = Vec::new();
    let mut in_code = false;
    for line in text.lines() {
        let line = clean(line);
        let body = line.trim_start();
        let leading = line.len() - body.len();
        if body.starts_with("```") {
            in_code = !in_code;
        } else if in_code {
            let code = Span::from(format!("  {line}")).green();
            lines.extend(wrap(vec![code], width, leading + 4));
        } else if let Some(title) = heading(body) {
            lines.extend(wrap(inline(title, Style::new().bold()), width, 0));
        } else {
            let (mark, rest) = match body.strip_prefix("- ").or(body.strip_prefix("* ")) {
                Some(rest) => ("• ".to_string(), rest),
                None => numbered(body),
            };
            let indent = leading + mark.chars().count();
            let mut spans = vec![Span::from(format!("{}{mark}", " ".repeat(leading)))];
            spans.extend(inline(rest, Style::new()));
            lines.extend(wrap(spans, width, indent));
        }
    }
    lines
}

fn heading(line: &str) -> Option<&str> {
    let title = line.trim_start_matches('#');
    let level = line.len() - title.len();
    (1..=6).contains(&level).then_some(())?;
    title.strip_prefix(' ')
}

/// Split the number off an item such as `2. Then`.
fn numbered(line: &str) -> (String, &str) {
    let digits = line.chars().take_while(char::is_ascii_digit).count();
    match line[digits..].strip_prefix(". ") {
        Some(rest) if digits > 0 => (format!("{}. ", &line[..digits]), rest),
        _ => (String::new(), line),
    }
}

/// Style `code` and **bold** parts. A mark that is never closed stays.
fn inline(text: &str, style: Style) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    let mut rest = text;
    let mut plain = String::new();
    while let Some(at) = rest.find(['`', '*']) {
        let mark = if rest[at..].starts_with('`') {
            "`"
        } else {
            "**"
        };
        let found = rest[at..].strip_prefix(mark).and_then(|r| {
            let end = r.find(mark).filter(|end| *end > 0)?;
            Some((&r[..end], &r[end + mark.len()..]))
        });
        plain += &rest[..at];
        let Some((inner, after)) = found else {
            plain += &rest[at..=at];
            rest = &rest[at + 1..];
            continue;
        };
        spans.push(Span::styled(std::mem::take(&mut plain), style));
        if mark == "`" {
            spans.push(Span::styled(inner.to_string(), style.green()));
        } else {
            spans.extend(inline(inner, style.bold()));
        }
        rest = after;
    }
    spans.push(Span::styled(plain + rest, style));
    spans
}

/// Break styled text into rows, at spaces where possible. Rows after the first
/// are indented.
fn wrap(spans: Vec<Span<'static>>, width: usize, indent: usize) -> Vec<Line<'static>> {
    let indent = indent.min(width / 2);
    let chars: Vec<(char, Style)> = (spans.iter())
        .flat_map(|s| s.content.chars().map(|c| (c, s.style)))
        .collect();
    let mut lines = Vec::new();
    let mut start = 0;
    loop {
        let margin = if lines.is_empty() { 0 } else { indent };
        let mut column = margin;
        let mut end = start;
        while end < chars.len() {
            let wide = chars[end].0.width().unwrap_or(0);
            if column + wide > width && end > start {
                break;
            }
            column += wide;
            end += 1;
        }
        let mut next = end;
        if end < chars.len() {
            // Back to the last space, unless the row is one long word.
            let space = (start + 1..=end).rev().find(|i| chars[*i].0 == ' ');
            // What comes before the indent, such as a bullet, is no word.
            let first = start + if lines.is_empty() { indent } else { 0 };
            let word = |i: usize| i > first && chars[first..i].iter().any(|(c, _)| *c != ' ');
            if let Some(space) = space.filter(|s| word(*s)) {
                (end, next) = (space, space + 1);
            }
        }
        let mut row = vec![Span::from(" ".repeat(margin))];
        for part in chars[start..end].chunk_by(|a, b| a.1 == b.1) {
            let text: String = part.iter().map(|(c, _)| *c).collect();
            row.push(Span::styled(text, part[0].1));
        }
        lines.push(Line::from(row));
        start = next;
        if start >= chars.len() {
            return lines;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(lines: &[Line]) -> Vec<String> {
        lines.iter().map(|l| l.to_string()).collect()
    }

    #[test]
    fn markdown_fits_the_pane() {
        let answer = "## What it *does*\n\n- moves `amount` of **the token**\n12. 日本語日本語\n\
                      ```rust\nlet a = b;\n```\n2 ** 3 and `open";
        let lines = markdown(answer, 14);
        let expected = [
            "What it *does*",
            "",
            "• moves amount",
            "  of the token",
            "12. 日本語日本",
            "    語",
            "  let a = b;",
            "2 ** 3 and",
            "`open",
        ];
        assert_eq!(text(&lines), expected);
        assert!(lines.iter().all(|l| l.width() <= 14));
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
            kept.update(&entries, width);
            let mut fresh = Transcript::default();
            fresh.update(&entries, width);
            assert_eq!(kept.entries, fresh.entries);
            assert_eq!(kept.entries.len(), entries.len());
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
