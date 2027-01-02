//! How the help is drawn: headings stand out, and each key looks like a key.

use super::app::Popup;
use super::{markdown, theme};
use ratatui::Frame;
use ratatui::layout::Rect;
use ratatui::style::{Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Paragraph};

/// Where the help's text has its keys, and where what they do begins.
const KEYS_AT: usize = 3;
const TEXT_AT: usize = 19;
/// Keys take more room once each has its own frame.
const KEYS_WIDTH: usize = 19;
/// The widest line of the help as drawn, with a margin.
const COLUMN: u16 = 84;

/// A line that is a heading: capitals, then nothing, or a note after `:` or
/// in brackets. Returns the two.
fn heading(line: &str) -> Option<(&str, &str)> {
    let text = line.strip_prefix(' ')?;
    let end = text
        .find(|c: char| !(c.is_ascii_uppercase() || c == ' ' || c == '\''))
        .unwrap_or(text.len());
    let (name, note) = text.split_at(end);
    let letters = name.chars().filter(char::is_ascii_uppercase).count();
    let follows = note.is_empty() || note.starts_with(':') || note.starts_with('(');
    (letters >= 4 && follows && !name.starts_with(' ')).then_some((name.trim_end(), note))
}

fn heading_line(name: &str, note: &str, width: usize) -> Line<'static> {
    let mut spans = vec![Span::from(format!(" {name}")).cyan().bold()];
    let note = note.trim_start_matches(':').trim();
    let used = 1 + name.chars().count();
    if note.is_empty() {
        let rule = "─".repeat(width.saturating_sub(used + 2));
        spans.push(Span::from(format!(" {rule}")).fg(theme::BORDER));
    } else {
        spans.push(Span::from(format!("  {note}")).dim());
    }
    Line::from(spans)
}

/// The keys of a row of the help, each in its frame, as wide as `KEYS_WIDTH`.
fn keys(text: &str) -> Vec<Span<'static>> {
    let key = |name: &str| Span::from(format!(" {name} ")).bg(theme::KEY).bold();
    let mut spans = Vec::new();
    if text.starts_with(['●', '○']) {
        spans.push(Span::from(format!(" {text}")).cyan().bold());
    } else if text.starts_with(':') {
        // A command, and what is typed after it.
        let (command, argument) = text.split_once(' ').unwrap_or((text, ""));
        spans.push(key(command));
        if !argument.is_empty() {
            spans.push(Span::from(format!(" {argument}")).dim());
        }
    } else {
        for (i, name) in text.split(", ").enumerate() {
            if i > 0 {
                spans.push(Span::from(" "));
            }
            spans.push(key(name));
        }
    }
    let used: usize = spans.iter().map(|s| s.content.chars().count()).sum();
    spans.push(Span::from(
        " ".repeat(KEYS_WIDTH.saturating_sub(used).max(1)),
    ));
    spans
}

/// The lines of the help, with the keys of its rows framed.
fn styled(text: &str, width: usize) -> Vec<Line<'static>> {
    let line = |line: &str| {
        if let Some((name, note)) = heading(line) {
            return heading_line(name, note, width);
        }
        let chars: Vec<char> = line.chars().collect();
        let part = |from: usize, to: usize| -> String {
            chars.iter().take(to).skip(from).collect::<String>()
        };
        let indent = chars.iter().take_while(|c| **c == ' ').count();
        if indent == KEYS_AT {
            let mut spans = vec![Span::from("  ")];
            spans.extend(keys(part(KEYS_AT, TEXT_AT).trim_end()));
            spans.push(Span::from(part(TEXT_AT, usize::MAX)));
            Line::from(spans)
        } else if indent >= TEXT_AT {
            // More about the row above, under its text.
            let pad = " ".repeat(2 + KEYS_WIDTH);
            Line::from(format!("{pad}{}", part(TEXT_AT, usize::MAX)))
        } else {
            Line::from(line.to_string())
        }
    };
    // What a key does goes on under itself where the window is narrow.
    let fold = |text: &str| {
        let indent = if text.starts_with(&" ".repeat(KEYS_AT)) {
            2 + KEYS_WIDTH
        } else {
            1
        };
        markdown::fold(line(text).spans, width, indent)
    };
    text.lines().flat_map(fold).collect()
}

/// The help: in two columns where the screen is wide enough for them.
pub fn draw(frame: &mut Frame, popup: &mut Popup) {
    let screen = frame.area();
    let two = screen.width >= 2 * COLUMN + 5;
    let column = COLUMN.min(screen.width.saturating_sub(2));
    // Sections stay whole, so the columns divide between two of them.
    let sections: Vec<Vec<Line>> = (super::ui::HELP.split("\n\n"))
        .map(|section| styled(section, usize::from(column)))
        .collect();
    let rows = |sections: &[Vec<Line>]| -> usize {
        sections
            .iter()
            .map(|s| s.len() + 1)
            .sum::<usize>()
            .saturating_sub(1)
    };
    let first = if two {
        (1..sections.len())
            .min_by_key(|n| rows(&sections[..*n]).max(rows(&sections[*n..])))
            .unwrap_or(sections.len())
    } else {
        sections.len()
    };
    let join = |sections: &[Vec<Line<'static>>]| -> Vec<Line<'static>> {
        let mut lines = Vec::new();
        for (i, section) in sections.iter().enumerate() {
            if i > 0 {
                lines.push(Line::default());
            }
            lines.extend(section.iter().cloned());
        }
        lines
    };
    let columns: Vec<Vec<Line>> = [&sections[..first], &sections[first..]]
        .into_iter()
        .filter(|sections| !sections.is_empty())
        .map(join)
        .collect();

    let tallest = columns.iter().map(Vec::len).max().unwrap_or(0) as u16;
    let width = (column * columns.len() as u16 + columns.len() as u16 + 1).min(screen.width);
    let height = tallest.saturating_add(2).min(screen.height);
    let hidden = (tallest + 2).saturating_sub(height);
    popup.scroll = popup.scroll.min(hidden);
    let area = Rect {
        x: (screen.width - width) / 2,
        y: (screen.height - height) / 2,
        width,
        height,
    };
    popup.area = area;
    let block = Block::bordered()
        .border_style(Style::new().cyan())
        .title(Line::from(format!(" {} ", popup.title)).bold())
        .title_bottom(super::ui::closing_hints(hidden));
    let inner = block.inner(area);
    super::ui::clear_around(frame, area);
    frame.render_widget(block, area);
    for (i, lines) in columns.into_iter().enumerate() {
        let x = inner.x + i as u16 * (column + 1);
        let place = Rect {
            x,
            width: column.min(inner.right().saturating_sub(x)),
            ..inner
        };
        let text = Paragraph::new(lines);
        frame.render_widget(text.scroll((popup.scroll, 0)), place);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(line: &Line) -> String {
        line.spans.iter().map(|s| s.content.as_ref()).collect()
    }

    #[test]
    fn headings_are_told_from_text() {
        assert_eq!(heading(" MOVING AROUND"), Some(("MOVING AROUND", "")));
        assert_eq!(
            heading(" COMMANDS: press : and type one"),
            Some(("COMMANDS", ": press : and type one"))
        );
        assert_eq!(
            heading(" STORAGE (press s for the map)").map(|h| h.0),
            Some("STORAGE")
        );
        assert_eq!(heading(" Move in one, and the other scrolls"), None);
        assert_eq!(heading(" K               show what it is"), None);
        assert_eq!(heading("   Up, Down        move one line"), None);
        assert_eq!(heading(" A key"), None);
    }

    #[test]
    fn keys_are_framed_and_their_text_stays_in_line() {
        let lines = styled(super::super::ui::HELP, 80);
        let row = |start: &str| {
            let found = lines
                .iter()
                .map(text)
                .find(|l| l.trim_start().starts_with(start));
            found.unwrap_or_else(|| panic!("no row starts with {start}"))
        };
        let at = 2 + KEYS_WIDTH;
        for (start, says) in [
            ("Up   Down", "move one line"),
            ("Ctrl+N   Ctrl+P", "show the next or previous place"),
            (":load  CONTRACT", "open another contract"),
            ("●", "this line matches one place"),
        ] {
            let row = row(start);
            let from: String = row.chars().skip(at).collect();
            assert!(from.starts_with(says), "{row:?}");
        }
        // Nothing is wider than a column, or it would be cut off.
        for line in &lines {
            assert!(line.width() <= usize::from(COLUMN), "{}", text(line));
        }
        // A key has its background; what it does has none.
        let up = lines.iter().find(|l| text(l).contains(" Up ")).unwrap();
        assert_eq!(up.spans[1].style.bg, Some(theme::KEY));
        assert_eq!(up.spans.last().unwrap().style.bg, None);
    }
}
