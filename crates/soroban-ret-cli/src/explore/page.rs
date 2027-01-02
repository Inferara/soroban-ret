//! The text of a box: headings with a rule, and rows that wrap under an indent
//! of their own. It is laid out when drawn, once the width is known.

use super::markdown;
use super::rust_doc::RustDoc;
use super::theme;
use super::ui::rust_spans;
use ratatui::style::{Style, Stylize};
use ratatui::text::{Line, Span};

/// Keeps what is on both sides of it on one row; drawn as a space.
const TIED: char = '\u{a0}';

enum Item {
    Blank,
    Rule,
    /// Its name, and what is said beside it.
    Heading(String, Vec<Span<'static>>),
    /// Rows after the first are indented by the number.
    Row(usize, Vec<Span<'static>>),
}

#[derive(Default)]
pub struct Page {
    /// Shown in a wider box than usual.
    pub wide: bool,
    items: Vec<Item>,
}

impl Page {
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn blank(&mut self) {
        self.items.push(Item::Blank);
    }

    pub fn rule(&mut self) {
        self.items.push(Item::Rule);
    }

    /// A heading, with an empty row before it unless it comes first.
    pub fn heading(&mut self, name: &str, note: Vec<Span<'static>>) {
        if !self.is_empty() {
            self.blank();
        }
        self.items.push(Item::Heading(name.into(), note));
    }

    pub fn row(&mut self, indent: usize, spans: Vec<Span<'static>>) {
        self.items.push(Item::Row(indent, spans));
    }

    /// Text whose `code` stands out, and whose `:commands` look like keys.
    pub fn prose(&mut self, text: &str) {
        for line in text.lines() {
            if line.trim().is_empty() {
                self.blank();
            } else {
                self.row(0, prose(line, Style::new()));
            }
        }
    }

    pub fn extend(&mut self, other: Page) {
        self.items.extend(other.items);
    }

    /// The lines, of at most `width` columns with a margin on both sides.
    pub fn lines(&self, width: usize) -> Vec<Line<'static>> {
        let inside = width.saturating_sub(2).max(1);
        let rule = |width: usize| Span::from("─".repeat(width)).fg(theme::BORDER);
        let mut lines = Vec::new();
        for item in &self.items {
            let rows = match item {
                Item::Blank => vec![Line::default()],
                Item::Rule => vec![Line::from(rule(inside))],
                Item::Heading(name, note) => {
                    let mut line = Line::from(Span::from(name.clone()).cyan().bold());
                    if !note.is_empty() {
                        line.push_span("  ");
                        line.spans.extend(note.iter().cloned());
                    }
                    let room = inside.saturating_sub(line.width() + 1);
                    if room > 0 {
                        line.push_span(" ");
                        line.push_span(rule(room));
                    }
                    vec![line]
                }
                Item::Row(indent, spans) => markdown::fold(spans.clone(), inside, *indent),
            };
            lines.extend(rows.into_iter().map(|mut line| {
                for span in &mut line.spans {
                    if span.content.contains(TIED) {
                        span.content = span.content.replace(TIED, " ").into();
                    }
                }
                line.spans.insert(0, Span::from(" "));
                line
            }));
        }
        lines
    }

    /// The words alone, with one space between them.
    #[cfg(test)]
    pub fn words(&self) -> String {
        let lines = self.lines(100);
        let text: Vec<String> = lines.iter().map(Line::to_string).collect();
        let text = text.join("\n");
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}

fn prose(text: &str, style: Style) -> Vec<Span<'static>> {
    let mut spans = markdown::inline(text, style);
    for span in &mut spans {
        if span.style != style && span.content.starts_with(':') {
            *span = key(&span.content);
        }
    }
    spans
}

/// `text` that is not broken over two rows.
pub fn tied(text: &str) -> String {
    text.replace(' ', &TIED.to_string())
}

/// A key or a command, in the frame that it has on the bottom line too.
pub fn key(name: &str) -> Span<'static> {
    Span::from(tied(&format!(" {name} "))).bg(theme::KEY).bold()
}

/// Keys and what they do, for the lower border of a box.
pub fn hints(hints: &[(&str, &str)]) -> Line<'static> {
    let mut spans = vec![Span::from(" ")];
    for (name, does) in hints {
        let name = Span::from(format!(" {name} "));
        spans.push(name.reset().bg(theme::KEY).bold());
        spans.push(Span::from(format!(" {does}  ")).reset().dim());
    }
    if let Some(last) = spans.last_mut() {
        last.content = format!("{} ", last.content.trim_end()).into();
    }
    Line::from(spans)
}

/// A piece of Rust in colors, as spans of their own.
pub fn rust(code: &str) -> Vec<Span<'static>> {
    owned(rust_spans(&RustDoc::snippet(code.into()), 0))
}

pub fn owned(spans: Vec<Span>) -> Vec<Span<'static>> {
    let own = |s: Span| Span::styled(s.content.into_owned(), s.style);
    spans.into_iter().map(own).collect()
}

/// A function's signature in colors, which wraps only between arguments or
/// before what it returns.
pub fn signature(code: &str) -> Vec<Span<'static>> {
    let mut spans = rust(code);
    let mut at = 0;
    for span in &mut spans {
        let mut tied = String::with_capacity(span.content.len());
        for c in span.content.chars() {
            let breaks = code[..at].ends_with(',') || code[at..].starts_with(" -> ");
            tied.push(if c == ' ' && !breaks { TIED } else { c });
            at += c.len_utf8();
        }
        span.content = tied.into();
    }
    let end = code.find('(').unwrap_or(code.len());
    // The name comes first, and is what the eye looks for.
    if let Some(name) = spans.iter_mut().find(|s| s.content == code[..end]) {
        name.style = name.style.fg(theme::CALL).bold();
    }
    spans
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(page: &Page, width: usize) -> Vec<String> {
        page.lines(width).iter().map(Line::to_string).collect()
    }

    #[test]
    fn a_signature_wraps_between_its_arguments() {
        let mut page = Page::default();
        page.row(
            5,
            signature("init(admin: Address, ttl: u32) -> Result<u32, Error>"),
        );
        assert_eq!(
            rows(&page, 26),
            [
                " init(admin: Address,",
                "      ttl: u32)",
                "      -> Result<u32,",
                "      Error>"
            ]
        );
        let name = page.lines(80)[0].spans[1].clone();
        assert_eq!((&*name.content, name.style.fg), ("init", Some(theme::CALL)));
    }

    #[test]
    fn nothing_is_wider_than_the_box() {
        let mut page = Page::default();
        page.heading("A HEADING", vec![Span::from("a note")]);
        page.prose("Type `:portal key` to turn it on, or `:portal off` to turn it off.");
        page.rule();
        for width in 20..90 {
            for line in page.lines(width) {
                assert!(line.width() < width, "{width}: {line}");
            }
        }
        // A command is framed as a whole.
        let lines = page.lines(80);
        let framed = |l: &Line| {
            let of = |s: &&Span| s.style.bg == Some(theme::KEY);
            l.spans
                .iter()
                .filter(of)
                .map(|s| s.content.to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(framed(&lines[1]), [" :portal key ", " :portal off "]);
    }
}
