//! Lays out what is said in the chat: Markdown as rows of a narrow pane, with
//! the places in the code that it names.

use super::mention::{self, Mention};
use super::rust_doc::RustDoc;
use super::ui::{rust_spans, wat_spans};
use ratatui::style::{Color, Style, Stylize};
use ratatui::text::{Line, Span};
use std::ops::Range;
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Row {
    pub line: Line<'static>,
    /// Columns that open something.
    pub links: Vec<(Range<usize>, Mention)>,
}

impl From<Line<'static>> for Row {
    fn from(line: Line<'static>) -> Self {
        Row {
            line,
            links: Vec::new(),
        }
    }
}

impl Row {
    fn push(&mut self, span: Span<'static>) {
        self.line.push_span(span);
    }

    fn append(&mut self, other: Row) {
        let at = self.line.width();
        let links = other.links.into_iter();
        (self.links).extend(links.map(|(c, to)| (c.start + at..c.end + at, to)));
        self.line.spans.extend(other.line.spans);
    }

    /// Put a mark before the row.
    pub fn after(self, mark: Span<'static>) -> Row {
        let mut row = Row::from(Line::from(mark));
        row.append(self);
        row
    }
}

const CODE: Color = Color::Green;
const LINK: Color = Color::Cyan;

/// A link that `text` starts with, as its text, its address and what follows.
fn link(text: &str) -> Option<(String, &str, &str)> {
    let (title, rest) = text.strip_prefix('[')?.split_once("](")?;
    // An address may hold brackets of its own, as in `Foo_(bar)`.
    let mut depth = 0;
    let end = rest.char_indices().find_map(|(at, c)| {
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => return Some(at),
            ')' => depth -= 1,
            _ => {}
        }
        None
    })?;
    let (address, rest) = (&rest[..end], &rest[end + 1..]);
    // A title for the link may follow the address.
    let address = address.split_whitespace().next()?;
    (address.starts_with("http") && !title.contains('['))
        .then(|| (title.to_string(), address, rest))
}

/// Lays out text for a pane of some width.
#[derive(Clone, Copy)]
pub struct Layout<'a> {
    pub width: usize,
    /// The contract's functions, which are links where they stand as `code`.
    pub functions: &'a [String],
    /// Whether places in the code that the text names, such as `Rust line
    /// 12`, are links. They are not in text that is about other code.
    pub places: bool,
}

impl Layout<'_> {
    pub fn narrower(self, by: usize) -> Self {
        let width = self.width.saturating_sub(by).max(1);
        Layout { width, ..self }
    }

    /// Text as it was typed, without links. Line breaks stay.
    pub fn plain(self, text: &str, style: Style) -> Vec<Row> {
        (text.lines())
            .flat_map(|line| wrap(vec![Span::styled(clean(line), style)], self.width, 0, &[]))
            .collect()
    }

    /// Text without blocks, such as a step. Line breaks stay.
    pub fn prose(self, text: &str, style: Style) -> Vec<Row> {
        (text.lines())
            .flat_map(|line| self.flow(inline(&clean(line), style), 0))
            .collect()
    }

    /// The parts of Markdown that agents use. Anything else is shown as it was
    /// written.
    pub fn markdown(self, text: &str) -> Vec<Row> {
        let mut rows: Vec<Row> = Vec::new();
        let source: Vec<String> = text.lines().map(clean).collect();
        let mut at = 0;
        while let Some(line) = source.get(at) {
            at += 1;
            let body = line.trim_start();
            let leading = line.len() - body.len();
            let fence = body
                .strip_prefix("```")
                .filter(|language| !language.contains('`'));
            if let Some(language) = fence {
                let end = (source[at..].iter()).position(|l| l.trim_start().starts_with("```"));
                let end = end.map_or(source.len(), |n| at + n);
                // Inside a list, the block is indented as a whole.
                let code: Vec<&str> = (source[at..end].iter())
                    .map(|l| l.get(leading..).unwrap_or(l.trim_start()))
                    .collect();
                rows.extend(self.code(language.trim(), &code));
                at = end + 1;
            } else if let Some(title) = heading(body) {
                rows.extend(self.flow(inline(title, Style::new().bold().magenta()), 0));
            } else if let Some(quoted) = body.strip_prefix('>') {
                let quoted = inline(quoted.trim_start(), Style::new().italic());
                let quoted = self.narrower(2).flow(quoted, 0).into_iter();
                rows.extend(quoted.map(|row| row.after(Span::from("▎ ").dim())));
            } else if is_rule(body) {
                rows.push(Line::from("─".repeat(self.width)).dim().into());
            } else if body.starts_with('|') && source.get(at).is_some_and(|l| is_table_rule(l)) {
                let more = source[at + 1..].iter();
                let more = more.take_while(|l| l.trim_start().starts_with('|'));
                let table: Vec<Vec<&str>> = std::iter::once(line)
                    .chain(more)
                    .map(|l| cells(l))
                    .collect();
                at += table.len();
                rows.extend(self.table(&table));
            } else {
                let bullet = ["- ", "* ", "+ "].iter();
                let (mark, rest) = match bullet.clone().find_map(|b| body.strip_prefix(b)) {
                    Some(rest) => ("• ".to_string(), rest),
                    None => numbered(body),
                };
                let indent = leading + mark.chars().count();
                let mut spans = vec![Span::from(format!("{}{mark}", " ".repeat(leading)))];
                spans.extend(inline(rest, Style::new()));
                rows.extend(self.flow(spans, indent));
            }
        }
        rows
    }

    fn code(self, language: &str, lines: &[&str]) -> Vec<Row> {
        let instruction = |l: &&str| {
            let l = l.trim_start_matches(|c: char| c.is_ascii_digit() || c == ' ');
            ["local.", "i32.", "i64.", "(func", "(module"]
                .iter()
                .any(|i| l.starts_with(i))
        };
        let language = match language {
            "" if lines.iter().any(instruction) => "wat",
            "" => "rust",
            language => language,
        };
        let inside = self.narrower(2);
        let mut rows = Vec::new();
        let mut add = |line: &str, spans: Vec<Span>| {
            let own = |s: Span| Span::styled(s.content.into_owned(), s.style);
            let spans = spans.into_iter().map(own).collect();
            let leading = line.len() - line.trim_start().len();
            let wrapped = wrap(spans, inside.width, leading + 2, &[]).into_iter();
            rows.extend(wrapped.map(|row| row.after(Span::from("│ ").dim())));
        };
        match language {
            "rust" | "rs" => {
                let code = RustDoc::snippet(lines.join("\n"));
                for (n, line) in lines.iter().enumerate() {
                    // The last line has no entry when it is empty.
                    let known = n < code.lines.len();
                    add(
                        line,
                        if known {
                            rust_spans(&code, n)
                        } else {
                            Vec::new()
                        },
                    );
                }
            }
            "wat" | "wasm" | "webassembly" => lines.iter().for_each(|l| add(l, wat_spans(l))),
            _ => lines.iter().for_each(|l| add(l, vec![Span::from(*l)])),
        }
        rows
    }

    /// Text that is wrapped, with links to the places it names.
    fn flow(self, mut spans: Vec<Span<'static>>, indent: usize) -> Vec<Row> {
        let chars: Vec<char> = spans.iter().flat_map(|s| s.content.chars()).collect();
        let mut links = if self.places {
            mention::find(&chars)
        } else {
            Vec::new()
        };
        let mut at = 0;
        for span in &spans {
            let end = at + span.content.chars().count();
            let name = span.content.split('(').next().unwrap_or_default();
            if span.style.fg == Some(CODE)
                && self.functions.iter().any(|f| f == name)
                && !links.iter().any(|(l, _)| l.start < end && at < l.end)
            {
                links.push((at..end, Mention::Function(name.into())));
            }
            at = end;
        }
        // An address is not about this contract, whatever it has in it.
        let mut at = 0;
        for span in &spans {
            let end = at + span.content.chars().count();
            if span.style.fg == Some(LINK) {
                links.retain(|(l, _)| !(l.start < end && at < l.end));
            }
            at = end;
        }
        links.sort_by_key(|(range, _)| range.start);
        if !links.is_empty() {
            spans = underline(spans, &links);
        }
        wrap(spans, self.width, indent, &links)
    }

    fn table(self, table: &[Vec<&str>]) -> Vec<Row> {
        const GAP: usize = 3;
        let columns = table.iter().map(Vec::len).max().unwrap_or(0);
        let natural = |column: usize| {
            let cells = table.iter().filter_map(|row| row.get(column));
            let widths = cells.map(|cell| {
                let spans = inline(cell, Style::new());
                spans.iter().map(Span::width).sum::<usize>()
            });
            widths.max().unwrap_or(0).max(1)
        };
        let mut widths: Vec<usize> = (0..columns).map(natural).collect();
        let room = self.width.saturating_sub(GAP * columns.saturating_sub(1));
        if widths.iter().sum::<usize>() > room {
            if room < columns * 10 {
                return self.records(table);
            }
            share(&mut widths, room);
        }
        let mut rows = Vec::new();
        for (n, line) in table.iter().enumerate() {
            let style = if n == 0 {
                Style::new().bold()
            } else {
                Style::new()
            };
            let cells: Vec<Vec<Row>> = (widths.iter().enumerate())
                .map(|(i, width)| {
                    let cell = inline(line.get(i).copied().unwrap_or_default(), style);
                    let width = *width;
                    Layout { width, ..self }.flow(cell, 0)
                })
                .collect();
            for i in 0..cells.iter().map(Vec::len).max().unwrap_or(0) {
                let mut row = Row::default();
                for (column, cell) in cells.iter().enumerate() {
                    if column > 0 {
                        row.push(Span::from(" │ ").dim());
                    }
                    let part = cell.get(i).cloned().unwrap_or_default();
                    let pad = widths[column].saturating_sub(part.line.width());
                    row.append(part);
                    row.push(Span::from(" ".repeat(pad)));
                }
                rows.push(row);
            }
            if n == 0 {
                let rule: Vec<String> = widths.iter().map(|w| "─".repeat(*w)).collect();
                rows.push(Line::from(rule.join("─┼─")).dim().into());
            }
        }
        rows
    }

    /// A table that is too wide: each row as a list of its cells.
    fn records(self, table: &[Vec<&str>]) -> Vec<Row> {
        let mut rows = Vec::new();
        for (n, line) in table.iter().enumerate().skip(1) {
            if n > 1 {
                rows.push(Row::default());
            }
            for (column, cell) in line.iter().enumerate() {
                // A row may have more cells than there are titles.
                let mut spans = match table[0].get(column) {
                    Some(title) => {
                        let mut spans = inline(title, Style::new().bold());
                        spans.push(Span::from(": "));
                        spans
                    }
                    None => Vec::new(),
                };
                spans.extend(inline(cell, Style::new()));
                rows.extend(self.flow(spans, 2));
            }
        }
        rows
    }
}

/// Make columns narrower until they fit in `room`, the widest first.
fn share(widths: &mut [usize], room: usize) {
    let mut order: Vec<usize> = (0..widths.len()).collect();
    order.sort_by_key(|i| widths[*i]);
    let mut left = room;
    for (n, i) in order.iter().enumerate() {
        let fair = left / (order.len() - n);
        widths[*i] = widths[*i].min(fair);
        left -= widths[*i];
    }
}

/// Tabs have no width of their own, and other control characters could reach
/// the terminal as commands.
fn clean(text: &str) -> String {
    let text = text.replace('\t', "    ");
    text.chars().filter(|c| !c.is_control()).collect()
}

fn heading(line: &str) -> Option<&str> {
    let title = line.trim_start_matches('#');
    let level = line.len() - title.len();
    (1..=6).contains(&level).then_some(())?;
    title.strip_prefix(' ')
}

fn is_rule(line: &str) -> bool {
    let line = line.trim_end();
    line.len() >= 3
        && ['-', '*', '_']
            .iter()
            .any(|m| line.chars().all(|c| c == *m))
}

fn is_table_rule(line: &str) -> bool {
    let line = line.trim();
    line.starts_with('|') && line.contains('-') && line.chars().all(|c| "|-: ".contains(c))
}

fn cells(line: &str) -> Vec<&str> {
    let line = line.trim();
    let line = line.strip_prefix('|').unwrap_or(line);
    let line = line.strip_suffix('|').unwrap_or(line);
    let mut cells = Vec::new();
    let (mut start, mut in_code, mut escaped) = (0, false, false);
    for (at, c) in line.char_indices() {
        match c {
            '`' => in_code = !in_code,
            '|' if !in_code && !escaped => {
                cells.push(line[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
        escaped = c == '\\';
    }
    cells.push(line[start..].trim());
    cells
}

/// Split the number off an item such as `2. Then`.
fn numbered(line: &str) -> (String, &str) {
    let digits = line.chars().take_while(char::is_ascii_digit).count();
    match line[digits..].strip_prefix(". ") {
        Some(rest) if digits > 0 => (format!("{}. ", &line[..digits]), rest),
        _ => (String::new(), line),
    }
}

/// Style `code`, **bold** and *italic* parts, and [links](address). A mark that
/// is never closed stays.
pub fn inline(text: &str, style: Style) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    let mut rest = text;
    let mut plain = String::new();
    while let Some(at) = rest.find(['`', '*', '[']) {
        let before = rest[..at].chars().next_back().or(plain.chars().next_back());
        let here = &rest[at..];
        let closed = |mark: &str| {
            let inner = here.strip_prefix(mark)?;
            let end = inner.find(mark).filter(|end| *end > 0)?;
            Some((&inner[..end], &inner[end + mark.len()..]))
        };
        let found = if here.starts_with('`') {
            closed("`")
                .map(|(inner, rest)| (vec![Span::styled(inner.to_string(), style.fg(CODE))], rest))
        } else if here.starts_with("**") {
            closed("**").map(|(inner, rest)| (inline(inner, style.bold()), rest))
        } else if here.starts_with('*') {
            // A product such as `2 * 3 * 4` is no emphasis.
            closed("*")
                .filter(|(inner, _)| {
                    !before.is_some_and(char::is_alphanumeric)
                        && !inner.starts_with(' ')
                        && !inner.ends_with(' ')
                })
                .map(|(inner, rest)| (inline(inner, style.italic()), rest))
        } else {
            link(here).map(|(mut title, address, mut rest)| {
                // A long address is sometimes written as several links in a
                // row, each with a piece of it as its text.
                while let Some((more, _, after)) =
                    link(rest).filter(|(_, again, _)| *again == address)
                {
                    title += &more;
                    rest = after;
                }
                let mut spans = Vec::new();
                let only_address = (title.starts_with("http://") || title.starts_with("https://"))
                    && !title.contains(char::is_whitespace);
                if only_address || title == address {
                    // The text is the address or a part of it: once is enough.
                    spans.push(Span::styled(address.to_string(), style.fg(LINK)));
                } else {
                    spans.extend(inline(&title, style));
                    spans.push(Span::styled(format!(" ({address})"), style.fg(LINK)));
                }
                (spans, rest)
            })
        };
        plain += &rest[..at];
        match found {
            Some((inner, after)) => {
                spans.push(Span::styled(std::mem::take(&mut plain), style));
                spans.extend(inner);
                rest = after;
            }
            None => {
                let mark = if here.starts_with("**") { 2 } else { 1 };
                plain += &here[..mark];
                rest = &here[mark..];
            }
        }
    }
    spans.push(Span::styled(plain + rest, style));
    spans
}

fn underline(spans: Vec<Span<'static>>, links: &[(Range<usize>, Mention)]) -> Vec<Span<'static>> {
    let mut at = 0;
    let mut out = Vec::new();
    for span in spans {
        for c in span.content.chars() {
            let linked = links.iter().any(|(l, _)| l.contains(&at));
            let style = if linked {
                span.style.underlined()
            } else {
                span.style
            };
            out.push(Span::styled(c.to_string(), style));
            at += 1;
        }
    }
    out
}

/// Styled text in lines of at most `width` columns, those after the first
/// indented.
pub fn fold(spans: Vec<Span<'static>>, width: usize, indent: usize) -> Vec<Line<'static>> {
    let rows = wrap(spans, width, indent, &[]);
    rows.into_iter().map(|row| row.line).collect()
}

/// Break styled text into rows, at spaces where possible. Rows after the first
/// are indented. `links` are ranges of characters.
fn wrap(
    spans: Vec<Span<'static>>,
    width: usize,
    indent: usize,
    links: &[(Range<usize>, Mention)],
) -> Vec<Row> {
    let indent = indent.min(width / 2);
    let chars: Vec<(char, Style)> = (spans.iter())
        .flat_map(|s| s.content.chars().map(|c| (c, s.style)))
        .collect();
    // How many characters make up each sign, and its width: an emoji can be
    // several, which are not to be measured or parted one by one.
    let mut signs: Vec<(usize, usize)> = vec![(1, 0); chars.len()];
    let text: String = chars.iter().map(|(c, _)| *c).collect();
    let mut at = 0;
    for sign in text.graphemes(true) {
        let count = sign.chars().count();
        signs[at] = (count, sign.width());
        at += count;
    }
    let mut rows = Vec::new();
    let mut start = 0;
    loop {
        let margin = if rows.is_empty() { 0 } else { indent };
        let mut column = margin;
        let mut end = start;
        while end < chars.len() {
            let (count, wide) = signs[end];
            if column + wide > width && end > start {
                break;
            }
            column += wide;
            end += count;
        }
        let mut next = end;
        if end < chars.len() {
            // What comes before the indent, such as a bullet, is no word.
            let first = start + if rows.is_empty() { indent } else { 0 };
            let word = |i: usize| i > first && chars[first..i].iter().any(|(c, _)| *c != ' ');
            let inside = |i: usize| links.iter().any(|(l, _)| l.start < i && i < l.end);
            // Back to the last space, unless the row is one long word. Links
            // are kept whole where they can be.
            let space = |keep: bool| {
                let mut at = (start + 1..=end).rev();
                at.find(|i| chars[*i].0 == ' ' && word(*i) && !(keep && inside(*i)))
            };
            if let Some(space) = space(true).or_else(|| space(false)) {
                (end, next) = (space, space + 1);
            }
        }
        let mut row = Row::from(Line::from(" ".repeat(margin)));
        for part in chars[start..end].chunk_by(|a, b| a.1 == b.1) {
            let text: String = part.iter().map(|(c, _)| *c).collect();
            row.push(Span::styled(text, part[0].1));
        }
        let column = |to: usize| {
            let text: String = chars[start..to].iter().map(|(c, _)| *c).collect();
            margin + text.width()
        };
        for (range, mention) in links {
            let (from, to) = (range.start.max(start), range.end.min(end));
            if from < to {
                row.links.push((column(from)..column(to), mention.clone()));
            }
        }
        rows.push(row);
        start = next;
        if start >= chars.len() {
            return rows;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use unicode_width::UnicodeWidthChar;

    fn lay_out(text: &str, width: usize) -> Vec<Row> {
        let functions = &["transfer".to_string()];
        let rows = Layout {
            width,
            functions,
            places: true,
        }
        .markdown(text);
        assert!(rows.iter().all(|r| r.line.width() <= width), "{rows:?}");
        rows
    }

    fn text(rows: &[Row]) -> Vec<String> {
        rows.iter().map(|r| r.line.to_string()).collect()
    }

    #[test]
    fn markdown_fits_the_pane() {
        let answer = "## What it *does*\n\n- moves `amount` of **the token**\n12. 日本語日本語\n\
                      ```rust\nlet a = b;\n\n```\n> quoted words\n---\n2 ** 3 * 4 * 5 and `open";
        let expected = [
            "What it does",
            "",
            "• moves amount",
            "  of the token",
            "12. 日本語日本",
            "    語",
            "│ let a = b;",
            "│ ",
            "▎ quoted words",
            "──────────────",
            "2 ** 3 * 4 * 5",
            "and `open",
        ];
        assert_eq!(text(&lay_out(answer, 14)), expected);
    }

    #[test]
    fn links_know_their_columns_after_wrapping() {
        let rows = lay_out(
            "- 語 `transfer(a)` checks it at bytecode line 20, not `other`",
            24,
        );
        let expected = [
            "• 語 transfer(a) checks",
            "  it at bytecode line 20,",
            "  not other",
        ];
        // The link is moved to the next row whole.
        assert_eq!(text(&rows)[0], expected[0]);
        let links: Vec<(String, &Mention)> = (rows.iter())
            .flat_map(|r| r.links.iter().map(|(c, to)| (r.line.to_string(), c, to)))
            .map(|(line, columns, to)| {
                let mut column = 0;
                let inside = line.chars().filter(|c| {
                    column += c.width().unwrap();
                    columns.contains(&(column - 1))
                });
                (inside.collect(), to)
            })
            .collect();
        assert_eq!(
            links,
            [
                ("transfer(a)".into(), &Mention::Function("transfer".into())),
                ("bytecode line 20".into(), &Mention::Wat(19)),
            ]
        );
    }

    #[test]
    fn tables_are_aligned_or_taken_apart() {
        let table = "| Name | Checks |\n|---|:--|\n| `a|b` | the caller and the amount |\n| c |";
        let wide = [
            "Name │ Checks                   ",
            "─────┼──────────────────────────",
            "a|b  │ the caller and the amount",
            "c    │                          ",
        ];
        assert_eq!(
            text(&lay_out(table, 40)),
            wide.map(|l| l.trim_end_matches('\n'))
        );
        let narrow = text(&lay_out(table, 26));
        assert!(
            narrow.len() > 4 && narrow[2].starts_with("a|b  │ the"),
            "{narrow:?}"
        );
        let records = text(&lay_out(table, 20));
        assert_eq!(
            records,
            [
                "Name: a|b",
                "Checks: the caller",
                "  and the amount",
                "",
                "Name: c"
            ]
        );
    }

    #[test]
    fn an_answer_can_be_cut_off_anywhere() {
        let answer = "## `a` *b*\n| a | b |\n|---|---|\n| [x](http://y) | \"1 |\n```rust\nfn f(\"\n\
                      /* { b'\n```\n```\n  local.get 0 ;; x\n```\n1. **bold** lines 3–5, é";
        for (at, _) in answer.char_indices() {
            for width in [1, 7, 30] {
                let layout = Layout {
                    width,
                    functions: &[],
                    places: true,
                };
                layout.markdown(&answer[..at]);
            }
        }
    }

    #[test]
    fn an_address_keeps_its_brackets_and_names_no_place() {
        let rows = lay_out(
            "[Foo](https://en.wikipedia.org/wiki/Foo_(bar)) and more",
            60,
        );
        assert_eq!(
            text(&rows),
            ["Foo (https://en.wikipedia.org/wiki/Foo_(bar)) and more"]
        );
        // Line 120 of another file is not line 120 of this contract.
        let rows = lay_out(
            "[the code](https://example.org/lib.rs#L120) is at Rust line 3",
            80,
        );
        let places: Vec<_> = rows.iter().flat_map(|row| &row.links).collect();
        assert_eq!(places.len(), 1, "{places:?}");
        assert_eq!(places[0].1, Mention::Rust(2));
    }

    #[test]
    fn a_table_shows_cells_that_have_no_title() {
        let table = "| a | b |\n|---|---|\n| 1 | u32 | None |";
        assert!(text(&lay_out(table, 40)).join(" ").contains("None"));
        // Also as a list, where it is too narrow for columns.
        assert!(text(&lay_out(table, 12)).join(" ").contains("None"));
    }

    #[test]
    fn code_fenced_on_one_line_does_not_swallow_what_follows() {
        let rows = text(&lay_out("```let x = 1;```\nplain words", 40));
        assert!(rows[0].contains("let x = 1;"), "{rows:?}");
        assert_eq!(rows[1], "plain words");
    }

    #[test]
    fn an_emoji_of_several_characters_is_measured_and_kept_whole() {
        // `lay_out` checks that no row is too wide.
        for width in 2..12 {
            let rows = text(&lay_out("⚠️⚠️⚠️ 1️⃣2️⃣3️⃣ 👩‍👩‍👧👩‍👩‍👧 ok", width));
            let whole: String = rows.concat().split(' ').collect();
            assert_eq!(whole, "⚠️⚠️⚠️1️⃣2️⃣3️⃣👩‍👩‍👧👩‍👩‍👧ok", "width {width}");
            assert!(
                rows.iter().all(|row| !row.starts_with('\u{fe0f}')),
                "{rows:?}"
            );
        }
    }
}
