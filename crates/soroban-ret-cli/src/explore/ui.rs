//! Draws the explorer. Colors come from the terminal's own palette, so it
//! follows the user's theme; every state also has a symbol, so none is told by
//! color alone.

use super::app::{App, Focus, Pane, State};
use super::rust_doc::{RustDoc, TokenKind};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Clear, Paragraph};
use soroban_ret::FnStatus;

const HELP: &str = " Tab, Shift+Tab    next or previous pane
 ↑ ↓  or  j k      move, the other side follows
 ← →  or  h l      scroll sideways
 PgUp PgDn         move a page (Ctrl+U Ctrl+D: half)
 g  G              first or last line
 Enter             open function, or cross to the matching line
 m                 next possible match
 ]  [              next or previous unresolved hole
 /  n  N           search this pane, next, previous
 q                 quit

 ●  the line's match on the other side
 ○  one of several places it could be

 Matches come from the order of host calls such as storage,
 auth and events. They are a reading aid, not proof.";

pub fn draw(frame: &mut Frame, app: &mut App) {
    let [title, body, status, keys] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Fill(1),
        Constraint::Length(1),
        Constraint::Length(1),
    ])
    .areas(frame.area());

    draw_title(frame, app, title);

    // Border, mark and padding take 6 columns.
    let longest = app.items.iter().map(|i| i.name.chars().count()).max();
    let list_width = (longest.unwrap_or(0) as u16 + 6).clamp(20, 40);
    let (list, code) = if body.width >= 100 || app.focus == Focus::Functions {
        let [list, code] =
            Layout::horizontal([Constraint::Length(list_width), Constraint::Fill(1)]).areas(body);
        (list, code)
    } else {
        // Too narrow for three panes: the list shows only while in use.
        (Rect::default(), body)
    };
    let halves = [Constraint::Fill(1), Constraint::Fill(1)];
    let [rust, wat] = if code.width >= 80 {
        Layout::horizontal(halves).areas(code)
    } else {
        Layout::vertical(halves).areas(code)
    };

    app.functions.area = frame_pane(frame, list, "Functions", app.focus == Focus::Functions);
    app.rust.area = frame_pane(frame, rust, "Rust", app.focus == Focus::Rust);
    app.wat.area = frame_pane(frame, wat, "Bytecode", app.focus == Focus::Wat);
    app.functions.keep_cursor_visible();
    let focused = match app.focus {
        Focus::Wat => &mut app.wat,
        _ => &mut app.rust,
    };
    focused.keep_cursor_visible();

    draw_functions(frame, app);
    draw_code(frame, app, Focus::Rust);
    draw_code(frame, app, Focus::Wat);

    let text = if app.search.typing {
        format!("/{}█", app.search.query)
    } else {
        app.message.clone().unwrap_or_else(|| app.describe())
    };
    frame.render_widget(Line::from(format!(" {text}")), status);
    frame.render_widget(
        Line::from(" Tab pane  Enter jump  ] next hole  / search  ? help  q quit").dim(),
        keys,
    );
    if app.help {
        draw_help(frame);
    }
}

fn draw_title(frame: &mut Frame, app: &App, area: Rect) {
    let state = match &app.state {
        State::Loading { since } => {
            const SPINNER: [char; 4] = ['|', '/', '-', '\\'];
            let elapsed = since.elapsed();
            let spinner = SPINNER[(elapsed.as_millis() / 200) as usize % SPINNER.len()];
            format!("{spinner} decompiling bodies, {}s", elapsed.as_secs())
        }
        State::Ready => app.summary.clone().unwrap_or_default(),
        State::Failed(error) => format!("Decompiling failed: {error}"),
    };
    let style = match app.state {
        State::Failed(_) => Style::new().red(),
        _ => Style::new(),
    };
    frame.render_widget(
        Line::from(vec![
            Span::from(format!(" {}  ", app.name)).bold(),
            Span::styled(state, style),
        ]),
        area,
    );
}

/// Draw a pane's border and return the space inside.
fn frame_pane(frame: &mut Frame, area: Rect, title: &str, focused: bool) -> Rect {
    if area.is_empty() {
        return Rect::default();
    }
    let block = Block::bordered().title(format!(" {title} "));
    let block = if focused {
        block.border_style(Style::new().cyan().bold())
    } else {
        block.border_style(Style::new().dim())
    };
    let inner = block.inner(area);
    frame.render_widget(block, area);
    inner
}

fn status_mark(status: FnStatus) -> (&'static str, Color) {
    match status {
        _ if status.is_fully_recovered() => ("✓", Color::Green),
        _ if status.is_lost() => ("✗", Color::Red),
        _ => ("~", Color::Yellow),
    }
}

fn draw_functions(frame: &mut Frame, app: &App) {
    let pane = &app.functions;
    let lines: Vec<Line> = visible(pane, app.items.len())
        .map(|i| {
            let item = &app.items[i];
            let (mark, color) = match &item.recovery {
                Some(r) => status_mark(r.status),
                None => ("·", Color::Reset),
            };
            let line = Line::from(vec![
                Span::from(format!(" {mark} ")).fg(color),
                Span::from(item.name.chars().skip(pane.left).collect::<String>()),
            ]);
            if i == pane.cursor {
                line.style(cursor_style(app.focus == Focus::Functions))
            } else {
                line
            }
        })
        .collect();
    frame.render_widget(Paragraph::new(lines), pane.area);
}

fn visible(pane: &Pane, len: usize) -> std::ops::Range<usize> {
    pane.top.min(len)..(pane.top + usize::from(pane.area.height)).min(len)
}

fn cursor_style(focused: bool) -> Style {
    if focused {
        Style::new().add_modifier(Modifier::REVERSED)
    } else {
        Style::new().add_modifier(Modifier::BOLD)
    }
}

fn draw_code(frame: &mut Frame, app: &App, side: Focus) {
    let (pane, len) = match side {
        Focus::Wat => (&app.wat, app.wat_doc.lines.len()),
        _ => (&app.rust, app.rust_doc.lines.len()),
    };
    let focused = app.focus == side;
    let target = app.target().filter(|_| !focused);
    let digits = len.max(1).to_string().len();
    let lines: Vec<Line> = visible(pane, len)
        .map(|n| {
            let linked = target.filter(|t| t.lines.contains(&n));
            let mark = match linked {
                Some(t) if t.certain => "●",
                Some(_) => "○",
                None => " ",
            };
            let mut spans = vec![
                Span::from(mark).yellow().bold(),
                Span::from(format!("{:>digits$} ", n + 1)).dim(),
            ];
            match side {
                Focus::Wat => wat_spans(&app.wat_doc.lines[n], pane.left, &mut spans),
                _ => rust_spans(&app.rust_doc, n, pane.left, &mut spans),
            }
            if linked.is_some_and(|t| t.certain) || (focused && n == pane.cursor) {
                // One solid bar: reversed syntax colors would break it up.
                for span in &mut spans {
                    span.style = Style::new();
                }
            }
            let line = Line::from(spans);
            match linked {
                _ if focused && n == pane.cursor => line.style(cursor_style(true)),
                Some(t) if t.certain => {
                    line.style(Style::new().add_modifier(Modifier::REVERSED | Modifier::BOLD))
                }
                Some(_) => line.style(Style::new().underlined()),
                None => line,
            }
        })
        .collect();
    frame.render_widget(Paragraph::new(lines), pane.area);
}

/// Append `text` without its first `skip` characters, counting them down over
/// a line's spans.
fn push<'a>(spans: &mut Vec<Span<'a>>, skip: &mut usize, text: &'a str, style: Style) {
    let from = text
        .char_indices()
        .nth(*skip)
        .map_or(text.len(), |(at, _)| at);
    *skip -= text[..from].chars().count();
    if from < text.len() {
        spans.push(Span::styled(&text[from..], style));
    }
}

fn rust_spans<'a>(doc: &'a RustDoc, line: usize, mut skip: usize, spans: &mut Vec<Span<'a>>) {
    let range = doc.lines[line].clone();
    let mut at = range.start;
    let tokens = doc.tokens_on(line);
    for (i, token) in tokens.iter().enumerate() {
        let (start, end) = (token.start.max(range.start), token.end.min(range.end));
        push(spans, &mut skip, &doc.text[at..start], Style::new());
        let text = &doc.text[start..end];
        let macro_call = tokens
            .get(i + 1)
            .is_some_and(|t| t.start == end && doc.text[t.start..].starts_with('!'));
        let style = match token.kind {
            TokenKind::Comment => Style::new().dim(),
            TokenKind::Text => Style::new().green(),
            TokenKind::Number => Style::new().yellow(),
            TokenKind::Punct => Style::new(),
            TokenKind::Ident if macro_call && text == "todo" => Style::new().red().bold(),
            TokenKind::Ident if macro_call => Style::new().cyan(),
            TokenKind::Ident if is_keyword(text) => Style::new().magenta().bold(),
            TokenKind::Ident if text.starts_with(char::is_uppercase) => Style::new().cyan(),
            TokenKind::Ident => Style::new(),
        };
        push(spans, &mut skip, text, style);
        at = end;
    }
    push(spans, &mut skip, &doc.text[at..range.end], Style::new());
}

fn is_keyword(word: &str) -> bool {
    matches!(
        word,
        "as" | "break"
            | "const"
            | "continue"
            | "else"
            | "enum"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "mut"
            | "pub"
            | "return"
            | "self"
            | "static"
            | "struct"
            | "trait"
            | "true"
            | "type"
            | "use"
            | "while"
    )
}

fn wat_spans<'a>(line: &'a str, mut skip: usize, spans: &mut Vec<Span<'a>>) {
    let (code, comment) = match line.find("  ;; ") {
        Some(at) => line.split_at(at),
        None => (line, ""),
    };
    let indent = code.len() - code.trim_start().len();
    let word = code[indent..].find(' ').map_or(code.len(), |n| indent + n);
    let name = &code[indent..word];
    let style = match name {
        "call" | "call_indirect" => Style::new().cyan(),
        "block" | "loop" | "if" | "else" | "end" | "br" | "br_if" | "br_table" | "return"
        | "unreachable" => Style::new().magenta().bold(),
        _ if name.starts_with('(') => Style::new().bold(),
        _ => Style::new(),
    };
    push(spans, &mut skip, &code[..indent], Style::new());
    push(spans, &mut skip, name, style);
    push(spans, &mut skip, &code[word..], Style::new());
    push(spans, &mut skip, comment, Style::new().yellow());
}

fn draw_help(frame: &mut Frame) {
    let area = frame.area();
    let height = (HELP.lines().count() as u16 + 2).min(area.height);
    let width = 68.min(area.width);
    let popup = Rect {
        x: (area.width - width) / 2,
        y: (area.height - height) / 2,
        width,
        height,
    };
    frame.render_widget(Clear, popup);
    frame.render_widget(
        Paragraph::new(HELP).block(Block::bordered().title(" Keys, any key closes ")),
        popup,
    );
}
