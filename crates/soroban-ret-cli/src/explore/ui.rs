//! Draws the explorer. Every state has a symbol besides its color, so none is
//! told by color alone.

use super::app::{App, Focus, Pane, Popup, State};
use super::chat_ui::{self, About};
use super::findings;
use super::help;
use super::page;
use super::rust_doc::{RustDoc, TokenKind};
use super::storage_map;
use super::theme::{self, Theme};
use ratatui::Frame;
use ratatui::buffer::Buffer;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Clear, Paragraph};
use soroban_ret::FnStatus;
use std::ops::Range;
use std::time::Duration;
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

pub const HELP: &str = " The decompiled Rust and the contract's bytecode are shown side by side.
 Move in one, and the other scrolls to the matching code.

 MOVING AROUND
   Up, Down        move one line (or k, j)
   PgUp, PgDn      move one page
   gg, G           go to the first or last line
   Tab             go to the next pane
   Enter           on a function: open it
                   on a line of code: go to its match in the other pane
   m               when a line matches several places: show the next one
   ]               go to the next todo!(), which marks code that could not be
                   recovered ( [ goes to the previous one)

 FOLLOWING A NAME: the one that keys act on is underlined
   Left, Right     go to another name on this line (or h, l)
   gd              go to its definition (or F12, or click it twice)
   gr              list everywhere it is used
   K               show what it is, and explain the host function called here.
                   In the bytecode, also say in plain words what the line does
   Ctrl+O          go back to where you jumped from (or Backspace)

 SEARCHING
   /               search this pane: type a word, then press Enter
   n, N            go to the next or previous result
   Esc             end the search

 UNDERSTANDING THE CODE
   o               about this contract: its code hash and SDK, what each function
                   does (authorization, storage, events, calls), and which ones
                   to look at first
   s               the storage map: every entry by kind, with the code that
                   writes it on the left and the code that reads it on the
                   right; Enter goes to the code
   a               ask Claude Code or Codex, in a chat beside the code
   p               search published audit findings on the Security Portal

 IN THE CHAT
   Ctrl+N, Ctrl+P  show the next or previous place that an answer names, such
                   as \"Rust line 12\"; a click on it does the same
   Up, Down        go through your earlier questions, and suggested ones
   PgUp, PgDn      scroll the conversation
   Enter           ask; while an answer comes in, ask once it is there
   Alt+Enter       start a new line
   Esc             stop the answer, clear the question, or leave the chat
   Ctrl+O          show or hide every step that led to an answer
   Ctrl+Y          copy the last answer
   Ctrl+F          give the chat the whole window, or go back

 CHANGING THE VIEW
   1, 2, 3, 4      hide or show the functions, Rust, bytecode, chat
   w               wrap long lines, or cut them off at the edge
   Left, Right     past the last name, scroll sideways if lines are cut off

 COMMANDS: press : and type one, Tab completes it
   :fn NAME        go to a function
   :about          the same as o ( :storage is the same as s)
   :42             go to line 42
   :colors NAME    use dark, light or the terminal's own colors ( :colors auto
                   picks dark or light to suit the background)
   :portal key     turn the Stellar Security Portal on: asks for your API
                   key and saves it ( :portal off removes it)
   :mcp            which tools the chat's agent has: this contract, the
                   Stellar Security Portal and Stellar Raven, and how to turn
                   each on
   :raven          turn Stellar Raven on for the chat and sign in through the
                   browser ( :raven off turns it off)
   :load CONTRACT  open another contract: a .wasm file, an address (C...) or a
                   link to it on stellar.expert. Without one, choose from
                   those built here and those opened before
   :w FILE         save the Rust to a file
   :def NAME       go to a definition ( :refs NAME lists its uses)
   :doc NAME       explain a host function by its name
   :claude ...     ask Claude Code (or :codex ...)
   :new            start a new conversation
   :full           go on with it in the agent's full interface
   :copy           copy the last answer
   :q              quit ( :wq saves the Rust first)

 WHAT THE MARKS MEAN
   \u{25cf}               this line matches one place in the other pane
   \u{25cb}               this line could match several places
 Matches are worked out from the order of host calls such as storage, auth
 and events. Use them as a guide, not as proof.";

pub fn draw(frame: &mut Frame, app: &mut App) {
    let [title, body, status, keys] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Fill(1),
        Constraint::Length(1),
        Constraint::Length(1),
    ])
    .areas(frame.area());

    draw_title(frame, app, title);

    let whole = body;
    let (body, chat) = if !app.chat.shown {
        (body, Rect::default())
    } else if body.width >= 100 {
        let width = (body.width * 2 / 5).min(90);
        let [body, chat] =
            Layout::horizontal([Constraint::Fill(1), Constraint::Length(width)]).areas(body);
        (body, chat)
    } else {
        let halves = [Constraint::Fill(1), Constraint::Fill(1)];
        let [body, chat] = Layout::vertical(halves).areas(body);
        (body, chat)
    };

    // Border, mark and padding take 6 columns.
    let longest = app.items.iter().map(|i| i.name.chars().count()).max();
    let list_width = (longest.unwrap_or(0) as u16 + 6).clamp(20, 40);
    let code_shown = app.is_shown(Focus::Rust) || app.is_shown(Focus::Wat);
    // Too narrow for three panes: the list shows only while in use. An
    // enlarged chat covers the code without changing how it is laid out.
    app.list_folded = code_shown && body.width < 100;
    let (body, chat) = match app.chat.shown && app.chat.large {
        true => (Rect::default(), whole),
        false => (body, chat),
    };
    let (list, code) = if !code_shown {
        (body, Rect::default())
    } else if app.is_shown(Focus::Functions) && (!app.list_folded || app.focus == Focus::Functions)
    {
        let [list, code] =
            Layout::horizontal([Constraint::Length(list_width), Constraint::Fill(1)]).areas(body);
        (list, code)
    } else {
        (Rect::default(), body)
    };
    let halves = [Constraint::Fill(1), Constraint::Fill(1)];
    let [rust, wat] = if !app.is_shown(Focus::Wat) {
        [code, Rect::default()]
    } else if !app.is_shown(Focus::Rust) {
        [Rect::default(), code]
    } else if code.width >= 80 {
        Layout::horizontal(halves).areas(code)
    } else {
        Layout::vertical(halves).areas(code)
    };

    let focused = |pane: Focus| app.focus == pane && !app.chat.focused;
    app.functions.area = frame_pane(frame, list, "1 Functions", focused(Focus::Functions));
    let title = |name: &str, pane: &Pane| match pane.left {
        0 => name.to_string(),
        _ => format!("{name} (h scrolls back)"),
    };
    let (rust_title, wat_title) = (title("2 Rust", &app.rust), title("3 Bytecode", &app.wat));
    app.rust.area = frame_pane(frame, rust, &rust_title, focused(Focus::Rust));
    app.wat.area = frame_pane(frame, wat, &wat_title, focused(Focus::Wat));
    app.functions.keep_cursor_visible();

    draw_functions(frame, app);
    draw_code(frame, app, Focus::Rust);
    draw_code(frame, app, Focus::Wat);

    let mut area = frame_pane(frame, chat, "4 Chat", app.chat.focused);
    if area.width > 2 {
        (area.x, area.width) = (area.x + 1, area.width - 2);
    }
    // Beside the title, on the border.
    let room = usize::from(chat.width).saturating_sub(12);
    if let Some(line) = chat_ui::status_line(&app.chat, room) {
        let width = line.width() as u16;
        let place = Rect {
            x: chat.right() - width - 1,
            y: chat.y,
            width,
            height: 1,
        };
        frame.render_widget(line, place);
    }
    let about = About {
        subject: app.subject(),
        place: app.whereabouts(),
        suggestions: app.suggestions(),
    };
    chat_ui::draw(frame, &mut app.chat, area, &about);

    let text = if let Some(secret) = &app.secret {
        let typed = "•".repeat(secret.chars().count().min(40));
        format!("Security Portal API key (not shown): {typed}█")
    } else if app.search.typing {
        format!("/{}█", app.search.query)
    } else if let Some(line) = &app.prompt.line {
        format!(":{line}█")
    } else {
        let opening = |named: &String| match (app.is_found, app.chat.running.is_some()) {
            (false, _) => format!("Opening {named}... (Esc to stop)"),
            (true, true) => format!("{named} is ready: it opens after the answer"),
            (true, false) => format!("{named} is ready: it opens when you are done here"),
        };
        (app.message.clone())
            .or_else(|| app.opening.as_ref().map(opening))
            .unwrap_or_else(|| app.describe())
    };
    frame.render_widget(Line::from(format!(" {text}")), status);
    frame.render_widget(key_hints(app, keys.width), keys);
    if app.storage_map.is_some() || app.popup.is_some() {
        recede(frame.buffer_mut(), status);
    }
    if let Some(map) = &mut app.storage_map {
        storage_map::draw(frame, map, cursor_style);
    }
    if let Some(popup) = &mut app.popup {
        draw_popup(frame, popup);
    }
    Theme::chosen(app.colors, app.detected).paint(frame.buffer_mut());
}

/// The keys that matter now, as many as fit.
fn key_hints(app: &App, width: u16) -> Line<'static> {
    let mut hints: Vec<(&str, &str)> = Vec::new();
    let mut last: Vec<(&str, &str)> = Vec::new();
    let mut note = String::new();
    if app.secret.is_some() {
        hints.extend([("Enter", "save"), ("Esc", "cancel")]);
        note = "Paste the key from the API keys tab of your profile at stellarsecurityportal.com"
            .into();
    } else if app.search.typing {
        hints.extend([("Enter", "find"), ("Esc", "cancel")]);
    } else if let Some(line) = &app.prompt.line {
        hints.extend([("Tab", "complete"), ("Enter", "run"), ("Esc", "cancel")]);
        note = if line.starts_with("findings ") {
            "Words to look for in audit findings".into()
        } else {
            app.candidates(line).join("  ")
        };
    } else if app.chat.focused {
        if app.chat.running.is_some() {
            hints.extend([("Esc", "stop the answer")]);
            if !app.chat.input.text.is_empty() {
                hints.push(("Enter", "ask next"));
            }
        } else if app.chat.input.text.is_empty() {
            hints.extend([
                ("Enter", "ask"),
                ("Esc", "back to the code"),
                (":", "commands"),
            ]);
        } else {
            hints.extend([
                ("Enter", "ask"),
                ("Esc", "clear"),
                ("Alt+Enter", "new line"),
            ]);
        }
        if app.chat.transcript.places().next().is_some() {
            hints.push(("Ctrl+N", "show next place named"));
        }
        if app.chat.hidden > 0 {
            hints.push(("PgUp", "scroll"));
        }
        if app.chat.input.text.is_empty() {
            hints.push(if app.chat.questions().is_empty() {
                ("Down", "suggested questions")
            } else {
                ("Up", "earlier questions")
            });
        }
        hints.push(("Tab", "next pane"));
        if app.chat.answer().is_some() {
            hints.push(("Ctrl+Y", "copy answer"));
        }
        let size = if app.chat.large { "smaller" } else { "larger" };
        hints.push(("Ctrl+F", size));
        last.push(("F1", "help"));
    } else if !app.search.query.is_empty() {
        hints.extend([
            ("n", "next result"),
            ("N", "previous result"),
            ("Esc", "end search"),
        ]);
    } else {
        hints.push(match app.focus {
            Focus::Functions => ("Enter", "open function"),
            Focus::Rust => ("Enter", "go to bytecode"),
            Focus::Wat => ("Enter", "go to Rust"),
        });
        hints.extend([("Tab", "next pane"), ("/", "search")]);
        hints.extend([("o", "about this contract"), ("s", "storage")]);
        if app.focus != Focus::Functions {
            hints.push(("K", "explain"));
        }
        hints.push(("a", "ask Claude or Codex"));
        hints.extend([
            ("p", "search audit findings"),
            ("w", "wrap lines"),
            ("1 2 3 4", "hide or show panes"),
        ]);
        last.push(("?", "help"));
    }

    let length = |(key, label): &(&str, &str)| key.len() + label.len() + 5;
    let mut room = usize::from(width).saturating_sub(last.iter().map(length).sum());
    let fitting = hints.into_iter().take_while(|hint| {
        let fits = length(hint) <= room;
        room = room.saturating_sub(length(hint));
        fits
    });
    let mut spans = Vec::new();
    for (key, label) in fitting.chain(last) {
        spans.push(Span::from(format!(" {key} ")).bg(theme::KEY).bold());
        spans.push(Span::from(format!(" {label}  ")).dim());
    }
    spans.push(Span::from(note).dim());
    Line::from(spans)
}

pub fn spinner(elapsed: Duration) -> char {
    const FRAMES: [char; 4] = ['|', '/', '-', '\\'];
    FRAMES[(elapsed.as_millis() / 200) as usize % FRAMES.len()]
}

fn draw_title(frame: &mut Frame, app: &App, area: Rect) {
    let state = match &app.state {
        State::Loading { since } => {
            let elapsed = since.elapsed();
            let spinner = spinner(elapsed);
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
            Span::from((app.notice).map_or(String::new(), |notice| format!("{notice}  ")))
                .yellow()
                .bold(),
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
    let title = Line::from(format!(" {title} "));
    let block = if focused {
        Block::bordered()
            .title(title)
            .border_style(Style::new().cyan().bold())
    } else {
        Block::bordered()
            .title(title.reset().dim())
            .border_style(theme::BORDER)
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

fn draw_functions(frame: &mut Frame, app: &mut App) {
    let pane = &app.functions;
    let height = usize::from(pane.area.height);
    // The mark and the spaces around it come before the name.
    let width = usize::from(pane.area.width).saturating_sub(3);
    let layout = |n: usize| wrap(&app.items[n].name, width, height.max(1), &['_']);
    let top = first_line(pane, height, |n| layout(n).rows.len());

    let mut lines: Vec<Line> = Vec::with_capacity(height);
    let mut drawn = Vec::with_capacity(height);
    let mut styles = Vec::with_capacity(height);
    for n in top..app.items.len() {
        if lines.len() >= height {
            break;
        }
        let item = &app.items[n];
        let (mark, color) = match &item.recovery {
            Some(r) => status_mark(r.status),
            None => ("·", Color::Reset),
        };
        let name = [Span::from(item.name.as_str())];
        let wrapped = layout(n);
        let last = wrapped.rows.len() - 1;
        for (i, row) in wrapped.rows.into_iter().enumerate() {
            let mut spans = vec![if i == 0 {
                Span::from(format!(" {mark} ")).fg(color)
            } else {
                Span::from(" ".repeat(3 + wrapped.indent))
            }];
            slice(&name, row, &mut spans);
            if wrapped.cut && i == last {
                spans.push(Span::from("…"));
            }
            lines.push(Line::from(spans));
            styles.push(if n == pane.cursor {
                cursor_style(app.focus == Focus::Functions)
            } else {
                Style::new()
            });
            drawn.push(n);
        }
    }
    lines.truncate(height);
    drawn.truncate(height);
    draw_rows(frame, pane.area, lines, &styles);
    app.functions.top = top;
    app.functions.rows = drawn;
}

/// The line to start drawing at so that the cursor's line fits. Lines take
/// different numbers of rows, so this goes up from the cursor.
fn first_line(pane: &Pane, height: usize, rows_of: impl Fn(usize) -> usize) -> usize {
    let mut first = pane.cursor;
    if first <= pane.top {
        return first;
    }
    let mut rows = rows_of(first);
    while first > pane.top {
        rows += rows_of(first - 1);
        if rows > height {
            break;
        }
        first -= 1;
    }
    first
}

fn cursor_style(focused: bool) -> Style {
    if focused {
        Style::new().bg(theme::CURSOR)
    } else {
        Style::new().bg(theme::MAYBE).bold()
    }
}

fn draw_code(frame: &mut Frame, app: &mut App, side: Focus) {
    let (pane, len) = match side {
        Focus::Wat => (&app.wat, app.wat_doc.lines.len()),
        _ => (&app.rust, app.rust_doc.lines.len()),
    };
    let area = pane.area;
    let height = usize::from(area.height);
    let focused = app.focus == side;
    let target = app.target().filter(|_| !focused);
    let digits = len.max(1).to_string().len();
    let width = pane.text_width(len);
    let layout = |n: usize| {
        let text = match side {
            Focus::Wat => app.wat_doc.lines[n].as_str(),
            _ => app.rust_doc.line(n),
        };
        if app.wrap {
            wrap(text, width, (height / 2).max(1), CODE_BREAKS)
        } else {
            Wrapped {
                indent: 0,
                rows: std::iter::once(pane.left..pane.left + width).collect(),
                cut: false,
            }
        }
    };

    let top = first_line(pane, height, |n| layout(n).rows.len());

    let mut lines: Vec<Line> = Vec::with_capacity(height);
    let mut starts = Vec::with_capacity(height);
    let mut drawn = Vec::with_capacity(height);
    let mut styles = Vec::with_capacity(height);
    for n in top..len {
        if lines.len() >= height {
            break;
        }
        let linked = target.filter(|t| t.lines.contains(&n));
        let mark = match linked {
            Some(t) if t.certain => "●",
            Some(_) => "○",
            None => " ",
        };
        let certain = linked.is_some_and(|t| t.certain);
        let cursor = focused && n == pane.cursor;
        let style = if cursor {
            cursor_style(true)
        } else if certain {
            Style::new().bg(theme::LINKED)
        } else if linked.is_some() {
            Style::new().bg(theme::MAYBE)
        } else {
            Style::new()
        };
        let mut code = match side {
            Focus::Wat => wat_spans(&app.wat_doc.lines[n]),
            _ => rust_spans(&app.rust_doc, n),
        };
        let dim = Style::new().dim();
        let (name, same) = app.marks(side, n);
        for range in name.into_iter().chain(same) {
            code = restyle(code, range, |style| style.underlined().bold());
        }
        let wrapped = layout(n);
        let last = wrapped.rows.len() - 1;
        for (i, row) in wrapped.rows.into_iter().enumerate() {
            let mut spans = if i == 0 {
                vec![
                    Span::from(mark).cyan().bold(),
                    Span::styled(format!("{:>digits$} ", n + 1), dim),
                ]
            } else {
                vec![Span::from(" ".repeat(digits + 2 + wrapped.indent))]
            };
            let margin = digits + 2 + if i == 0 { 0 } else { wrapped.indent };
            starts.push((margin, row.start));
            slice(&code, row, &mut spans);
            if wrapped.cut && i == last {
                spans.push(Span::styled("…", dim));
            }
            lines.push(Line::from(spans));
            styles.push(style);
            drawn.push(n);
        }
    }
    lines.truncate(height);
    drawn.truncate(height);
    starts.truncate(height);
    let pane = match side {
        Focus::Wat => &mut app.wat,
        _ => &mut app.rust,
    };
    pane.top = top;
    pane.rows = drawn;
    pane.starts = starts;
    draw_rows(frame, area, lines, &styles);
}

/// Draw rows of text, each with a style over the whole width.
fn draw_rows(frame: &mut Frame, area: Rect, lines: Vec<Line>, styles: &[Style]) {
    frame.render_widget(Paragraph::new(lines), area);
    for (row, style) in area.rows().zip(styles) {
        frame.buffer_mut().set_style(row, *style);
    }
}

/// Change the style of some characters of a line.
pub fn restyle<'a>(
    spans: Vec<Span<'a>>,
    range: Range<usize>,
    style: impl Fn(Style) -> Style,
) -> Vec<Span<'a>> {
    let mut out = Vec::new();
    slice(&spans, 0..range.start, &mut out);
    let from = out.len();
    slice(&spans, range.clone(), &mut out);
    for span in &mut out[from..] {
        span.style = style(span.style);
    }
    slice(&spans, range.end..usize::MAX, &mut out);
    out
}

/// How a line is laid out over rows, as ranges of its characters.
struct Wrapped {
    /// Columns that every row but the first is indented by.
    indent: usize,
    rows: Vec<Range<usize>>,
    /// The line goes on after the last row.
    cut: bool,
}

/// Where a line of code is best broken: after one of these.
const CODE_BREAKS: &[char] = &[' ', ',', '(', '[', '{', ';'];

/// Break `text` into rows of `width` columns, after one of `breaks` where
/// there is one. Embedded data can be thousands of
/// characters long, so a line stops after `max_rows`.
fn wrap(text: &str, width: usize, max_rows: usize, breaks: &[char]) -> Wrapped {
    let chars: Vec<char> = text.chars().collect();
    let leading = chars.iter().take_while(|c| **c == ' ').count();
    let indent = (leading + 2).min(width / 2);
    let mut rows = Vec::new();
    let mut start = 0;
    let mut room = width.max(1);
    // How many characters from `start` fit in `room` columns: a wide one, as
    // in Chinese text, takes two.
    let fit = |start: usize, room: usize| {
        let mut used = 0;
        let fitting = chars[start..].iter().take_while(|c| {
            used += c.width().unwrap_or(0);
            used <= room
        });
        fitting.count()
    };
    while start + fit(start, room) < chars.len() {
        // The mark for a cut line needs a column of its own.
        if rows.len() + 1 == max_rows {
            rows.push(start..start + fit(start, room - 1));
            return Wrapped {
                indent,
                rows,
                cut: true,
            };
        }
        // A row takes one character at least, whatever its width.
        let end = start + fit(start, room).max(1);
        // Not in the first half: a lone short word would waste the row.
        let at = (start + (end - start) / 2 + 1..=end)
            .rev()
            .find(|at| {
                let separates = breaks.contains(&chars[at - 1]);
                let empty_call = chars[at - 1] == '(' && chars[*at] == ')';
                *at > leading && separates && !empty_call
            })
            .unwrap_or(end);
        rows.push(start..at);
        start = at;
        room = (width - indent).max(1);
    }
    rows.push(start..chars.len());
    Wrapped {
        indent,
        rows,
        cut: false,
    }
}

/// Append the characters of `spans` that fall in `range`.
pub fn slice<'a>(spans: &[Span<'a>], range: Range<usize>, out: &mut Vec<Span<'a>>) {
    let mut at = 0;
    for span in spans {
        let len = span.content.chars().count();
        let from = range.start.saturating_sub(at).min(len);
        let to = range.end.saturating_sub(at).min(len);
        if from < to {
            let text: String = span.content.chars().skip(from).take(to - from).collect();
            out.push(Span::styled(text, span.style));
        }
        at += len;
    }
}

pub fn rust_spans(doc: &RustDoc, line: usize) -> Vec<Span<'_>> {
    let mut spans = Vec::new();
    let range = doc.lines[line].clone();
    let mut at = range.start;
    let tokens = doc.tokens_on(line);
    for (i, token) in tokens.iter().enumerate() {
        let (start, end) = (token.start.max(range.start), token.end.min(range.end));
        spans.push(Span::from(&doc.text[at..start]));
        let text = &doc.text[start..end];
        let macro_call = tokens
            .get(i + 1)
            .is_some_and(|t| t.start == end && doc.text[t.start..].starts_with('!'));
        let style = match token.kind {
            TokenKind::Comment => Style::new().dim(),
            TokenKind::Text => Style::new().green(),
            TokenKind::Number => Style::new().fg(theme::NUMBER),
            TokenKind::Punct => Style::new(),
            TokenKind::Ident if macro_call && text == "todo" => Style::new().red().bold(),
            TokenKind::Ident if macro_call => Style::new().fg(theme::CALL),
            TokenKind::Ident if is_keyword(text) => Style::new().magenta().bold(),
            TokenKind::Ident if text.starts_with(char::is_uppercase) => Style::new().cyan(),
            TokenKind::Ident if is_called(&doc.text[end..]) => Style::new().fg(theme::CALL),
            TokenKind::Ident => Style::new(),
        };
        spans.push(Span::styled(text, style));
        at = end;
    }
    spans.push(Span::from(&doc.text[at..range.end]));
    spans
}

/// Whether the name before this text is a function that is defined or called.
fn is_called(after: &str) -> bool {
    after.starts_with('(') || after.starts_with("::<")
}

pub fn is_keyword(word: &str) -> bool {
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

pub fn wat_spans(line: &str) -> Vec<Span<'_>> {
    let (code, comment) = match line.find("  ;; ") {
        Some(at) => line.split_at(at),
        None => (line, ""),
    };
    let indent = code.len() - code.trim_start().len();
    let word = code[indent..].find(' ').map_or(code.len(), |n| indent + n);
    let name = &code[indent..word];
    let style = match name {
        "call" | "call_indirect" => Style::new().fg(theme::CALL),
        "block" | "loop" | "if" | "else" | "end" | "br" | "br_if" | "br_table" | "return"
        | "unreachable" => Style::new().magenta().bold(),
        _ if name.starts_with('(') => Style::new().bold(),
        _ => Style::new(),
    };
    // What the printer notes about a block, such as `;; label = @1`.
    let (operand, note) = match code[word..].find([';', '(']) {
        Some(at) if !name.starts_with('(') && code[word + at..].contains(';') => {
            code[word..].split_at(at)
        }
        _ => (&code[word..], ""),
    };
    let number = name.ends_with(".const");
    vec![
        Span::from(&code[..indent]),
        Span::styled(name, style),
        Span::styled(
            operand,
            if number {
                Style::new().fg(theme::NUMBER)
            } else {
                Style::new()
            },
        ),
        Span::from(note).dim(),
        Span::styled(comment, Style::new().yellow()),
    ]
}

/// Fade everything on screen but `status`, so that a box over it stands out.
fn recede(buffer: &mut Buffer, status: Rect) {
    let width = usize::from(buffer.area.width.max(1));
    for (i, cell) in buffer.content.iter_mut().enumerate() {
        if i / width != usize::from(status.y - buffer.area.y) {
            (cell.fg, cell.bg) = (theme::BORDER, Color::Reset);
            cell.modifier = Modifier::empty();
        }
    }
}

/// Make room for a box, with a margin that keeps the code off its border.
pub fn clear_around(frame: &mut Frame, area: Rect) {
    let wider = Rect {
        x: area.x.saturating_sub(1),
        width: area.width + 2,
        ..area
    };
    frame.render_widget(Clear, wider.intersection(frame.area()));
}

/// A box in the middle of the screen, as its area and its frame.
fn boxed(screen: Rect, popup: &Popup, width: u16, rows: usize) -> (Rect, Block<'static>) {
    let width = width.min(screen.width);
    let rows = rows.min(usize::from(screen.height)) as u16;
    let height = (rows + 2).min(screen.height);
    let area = Rect {
        x: (screen.width - width) / 2,
        y: (screen.height - height) / 2,
        width,
        height,
    };
    let block = Block::bordered()
        .border_style(Style::new().cyan())
        .title(Line::from(format!(" {} ", popup.title)).bold());
    (area, block)
}

fn draw_choices(frame: &mut Frame, popup: &mut Popup) {
    let screen = frame.area();
    let width = if popup.findings.is_empty() {
        let longest = popup.rows.iter().map(Line::width).max().unwrap_or(0);
        // Borders and a margin on both sides.
        (longest.max(popup.title.width() + 2) + 4).clamp(70, 120) as u16
    } else {
        140
    };
    let (area, mut block) = boxed(screen, popup, width, popup.rows.len());
    let inner = block.inner(area);
    let rows = usize::from(inner.height);
    let top = (popup.selected + 1).saturating_sub(rows);
    (popup.area, popup.top) = (area, top);
    let inside = usize::from(inner.width);
    let who = findings::who_width(&popup.findings, inside);
    let mut styles = Vec::with_capacity(rows);
    let lines: Vec<Line> = (popup.rows.iter().enumerate())
        .skip(top)
        .take(rows)
        .map(|(i, row)| {
            styles.push(if i == popup.selected {
                cursor_style(true)
            } else {
                Style::new()
            });
            if let Some(finding) = popup.findings.get(i) {
                return findings::row(finding, inside, who);
            }
            let mut spans = vec![Span::from(" ")];
            if row.width() + 2 > inside {
                slice(&row.spans, 0..inside.saturating_sub(3), &mut spans);
                spans.push(Span::from("…").dim());
            } else {
                spans.extend(row.spans.iter().cloned());
            }
            Line::from(spans)
        })
        .collect();
    block = block.title_bottom(page::hints(&[
        ("j k", "move"),
        ("Enter", "open"),
        ("Esc", "close"),
    ]));
    let note = if popup.rows.len() > rows {
        format!(" {} of {} ", popup.selected + 1, popup.rows.len())
    } else if !popup.sources.is_empty() {
        " or :load and a file, an address or a link ".into()
    } else {
        String::new()
    };
    // The keys take 37 columns on the same border.
    if !note.is_empty() && note.width() + 40 <= inside {
        block = block.title_bottom(Line::from(note).reset().dim().right_aligned());
    }
    clear_around(frame, area);
    frame.render_widget(block, area);
    draw_rows(frame, inner, lines, &styles);
}

fn draw_popup(frame: &mut Frame, popup: &mut Popup) {
    let screen = frame.area();
    if !popup.rows.is_empty() {
        return draw_choices(frame, popup);
    }
    if popup.help {
        return help::draw(frame, popup);
    }
    let width = match (&popup.finding, popup.page.wide) {
        (Some(_), _) => 110,
        (None, true) => 104,
        (None, false) => 84,
    };
    let inside = usize::from(width.min(screen.width).saturating_sub(2));
    let lines = match &popup.finding {
        // Laid out to fit, with a margin on both sides.
        Some(finding) => {
            let lines = findings::detail(finding, inside.saturating_sub(2));
            let indent = |mut line: Line<'static>| {
                line.spans.insert(0, Span::from(" "));
                line
            };
            lines.into_iter().map(indent).collect()
        }
        None => popup.page.lines(inside),
    };
    let (area, block) = boxed(screen, popup, width, lines.len());
    let hidden = (lines.len() as u16 + 2).saturating_sub(area.height);
    popup.scroll = popup.scroll.min(hidden);
    popup.area = area;
    let block = block.title_bottom(closing_hints(hidden));
    clear_around(frame, area);
    let text = Paragraph::new(lines).scroll((popup.scroll, 0));
    frame.render_widget(text.block(block), area);
}

/// The keys of a box of text that has this many rows out of sight.
pub fn closing_hints(hidden: u16) -> Line<'static> {
    page::hints(if hidden > 0 {
        &[("j k", "scroll"), ("any other key", "close")]
    } else {
        &[("any key", "close")]
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(text: &str, width: usize, max_rows: usize) -> Vec<String> {
        let wrapped = wrap(text, width, max_rows, CODE_BREAKS);
        let take = |r: Range<usize>| text.chars().skip(r.start).take(r.len()).collect();
        wrapped.rows.into_iter().map(take).collect()
    }

    #[test]
    fn lines_break_after_a_separator_and_keep_every_character() {
        assert_eq!(rows("short", 10, 9), ["short"]);
        assert_eq!(rows("  call(one, two)", 12, 9), ["  call(one, ", "two)"]);
        assert_eq!(rows("a.b(), ccc().d()", 11, 9), ["a.b(), ", "ccc().d()"]);
        assert_eq!(rows("abcdefghij", 6, 9), ["abcdef", "ghij"]);
        for width in 0..20 {
            let text = "    let x = f(a, b).unwrap();";
            assert_eq!(rows(text, width, 99).concat(), text, "width {width}");
        }
    }

    #[test]
    fn a_very_long_line_is_cut() {
        let long = "x".repeat(1000);
        assert_eq!(wrap(&long, 10, 3, CODE_BREAKS).rows.len(), 3);
        assert!(wrap(&long, 10, 3, CODE_BREAKS).cut);
    }

    #[test]
    fn wide_characters_take_two_columns_of_a_row() {
        // Ten columns hold five of these, not ten.
        let text = "代币余额不足代币余额不足";
        let wrapped = rows(text, 10, 9);
        assert_eq!(wrapped, ["代币余额不", "足代币余", "额不足"]);
        assert_eq!(wrapped.concat(), text);
        // A row always takes a character, however narrow it is.
        assert_eq!(rows("代币", 1, 9).concat(), "代币");
    }
}
