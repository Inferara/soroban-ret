//! The storage map: every entry in the middle, with the code that writes the
//! chosen one on its left and the code that reads it on its right.

use super::findings::clip;
use super::link::Durability;
use super::storage::{self, Access, Use};
use super::{page, theme, ui};
use ratatui::Frame;
use ratatui::buffer::Buffer;
use ratatui::crossterm::event::KeyCode;
use ratatui::layout::{Position, Rect};
use ratatui::style::{Color, Style, Stylize};
use ratatui::text::Line;
use ratatui::widgets::Block;

/// A function that uses an entry, and the lines where it does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Site {
    pub function: String,
    pub lines: Vec<usize>,
    pub access: Access,
}

impl Site {
    fn label(&self) -> String {
        let function = if self.function.is_empty() {
            "outside a function"
        } else {
            &self.function
        };
        let deletes = if self.access == Access::Delete {
            " (deletes)"
        } else {
            ""
        };
        let first = self.lines[0] + 1;
        match self.lines[..] {
            [_] => format!("{function}, line {first}{deletes}"),
            [_, second] => format!("{function}, lines {first} and {}{deletes}", second + 1),
            _ => format!(
                "{function}, {} places from line {first}{deletes}",
                self.lines.len()
            ),
        }
    }
}

pub struct Entry {
    pub key: String,
    pub kind: Durability,
    /// Writes, then deletions.
    pub writers: Vec<Site>,
    pub readers: Vec<Site>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Column {
    Writers,
    Entries,
    Readers,
}

/// What a key did to the map.
pub enum Outcome {
    Stay,
    Close,
    /// Go to this line of the Rust.
    Open(usize),
}

pub struct Map {
    pub entries: Vec<Entry>,
    pub selected: usize,
    pub column: Column,
    /// Which writer or reader is chosen, in a side column.
    pub site: usize,
    /// The first row of entries on screen.
    top: usize,
    /// Where it was drawn, border included.
    pub area: Rect,
    /// What a click does, by where it lands.
    hits: Vec<(Rect, Hit)>,
}

#[derive(Clone, Copy)]
enum Hit {
    Entry(usize),
    Site(Column, usize),
}

/// A row of the middle column.
enum Row {
    Heading(Durability),
    Entry(usize),
    Blank,
}

const KINDS: [Durability; 3] = [
    Durability::Instance,
    Durability::Persistent,
    Durability::Temporary,
];

pub fn kind_color(kind: Durability) -> Color {
    match kind {
        Durability::Instance => Color::Cyan,
        Durability::Persistent => Color::Green,
        Durability::Temporary => Color::Yellow,
    }
}

fn kind_note(kind: Durability) -> &'static str {
    match kind {
        Durability::Instance => "kept with the contract itself",
        Durability::Persistent => "kept until it is removed",
        Durability::Temporary => "gone after a while by itself",
    }
}

pub const WRITE: Color = Color::Magenta;
const READ: Color = theme::CALL;

impl Map {
    /// `uses` come sorted by key, with keys without a name last.
    pub fn new(uses: &[Use]) -> Map {
        let mut entries: Vec<Entry> = Vec::new();
        for kind in KINDS {
            for u in uses.iter().filter(|u| u.kind == kind) {
                let entry = match entries.last_mut() {
                    Some(last) if last.kind == kind && last.key == u.key => last,
                    _ => {
                        entries.push(Entry {
                            key: u.key.clone(),
                            kind,
                            writers: Vec::new(),
                            readers: Vec::new(),
                        });
                        entries.last_mut().expect("just pushed")
                    }
                };
                let sites = if u.access == Access::Read {
                    &mut entry.readers
                } else {
                    &mut entry.writers
                };
                match sites.last_mut() {
                    Some(last) if last.function == u.function && last.access == u.access => {
                        last.lines.push(u.line);
                    }
                    _ => sites.push(Site {
                        function: u.function.clone(),
                        lines: vec![u.line],
                        access: u.access,
                    }),
                }
            }
        }
        Map {
            entries,
            selected: 0,
            column: Column::Entries,
            site: 0,
            top: 0,
            area: Rect::default(),
            hits: Vec::new(),
        }
    }

    fn sites(&self, column: Column) -> &[Site] {
        let entry = &self.entries[self.selected];
        match column {
            Column::Writers => &entry.writers,
            Column::Readers => &entry.readers,
            Column::Entries => &[],
        }
    }

    fn rows(&self) -> Vec<Row> {
        let mut rows = Vec::new();
        for kind in KINDS {
            let mut of_kind = (self.entries.iter().enumerate()).filter(|(_, e)| e.kind == kind);
            let Some((first, _)) = of_kind.next() else {
                continue;
            };
            if !rows.is_empty() {
                rows.push(Row::Blank);
            }
            rows.push(Row::Heading(kind));
            rows.push(Row::Entry(first));
            rows.extend(of_kind.map(|(i, _)| Row::Entry(i)));
        }
        rows
    }

    fn go(&mut self, column: Column) {
        if column == Column::Entries || !self.sites(column).is_empty() {
            (self.column, self.site) = (column, 0);
        }
    }

    fn step(&mut self, by: isize) {
        let (at, len) = match self.column {
            Column::Entries => (&mut self.selected, self.entries.len()),
            column => {
                let len = self.sites(column).len();
                (&mut self.site, len)
            }
        };
        *at = at.saturating_add_signed(by).min(len.saturating_sub(1));
    }

    pub fn key(&mut self, code: KeyCode) -> Outcome {
        match code {
            KeyCode::Down | KeyCode::Char('j') => self.step(1),
            KeyCode::Up | KeyCode::Char('k') => self.step(-1),
            KeyCode::PageDown | KeyCode::Char(' ') => self.step(10),
            KeyCode::PageUp => self.step(-10),
            KeyCode::Home | KeyCode::Char('g') => self.step(isize::MIN),
            KeyCode::End | KeyCode::Char('G') => self.step(isize::MAX),
            KeyCode::Left | KeyCode::Char('h') => match self.column {
                Column::Readers => self.go(Column::Entries),
                _ => self.go(Column::Writers),
            },
            KeyCode::Right | KeyCode::Char('l') => match self.column {
                Column::Writers => self.go(Column::Entries),
                _ => self.go(Column::Readers),
            },
            KeyCode::Tab => {
                let next = match self.column {
                    Column::Entries => [Column::Readers, Column::Writers],
                    Column::Readers => [Column::Writers, Column::Entries],
                    Column::Writers => [Column::Entries, Column::Entries],
                };
                let open = |c: &Column| *c == Column::Entries || !self.sites(*c).is_empty();
                let to = next.into_iter().find(open).unwrap_or(Column::Entries);
                self.go(to);
            }
            KeyCode::Enter => {
                let entry = &self.entries[self.selected];
                let site = match self.column {
                    Column::Entries => entry.writers.first().or(entry.readers.first()),
                    column => self.sites(column).get(self.site),
                };
                return site.map_or(Outcome::Stay, |s| Outcome::Open(s.lines[0]));
            }
            KeyCode::Esc | KeyCode::Char('q' | 's') => return Outcome::Close,
            _ => {}
        }
        Outcome::Stay
    }

    /// A click on an entry chooses it, one on a writer or reader goes to its
    /// line, and one outside closes.
    pub fn click(&mut self, at: Position) -> Outcome {
        if !self.area.contains(at) {
            return Outcome::Close;
        }
        let hit = self.hits.iter().find(|(area, _)| area.contains(at));
        match hit.map(|(_, hit)| *hit) {
            Some(Hit::Entry(i)) => {
                (self.selected, self.column, self.site) = (i, Column::Entries, 0);
                Outcome::Stay
            }
            Some(Hit::Site(column, i)) => {
                (self.column, self.site) = (column, i);
                self.key(KeyCode::Enter)
            }
            None => Outcome::Stay,
        }
    }

    /// What the chosen entry is, in a sentence.
    pub fn sentence(&self) -> String {
        let entry = &self.entries[self.selected];
        let places = |n: usize| match n {
            1 => "1 place".to_string(),
            n => format!("{n} places"),
        };
        let count = |sites: &[Site], access: Access| -> usize {
            (sites.iter().filter(|s| s.access == access))
                .map(|s| s.lines.len())
                .sum()
        };
        let deleted = count(&entry.writers, Access::Delete);
        let written = count(&entry.writers, Access::Write);
        let read = count(&entry.readers, Access::Read);
        let mut parts = Vec::new();
        if written > 0 {
            parts.push(format!("written in {}", places(written)));
        }
        if deleted > 0 {
            parts.push(format!("deleted in {}", places(deleted)));
        }
        if read > 0 {
            parts.push(format!("read in {}", places(read)));
        }
        let mut text = format!(
            "{}: {} storage, {}.",
            entry.key,
            storage::kind_name(entry.kind),
            parts.join(", ")
        );
        if written == 0 {
            text.push_str(" No write of it was found in the recovered Rust.");
        } else if read == 0 {
            text.push_str(" No read of it was found in the recovered Rust.");
        }
        text
    }
}

/// The line that joins the rows `from` to the row `to`, drawn down column `x`.
/// `inward_right` says which side the single row is on: true for the right.
fn join(buffer: &mut Buffer, x: u16, from: &[u16], to: u16, inward_right: bool, style: Style) {
    let (Some(&first), Some(&last)) = (from.iter().min(), from.iter().max()) else {
        return;
    };
    let (top, bottom) = (first.min(to), last.max(to));
    for y in top..=bottom {
        let (many, one) = (from.contains(&y), y == to);
        let (left, right) = if inward_right {
            (many, one)
        } else {
            (one, many)
        };
        let symbol = match (y > top, y < bottom, left, right) {
            (true, true, true, true) => "┼",
            (true, true, true, false) => "┤",
            (true, true, false, true) => "├",
            (true, true, false, false) => "│",
            (false, true, true, true) => "┬",
            (false, true, true, false) => "╮",
            (false, true, false, true) => "╭",
            (true, false, true, true) => "┴",
            (true, false, true, false) => "╯",
            (true, false, false, true) => "╰",
            (false, false, true, true) => "─",
            _ => " ",
        };
        buffer.set_string(x, y, symbol, style);
    }
}

fn dashes(buffer: &mut Buffer, columns: std::ops::Range<u16>, y: u16, style: Style) {
    for x in columns {
        buffer.set_string(x, y, "─", style);
    }
}

/// The rows of a side column: where the first one goes, and which sites show.
fn window(count: usize, height: usize, toward: usize, chosen: Option<usize>) -> (usize, usize) {
    if count <= height {
        let first = toward.saturating_sub(count / 2).min(height - count);
        return (first, 0);
    }
    let skip = chosen.map_or(0, |c| c.saturating_sub(height / 2).min(count - height));
    (0, skip)
}

pub fn draw(frame: &mut Frame, map: &mut Map, cursor: fn(bool) -> Style) {
    let screen = frame.area();
    let rows = map.rows();
    let most = (map.entries.iter())
        .map(|e| e.writers.len().max(e.readers.len()))
        .max()
        .unwrap_or(0);
    let longest_key = (map.entries.iter())
        .map(|e| e.key.chars().count())
        .max()
        .unwrap_or(0);
    let width = screen.width.min(150);
    let height = ((rows.len().max(most.min(24)) + 7) as u16).clamp(12, screen.height.max(12));
    let height = height.min(screen.height);
    let area = Rect {
        x: (screen.width - width) / 2,
        y: (screen.height - height) / 2,
        width,
        height,
    };
    map.area = area;
    map.hits.clear();
    let block = Block::bordered()
        .border_style(Style::new().cyan())
        .title(Line::from(" Storage map: what writes each entry, and what reads it ").bold())
        .title_bottom(page::hints(if width >= 96 {
            &[
                ("Up Down", "choose"),
                ("Left Right", "to the writers or readers"),
                ("Enter", "go to the code"),
                ("Esc", "close"),
            ]
        } else {
            &[("Arrows", "move"), ("Enter", "go"), ("Esc", "close")]
        }));
    let inner = block.inner(area);
    ui::clear_around(frame, area);
    frame.render_widget(block, area);
    if inner.width < 40 || inner.height < 7 {
        return;
    }
    let buffer = frame.buffer_mut();

    // Columns: writers, a gap for the lines, entries, a gap, readers.
    let longest = |column: fn(&Entry) -> &Vec<Site>| {
        (map.entries.iter())
            .flat_map(|e| column(e).iter())
            .map(|s| s.label().chars().count())
            .max()
            .unwrap_or(0)
    };
    let side = (inner.width / 4).max(12);
    let left = (longest(|e| &e.writers).max(22) as u16).min(side);
    let right = (longest(|e| &e.readers).max(22) as u16).min(side);
    const GAP: u16 = 7;
    let room = inner.width.saturating_sub(left + right + 2 * GAP + 2);
    // No wider than its longest line, so that the lines across stay short.
    let middle = room.min((longest_key.max(42) + 20) as u16);
    if middle < 16 {
        let note = "Make the window wider to see the map";
        buffer.set_string(
            inner.x + 1,
            inner.y + 1,
            clip(note, inner.width.into()),
            Style::new(),
        );
        return;
    }
    let left_x = inner.x + 1 + (room - middle) / 2;
    let middle_x = left_x + left + GAP;
    let right_x = middle_x + middle + GAP;
    let body = Rect {
        y: inner.y + 2,
        height: inner.height.saturating_sub(5),
        ..inner
    };
    let body_rows = usize::from(body.height);

    let title = Style::new().bold();
    let heading = format!("{:>1$}", "WRITTEN BY", usize::from(left));
    buffer.set_string(left_x, inner.y, heading, title.fg(WRITE));
    buffer.set_string(middle_x, inner.y, "ENTRY", title);
    buffer.set_string(right_x, inner.y, "READ BY", title.fg(READ));

    // The entries, scrolled to keep the chosen one in view.
    let chosen_row = (rows.iter())
        .position(|r| matches!(r, Row::Entry(i) if *i == map.selected))
        .unwrap_or(0);
    if chosen_row < map.top + 1 {
        map.top = chosen_row.saturating_sub(1);
    } else if chosen_row >= map.top + body_rows {
        map.top = chosen_row + 1 - body_rows;
    }
    map.top = map.top.min(rows.len().saturating_sub(body_rows));
    let target = body.y + (chosen_row - map.top) as u16;
    for (row, y) in rows.iter().skip(map.top).zip(body.y..body.bottom()) {
        match row {
            Row::Blank => {}
            Row::Heading(kind) => {
                let name = storage::kind_name(*kind).to_uppercase();
                let style = Style::new().fg(kind_color(*kind)).bold();
                buffer.set_string(middle_x, y, &name, style);
                let note = clip(
                    kind_note(*kind),
                    usize::from(middle).saturating_sub(name.len() + 2),
                );
                let x = middle_x + name.len() as u16 + 2;
                buffer.set_string(x, y, note, Style::new().dim());
            }
            Row::Entry(i) => {
                let entry = &map.entries[*i];
                let here = *i == map.selected;
                let line = Rect::new(middle_x, y, middle, 1);
                map.hits.push((line, Hit::Entry(*i)));
                if here {
                    buffer.set_style(line, cursor(map.column == Column::Entries));
                }
                buffer.set_string(middle_x, y, "▌", Style::new().fg(kind_color(entry.kind)));
                // How much it is used, as blocks: writes, then reads.
                let blocks = |sites: &[Site]| {
                    let places: usize = sites.iter().map(|s| s.lines.len()).sum();
                    "■".repeat(places.min(8))
                };
                let (w, r) = (blocks(&entry.writers), blocks(&entry.readers));
                let meter = (w.chars().count() + r.chars().count() + 1) as u16;
                // The name matters more than the blocks.
                let fits =
                    usize::from(middle) >= entry.key.chars().count() + usize::from(meter) + 5;
                let room = usize::from(middle.saturating_sub(if fits { meter + 4 } else { 3 }));
                let name = clip(&entry.key, room);
                let style = if here {
                    Style::new().bold()
                } else {
                    Style::new()
                };
                buffer.set_string(middle_x + 2, y, name, style);
                if fits {
                    let x = middle_x + middle - meter - 1;
                    buffer.set_string(x, y, &w, Style::new().fg(WRITE));
                    let x = x + w.chars().count() as u16 + 1;
                    buffer.set_string(x, y, &r, Style::new().fg(READ));
                }
            }
        }
    }

    // The chosen entry's writers and readers, joined to it.
    let entry = &map.entries[map.selected];
    for column in [Column::Writers, Column::Readers] {
        let writers = column == Column::Writers;
        let sites = if writers {
            &entry.writers
        } else {
            &entry.readers
        };
        let (x, width, color) = if writers {
            (left_x, left, WRITE)
        } else {
            (right_x, right, READ)
        };
        let line = Style::new().fg(color);
        if sites.is_empty() {
            let text = if writers {
                "no write found"
            } else {
                "no read found"
            };
            let text = clip(text, usize::from(width));
            let at = if writers {
                x + width - text.chars().count() as u16
            } else {
                x
            };
            buffer.set_string(at, target, text, Style::new().fg(Color::Yellow));
            continue;
        }
        let chosen = (map.column == column).then_some(map.site);
        let toward = usize::from(target - body.y);
        let (first, skip) = window(sites.len(), body_rows, toward, chosen);
        let mut ys = Vec::new();
        for (i, site) in sites.iter().enumerate().skip(skip).take(body_rows) {
            let y = body.y + (first + i - skip) as u16;
            ys.push(y);
            let label = clip(&site.label(), usize::from(width));
            let len = label.chars().count() as u16;
            let at = if writers { x + width - len } else { x };
            let area = Rect::new(at, y, len, 1);
            map.hits.push((area, Hit::Site(column, i)));
            let style = if site.access == Access::Delete {
                Style::new().fg(Color::Red)
            } else {
                Style::new()
            };
            buffer.set_string(at, y, label, style);
            if chosen == Some(i) {
                buffer.set_style(area, cursor(true));
            }
        }
        // The line: label, branch, trunk, and on to the entry.
        if writers {
            let trunk = x + width + 3;
            for &y in &ys {
                dashes(buffer, x + width + 1..trunk, y, line);
            }
            join(buffer, trunk, &ys, target, true, line);
            dashes(buffer, trunk + 1..middle_x - 2, target, line);
            buffer.set_string(middle_x - 2, target, "▶", line);
        } else {
            let trunk = right_x - 4;
            dashes(buffer, middle_x + middle + 1..trunk, target, line);
            join(buffer, trunk, &ys, target, false, line);
            for &y in &ys {
                dashes(buffer, trunk + 1..right_x - 2, y, line);
                buffer.set_string(right_x - 2, y, "▶", line);
            }
        }
        let hidden = sites.len().saturating_sub(body_rows);
        if hidden > 0 {
            let note = clip(&format!("{} in all", sites.len()), usize::from(width));
            let at = if writers {
                x + width - note.chars().count() as u16
            } else {
                x
            };
            buffer.set_string(at, inner.y + 1, note, Style::new().dim());
        }
    }

    let legend = inner.bottom() - 2;
    if middle >= 44 {
        buffer.set_string(middle_x, legend, "■", Style::new().fg(WRITE));
        buffer.set_string(
            middle_x + 2,
            legend,
            "a place that writes",
            Style::new().dim(),
        );
        buffer.set_string(middle_x + 24, legend, "■", Style::new().fg(READ));
        buffer.set_string(
            middle_x + 26,
            legend,
            "a place that reads",
            Style::new().dim(),
        );
    }
    let sentence = clip(&map.sentence(), usize::from(inner.width.saturating_sub(2)));
    buffer.set_string(inner.x + 1, inner.bottom() - 1, sentence, Style::new());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn used(key: &str, kind: Durability, access: Access, function: &str, line: usize) -> Use {
        Use {
            key: key.into(),
            kind,
            access,
            function: function.into(),
            line,
        }
    }

    fn map() -> Map {
        Map::new(&[
            used("Admin", Durability::Instance, Access::Write, "init", 3),
            used("Admin", Durability::Instance, Access::Read, "admin", 9),
            used("Admin", Durability::Instance, Access::Read, "admin", 11),
            used("Admin", Durability::Instance, Access::Read, "upgrade", 14),
            used(
                "Balance(..)",
                Durability::Persistent,
                Access::Write,
                "mint",
                20,
            ),
            used(
                "Balance(..)",
                Durability::Persistent,
                Access::Delete,
                "burn",
                25,
            ),
            used("Quote", Durability::Temporary, Access::Read, "price", 30),
        ])
    }

    #[test]
    fn entries_are_grouped_by_kind_with_writers_and_readers_apart() {
        let map = map();
        let keys: Vec<&str> = map.entries.iter().map(|e| e.key.as_str()).collect();
        assert_eq!(keys, ["Admin", "Balance(..)", "Quote"]);
        assert_eq!(map.entries[0].writers.len(), 1);
        assert_eq!(map.entries[0].readers.len(), 2);
        assert_eq!(map.entries[0].readers[0].label(), "admin, lines 10 and 12");
        assert_eq!(map.entries[1].writers.len(), 2);
        assert!(
            map.sentence()
                .starts_with("Admin: instance storage, written in 1 place, read in 3 places.")
        );
    }

    #[test]
    fn the_same_key_in_two_kinds_is_two_entries() {
        let map = Map::new(&[
            used("Key", Durability::Temporary, Access::Write, "a", 1),
            used("Key", Durability::Instance, Access::Read, "b", 2),
        ]);
        assert_eq!(map.entries.len(), 2);
        assert_eq!(map.entries[0].kind, Durability::Instance);
    }

    #[test]
    fn keys_move_between_entries_and_their_sites() {
        let mut map = map();
        // Enter on an entry goes to its first write.
        assert!(matches!(map.key(KeyCode::Enter), Outcome::Open(3)));
        map.key(KeyCode::Right);
        assert_eq!(map.column, Column::Readers);
        map.key(KeyCode::Down);
        assert!(matches!(map.key(KeyCode::Enter), Outcome::Open(14)));
        map.key(KeyCode::Down);
        assert_eq!(map.site, 1, "the last reader is as far as it goes");
        assert_eq!(map.sites(Column::Readers)[1].label(), "upgrade, line 15");
        map.key(KeyCode::Left);
        map.key(KeyCode::Left);
        assert_eq!((map.column, map.site), (Column::Writers, 0));
        map.key(KeyCode::Right);
        map.key(KeyCode::Char('G'));
        assert_eq!(map.selected, 2);
        // An entry that nothing writes has no writers to go to.
        map.key(KeyCode::Left);
        assert_eq!(map.column, Column::Entries);
        assert!(map.sentence().contains("No write of it was found"));
        assert!(matches!(map.key(KeyCode::Enter), Outcome::Open(30)));
        assert!(matches!(map.key(KeyCode::Esc), Outcome::Close));
    }

    #[test]
    fn a_side_column_longer_than_the_screen_follows_the_chosen_site() {
        assert_eq!(window(3, 10, 5, None), (4, 0));
        assert_eq!(window(3, 10, 9, None), (7, 0));
        assert_eq!(window(30, 10, 5, None), (0, 0));
        assert_eq!(window(30, 10, 5, Some(29)), (0, 20));
    }
}
