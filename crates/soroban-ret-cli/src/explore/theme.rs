//! The explorer's colors. Everything is drawn with the terminal's 16 colors,
//! each of which has one meaning here, and `Theme::paint` then puts the colors
//! of a theme in their place. A terminal's own shades are made to look good
//! together, and many are hard to read as text.

use ratatui::buffer::{Buffer, Cell};
use ratatui::crossterm::style::available_color_count;
use ratatui::style::{Color, Modifier};
use serde::{Deserialize, Serialize};
use terminal_colorsaurus::{QueryOptions, ThemeMode, theme_mode};

// The other colors, by their use: magenta for keywords, cyan for types and
// what is in focus, green for text and success, yellow for notes, red for
// problems, and dim for what matters less.
pub const NUMBER: Color = Color::LightYellow;
pub const CALL: Color = Color::Blue;
pub const BORDER: Color = Color::DarkGray;

// Backgrounds.
/// The line that keys act on.
pub const CURSOR: Color = Color::Blue;
/// Code that matches it.
pub const LINKED: Color = Color::Green;
/// Code that could match it.
pub const MAYBE: Color = Color::DarkGray;
/// A key to press.
pub const KEY: Color = Color::Gray;

/// What the user chose with `:colors`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Choice {
    /// Dark or light, like the terminal's background.
    #[default]
    Auto,
    Dark,
    Light,
    Terminal,
}

pub const CHOICES: [(&str, Choice); 4] = [
    ("auto", Choice::Auto),
    ("dark", Choice::Dark),
    ("light", Choice::Light),
    ("terminal", Choice::Terminal),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Theme {
    Dark,
    Light,
    /// The terminal's own colors.
    Terminal,
}

#[derive(Debug)]
struct Palette {
    text: u32,
    /// Line numbers, comments and hints.
    muted: u32,
    border: u32,
    keyword: u32,
    accent: u32,
    string: u32,
    number: u32,
    call: u32,
    note: u32,
    bad: u32,
    // Backgrounds.
    cursor: u32,
    linked: u32,
    maybe: u32,
    key: u32,
}

const DARK: Palette = Palette {
    text: 0xe8eaed,
    muted: 0xaab2bd,
    border: 0x7b8594,
    keyword: 0xd7a6ff,
    accent: 0x6fdcd0,
    string: 0xa8dd86,
    number: 0xffb86c,
    call: 0x82c7ff,
    note: 0xf2d675,
    bad: 0xff9494,
    cursor: 0x2f3b4e,
    linked: 0x274842,
    maybe: 0x2b3135,
    key: 0x3c4554,
};

const LIGHT: Palette = Palette {
    text: 0x1c2128,
    muted: 0x505a66,
    border: 0x78818c,
    keyword: 0x6a2bbd,
    accent: 0x0a615a,
    string: 0x1a642a,
    number: 0x8f4400,
    call: 0x0a50a8,
    note: 0x735000,
    bad: 0xb0211a,
    cursor: 0xd3e2f8,
    linked: 0xcfeadd,
    maybe: 0xeceff2,
    key: 0xd5dae1,
};

impl Theme {
    /// The theme that suits this terminal. This asks the terminal for its
    /// background, so it has to come before anything else reads its input.
    pub fn detect() -> Theme {
        let term = std::env::var("TERM").unwrap_or_default();
        // These may leave out how many colors they have, as over SSH.
        let known = ["256color", "ghostty", "kitty", "alacritty", "wezterm"];
        if available_color_count() < 256 && !known.iter().any(|name| term.contains(name)) {
            return Theme::Terminal;
        }
        match theme_mode(QueryOptions::default()) {
            Ok(ThemeMode::Dark) => Theme::Dark,
            Ok(ThemeMode::Light) => Theme::Light,
            // A theme for the wrong background would be worse.
            Err(_) => Theme::Terminal,
        }
    }

    pub fn chosen(choice: Choice, detected: Theme) -> Theme {
        // Without colors, the current line is told by being reversed.
        if std::env::var_os("NO_COLOR").is_some_and(|value| !value.is_empty()) {
            return Theme::Terminal;
        }
        match choice {
            Choice::Auto => detected,
            Choice::Dark => Theme::Dark,
            Choice::Light => Theme::Light,
            Choice::Terminal => Theme::Terminal,
        }
    }

    pub fn paint(self, buffer: &mut Buffer) {
        let palette = match self {
            Theme::Dark => &DARK,
            Theme::Light => &LIGHT,
            Theme::Terminal => return buffer.content.iter_mut().for_each(plain),
        };
        let exact = available_color_count() > 256;
        for cell in &mut buffer.content {
            palette.paint(cell, exact);
        }
    }
}

impl Palette {
    fn paint(&self, cell: &mut Cell, exact: bool) {
        let color = |rgb: u32| {
            if exact {
                Color::from_u32(rgb)
            } else {
                Color::Indexed(nearest(rgb))
            }
        };
        let dim = cell.modifier.contains(Modifier::DIM);
        cell.modifier.remove(Modifier::DIM);
        cell.fg = color(match cell.fg {
            Color::Reset if dim => self.muted,
            Color::Magenta => self.keyword,
            Color::Cyan => self.accent,
            Color::Green => self.string,
            NUMBER => self.number,
            CALL => self.call,
            Color::Yellow => self.note,
            Color::Red => self.bad,
            BORDER => self.border,
            _ => self.text,
        });
        cell.bg = match cell.bg {
            CURSOR => color(self.cursor),
            LINKED => color(self.linked),
            MAYBE => color(self.maybe),
            KEY => color(self.key),
            _ => return,
        };
    }
}

/// Show with the terminal's own colors what they can show.
fn plain(cell: &mut Cell) {
    match cell.fg {
        NUMBER => cell.fg = Color::Yellow,
        CALL => cell.fg = Color::Cyan,
        BORDER => {
            cell.fg = Color::Reset;
            cell.modifier.insert(Modifier::DIM);
        }
        _ => {}
    }
    let mark = match cell.bg {
        CURSOR | KEY => Modifier::REVERSED,
        LINKED => Modifier::REVERSED | Modifier::BOLD,
        MAYBE => Modifier::UNDERLINED,
        _ => return,
    };
    cell.bg = Color::Reset;
    if mark.contains(Modifier::REVERSED) {
        // One solid bar: reversed colors would break it up.
        cell.fg = Color::Reset;
        cell.modifier.remove(Modifier::DIM);
    }
    cell.modifier.insert(mark);
}

/// The closest of the 256 colors that most terminals have. The first 16 are
/// left out, because each terminal has its own.
fn nearest(rgb: u32) -> u8 {
    const LEVELS: [i32; 6] = [0, 95, 135, 175, 215, 255];
    let [_, r, g, b] = rgb.to_be_bytes().map(i32::from);
    let off = |c: [i32; 3]| (c[0] - r).pow(2) + (c[1] - g).pow(2) + (c[2] - b).pow(2);
    // The closest in the cube of 6 levels, and of the 24 grays.
    let steps = [r, g, b].map(|c| {
        (0..6)
            .rev()
            .find(|i| *i == 0 || c * 2 > LEVELS[i - 1] + LEVELS[*i])
    });
    let steps = steps.map(Option::unwrap_or_default);
    let gray = ((r + g + b) / 3 - 3).clamp(0, 239) / 10;
    if off([8 + 10 * gray; 3]) < off(steps.map(|i| LEVELS[i])) {
        232 + gray as u8
    } else {
        (16 + 36 * steps[0] + 6 * steps[1] + steps[2]) as u8
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn luminance(rgb: u32) -> f64 {
        let [_, r, g, b] = rgb.to_be_bytes().map(|c| {
            let c = f64::from(c) / 255.0;
            if c <= 0.04045 {
                c / 12.92
            } else {
                ((c + 0.055) / 1.055).powf(2.4)
            }
        });
        0.2126 * r + 0.7152 * g + 0.0722 * b
    }

    fn contrast(a: u32, b: u32) -> f64 {
        let (a, b) = (luminance(a) + 0.05, luminance(b) + 0.05);
        a.max(b) / a.min(b)
    }

    /// The color that a terminal with 256 colors shows.
    fn rounded(rgb: u32) -> u32 {
        let n = u32::from(nearest(rgb));
        let level = |i: u32| if i == 0 { 0 } else { 55 + 40 * i };
        let [r, g, b] = match n {
            232.. => [8 + 10 * (n - 232); 3],
            _ => [(n - 16) / 36, (n - 16) / 6 % 6, (n - 16) % 6].map(level),
        };
        r << 16 | g << 8 | b
    }

    #[test]
    fn every_color_can_be_read() {
        // Of some popular themes, the darkest and the least dark or light.
        let themes = [
            (DARK, [0x000000, 0x282c34, 0x002b36]),
            (LIGHT, [0xffffff, 0xfdf6e3, 0xfbf1c7]),
        ];
        for (p, backgrounds) in themes {
            let colors = [
                p.text, p.muted, p.keyword, p.accent, p.string, p.number, p.call, p.note, p.bad,
            ];
            let exact = |c| c;
            // 4.5 is what WCAG asks of text, and 7 is its stricter level.
            for (round, least, band_least) in
                [(exact as fn(u32) -> u32, 6.0, 4.5), (rounded, 4.5, 4.0)]
            {
                for color in colors.map(round) {
                    for background in backgrounds {
                        let found = contrast(color, background);
                        assert!(found > least, "{color:06x} on {background:06x}: {found}");
                    }
                    for band in [p.cursor, p.linked, p.maybe].map(round) {
                        let found = contrast(color, band);
                        assert!(found > band_least, "{color:06x} on {band:06x}: {found}");
                    }
                }
                assert!(contrast(round(p.text), round(p.key)) > 7.0);
                for background in backgrounds {
                    assert!(contrast(round(p.border), background) > 3.0);
                }
            }
        }
    }

    #[test]
    fn without_a_theme_the_current_line_is_one_reversed_bar() {
        let mut cell = Cell::new("x");
        (cell.fg, cell.bg) = (Color::Magenta, CURSOR);
        plain(&mut cell);
        assert_eq!((cell.fg, cell.bg), (Color::Reset, Color::Reset));
        assert_eq!(cell.modifier, Modifier::REVERSED);
    }
}
