//! Finds the places in the code that a text names, such as "Rust line 12" or
//! "function 68", so that they can be opened from it.

use std::ops::Range;

/// Something in the chat that can be opened. Lines are counted from 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mention {
    Rust(usize),
    Wat(usize),
    /// An exported function.
    Function(String),
    /// A function by its index in the bytecode.
    WatFunction(u32),
    /// A question to put in the input.
    Question(String),
    /// Show or fold the steps an agent took.
    Steps,
}

impl Mention {
    pub fn is_code(&self) -> bool {
        !matches!(self, Mention::Question(_) | Mention::Steps)
    }
}

/// The places named in `text`, with the characters that name each. A line
/// belongs to the side named last before it, or right after it, or else to the
/// Rust.
pub fn find(text: &[char]) -> Vec<(Range<usize>, Mention)> {
    let mut found = Vec::new();
    let mut bytecode = false;
    // Where the name of a side starts, while nothing but a space follows it.
    let mut side: Option<usize> = None;
    let mut at = 0;
    while at < text.len() {
        let end = at + text[at..].iter().take_while(|c| is_word(**c)).count();
        if end == at {
            if text[at] != ' ' {
                side = None;
            }
            at += 1;
            continue;
        }
        let word: String = text[at..end]
            .iter()
            .flat_map(|c| c.to_lowercase())
            .collect();
        let (start, from) = (side.take().unwrap_or(at), end + spaces(&text[end..]));
        let numbers = match word.as_str() {
            "rust" | "bytecode" => {
                bytecode = word == "bytecode";
                side = Some(at);
                numbers(text, from)
            }
            "line" | "lines" | "function" | "functions" => numbers(text, from),
            // As in L12: with a capital, and not as part of an address.
            _ => match word.strip_prefix('l').map(str::parse) {
                Some(Ok(line)) if text[at] == 'L' && !after_mark(text, at) => {
                    vec![(at..end, line)]
                }
                _ => Vec::new(),
            },
        };
        let Some((last, _)) = numbers.last() else {
            at = end;
            continue;
        };
        (at, side) = (last.end, None);
        let after: String = text[at..].iter().take(20).collect();
        let after = after.to_lowercase();
        let after = [" of the ", " in the ", " of ", " in ", " ("]
            .iter()
            .find_map(|joint| after.strip_prefix(joint));
        let bytecode = match after {
            Some(after) if after.starts_with("bytecode") => true,
            Some(after) if after.starts_with("rust") => false,
            _ => bytecode,
        };
        for (i, (range, number)) in numbers.into_iter().enumerate() {
            let mention = match number.checked_sub(1) {
                _ if word.starts_with("function") => Mention::WatFunction(number),
                Some(line) if bytecode => Mention::Wat(line as usize),
                Some(line) => Mention::Rust(line as usize),
                None => continue,
            };
            let start = if i == 0 { start } else { range.start };
            found.push((start..range.end, mention));
        }
    }
    found
}

/// Whether what stands before `at` joins it to something else, as in
/// `lib.rs#L12` or `zk-L2`.
fn after_mark(text: &[char], at: usize) -> bool {
    at.checked_sub(1)
        .is_some_and(|before| matches!(text[before], '#' | '/' | '-' | '.' | ':'))
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn spaces(text: &[char]) -> usize {
    text.iter().take_while(|c| **c == ' ').count()
}

/// Read a list such as `12, 14-20 and 31`. A range counts as its start.
fn numbers(text: &[char], mut at: usize) -> Vec<(Range<usize>, u32)> {
    let mut found = Vec::new();
    while let Some((mut end, number)) = number(text, at) {
        for joint in ["-", "–", "—", " to ", " - ", " – "] {
            if let Some((last, _)) = skip(text, end, joint).and_then(|at| self::number(text, at)) {
                end = last;
                break;
            }
        }
        found.push((at..end, number));
        let joints = [", and ", ", ", ",", " and ", " or ", " & "];
        match joints.iter().find_map(|joint| skip(text, end, joint)) {
            Some(next) => at = next,
            None => break,
        }
    }
    found
}

fn skip(text: &[char], at: usize, joint: &str) -> Option<usize> {
    let end = at + joint.chars().count();
    (text.get(at..end)?.iter().copied().eq(joint.chars())).then_some(end)
}

/// The whole number that starts here, unless it is part of something else.
fn number(text: &[char], at: usize) -> Option<(usize, u32)> {
    let end = at + text[at..].iter().take_while(|c| c.is_ascii_digit()).count();
    let fraction =
        text.get(end) == Some(&'.') && text.get(end + 1).is_some_and(char::is_ascii_digit);
    if fraction || text.get(end).is_some_and(|c| is_word(*c)) {
        return None;
    }
    let digits: String = text[at..end].iter().collect();
    Some((end, digits.parse().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn places_are_found_in_prose() {
        let find = |text: &str| -> Vec<(String, Mention)> {
            let chars: Vec<char> = text.chars().collect();
            let found = find(&chars).into_iter();
            found
                .map(|(range, place)| (chars[range].iter().collect(), place))
                .collect()
        };
        let named = |text: &str, place| (text.to_string(), place);
        assert_eq!(
            find("Zé: Rust lines 12-14, 20 and 31; then line 40 (bytecode) or L7."),
            [
                named("Rust lines 12-14", Mention::Rust(11)),
                named("20", Mention::Rust(19)),
                named("31", Mention::Rust(30)),
                named("line 40", Mention::Wat(39)),
                named("L7", Mention::Wat(6)),
            ]
        );
        assert_eq!(
            find("The bytecode calls function 68 at line 2151, bytecode 9"),
            [
                named("function 68", Mention::WatFunction(68)),
                named("line 2151", Mention::Wat(2150)),
                named("bytecode 9", Mention::Wat(8)),
            ]
        );
        assert_eq!(
            find("Rust 1.85, 5 lines, line 0, online 3, lines, line 3x"),
            []
        );
        assert_eq!(find("line 99999999999999"), []);
    }

    #[test]
    fn an_address_or_a_word_is_not_a_place() {
        let text = "See https://github.com/a/b/blob/main/src/lib.rs#L120-L140, local l5 and zk-L2.";
        assert_eq!(find(&text.chars().collect::<Vec<_>>()), []);
        let found = find(&"It is at L12.".chars().collect::<Vec<_>>());
        assert_eq!(found, [(9..12, Mention::Rust(11))]);
    }
}
