//! Matches Rust lines to bytecode lines.
//!
//! The decompiler does not record which instructions a Rust line came from, so
//! this lines up what both sides show: the host calls (storage, auth, events,
//! errors) of an exported function, in order. A call is linked to a place only
//! if every best way of lining the two up puts it there. Otherwise all the
//! places it could be are kept as candidates, and shown as such.

use super::rust_doc::RustDoc;
use super::wat_doc::WatDoc;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Durability {
    Temporary,
    Persistent,
    Instance,
}

/// A host call, with what is known about its arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Anchor {
    pub call: String,
    pub durability: Option<Durability>,
    pub error_code: Option<u32>,
}

impl Anchor {
    /// Whether the two can be the same call. An argument that only one side
    /// shows does not count against it.
    fn fits(&self, other: &Anchor) -> bool {
        fn agree<T: PartialEq>(a: Option<T>, b: Option<T>) -> bool {
            a.is_none() || b.is_none() || a == b
        }
        self.call == other.call
            && agree(self.durability, other.durability)
            && agree(self.error_code, other.error_code)
    }
}

/// Where a line's code is on the other side.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Target {
    pub lines: BTreeSet<usize>,
    /// Every line here is a match, rather than one of them.
    pub certain: bool,
}

#[derive(Debug, Default)]
pub struct Links {
    pub from_rust: HashMap<usize, Target>,
    pub from_wat: HashMap<usize, Target>,
}

impl Links {
    pub fn new(rust: &RustDoc, wat: &WatDoc) -> Self {
        let mut links = Links::default();
        for f in &rust.functions {
            let Some(anchors) = wat
                .exports
                .iter()
                .find(|e| e.name == f.name)
                .and_then(|e| e.anchors.as_ref())
            else {
                continue;
            };
            let left: Vec<&Anchor> = f.anchors.iter().map(|a| &a.anchor).collect();
            let right: Vec<(&Anchor, usize)> =
                anchors.iter().map(|a| (&a.anchor, a.line)).collect();
            for (found, call) in align(&left, &right).into_iter().zip(&f.anchors) {
                if found.lines.is_empty() {
                    continue;
                }
                for line in call.lines.clone() {
                    add(&mut links.from_rust, line, &found.lines, found.certain);
                }
                // The call itself is on the statement's last lines, but the
                // statement is what a reader looks for.
                let start = BTreeSet::from([call.lines.start]);
                for line in &found.lines {
                    add(&mut links.from_wat, *line, &start, found.certain);
                }
            }
        }
        links
    }
}

/// A certain match replaces candidates, and is not weakened by later ones.
fn add(map: &mut HashMap<usize, Target>, from: usize, to: &BTreeSet<usize>, certain: bool) {
    let target = map.entry(from).or_default();
    if certain && !target.certain {
        target.lines.clear();
        target.certain = true;
    }
    if certain == target.certain {
        target.lines.extend(to);
    }
}

/// For each call on the left, the lines on the right that it takes in some
/// longest common sequence of the two. It is certain when there is one such
/// line and no longest sequence leaves the call out.
fn align(left: &[&Anchor], right: &[(&Anchor, usize)]) -> Vec<Target> {
    let (n, m) = (left.len(), right.len());
    let fits = |i: usize, j: usize| left[i].fits(right[j].0);
    let width = m + 1;
    // before[i][j]: longest sequence of left[..i] and right[..j].
    // after[i][j]: longest sequence of left[i..] and right[j..].
    let mut before = vec![0u32; (n + 1) * width];
    let mut after = vec![0u32; (n + 1) * width];
    for i in 1..=n {
        for j in 1..=m {
            before[i * width + j] = if fits(i - 1, j - 1) {
                before[(i - 1) * width + j - 1] + 1
            } else {
                0
            }
            .max(before[(i - 1) * width + j])
            .max(before[i * width + j - 1]);
        }
    }
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            after[i * width + j] = if fits(i, j) {
                after[(i + 1) * width + j + 1] + 1
            } else {
                0
            }
            .max(after[(i + 1) * width + j])
            .max(after[i * width + j + 1]);
        }
    }
    let best = before[n * width + m];
    (0..n)
        .map(|i| {
            let lines: BTreeSet<usize> = (0..m)
                .filter(|&j| {
                    fits(i, j) && before[i * width + j] + 1 + after[(i + 1) * width + j + 1] == best
                })
                .map(|j| right[j].1)
                .collect();
            let skippable =
                (0..=m).any(|j| before[i * width + j] + after[(i + 1) * width + j] == best);
            Target {
                certain: lines.len() == 1 && !skippable,
                lines,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(name: &str) -> Anchor {
        Anchor {
            call: name.to_string(),
            durability: None,
            error_code: None,
        }
    }

    fn run(left: &[Anchor], right: &[Anchor]) -> Vec<(Vec<usize>, bool)> {
        let left: Vec<&Anchor> = left.iter().collect();
        let right: Vec<_> = right.iter().enumerate().map(|(n, a)| (a, n)).collect();
        align(&left, &right)
            .into_iter()
            .map(|t| (t.lines.into_iter().collect(), t.certain))
            .collect()
    }

    #[test]
    fn a_call_with_one_possible_place_is_certain() {
        let found = run(
            &[call("auth"), call("put")],
            &[call("has"), call("auth"), call("get"), call("put")],
        );
        assert_eq!(found, [(vec![1], true), (vec![3], true)]);
    }

    #[test]
    fn a_call_with_two_possible_places_lists_both() {
        assert_eq!(
            run(&[call("get")], &[call("get"), call("get")]),
            [(vec![0, 1], false)]
        );
        // The Rust side has one more than the bytecode: either may be the one.
        assert_eq!(
            run(&[call("get"), call("get")], &[call("get")]),
            [(vec![0], false), (vec![0], false)]
        );
    }

    #[test]
    fn known_arguments_rule_places_out() {
        let with = |d| Anchor {
            durability: d,
            ..call("get")
        };
        let found = run(
            &[with(Some(Durability::Instance))],
            &[
                with(Some(Durability::Persistent)),
                with(Some(Durability::Instance)),
            ],
        );
        assert_eq!(found, [(vec![1], true)]);
    }

    #[test]
    fn a_call_missing_from_the_bytecode_has_no_place() {
        assert_eq!(run(&[call("call")], &[call("get")]), [(vec![], false)]);
    }
}
