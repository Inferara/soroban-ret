//! The contract's bytecode as text (WAT), with the host calls each exported
//! function can reach.

use super::link::{Anchor, Durability};
use soroban_ret::WasmModule;
use std::collections::{BTreeSet, HashMap};
use std::ops::Range;
use std::sync::Arc;
use wasmparser::{Operator, Parser, Payload};

/// Stop following helpers past this many host calls in one export: helpers
/// that call helpers can otherwise multiply without end.
const MAX_ANCHORS: usize = 4000;
/// The same for the calls followed to find them: helpers that call each other
/// can be walked in endless orders without another host call.
const MAX_STEPS_EACH: usize = 50_000;
/// And for all exports together. Finding which exports use a function has as
/// many steps of its own.
const MAX_STEPS: usize = 2_000_000;
/// Helpers that call helpers this deep are not followed: the walk uses the
/// thread's stack.
const MAX_DEPTH: usize = 500;

/// A host call in the bytecode.
#[derive(Clone, Debug)]
pub struct WatAnchor {
    pub anchor: Anchor,
    pub line: usize,
}

#[derive(Debug)]
pub struct WatFn {
    pub index: u32,
    pub lines: Range<usize>,
    /// Exports that run this function, directly or through helpers.
    pub used_by: Vec<String>,
}

#[derive(Debug)]
pub struct WatExport {
    pub name: String,
    pub line: usize,
    /// Host calls in text order, helpers expanded where they are called.
    /// `None` when there are too many to match.
    pub anchors: Option<Vec<WatAnchor>>,
    /// The host calls it can reach through the table, where the function
    /// called is chosen while running: each kind of call once, in no order.
    /// One list for all exports, since a contract can have thousands of both.
    pub via_table: Arc<[Anchor]>,
    /// Whether it can call a function chosen while running that could not be
    /// followed, so that the calls here do not cover it.
    pub indirect: bool,
}

pub struct WatDoc {
    pub lines: Vec<String>,
    pub functions: Vec<WatFn>,
    pub exports: Vec<WatExport>,
    /// The contract's size in bytes.
    pub size: usize,
    /// Whether every export's calls were followed, so that `used_by` is
    /// complete.
    all_followed: bool,
}

enum Step {
    Host(WatAnchor),
    Call(u32),
    /// A call through the table: to a function chosen while running.
    Indirect,
}

impl WatDoc {
    pub fn new(wasm: &[u8]) -> Result<Self, String> {
        let module = WasmModule::parse(wasm)?;
        let mut text = String::new();
        let mut lines = Vec::new();
        let mut line_at = HashMap::new();
        for (offset, line) in wasmprinter::Config::new()
            .offsets_and_lines(wasm, &mut text)
            .map_err(|e| e.to_string())?
        {
            if let Some(offset) = offset {
                line_at.entry(offset).or_insert(lines.len());
            }
            lines.push(line.trim_end().to_string());
        }

        let mut functions: Vec<WatFn> = Vec::new();
        // Counted, not read from the line: a name before the index can hold
        // any text, such as another index.
        let mut indices = module.num_imported_functions..;
        for (n, line) in lines.iter().enumerate() {
            if line.starts_with("  (func ")
                && let Some(index) = indices.next()
            {
                let mut end = n + 1;
                // The printer indents a function's body deeper than its header
                // and closes it at the header's own indent.
                while end < lines.len() && lines[end].starts_with("    ") {
                    end += 1;
                }
                if lines.get(end).is_some_and(|l| l == "  )") {
                    end += 1;
                }
                functions.push(WatFn {
                    index,
                    lines: n..end,
                    used_by: Vec::new(),
                });
            }
        }

        let bodies = read_bodies(wasm, &module, &line_at, &mut lines)?;
        // Helpers that never reach the host add nothing to match, and skipping
        // them keeps the expansion below as small as its output.
        let calls_host = calls_host(&bodies);
        let table = read_table(wasm, &module);
        // What any call through the table can reach.
        let mut by_table = BTreeSet::new();
        for index in table.iter().flatten() {
            reach(*index, &bodies, &table, &mut by_table);
        }
        let hosts = |index: &u32| {
            let steps = bodies.get(index).into_iter().flatten();
            steps.filter_map(|step| match step {
                Step::Host(host) => Some(host.anchor.clone()),
                Step::Call(_) | Step::Indirect => None,
            })
        };
        let mut via_table: Vec<Anchor> = Vec::new();
        let mut listed = BTreeSet::new();
        for anchor in by_table.iter().flat_map(hosts) {
            if listed.insert((anchor.call.clone(), anchor.durability)) {
                via_table.push(Anchor {
                    error_code: None,
                    ..anchor
                });
            }
        }
        let via_table: Arc<[Anchor]> = via_table.into();
        let nothing: Arc<[Anchor]> = Vec::new().into();
        // Shared by all exports, since a contract can have thousands.
        let mut left = MAX_STEPS;
        let mut left_to_reach = MAX_STEPS;
        let mut all_followed = true;
        let mut exports = Vec::new();
        for export in module.exports.contract_functions() {
            // An export uses itself, even if its calls are not followed.
            let mut reached = BTreeSet::from([export.func_index]);
            let followed = left_to_reach > 0;
            if followed {
                reached.clear();
                reach(export.func_index, &bodies, &table, &mut reached);
                left_to_reach = left_to_reach.saturating_sub(reached.len());
            } else {
                all_followed = false;
            }
            for f in &mut functions {
                if reached.contains(&f.index) {
                    f.used_by.push(export.name.clone());
                }
            }
            let Some(line) = functions
                .iter()
                .find(|f| f.index == export.func_index)
                .map(|f| f.lines.start)
            else {
                continue;
            };
            let mut anchors = Vec::new();
            let most = left.min(MAX_STEPS_EACH);
            let mut steps = most;
            let complete = expand(
                export.func_index,
                &bodies,
                &calls_host,
                &mut Vec::new(),
                &mut steps,
                &mut anchors,
            );
            left -= most - steps;
            let indirect = |index: &u32| {
                let steps = bodies.get(index).into_iter().flatten();
                steps.into_iter().any(|step| matches!(step, Step::Indirect))
            };
            let indirect = !followed || reached.iter().any(indirect);
            exports.push(WatExport {
                name: export.name.clone(),
                line,
                anchors: complete.then_some(anchors),
                via_table: match (indirect, &table) {
                    (true, Some(_)) => via_table.clone(),
                    _ => nothing.clone(),
                },
                indirect: indirect && (!followed || table.is_none()),
            });
        }
        Ok(WatDoc {
            lines,
            functions,
            exports,
            size: wasm.len(),
            all_followed,
        })
    }

    /// Which exports use a function, in words.
    pub fn users(&self, function: &WatFn) -> String {
        let names = function.used_by.join(", ");
        match (names.as_str(), self.all_followed) {
            ("", true) => "not reached by a direct call".into(),
            ("", false) => "the contract has too many calls to tell what uses it".into(),
            (names, true) => format!("used by {names}"),
            (names, false) => format!("used by {names}, and maybe by others"),
        }
    }

    pub fn function_at(&self, line: usize) -> Option<&WatFn> {
        let i = self.functions.partition_point(|f| f.lines.end <= line);
        self.functions.get(i).filter(|f| f.lines.contains(&line))
    }
}

/// Each function's calls in text order. Lines get a comment where the number in
/// them stands for something: the name of the host function called (the import
/// only has a letter code), the text at an address, or a contract error's code.
fn read_bodies(
    wasm: &[u8],
    module: &WasmModule,
    line_at: &HashMap<usize, usize>,
    lines: &mut [String],
) -> Result<HashMap<u32, Vec<Step>>, String> {
    let mut bodies = HashMap::new();
    let mut index = module.num_imported_functions;
    for payload in Parser::new(0).parse_all(wasm) {
        let Payload::CodeSectionEntry(body) = payload.map_err(|e| e.to_string())? else {
            continue;
        };
        let mut steps = Vec::new();
        let mut last_const = None;
        let mut last_address = None;
        let reader = body.get_operators_reader().map_err(|e| e.to_string())?;
        for op in reader.into_iter_with_offsets() {
            let (op, offset) = op.map_err(|e| e.to_string())?;
            let constant = last_const.take();
            let address = last_address.take();
            match op {
                Operator::I64Const { value } => last_const = Some((value, offset)),
                Operator::I32Const { value } => {
                    if let Some((address, at)) = address
                        && let Some(text) = text_at(module, address, value as u32)
                        && let Some(&line) = line_at.get(&at)
                    {
                        lines[line] += &format!("  ;; \"{text}\"");
                    }
                    last_address = Some((value as u32, offset));
                }
                Operator::Call { function_index } => {
                    if let Some((value, at)) = constant
                        && let Some(code) = contract_error(value).filter(|code| *code > 0)
                        && let Some(&line) = line_at.get(&at)
                    {
                        lines[line] += &format!("  ;; contract error {code}");
                    }
                    match module.imports.get_by_index(function_index) {
                        Some(host) => {
                            let Some(&line) = line_at.get(&offset) else {
                                continue;
                            };
                            lines[line] += &format!("  ;; {}", host.name);
                            steps.push(Step::Host(WatAnchor {
                                anchor: host_anchor(&host.name, constant.map(|(value, _)| value)),
                                line,
                            }));
                        }
                        None => steps.push(Step::Call(function_index)),
                    }
                }
                Operator::CallIndirect { .. } => steps.push(Step::Indirect),
                _ => {}
            }
        }
        bodies.insert(index, steps);
        index += 1;
    }
    Ok(bodies)
}

/// The text that a string's address and length, pushed one after the other,
/// point to in the contract's data.
fn text_at(module: &WasmModule, address: u32, len: u32) -> Option<&str> {
    let bytes = (1..=64)
        .contains(&len)
        .then(|| module.data_sections.read_bytes(address, len))??;
    let printable = bytes.iter().all(|b| matches!(b, b' '..=b'~'));
    std::str::from_utf8(bytes).ok().filter(|_| printable)
}

/// The code of a contract error value: it is in the high half, above the
/// error's type (0 for contract errors) and the tag 3 in the low byte.
fn contract_error(value: i64) -> Option<u32> {
    (value as u32 == 3).then_some((value as u64 >> 32) as u32)
}

/// `constant` is the call's last argument, when it is written right there.
fn host_anchor(name: &str, constant: Option<i64>) -> Anchor {
    let durability = match (name, constant) {
        (
            "get_contract_data" | "has_contract_data" | "put_contract_data" | "del_contract_data",
            Some(n),
        ) => match n {
            0 => Some(Durability::Temporary),
            1 => Some(Durability::Persistent),
            2 => Some(Durability::Instance),
            _ => None,
        },
        _ => None,
    };
    let error_code = constant
        .filter(|_| name == "fail_with_error")
        .and_then(contract_error);
    Anchor {
        call: name.to_string(),
        durability,
        error_code,
    }
}

/// The functions that a call through the table can run. `None` when the
/// table is not only what the contract's elements put in it.
fn read_table(wasm: &[u8], module: &WasmModule) -> Option<BTreeSet<u32>> {
    use wasmparser::ElementItems;
    let mut table = BTreeSet::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.ok()? {
            Payload::ElementSection(elements) => {
                for element in elements {
                    match element.ok()?.items {
                        ElementItems::Functions(indices) => {
                            for index in indices {
                                table.insert(index.ok()?);
                            }
                        }
                        ElementItems::Expressions(_, values) => {
                            for value in values {
                                for op in value.ok()?.get_operators_reader() {
                                    match op.ok()? {
                                        Operator::RefFunc { function_index } => {
                                            table.insert(function_index);
                                        }
                                        Operator::RefNull { .. } | Operator::End => {}
                                        _ => return None,
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                for op in body.get_operators_reader().ok()? {
                    // The code can put any function it has a reference to there.
                    if matches!(
                        op.ok()?,
                        Operator::TableSet { .. }
                            | Operator::TableFill { .. }
                            | Operator::TableCopy { .. }
                            | Operator::TableGrow { .. }
                    ) {
                        return None;
                    }
                }
            }
            _ => {}
        }
    }
    // A host function in the table is called without a call to follow.
    let ours = table.iter().all(|i| *i >= module.num_imported_functions);
    ours.then_some(table)
}

/// Adds what `index` can run to `seen`. A call through the table can run any
/// function in it.
fn reach(
    index: u32,
    bodies: &HashMap<u32, Vec<Step>>,
    table: &Option<BTreeSet<u32>>,
    seen: &mut BTreeSet<u32>,
) {
    let mut todo = vec![index];
    // Added once: a body can hold thousands of calls through it.
    let mut table = table.iter().flatten();
    while let Some(index) = todo.pop() {
        if seen.insert(index) {
            for step in bodies.get(&index).into_iter().flatten() {
                match step {
                    Step::Call(callee) => todo.push(*callee),
                    Step::Indirect => todo.extend(table.by_ref()),
                    Step::Host(_) => {}
                }
            }
        }
    }
}

/// The functions that reach the host, directly or through others.
fn calls_host(bodies: &HashMap<u32, Vec<Step>>) -> BTreeSet<u32> {
    let mut callers: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut todo = Vec::new();
    for (index, steps) in bodies {
        for step in steps {
            match step {
                Step::Host(_) => todo.push(*index),
                Step::Call(callee) => callers.entry(*callee).or_default().push(*index),
                Step::Indirect => {}
            }
        }
    }
    let mut found = BTreeSet::new();
    while let Some(index) = todo.pop() {
        if found.insert(index) {
            todo.extend(callers.get(&index).into_iter().flatten());
        }
    }
    found
}

/// Returns false when the function has too many host calls to list, or takes
/// more than `left` steps to walk.
fn expand(
    index: u32,
    bodies: &HashMap<u32, Vec<Step>>,
    calls_host: &BTreeSet<u32>,
    stack: &mut Vec<u32>,
    left: &mut usize,
    out: &mut Vec<WatAnchor>,
) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    if stack.contains(&index) || !calls_host.contains(&index) {
        return true;
    }
    if stack.len() == MAX_DEPTH {
        return false;
    }
    stack.push(index);
    let mut complete = true;
    for step in bodies.get(&index).into_iter().flatten() {
        complete = match step {
            Step::Host(anchor) => {
                out.push(anchor.clone());
                *left = left.saturating_sub(1);
                out.len() <= MAX_ANCHORS
            }
            Step::Call(callee) => expand(*callee, bodies, calls_host, stack, left, out),
            Step::Indirect => true,
        };
        if !complete {
            break;
        }
    }
    stack.pop();
    complete
}

/// A contract without a specification that exports `go`, which calls the other
/// export, `again`. `names` are what its name section calls the two.
#[cfg(test)]
pub fn two_functions(names: [&str; 2]) -> Vec<u8> {
    let text = |s: &str| [&[s.len() as u8], s.as_bytes()].concat();
    let section = |id: u8, body: &[u8]| [&[id, body.len() as u8], body].concat();
    let exports = [&[2], &text("go")[..], &[0, 0], &text("again"), &[0, 1]].concat();
    let named = [&[2, 0], &text(names[0])[..], &[1], &text(names[1])].concat();
    [
        b"\0asm\x01\0\0\0".to_vec(),
        section(1, &[1, 0x60, 0, 0]),
        section(3, &[2, 0, 0]),
        section(7, &exports),
        section(10, &[2, 4, 0, 0x10, 1, 0x0b, 2, 0, 0x0b]),
        section(0, &[text("name"), section(1, &named)].concat()),
    ]
    .concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_call_through_the_table_reaches_what_the_table_holds() {
        // Many such calls add the table once, not once each.
        let mut bodies: HashMap<u32, Vec<Step>> = HashMap::new();
        bodies.insert(0, (0..100_000).map(|_| Step::Indirect).collect());
        bodies.insert(1, vec![Step::Call(2)]);
        let table = Some((1..50_000).filter(|i| *i != 2).collect());
        let mut seen = BTreeSet::new();
        reach(0, &bodies, &table, &mut seen);
        assert_eq!(seen.len(), 50_000);
        assert!(seen.contains(&2));

        let mut seen = BTreeSet::new();
        reach(0, &bodies, &None, &mut seen);
        assert_eq!(seen, BTreeSet::from([0]));
    }

    #[test]
    fn helpers_that_all_call_each_other_are_given_up_on() {
        let host = Step::Host(WatAnchor {
            anchor: host_anchor("require_auth", None),
            line: 0,
        });
        let mut bodies = HashMap::from([(0, vec![host, Step::Call(1)])]);
        for helper in 1..=30 {
            bodies.insert(helper, (0..=30).map(Step::Call).collect());
        }
        let calls_host = calls_host(&bodies);
        assert_eq!(calls_host.len(), 31);
        let (mut left, mut found) = (MAX_STEPS_EACH, Vec::new());
        let stack = &mut Vec::new();
        assert!(!expand(
            0,
            &bodies,
            &calls_host,
            stack,
            &mut left,
            &mut found
        ));
    }

    #[test]
    fn a_long_chain_of_helpers_is_given_up_on() {
        let host = Step::Host(WatAnchor {
            anchor: host_anchor("require_auth", None),
            line: 0,
        });
        let last = 100_000;
        let mut bodies: HashMap<u32, Vec<Step>> =
            (0..last).map(|i| (i, vec![Step::Call(i + 1)])).collect();
        bodies.insert(last, vec![host]);
        let calls_host = calls_host(&bodies);
        assert_eq!(calls_host.len(), bodies.len());
        let run = |from| {
            let (mut left, mut found) = (MAX_STEPS_EACH, Vec::new());
            let stack = &mut Vec::new();
            expand(from, &bodies, &calls_host, stack, &mut left, &mut found)
        };
        assert!(!run(0));
        assert!(run(last - 100));
    }

    #[test]
    fn functions_are_not_called_unused_when_calls_were_not_followed() {
        let mut wat = WatDoc::new(&two_functions(["go", "again"])).unwrap();
        assert_eq!(wat.users(&wat.functions[1]), "used by go, again");
        wat.functions[1].used_by.clear();
        assert_eq!(wat.users(&wat.functions[1]), "not reached by a direct call");
        wat.all_followed = false;
        assert!(wat.users(&wat.functions[1]).contains("too many calls"));
        assert!(wat.users(&wat.functions[0]).contains("maybe by others"));
    }

    #[test]
    fn a_name_cannot_pass_for_another_function() {
        let wat = WatDoc::new(&two_functions(["go(;1;)", "again"])).unwrap();
        assert!(wat.lines.iter().any(|l| l.contains("$\"go(;1;)\" (;0;)")));
        let indices: Vec<u32> = wat.functions.iter().map(|f| f.index).collect();
        assert_eq!(indices, [0, 1]);
        let of = |e: &WatExport| (e.name.clone(), wat.function_at(e.line).unwrap().index);
        let exports: Vec<_> = wat.exports.iter().map(of).collect();
        assert_eq!(exports, [("go".into(), 0), ("again".into(), 1)]);
    }

    #[test]
    fn numbers_that_stand_for_something_are_explained() {
        let root = env!("CARGO_MANIFEST_DIR");
        let file = "benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm";
        let wasm = std::fs::read(format!("{root}/../../{file}")).unwrap();
        let wat = WatDoc::new(&wasm).unwrap();
        let shown = |line: &str| wat.lines.iter().any(|l| l.trim() == line);
        assert!(shown("i32.const 1049292  ;; \"balance\""));
        assert!(shown("i64.const 38654705667  ;; contract error 9"));
        assert!(shown("call 7  ;; require_auth"));
    }
}
