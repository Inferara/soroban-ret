//! A line of bytecode in plain words.
//!
//! The bytecode is WebAssembly, which works on a stack: an instruction takes
//! the values it needs off the top and puts its result back there.

use super::wat_doc::WatDoc;
use crate::docs;

/// What the line does, for a reader who does not know WebAssembly. `None`
/// for a line that says nothing by itself, such as a closing bracket.
pub fn explain(doc: &WatDoc, line: usize) -> Option<String> {
    let text = doc.lines.get(line)?.trim();
    let (code, comment) = match text.split_once(";; ") {
        Some((code, comment)) => (code.trim(), comment.trim()),
        None => (text, ""),
    };
    let mut words = code.split_whitespace();
    let op = words.next()?;
    let rest: Vec<&str> = words.collect();
    let first = rest.first().copied().unwrap_or("");
    if let Some(said) = header(op, code) {
        return Some(said);
    }
    let said = match op {
        "local.get" => format!("Puts a copy of {} on the stack.", local(doc, line, first)),
        "local.set" => format!(
            "Takes the top value off the stack and keeps it in {}.",
            local(doc, line, first)
        ),
        "local.tee" => format!(
            "Keeps the top value of the stack in {}, and leaves it on the stack too.",
            local(doc, line, first)
        ),
        "global.get" => format!(
            "Puts the value of global {first} on the stack. A global is a variable that all \
             functions share.{}",
            stack_pointer(doc, first, false)
        ),
        "global.set" => format!(
            "Takes the top value off the stack and keeps it in global {first}, a variable that \
             all functions share.{}",
            stack_pointer(doc, first, true)
        ),
        "call" => call(first, comment),
        "call_indirect" => "Takes a number off the stack and calls the function at that place in \
                            the contract's table, so which function runs is decided while \
                            running. Its arguments come off the stack, and its result goes on."
            .into(),
        "block" => format!(
            "Starts a block{}. A jump to it goes to its `end`, skipping what is left of it.",
            label(comment)
        ),
        "loop" => format!(
            "Starts a loop{}. A jump to it goes back to here; without one, it runs once.",
            label(comment)
        ),
        "if" => format!(
            "Takes the top value off the stack. If it is not 0, the lines up to `else` or `end` \
             run; otherwise they are skipped{}.",
            match label(comment) {
                l if l.is_empty() => l,
                l => format!(". This block is{}", l.replacen(",", "", 1)),
            }
        ),
        "else" => "The lines from here to `end` run when the value that `if` took was 0.".into(),
        "end" => "Ends the block, loop, `if` or function that is open here.".into(),
        "br" => format!("Jumps {}.", target(&rest)),
        "br_if" => format!(
            "Takes the top value off the stack and, if it is not 0, jumps {}. Otherwise goes on \
             with the next line.",
            target(&rest)
        ),
        "br_table" => "Takes a number off the stack and jumps to the block listed at that place: \
                       0 for the first, 1 for the second, and the last one for any larger number. \
                       This is how a `match` on a number is written."
            .into(),
        "return" => "Leaves the function. What is on top of the stack is its result.".into(),
        "unreachable" => "Stops the contract with an error, and the whole transaction fails. \
                          This is where a `panic!` or a failed check ends up."
            .into(),
        "drop" => "Takes the top value off the stack and forgets it.".into(),
        "select" => "Takes three values off the stack: two candidates and a condition. Puts the \
                     first candidate back if the condition is not 0, otherwise the second."
            .into(),
        "nop" => "Does nothing.".into(),
        "memory.size" => {
            "Puts the size of the contract's memory on the stack, in pages of 64 KiB.".into()
        }
        "memory.grow" => "Takes a number off the stack and makes the contract's memory that many \
                          pages (64 KiB each) larger. Puts the old size on the stack, or -1 if \
                          it could not grow."
            .into(),
        "memory.copy" => "Takes a destination, a source and a length off the stack, and copies \
                          that many bytes of memory from the source to the destination."
            .into(),
        "memory.fill" => "Takes an address, a byte and a length off the stack, and fills that \
                          many bytes of memory with the byte."
            .into(),
        _ => number(op, &rest)?,
    };
    Some(said)
}

/// A line outside of a function's instructions.
fn header(op: &str, code: &str) -> Option<String> {
    let between = |open: &str| -> Option<&str> {
        let rest = &code[code.find(open)? + open.len()..];
        Some(&rest[..rest.find(')')?])
    };
    let types = |open: &str| -> Vec<&str> {
        let mut found = Vec::new();
        let mut code = code;
        while let Some(at) = code.find(open) {
            let rest = &code[at + open.len()..];
            let end = rest.find(')').unwrap_or(rest.len());
            let words = rest[..end].split_whitespace();
            // A name that was kept is not a type.
            found.extend(words.filter(|word| !word.starts_with('$')));
            code = &rest[end..];
        }
        found
    };
    Some(match op {
        "(func" => {
            let index = between("(;").map_or("", |i| i.trim_end_matches(';'));
            let takes = match types("(param ").as_slice() {
                [] => "takes no arguments".into(),
                [one] => format!("takes one argument ({})", kind(one)),
                many => format!("takes {} arguments ({})", many.len(), kinds(many)),
            };
            let gives = match types("(result ").as_slice() {
                [] => "returns nothing".into(),
                many => format!("returns {}", kinds(many)),
            };
            format!("Function {index} starts here. It {takes} and {gives}.")
        }
        "(local" => {
            let locals = types("(local ");
            format!(
                "The function's own variables, after its arguments: {} of them ({}). They \
                 start at 0.",
                locals.len(),
                kinds(&locals)
            )
        }
        "(import" => "A function that the contract does not have itself: the Soroban host \
                      provides it. The two short names say which one; the comment on a `call` \
                      line gives its real name."
            .into(),
        "(export" => "Makes something visible from outside. An exported function is one that \
                      can be called on the contract."
            .into(),
        "(global" => "A variable that all functions share, with the value it starts at. `mut` \
                      means it can change."
            .into(),
        "(type" => "A shape of function: what it takes and what it returns. Functions name \
                    their shape by its number."
            .into(),
        "(memory" => "The contract's memory, with its starting size in pages of 64 KiB.".into(),
        "(table" => "A list of functions that `call_indirect` chooses from by number.".into(),
        "(elem" => "Fills the table: the functions that `call_indirect` can choose from.".into(),
        "(data" => "Bytes put into memory before the contract runs: its texts and constants, \
                    at the address given first."
            .into(),
        "(@custom" => "Data for tools, not code. Soroban keeps the contract's interface \
                       (`contractspecv0`), its SDK version and its metadata in such sections."
            .into(),
        "(module" => "The contract starts here.".into(),
        "(@producers" | "(language" | "(processed-by" => {
            "Which compiler and tools built the contract. Not code.".into()
        }
        _ => return None,
    })
}

fn kind(ty: &str) -> &'static str {
    match ty {
        "i32" => "a 32-bit number",
        "i64" => "a 64-bit number",
        "f32" | "f64" => "a number with a fraction",
        _ => "a value",
    }
}

/// `i64 i64 i32` as "two 64-bit numbers and a 32-bit number", in short.
fn kinds(types: &[&str]) -> String {
    let mut groups: Vec<(&str, usize)> = Vec::new();
    for ty in types {
        match groups.last_mut() {
            Some((last, count)) if last == ty => *count += 1,
            _ => groups.push((ty, 1)),
        }
    }
    let said: Vec<String> = (groups.iter())
        .map(|(ty, count)| match count {
            1 => ty.to_string(),
            n => format!("{n} × {ty}"),
        })
        .collect();
    said.join(", ")
}

/// Local `index` of the function around `line`: an argument or a variable.
fn local(doc: &WatDoc, line: usize, index: &str) -> String {
    let arguments = doc.function_at(line).and_then(|f| {
        let head = doc.lines.get(f.lines.start)?;
        let mut count = 0;
        for part in head.split("(param ").skip(1) {
            let words = part.split(')').next()?.split_whitespace();
            // A name that was kept is not one more argument.
            count += words.filter(|word| !word.starts_with('$')).count();
        }
        Some(count)
    });
    match (index.parse::<usize>(), arguments) {
        (Ok(n), Some(arguments)) if n < arguments => {
            format!("local {index}, the function's argument number {}", n + 1)
        }
        (Ok(_), Some(_)) => format!("local {index}, one of the function's own variables"),
        _ => format!("local {index}"),
    }
}

/// What global 0 is in a contract built from Rust.
fn stack_pointer(doc: &WatDoc, index: &str, set: bool) -> String {
    let declared = (doc.lines.iter()).find(|l| l.trim_start().starts_with("(global (;0;)"));
    let is_pointer = index == "0" && declared.is_some_and(|l| l.contains("(mut i32)"));
    match (is_pointer, set) {
        (false, _) => String::new(),
        (true, false) => " In a contract built from Rust, global 0 is the stack pointer: the \
                          address where the working memory in use ends. A function reads it, \
                          subtracts what it needs, and has that much memory for itself."
            .into(),
        (true, true) => " In a contract built from Rust, global 0 is the stack pointer: the \
                         address where the working memory in use ends. Lowering it reserves \
                         memory for this function; raising it back gives the memory up."
            .into(),
    }
}

fn call(index: &str, comment: &str) -> String {
    let host = comment.split_whitespace().next().unwrap_or("");
    match docs::find(host) {
        Some(_) => format!(
            "Calls `{host}`, a function of the Soroban host, which is explained below. Its \
             arguments come off the stack, and its result goes on."
        ),
        // Only a call to the host has a comment, which is then its code.
        None if !host.is_empty() => format!(
            "Calls a function of the Soroban host that this version of the explorer does not \
             know (`{host}`). Its arguments come off the stack, and its result goes on."
        ),
        None => format!(
            "Calls function {index} of this contract. Its arguments come off the stack, and \
             its result, if it has one, goes on."
        ),
    }
}

/// The label in `label = @2`, in words.
fn label(comment: &str) -> String {
    match comment.strip_prefix("label = ") {
        Some(label) => format!(", named {label}"),
        None => String::new(),
    }
}

/// Where `br 1 (;@2;)` goes.
fn target(rest: &[&str]) -> String {
    let named = rest
        .get(1)
        .map(|l| l.trim_matches(|c| c == '(' || c == ')' || c == ';'));
    match named {
        Some(label) => {
            format!("to {label}: to the end of that block, or back to its start if it is a loop")
        }
        None => "out of the enclosing block, or back to the start of the enclosing loop".into(),
    }
}

/// An instruction on numbers: `i64.add`, `i32.load offset=8`.
fn number(op: &str, rest: &[&str]) -> Option<String> {
    let (ty, name) = op.split_once('.')?;
    let bits = match ty {
        "i32" => 32,
        "i64" => 64,
        _ => return None,
    };
    let two =
        |result: &str| format!("Takes the top two values off the stack and puts back {result}.");
    let sign = |name: &str| match name.rsplit_once('_') {
        Some((_, "s")) => " Both are read as signed, so they can be negative.",
        Some((_, "u")) => " Both are read as unsigned, so never negative.",
        _ => "",
    };
    let compare = |how: &str| {
        format!(
            "Takes the top two values off the stack and puts back 1 if the first is {how} the \
             second, otherwise 0.{}",
            sign(name)
        )
    };
    Some(match name {
        "const" => {
            let value = rest.first()?;
            let read = (bits == 64)
                .then(|| value.parse::<i64>().ok().and_then(soroban_value))
                .flatten();
            match read {
                Some(read) => format!(
                    "Puts the number {value} on the stack. If it stands for a Soroban value, \
                     that value is {read}."
                ),
                None => {
                    let upper = (bits == 64)
                        .then(|| value.parse::<i64>().ok().and_then(upper_half))
                        .flatten();
                    format!(
                        "Puts the number {value} on the stack.{}",
                        upper.unwrap_or_default()
                    )
                }
            }
        }
        "add" => two("their sum"),
        "sub" => two("the first minus the second"),
        "mul" => two("their product"),
        "div_s" | "div_u" => two("the first divided by the second, rounded toward 0") + sign(name),
        "rem_s" | "rem_u" => {
            two("what is left over when the first is divided by the second") + sign(name)
        }
        "and" => two("the bits that are set in both"),
        "or" => two("the bits that are set in either"),
        "xor" => two("the bits that are set in exactly one of them"),
        "shl" => two(
            "the first with its bits moved left by the second. Moving left by n multiplies by 2 n times",
        ),
        "shr_u" | "shr_s" => two(
            "the first with its bits moved right by the second. Moving right by n divides by 2 n \
             times; Soroban values are taken apart this way",
        ),
        "rotl" | "rotr" => two("the first with its bits rotated by the second"),
        "eq" => compare("equal to"),
        "ne" => compare("different from"),
        "lt_s" | "lt_u" => compare("less than"),
        "gt_s" | "gt_u" => compare("greater than"),
        "le_s" | "le_u" => compare("less than or equal to"),
        "ge_s" | "ge_u" => compare("greater than or equal to"),
        "eqz" => "Takes the top value off the stack and puts back 1 if it is 0, otherwise 0. \
                  This turns a condition around."
            .into(),
        "clz" => {
            "Takes the top value off the stack and puts back how many 0 bits it starts with.".into()
        }
        "ctz" => {
            "Takes the top value off the stack and puts back how many 0 bits it ends with.".into()
        }
        "popcnt" => {
            "Takes the top value off the stack and puts back how many of its bits are 1.".into()
        }
        "wrap_i64" => "Takes a 64-bit number off the stack and puts back its lower 32 bits.".into(),
        "extend_i32_u" => "Takes a 32-bit number off the stack and puts it back as a 64-bit one, \
                           read as unsigned."
            .into(),
        "extend_i32_s" | "extend8_s" | "extend16_s" | "extend32_s" => {
            "Takes a number off the stack and puts it back widened, keeping its sign.".into()
        }
        _ if name.starts_with("load") => {
            let bytes = width(name, "load", bits);
            format!(
                "Takes an address off the stack and puts back the {bytes} that memory holds \
                 there{}.",
                offset(rest)
            )
        }
        _ if name.starts_with("store") => {
            let bytes = width(name, "store", bits);
            format!(
                "Takes a value and, under it, an address off the stack, and writes the value \
                 into memory there as {bytes}{}.",
                offset(rest)
            )
        }
        _ => return None,
    })
}

/// How much `load8_u` or `store32` reads or writes.
fn width(name: &str, prefix: &str, bits: u32) -> String {
    let narrow: String = name[prefix.len()..]
        .chars()
        .take_while(char::is_ascii_digit)
        .collect();
    match narrow.parse::<u32>().unwrap_or(bits) / 8 {
        1 => "1 byte".into(),
        n => format!("{n} bytes"),
    }
}

fn offset(rest: &[&str]) -> String {
    let offset = rest.iter().find_map(|part| part.strip_prefix("offset="));
    match offset {
        Some(offset) => format!(", {offset} bytes after the address"),
        None => String::new(),
    }
}

/// What a 64-bit number is when it is a Soroban value written in place: the
/// low byte says what kind, and the rest holds it.
fn soroban_value(value: i64) -> Option<String> {
    let bits = value as u64;
    let (tag, body) = (bits & 0xff, bits >> 8);
    let major = (bits >> 32) as u32;
    Some(match tag {
        0 if body == 0 => "`false`".into(),
        1 if body == 0 => "`true`".into(),
        2 if body == 0 => "void, which is `()` in Rust".into(),
        3 if (bits >> 8) & 0xff_ffff == 0 => format!("contract error {major}"),
        4 if bits & 0xffff_ff00 == 0 => format!("the u32 {major}"),
        5 if bits & 0xffff_ff00 == 0 => format!("the i32 {}", major as i32),
        6 => format!("the u64 {body}"),
        7 => format!("the i64 {}", value >> 8),
        10 => format!("the u128 {body}"),
        11 => format!("the i128 {}", value >> 8),
        14 => format!("the symbol `{}`", small_symbol(body)?),
        _ => return None,
    })
}

/// A number with nothing in its lower half is a count in the upper half,
/// which is where a Soroban value keeps a 32-bit number.
fn upper_half(value: i64) -> Option<String> {
    let bits = value as u64;
    if value == -4_294_967_296 {
        return Some(
            " This is a mask: with `and`, it keeps the upper half of a number and clears the \
             lower half."
                .into(),
        );
    }
    (value > 0 && bits & 0xffff_ffff == 0).then(|| {
        format!(
            " This is {} in the upper half of the number, where a Soroban value keeps a 32-bit \
             number: adding it adds {0} to such a value.",
            bits >> 32
        )
    })
}

/// A symbol of up to 9 characters, 6 bits each.
fn small_symbol(mut body: u64) -> Option<String> {
    let mut text = Vec::new();
    while body != 0 {
        text.push(match (body & 63) as u8 {
            1 => b'_',
            n @ 2..=11 => b'0' + n - 2,
            n @ 12..=37 => b'A' + n - 12,
            n @ 38..=63 => b'a' + n - 38,
            _ => return None,
        });
        body >>= 6;
    }
    text.reverse();
    (!text.is_empty())
        .then(|| String::from_utf8(text).ok())
        .flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn corpus() -> Vec<WatDoc> {
        let mut docs = Vec::new();
        for folder in ["benchmark-data/mainnet", "tests/fixtures"] {
            let folder = format!("{}/../../{folder}", env!("CARGO_MANIFEST_DIR"));
            for file in std::fs::read_dir(folder).unwrap() {
                let path = file.unwrap().path();
                if path.extension().is_some_and(|e| e == "wasm") {
                    docs.push(WatDoc::new(&std::fs::read(&path).unwrap()).unwrap());
                }
            }
        }
        docs
    }

    #[test]
    fn every_line_of_every_contract_is_explained() {
        for doc in corpus() {
            for (n, line) in doc.lines.iter().enumerate() {
                let said = explain(&doc, n);
                // Only a closing bracket and a continued line say nothing.
                let code = line.trim();
                let silent = code == ")" || code.starts_with('"') || code.starts_with("(;");
                assert!(said.is_some() || silent, "{line}");
            }
        }
    }

    #[test]
    fn a_line_says_what_it_does_to_the_stack() {
        let wasm = super::super::wat_doc::two_functions(["go", "again"]);
        let mut doc = WatDoc::new(&wasm).unwrap();
        let mut said = |line: &str| {
            doc.lines.push(line.into());
            explain(&doc, doc.lines.len() - 1).unwrap()
        };
        assert!(said("i64.const 2").ends_with("that value is void, which is `()` in Rust."));
        assert!(said("i64.const 12884901891").contains("contract error 3"));
        assert!(said("i64.const 4294967300").contains("the u32 1"));
        assert_eq!(said("i32.const 16"), "Puts the number 16 on the stack.");
        assert!(said("i64.const 4294967296").contains("This is 1 in the upper half"));
        assert!(said("i64.const -4294967296").contains("This is a mask"));
        assert_eq!(
            said("i64.const -9223372036854775808"),
            "Puts the number -9223372036854775808 on the stack."
        );
        // A host function newer than the list is still not the contract's own.
        assert!(said("call 0  ;; ~").contains("a function of the Soroban host that this"));
        assert!(said("i64.lt_u").contains("less than the second"));
        assert!(said("i64.load32_u offset=4").contains("the 4 bytes"));
        assert!(said("i64.load32_u offset=4").contains("4 bytes after the address"));
        assert!(said("br_if 1 (;@2;)").contains("jumps to @2"));
        assert!(said("call 4  ;; vec_len").contains("Calls `vec_len`"));
        assert!(said("call 40").contains("function 40 of this contract"));
        assert!(
            said("(func (;43;) (type 10) (param i64 i64) (result i64)").starts_with(
                "Function 43 starts here. It takes 2 arguments (2 × i64) and returns i64."
            )
        );
    }

    #[test]
    fn a_symbol_written_in_place_is_read() {
        // `symbol_short!("admin")`, as the SDK encodes it.
        let mut body = 0u64;
        for c in "admin".bytes() {
            body = (body << 6) | u64::from(c - b'a' + 38);
        }
        let value = ((body << 8) | 14) as i64;
        assert_eq!(soroban_value(value).unwrap(), "the symbol `admin`");
    }
}
