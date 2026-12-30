//! Where the decompiled Rust reads and writes the contract's storage.

use super::link::Durability;
use super::rust_doc::RustDoc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Access {
    Write,
    Delete,
    Read,
}

#[cfg(test)]
impl Access {
    fn word(self) -> &'static str {
        match self {
            Access::Write => "written",
            Access::Delete => "deleted",
            Access::Read => "read",
        }
    }
}

/// One use of an entry.
#[derive(Debug, PartialEq, Eq)]
pub struct Use {
    /// The key as the code names it, without the values it is built from:
    /// `DataKey::Balance(..)`.
    pub key: String,
    pub kind: Durability,
    pub access: Access,
    /// The function it is in; empty outside of one.
    pub function: String,
    pub line: usize,
}

pub fn kind_name(kind: Durability) -> &'static str {
    match kind {
        Durability::Temporary => "temporary",
        Durability::Persistent => "persistent",
        Durability::Instance => "instance",
    }
}

/// A key that the Rust does not have.
pub const UNKNOWN: &str = "a key that was not recovered";
/// A key that is there, but as arithmetic rather than a name.
const COMPUTED: &str = "a key worked out from other values";

/// Every use in the code, by key, with writes before reads. Keys without a
/// name come last.
pub fn uses(doc: &RustDoc) -> Vec<Use> {
    const START: &str = "storage()";
    let mut uses = Vec::new();
    let mut from = 0;
    while let Some(found) = doc.text[from..].find(START) {
        let at = from + found;
        from = at + START.len();
        let Some((kind, access, key)) = read(&doc.text[from..]) else {
            continue;
        };
        let line = doc.lines.partition_point(|l| l.end < at);
        let function = doc.function_at(line);
        // What the function has said so far names a key held in a variable.
        let before = function.map_or("", |f| &doc.text[doc.lines[f.lines.start].start..at]);
        let key = name_of(key, before);
        if key.is_empty() {
            continue;
        }
        uses.push(Use {
            key,
            kind,
            access,
            function: function.map(|f| f.name.clone()).unwrap_or_default(),
            line,
        });
    }
    let unnamed = |key: &str| key.starts_with("a key ") || key.starts_with("the argument ");
    uses.sort_by(|a, b| {
        (unnamed(&a.key), &a.key, a.kind, a.access, a.line).cmp(&(
            unnamed(&b.key),
            &b.key,
            b.kind,
            b.access,
            b.line,
        ))
    });
    uses
}

/// What follows `storage()`: `.persistent().get::<_, T>(&KEY ...`, with the
/// key as it is written.
fn read(code: &str) -> Option<(Durability, Access, &str)> {
    let (kind, rest) = method(code)?;
    let kind = match kind {
        "temporary" => Durability::Temporary,
        "persistent" => Durability::Persistent,
        "instance" => Durability::Instance,
        _ => return None,
    };
    let rest = rest.trim_start().strip_prefix(')')?;
    let (name, rest) = method(rest)?;
    let access = match name {
        "set" | "update" | "try_update" => Access::Write,
        "remove" => Access::Delete,
        "get" | "has" => Access::Read,
        // Extending its life changes nothing in it.
        _ => return None,
    };
    Some((kind, access, &rest[..end_of_value(rest)?]))
}

/// Where a value ends: at a comma, semicolon or bracket that is not inside it.
fn end_of_value(code: &str) -> Option<usize> {
    let (mut depth, mut text, mut before) = (0, false, ' ');
    code.find(|c| {
        let last = std::mem::replace(&mut before, c);
        match c {
            // Text may hold any of these marks.
            '"' if last != '\\' => text = !text,
            _ if text => {}
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' if depth == 0 => return true,
            ')' | ']' | '}' => depth -= 1,
            ',' | ';' if depth == 0 => return true,
            _ => {}
        }
        false
    })
}

/// A key as it is listed, which is its name without the values it is built
/// from, so that every use of `DataKey::Balance(..)` is one entry. `before` is
/// the function's code up to the key.
fn name_of(code: &str, before: &str) -> String {
    let key = tidy(code);
    // A key converted by its variant is still that variable.
    let converted = key.strip_prefix("match &").and_then(|k| k.split_once(' '));
    let key = match converted {
        Some((name, _)) if is_variable(name) => name.to_string(),
        _ => key,
    };
    if !is_variable(&key) {
        return named(&key);
    }
    match assigned(&key, before) {
        Some(value) => {
            let name = named(&tidy(value));
            let told = !is_variable(&name) && name != COMPUTED;
            if told { name } else { UNKNOWN.into() }
        }
        None if is_argument(&key, before) => format!("the argument `{key}`"),
        None => UNKNOWN.into(),
    }
}

/// Code on one line, without the reference in front of it.
fn tidy(code: &str) -> String {
    let joined = code.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut key = joined.trim_start_matches('&').trim().to_string();
    for (from, to) in [
        ("( ", "("),
        ("[ ", "["),
        (", )", ")"),
        (", ]", "]"),
        (" )", ")"),
    ] {
        key = key.replace(from, to);
    }
    // A copy of a key is that key.
    while let Some(copied) = key.strip_suffix(".clone()") {
        key.truncate(copied.len());
    }
    key
}

/// Whether this is a variable's name, rather than a constant's or a value.
fn is_variable(code: &str) -> bool {
    let word = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_';
    code.starts_with(|c: char| c.is_ascii_lowercase() || c == '_') && code.chars().all(word)
}

/// What the variable was last declared as.
fn assigned<'a>(name: &str, before: &'a str) -> Option<&'a str> {
    let found = ["let ", "let mut "].into_iter().filter_map(|declared| {
        let start = format!("{declared}{name} = ");
        before.rfind(&start).map(|at| at + start.len())
    });
    let value = &before[found.max()?..];
    Some(&value[..end_of_value(value)?])
}

/// Whether the function takes this as an argument.
fn is_argument(name: &str, before: &str) -> bool {
    let head = before.split_once('{').map_or(before, |(head, _)| head);
    let takes = format!("{name}: ");
    head.match_indices(&takes).any(|(at, _)| {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        !head[..at].ends_with(word)
    })
}

/// The name of a key that is written out.
fn named(key: &str) -> String {
    if key.is_empty() {
        return String::new();
    }
    if key == "()" {
        return key.into();
    }
    // A key of several parts is named by its first: the others are values,
    // which differ from one use to the next.
    for (open, close) in [("vec![", ']'), ("(", ')')] {
        let inside = key.strip_prefix(open).and_then(|k| k.strip_suffix(close));
        let Some(parts) = inside.map(parts) else {
            continue;
        };
        let Some(at) = parts.iter().position(|part| *part != "&env") else {
            continue;
        };
        let first = &parts[at];
        let more = if at + 1 == parts.len() { "" } else { ", .." };
        let first = value(first);
        if first.contains("todo!") {
            return UNKNOWN.into();
        }
        let inner = named(first);
        if inner.starts_with("a key ") {
            return inner;
        }
        return match (text(first), open) {
            // How an enum's variant is stored: its name, then its values.
            (Some(name), "vec![") if more.is_empty() => name.into(),
            (Some(name), "vec![") => format!("{name}(..)"),
            (Some(name), _) => format!("(\"{name}\"{more})"),
            (None, "vec![") => format!("[{inner}{more}]"),
            (None, _) => format!("({inner}{more})"),
        };
    }
    if let Some(name) = text(key) {
        return format!("\"{name}\"");
    }
    let name = key.split_once('(').map_or(key, |(name, _)| name);
    let is_path = name
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == ':');
    let variant = name.rsplit("::").next().unwrap_or(name);
    if name.contains("todo!") {
        UNKNOWN.into()
    } else if is_path && variant.starts_with(char::is_uppercase) {
        if name == key {
            key.into()
        } else {
            format!("{name}(..)")
        }
    } else if is_path && name == key {
        key.into()
    } else {
        COMPUTED.into()
    }
}

/// The text of a key that is a symbol or a string.
fn text(code: &str) -> Option<&str> {
    let inside = [
        "Symbol::new(&env, \"",
        "symbol_short!(\"",
        "String::from_str(&env, \"",
    ]
    .into_iter()
    .find_map(|start| code.strip_prefix(start))?
    .strip_suffix("\")")?;
    (!inside.contains('"')).then_some(inside)
}

/// A value without the conversion around it:
/// `IntoVal::<_, Val>::into_val(&(X), &env)` is `X`.
fn value(code: &str) -> &str {
    let inside = code
        .strip_prefix("IntoVal::<_, Val>::into_val(&(")
        .and_then(|rest| rest.strip_suffix("), &env)"));
    inside.unwrap_or(code)
}

/// The parts of a list, which commas outside of brackets, type arguments and
/// text separate.
fn parts(list: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut text, mut start) = (0, false, 0);
    let mut before = ' ';
    for (at, c) in list.char_indices() {
        match c {
            '"' if before != '\\' => text = !text,
            _ if text => {}
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            // Only `::<` opens type arguments; elsewhere it compares.
            '<' if before == ':' => depth += 1,
            '>' if before != '-' && before != '=' && depth > 0 => depth -= 1,
            ',' if depth == 0 => {
                parts.push(list[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
        before = c;
    }
    parts.push(list[start..].trim());
    parts.retain(|part| !part.is_empty());
    parts
}

/// The name in `.name::<..>(`, and what follows the bracket.
fn method(code: &str) -> Option<(&str, &str)> {
    let code = code.trim_start().strip_prefix('.')?;
    let end = code.find(|c: char| !c.is_alphanumeric() && c != '_')?;
    let (name, mut rest) = code.split_at(end);
    if let Some(types) = rest.strip_prefix("::<") {
        let mut depth = 1;
        let close = types.find(|c| {
            match c {
                '<' => depth += 1,
                '>' => depth -= 1,
                _ => {}
            }
            depth == 0
        })?;
        rest = &types[close + 1..];
    }
    Some((name, rest.strip_prefix('(')?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_are_found_with_their_kind_and_use() {
        let code = "impl C {
    pub fn put(env: Env, a: Address) {
        env.storage().instance().extend_ttl(1, 2);
        if env
            .storage()
            .persistent()
            .has(&DataKey::Balance(a.clone()))
        {
            env.storage().persistent().set::<_, Map<u32, Val>>(
                &DataKey::Balance(a.clone()),
                todo!(\"unknown value\"),
            );
        }
        env.storage().instance().set(&symbol_short!(\"ADMIN\"), &a);
        env.storage().temporary().remove(&todo!(\"unknown value\"));
        let x = env.storage().instance().get::<_, Address>(&KEY).unwrap();
        env.storage().instance().set(&String::from_str(&env, \"admin\"), &a);
        env.storage().persistent().set(&Key::Dist(todo!(\"unknown value\")), &a);
        env.storage().instance().set(
            &vec![
                &env,
                Symbol::new(&env, \"Fee\"),
            ],
            &a,
        );
        for hash in [\"hash\", \"env.crypto().sha256(&bytes_1)\", \"todo!(\\\"unknown value\\\")\"] {
            env.storage().persistent().has(&vec![
                &env,
                IntoVal::<_, Val>::into_val(&(Symbol::new(&env, \"Pools, all\")), &env),
                IntoVal::<_, Val>::into_val(&(hash), &env),
            ]);
        }
        env.storage().temporary().has(&(symbol_short!(\"A\"), a.clone()));
        let mut held = DataKey::Config;
        env.storage().instance().get::<_, u32>(&held);
        let lost = todo!(\"unknown value\");
        env.storage().instance().get::<_, u32>(&lost);
        env.storage().persistent().get::<_, u32>(&a.clone());
        env.storage().persistent().get::<_, u32>(&((a as u128) << 64));
    }
}";
        let found: Vec<_> = uses(&RustDoc::new(code.into()))
            .into_iter()
            .map(|u| {
                assert_eq!(u.function, "put");
                (u.key, kind_name(u.kind), u.access.word(), u.line + 1)
            })
            .collect();
        let expected = [
            // Text, as a symbol or a string.
            ("\"ADMIN\"", "instance", "written", 14),
            ("\"admin\"", "instance", "written", 17),
            ("(\"A\", ..)", "temporary", "read", 33),
            ("DataKey::Balance(..)", "persistent", "written", 9),
            ("DataKey::Balance(..)", "persistent", "read", 5),
            // Held in a variable.
            ("DataKey::Config", "instance", "read", 35),
            // An enum's variant, as it is stored.
            ("Fee", "instance", "written", 19),
            ("KEY", "instance", "read", 16),
            ("Key::Dist(..)", "persistent", "written", 18),
            ("Pools, all(..)", "persistent", "read", 27),
            ("a key that was not recovered", "temporary", "deleted", 15),
            ("a key that was not recovered", "instance", "read", 37),
            (
                "a key worked out from other values",
                "persistent",
                "read",
                39,
            ),
            ("the argument `a`", "persistent", "read", 38),
        ];
        let expected =
            expected.map(|(key, kind, access, line)| (key.to_string(), kind, access, line));
        assert_eq!(found, expected);
    }

    #[test]
    fn marks_inside_text_do_not_end_a_key() {
        let code = "impl C {
    pub fn put(env: Env, a: Address) {
        env.storage().instance().set(&String::from_str(&env, \"a)b, c\"), &a);
        env.storage().instance().set(&(KEY, KEY), &a);
        env.storage().instance().set(&(), &a);
    }
}";
        let keys: Vec<String> = uses(&RustDoc::new(code.into()))
            .into_iter()
            .map(|u| u.key)
            .collect();
        assert_eq!(keys.len(), 3, "{keys:?}");
        assert!(keys.contains(&"\"a)b, c\"".to_string()), "{keys:?}");
        assert!(keys.contains(&"()".to_string()), "{keys:?}");
        // Two parts that read the same are still two parts.
        assert!(keys.contains(&"(KEY, ..)".to_string()), "{keys:?}");
    }
}
