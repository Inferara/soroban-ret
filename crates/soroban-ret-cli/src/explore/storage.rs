//! Where the decompiled Rust reads and writes the contract's storage.

use super::link::Durability;
use super::rust_doc::RustDoc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Access {
    Write,
    Delete,
    Read,
}

impl Access {
    pub fn word(self) -> &'static str {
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

/// Every use in the code, by key, with writes before reads.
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
        let function = doc.function_at(line).map(|f| f.name.clone());
        uses.push(Use {
            key,
            kind,
            access,
            function: function.unwrap_or_default(),
            line,
        });
    }
    uses.sort_by(|a, b| {
        (&a.key, a.kind, a.access, a.line).cmp(&(&b.key, b.kind, b.access, b.line))
    });
    uses
}

/// What follows `storage()`: `.persistent().get::<_, T>(&KEY ...`.
fn read(code: &str) -> Option<(Durability, Access, String)> {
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
    // The first argument ends at a comma or bracket that is not inside it.
    let mut depth = 0;
    let end = rest.find(|c| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' if depth == 0 => return true,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => return true,
            _ => {}
        }
        false
    })?;
    let key = name_of(&rest[..end]);
    (!key.is_empty()).then_some((kind, access, key))
}

/// A key as it is listed. The values an enum key is built from are left out,
/// so that every use of `DataKey::Balance(..)` is one entry. Other keys keep
/// their text, which is what tells them apart: `Symbol::new(&env, "admin")`.
fn name_of(code: &str) -> String {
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
    // A key of several parts is named by its first: the others are values,
    // which differ from one use to the next.
    for (open, close) in [("vec![", ']'), ("(", ')')] {
        if let Some(inside) = key.strip_prefix(open).and_then(|k| k.strip_suffix(close)) {
            let parts = parts(inside);
            let named = parts.iter().position(|part| *part != "&env");
            if let Some(named) = named.filter(|named| parts.len() > named + 1) {
                let before = parts[..named].iter().map(|part| format!("{part}, "));
                let before: String = before.collect();
                return format!("{open}{before}{}, ..{close}", value(parts[named]));
            }
            if let (Some(named), "vec![") = (named, open) {
                return key.replace(parts[named], &value(parts[named]));
            }
        }
    }
    let Some((name, _)) = key.split_once('(') else {
        return key;
    };
    let is_path = name
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == ':');
    let variant = name.rsplit("::").next().unwrap_or(name);
    if name.contains("todo!") {
        "a key that was not recovered".into()
    } else if is_path && variant.starts_with(char::is_uppercase) {
        format!("{name}(..)")
    } else {
        key
    }
}

/// A value without the conversion around it:
/// `IntoVal::<_, Val>::into_val(&(X), &env)` is `X`.
fn value(code: &str) -> String {
    let inside = code
        .strip_prefix("IntoVal::<_, Val>::into_val(&(")
        .and_then(|rest| rest.strip_suffix("), &env)"));
    inside.unwrap_or(code).to_string()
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
    }
}";
        let found: Vec<_> = uses(&RustDoc::new(code.into()))
            .into_iter()
            .map(|u| {
                (
                    u.key,
                    kind_name(u.kind),
                    u.access.word(),
                    u.function,
                    u.line + 1,
                )
            })
            .collect();
        let put = String::from("put");
        assert_eq!(
            found,
            [
                (
                    "(symbol_short!(\"A\"), ..)".into(),
                    "temporary",
                    "read",
                    put.clone(),
                    33
                ),
                (
                    "DataKey::Balance(..)".into(),
                    "persistent",
                    "written",
                    put.clone(),
                    9
                ),
                (
                    "DataKey::Balance(..)".into(),
                    "persistent",
                    "read",
                    put.clone(),
                    5
                ),
                ("KEY".into(), "instance", "read", put.clone(), 16),
                (
                    "Key::Dist(..)".into(),
                    "persistent",
                    "written",
                    put.clone(),
                    18
                ),
                (
                    "String::from_str(&env, \"admin\")".into(),
                    "instance",
                    "written",
                    put.clone(),
                    17
                ),
                (
                    "a key that was not recovered".into(),
                    "temporary",
                    "deleted",
                    put.clone(),
                    15
                ),
                (
                    "symbol_short!(\"ADMIN\")".into(),
                    "instance",
                    "written",
                    put.clone(),
                    14
                ),
                (
                    "vec![&env, Symbol::new(&env, \"Fee\")]".into(),
                    "instance",
                    "written",
                    put.clone(),
                    19
                ),
                (
                    "vec![&env, Symbol::new(&env, \"Pools, all\"), ..]".into(),
                    "persistent",
                    "read",
                    put,
                    27
                ),
            ]
        );
    }
}
