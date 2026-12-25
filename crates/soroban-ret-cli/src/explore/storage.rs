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
    let key = rest[..end].trim().trim_start_matches('&').trim();
    let key = match key.split_once('(') {
        _ if key.contains("todo!") => "a key that was not recovered".into(),
        Some((name, _)) if !name.ends_with('!') => format!("{name}(..)"),
        _ => key.split_whitespace().collect::<Vec<_>>().join(" "),
    };
    (!key.is_empty()).then_some((kind, access, key))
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
                    put,
                    14
                ),
            ]
        );
    }
}
