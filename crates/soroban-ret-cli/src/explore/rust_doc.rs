//! The decompiled Rust as the explorer needs it: tokens for coloring, function
//! ranges, unresolved holes, and the host calls each function makes.

use super::link::{Anchor, Durability};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident,
    Number,
    Text,
    Comment,
    Punct,
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub start: usize,
    pub end: usize,
    pub line: usize,
}

/// A host call in the Rust source.
#[derive(Debug)]
pub struct RustAnchor {
    pub anchor: Anchor,
    /// Lines of the statement up to and including the call.
    pub lines: Range<usize>,
}

#[derive(Debug)]
pub struct RustFn {
    pub name: String,
    pub lines: Range<usize>,
    /// In evaluation order.
    pub anchors: Vec<RustAnchor>,
}

pub struct RustDoc {
    pub text: String,
    /// Byte range of each line, without its line break.
    pub lines: Vec<Range<usize>>,
    pub tokens: Vec<Token>,
    pub functions: Vec<RustFn>,
    /// Lines holding at least one `todo!()`.
    pub holes: Vec<usize>,
}

impl RustDoc {
    pub fn new(text: String) -> Self {
        let mut doc = RustDoc::snippet(text);
        let code = Code::new(&doc);
        let functions = code.functions();
        let holes = code.holes();
        doc.functions = functions;
        doc.holes = holes;
        doc
    }

    /// Any piece of Rust, only to be shown: its functions are not looked for.
    pub fn snippet(text: String) -> Self {
        let mut lines = Vec::new();
        let mut start = 0;
        for line in text.split_inclusive('\n') {
            lines.push(start..start + line.trim_end_matches(['\n', '\r']).len());
            start += line.len();
        }
        if lines.is_empty() {
            lines.push(0..0);
        }
        let tokens = tokenize(&text);
        RustDoc {
            text,
            lines,
            tokens,
            functions: Vec::new(),
            holes: Vec::new(),
        }
    }

    pub fn line(&self, line: usize) -> &str {
        self.lines.get(line).map_or("", |r| &self.text[r.clone()])
    }

    pub fn function_at(&self, line: usize) -> Option<&RustFn> {
        self.functions.iter().find(|f| f.lines.contains(&line))
    }

    /// Tokens that touch `line`, which may start or end outside it.
    pub fn tokens_on(&self, line: usize) -> &[Token] {
        let Some(range) = self.lines.get(line) else {
            return &[];
        };
        let from = self.tokens.partition_point(|t| t.end <= range.start);
        let to = self.tokens.partition_point(|t| t.start < range.end);
        &self.tokens[from..to.max(from)]
    }
}

fn tokenize(text: &str) -> Vec<Token> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let (mut i, mut line) = (0, 0);
    let ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            line += usize::from(b == b'\n');
            i += 1;
            continue;
        }
        let kind = if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            TokenKind::Comment
        } else if bytes[i..].starts_with(b"/*") {
            i = text[i + 2..].find("*/").map_or(bytes.len(), |n| i + n + 4);
            TokenKind::Comment
        } else if let Some(end) = string_end(bytes, i) {
            i = end;
            TokenKind::Text
        } else if b.is_ascii_digit() {
            while i < bytes.len() && ident(bytes[i]) {
                i += 1;
            }
            TokenKind::Number
        } else if ident(b) {
            // `r#try` is one name.
            if bytes[i..].starts_with(b"r#") && bytes.get(i + 2).copied().is_some_and(ident) {
                i += 2;
            }
            while i < bytes.len() && ident(bytes[i]) {
                i += 1;
            }
            TokenKind::Ident
        } else {
            i += 1;
            TokenKind::Punct
        };
        tokens.push(Token {
            kind,
            start,
            end: i,
            line,
        });
        line += bytes[start..i].iter().filter(|b| **b == b'\n').count();
    }
    tokens
}

/// End of the string or character literal starting at `i`, if one does. A
/// lifetime (`'a`) is not a literal.
fn string_end(bytes: &[u8], i: usize) -> Option<usize> {
    let mut at = i;
    let prefix = usize::from(matches!(bytes[at], b'b' | b'c'));
    at += prefix;
    if bytes.get(at) == Some(&b'r') {
        let hashes = bytes[at + 1..].iter().take_while(|b| **b == b'#').count();
        if bytes.get(at + 1 + hashes) != Some(&b'"') {
            return None;
        }
        let mut close = vec![b'"'];
        close.resize(hashes + 1, b'#');
        let body = at + 2 + hashes;
        let end = bytes[body..]
            .windows(close.len())
            .position(|w| w == close)
            .map_or(bytes.len(), |n| body + n + close.len());
        return Some(end);
    }
    let quote = *bytes.get(at)?;
    if quote == b'\'' {
        let is_char = bytes.get(at + 1) == Some(&b'\\')
            || bytes[at + 1..].iter().take(5).skip(1).find(|b| **b < 0x80) == Some(&b'\'');
        if !is_char {
            return None;
        }
    } else if quote != b'"' {
        return None;
    }
    at += 1;
    while at < bytes.len() && bytes[at] != quote {
        at += if bytes[at] == b'\\' { 2 } else { 1 };
    }
    Some((at + 1).min(bytes.len()))
}

/// The source's tokens without comments, for reading its structure.
pub struct Code<'a> {
    pub text: &'a str,
    pub tokens: Vec<Token>,
    /// For each bracket, the index of the one it pairs with.
    pub pairs: Vec<Option<usize>>,
}

impl<'a> Code<'a> {
    pub fn new(doc: &'a RustDoc) -> Self {
        let tokens: Vec<Token> = doc
            .tokens
            .iter()
            .filter(|t| t.kind != TokenKind::Comment)
            .copied()
            .collect();
        let mut pairs = vec![None; tokens.len()];
        let mut open = Vec::new();
        for (i, t) in tokens.iter().enumerate() {
            if t.kind != TokenKind::Punct {
                continue;
            }
            match &doc.text[t.start..t.end] {
                "(" | "[" | "{" => open.push(i),
                ")" | "]" | "}" => {
                    if let Some(o) = open.pop() {
                        pairs[o] = Some(i);
                        pairs[i] = Some(o);
                    }
                }
                _ => {}
            }
        }
        Code {
            text: &doc.text,
            tokens,
            pairs,
        }
    }

    pub fn at(&self, i: usize) -> &'a str {
        self.tokens
            .get(i)
            .map_or("", |t| &self.text[t.start..t.end])
    }

    pub fn is(&self, i: usize, expected: &[&str]) -> bool {
        expected
            .iter()
            .enumerate()
            .all(|(n, e)| self.at(i + n) == *e)
    }

    fn holes(&self) -> Vec<usize> {
        let mut holes: Vec<usize> = (0..self.tokens.len())
            .filter(|i| self.is(*i, &["todo", "!"]))
            .map(|i| self.tokens[i].line)
            .collect();
        holes.dedup();
        holes
    }

    fn functions(&self) -> Vec<RustFn> {
        let mut functions = Vec::new();
        let mut i = 0;
        while i < self.tokens.len() {
            if self.at(i) != "fn" || self.tokens[i].kind != TokenKind::Ident {
                i += 1;
                continue;
            }
            // The body is the first `{` outside brackets. A declaration
            // without one ends at `;`.
            let mut body = i + 2;
            while body < self.tokens.len() && !matches!(self.at(body), "{" | ";") {
                body = match self.at(body) {
                    "(" | "[" => self.pairs[body].unwrap_or(body) + 1,
                    _ => body + 1,
                };
            }
            let end = match self.at(body) {
                "{" => self.pairs[body].unwrap_or(self.tokens.len() - 1),
                _ => {
                    i = body;
                    continue;
                }
            };
            functions.push(RustFn {
                // As it is exported, also when it is a keyword.
                name: self.at(i + 1).trim_start_matches("r#").to_string(),
                lines: self.tokens[i].line..self.tokens[end].line + 1,
                anchors: self.anchors(body + 1..end),
            });
            i = end + 1;
        }
        functions
    }

    fn anchors(&self, body: Range<usize>) -> Vec<RustAnchor> {
        let mut found: Vec<(usize, RustAnchor)> = Vec::new();
        for i in body.clone() {
            let Some((call, durability, close)) = self.host_call(i) else {
                continue;
            };
            let start = self.statement_start(i, body.start);
            let lines = self.tokens[start].line..self.tokens[close].line + 1;
            let error_code = (call == "fail_with_error")
                .then(|| self.error_code(i..close))
                .flatten();
            found.push((
                close,
                RustAnchor {
                    anchor: Anchor {
                        call: call.to_string(),
                        durability,
                        error_code,
                    },
                    lines,
                },
            ));
        }
        // A call runs after its arguments, so the order calls run in is the
        // order they close in.
        found.sort_by_key(|(close, _)| *close);
        found.into_iter().map(|(_, a)| a).collect()
    }

    /// The host function that the method or macro name at `i` stands for, and
    /// the index of its closing bracket. Only names that stand for one host
    /// function are listed: `.get()` is storage only after `.storage()`, and
    /// `.len()` could be a map, a vector or bytes, so it is left out.
    fn host_call(&self, i: usize) -> Option<(&'static str, Option<Durability>, usize)> {
        if self.tokens[i].kind != TokenKind::Ident {
            return None;
        }
        let name = self.at(i);
        if self.at(i + 1) == "!" {
            let close = self.pairs.get(i + 2).copied().flatten()?;
            return (name == "panic_with_error").then_some(("fail_with_error", None, close));
        }
        if i == 0 || self.at(i - 1) != "." {
            return None;
        }
        let close = self.call_end(i + 1)?;
        if i >= 9 && self.is(i - 8, &["storage", "(", ")", "."]) && self.is(i - 3, &["(", ")", "."])
        {
            let durability = match self.at(i - 4) {
                "temporary" => Durability::Temporary,
                "persistent" => Durability::Persistent,
                "instance" => Durability::Instance,
                _ => return None,
            };
            let call = match name {
                "get" => "get_contract_data",
                "has" => "has_contract_data",
                "set" => "put_contract_data",
                "remove" => "del_contract_data",
                "extend_ttl" if durability == Durability::Instance => {
                    return Some(("extend_current_contract_instance_and_code_ttl", None, close));
                }
                "extend_ttl" => "extend_contract_data_ttl",
                _ => return None,
            };
            return Some((call, Some(durability), close));
        }
        let call = match name {
            "require_auth" => "require_auth",
            "require_auth_for_args" => "require_auth_for_args",
            "authorize_as_current_contract" => "authorize_as_curr_contract",
            "publish" => "contract_event",
            "invoke_contract" => "call",
            "try_invoke_contract" => "try_call",
            "current_contract_address" => "get_current_contract_address",
            "timestamp" => "get_ledger_timestamp",
            "sequence" => "get_ledger_sequence",
            "network_id" => "get_ledger_network_id",
            "sha256" => "compute_hash_sha256",
            "keccak256" => "compute_hash_keccak256",
            "ed25519_verify" => "verify_sig_ed25519",
            "secp256k1_recover" => "recover_key_ecdsa_secp256k1",
            "update_current_contract_wasm" => "update_current_contract_wasm",
            "push_back" => "vec_push_back",
            "push_front" => "vec_push_front",
            _ => return None,
        };
        Some((call, None, close))
    }

    /// Closing bracket of the call whose arguments, after any `::<..>`, start
    /// at `i`.
    fn call_end(&self, mut i: usize) -> Option<usize> {
        if self.is(i, &[":", ":", "<"]) {
            i += 2;
            let mut depth = 0;
            loop {
                match self.at(i) {
                    "<" => depth += 1,
                    ">" => depth -= 1,
                    "" => return None,
                    _ => {}
                }
                i += 1;
                if depth == 0 {
                    break;
                }
            }
        }
        (self.at(i) == "(").then(|| self.pairs[i]).flatten()
    }

    /// First token of the statement or argument that holds token `i`.
    fn statement_start(&self, i: usize, floor: usize) -> usize {
        let mut at = i;
        while at > floor {
            let before = at - 1;
            match self.at(before) {
                ";" | "," | "(" | "[" | "{" => break,
                // `Event { .. }.publish()` goes on; `if x { .. } foo()` does not.
                "}" if self.at(at) != "." => break,
                ")" | "]" | "}" => match self.pairs[before] {
                    Some(open) if open >= floor => at = open,
                    _ => break,
                },
                // The commas in `get::<_, Address>(..)` separate types.
                ">" if self.at(at) == "(" => at = self.turbofish_start(before).unwrap_or(before),
                _ => at = before,
            }
        }
        at
    }

    /// The `<` of the `::<..>` that ends at `end`.
    fn turbofish_start(&self, end: usize) -> Option<usize> {
        let mut depth = 0;
        for i in (0..=end).rev() {
            match self.at(i) {
                ">" => depth += 1,
                "<" => depth -= 1,
                ";" | "{" | "}" => return None,
                _ => {}
            }
            if depth == 0 {
                return (i >= 2 && self.is(i - 2, &[":", ":"])).then_some(i);
            }
        }
        None
    }

    /// The number of the contract error named in `range`, read from the
    /// `Name = 1` lines of the source's own enums.
    fn error_code(&self, range: Range<usize>) -> Option<u32> {
        if let Some(i) = range.clone().find(|i| self.at(*i) == "from_contract_error") {
            return self.at(i + 2).parse().ok();
        }
        let path = range
            .rev()
            .find(|i| *i >= 3 && self.is(i - 2, &[":", ":"]))?;
        let (ty, variant) = (self.at(path - 3), self.at(path));
        let decl = (0..self.tokens.len()).find(|i| self.is(*i, &["enum", ty, "{"]))? + 2;
        (decl..self.pairs[decl]?)
            .find(|i| self.is(*i, &[variant, "="]))
            .and_then(|i| self.at(i + 2).parse().ok())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = r#"
pub enum Error { Bad = 7 }
impl Contract {
    pub fn run(env: Env, a: Address) -> i128 {
        a.require_auth(); // .publish(
        let s = "todo!() .publish(";
        env.storage()
            .persistent()
            .set(&KEY, &env.storage().instance().get::<_, Vec<i128>>(&A).unwrap());
        if s.len() > 0 {
            panic_with_error!(&env, Error::Bad);
        }
        Moved {
            to: todo!("unknown value"),
        }
        .publish(&env);
        map.get(&A)
    }
}
"#;

    #[test]
    fn host_calls_are_found_in_evaluation_order() {
        let doc = RustDoc::new(SOURCE.to_string());
        let f = &doc.functions[0];
        assert_eq!((f.name.as_str(), f.lines.clone()), ("run", 3..18));
        let calls: Vec<_> = f
            .anchors
            .iter()
            .map(|a| (a.anchor.call.as_str(), a.anchor.durability, a.lines.clone()))
            .collect();
        assert_eq!(
            calls,
            [
                ("require_auth", None, 4..5),
                ("get_contract_data", Some(Durability::Instance), 8..9),
                ("put_contract_data", Some(Durability::Persistent), 6..9),
                ("fail_with_error", None, 10..11),
                ("contract_event", None, 12..16),
            ]
        );
        assert_eq!(f.anchors[3].anchor.error_code, Some(7));
        assert_eq!(doc.holes, [13]);
    }

    #[test]
    fn a_statement_starts_before_its_type_arguments() {
        let source = "fn f() {\n  env.storage()\n    .instance()\n    .get::<_, Map<K, V>>(&A)\n    \
                      .require_auth();\n  g(x, a > (b),\n    c.require_auth());\n}";
        let doc = RustDoc::new(source.to_string());
        let lines: Vec<_> = (doc.functions[0].anchors.iter())
            .map(|a| a.lines.clone())
            .collect();
        assert_eq!(lines, [1..4, 1..5, 6..7]);
    }

    #[test]
    fn lifetimes_and_char_literals_are_told_apart() {
        let kinds = |s: &str| -> Vec<TokenKind> { tokenize(s).iter().map(|t| t.kind).collect() };
        use TokenKind::*;
        assert_eq!(kinds("&'a T"), [Punct, Punct, Ident, Ident]);
        assert_eq!(kinds("'\"' x"), [Text, Ident]);
        assert_eq!(kinds(r"'\'' x"), [Text, Ident]);
        assert_eq!(kinds("r#\"a\"b\"# x"), [Text, Ident]);
    }
}
