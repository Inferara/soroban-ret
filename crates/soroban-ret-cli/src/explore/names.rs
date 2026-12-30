//! What each name in the code refers to: where it is defined, and where else
//! it is used.
//!
//! The Rust is read token by token rather than parsed, since what is inside
//! macros counts too. A name whose meaning is not certain is left out.

use super::rust_doc::{Code, RustDoc, TokenKind};
use super::ui::is_keyword;
use super::wat_doc::WatDoc;
use std::collections::HashMap;
use std::ops::Range;

/// Something with a name.
#[derive(Debug)]
pub struct Symbol {
    pub name: String,
    /// What it is, such as "field of Config".
    pub kind: String,
    /// Its type, where the code gives one.
    pub ty: Option<String>,
    pub place: Place,
    /// Lines that define it.
    pub lines: Range<usize>,
    /// Everywhere else that it is named, in order.
    pub uses: Vec<Place>,
}

/// A line, and the characters in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub line: usize,
    pub columns: Range<usize>,
}

/// A name on a line.
#[derive(Clone, Debug)]
pub struct Name {
    pub columns: Range<usize>,
    /// Index of the symbol.
    pub symbol: usize,
}

#[derive(Default)]
pub struct Names {
    pub symbols: Vec<Symbol>,
    /// The names on each line, from left to right.
    lines: HashMap<usize, Vec<Name>>,
}

impl Symbol {
    /// What it is, in one line.
    pub fn describe(&self) -> String {
        let used = match self.uses.len() {
            0 => "not used elsewhere".to_string(),
            1 => "used once".to_string(),
            n => format!("used {n} times"),
        };
        let mut text = self.name.clone();
        // The bytecode's functions have no name but this.
        if !text.starts_with(&format!("{} ", self.kind)) {
            text += &format!(", {}", self.kind);
        }
        // A function's type is its whole signature.
        if let Some(ty) = self.ty.as_ref().filter(|_| self.kind != "function") {
            text += &format!(": {ty}");
        }
        text + &format!(", line {}, {used}", self.place.line + 1)
    }
}

impl Names {
    pub fn on(&self, line: usize) -> &[Name] {
        self.lines.get(&line).map_or(&[], Vec::as_slice)
    }

    /// Symbols other than local ones, to look up by name.
    pub fn global(&self) -> impl Iterator<Item = (usize, &Symbol)> {
        let local = ["local variable", "parameter", "block"];
        let symbols = self.symbols.iter().enumerate();
        symbols.filter(move |(_, s)| !local.contains(&s.kind.as_str()))
    }

    fn define(&mut self, symbol: Symbol) -> usize {
        self.symbols.push(symbol);
        self.symbols.len() - 1
    }

    /// Put every name on its line.
    fn finish(mut self) -> Self {
        for (index, symbol) in self.symbols.iter_mut().enumerate() {
            symbol.uses.sort_by_key(|p| (p.line, p.columns.start));
            for place in symbol.uses.iter().chain([&symbol.place]) {
                self.lines.entry(place.line).or_default().push(Name {
                    columns: place.columns.clone(),
                    symbol: index,
                });
            }
        }
        for names in self.lines.values_mut() {
            names.sort_by_key(|n| n.columns.start);
        }
        self
    }

    pub fn of_rust(doc: &RustDoc) -> Self {
        let code = Code::new(doc);
        let mut open = Vec::new();
        let mut around = Vec::with_capacity(code.tokens.len());
        for (i, pair) in code.pairs.iter().enumerate() {
            if pair.is_some_and(|p| p < i) {
                open.pop();
            }
            around.push(open.last().copied());
            if pair.is_some_and(|p| p > i) {
                open.push(i);
            }
        }
        let mut reader = Reader {
            doc,
            code,
            around,
            names: Names::default(),
            defined: HashMap::new(),
            items: HashMap::new(),
            members: HashMap::new(),
            locals: HashMap::new(),
        };
        reader.items();
        reader.locals();
        reader.uses();
        reader.names.finish()
    }

    pub fn of_wat(doc: &WatDoc) -> Self {
        let mut names = Names::default();
        // By kind and number, or name if the contract kept its names.
        let mut global: HashMap<(&str, &str), usize> = HashMap::new();
        for (n, line) in doc.lines.iter().enumerate() {
            let words = words(line);
            let Some(define) = definition(&words) else {
                continue;
            };
            let (kind, number, column) = define;
            let function = (kind == "func").then(|| doc.function_at(n)).flatten();
            let what = match kind {
                "func" if function.is_none() => "imported host function",
                "func" => "function",
                "type" => "function type",
                other => other,
            };
            let exported = doc.exports.iter().find(|e| e.line == n);
            let symbol = names.define(Symbol {
                name: match exported {
                    Some(export) => format!("function {number} ({})", export.name),
                    None => format!(
                        "{} {number}",
                        if kind == "func" { "function" } else { kind }
                    ),
                },
                kind: what.into(),
                ty: None,
                place: Place {
                    line: n,
                    columns: column..column + number.chars().count(),
                },
                lines: function.map_or(n..n + 1, |f| f.lines.clone()),
                uses: Vec::new(),
            });
            global.insert((kind, number), symbol);
            if let Some((_, name)) = words.iter().find(|(_, word)| word.starts_with('$')) {
                global.insert((kind, name), symbol);
            }
        }

        let mut locals: HashMap<String, usize> = HashMap::new();
        let mut count = 0;
        // The blocks around the line, by how deep they are.
        let mut labels: HashMap<&str, usize> = HashMap::new();
        for (n, line) in doc.lines.iter().enumerate() {
            let words = words(line);
            let place = |column: usize, word: &str| Place {
                line: n,
                columns: column..column + word.chars().count(),
            };
            let starts = doc
                .functions
                .binary_search_by_key(&n, |f| f.lines.start)
                .is_ok();
            if starts {
                (count, locals) = (0, HashMap::new());
                labels.clear();
            }
            let inside = doc.function_at(n);
            // Parameters and locals share one numbering.
            let declares = |word: &str| (starts && word == "param") || word == "local";
            let mut at = 0;
            while let (true, Some((_, word))) = (inside.is_some(), words.get(at)) {
                at += 1;
                if !declares(word) {
                    continue;
                }
                let kind = if *word == "param" {
                    "parameter"
                } else {
                    "local variable"
                };
                let mut own_name = None;
                while let Some((column, ty)) = words.get(at) {
                    if ty.starts_with('$') {
                        own_name = Some((*column, *ty));
                        at += 1;
                        continue;
                    }
                    if !["i32", "i64", "f32", "f64", "v128", "funcref", "externref"].contains(ty) {
                        break;
                    }
                    let (column, shown) = own_name.unwrap_or((*column, ty));
                    let symbol = names.define(Symbol {
                        name: format!("local {count}"),
                        kind: kind.into(),
                        ty: Some(ty.to_string()),
                        place: place(column, shown),
                        lines: n..n + 1,
                        uses: Vec::new(),
                    });
                    locals.insert(count.to_string(), symbol);
                    if let Some((_, name)) = own_name.take() {
                        locals.insert(name.into(), symbol);
                    }
                    count += 1;
                    at += 1;
                }
            }

            let instruction = words.first().map_or("", |(_, word)| *word);
            if let Some((column, label)) = (words.last()).filter(|(_, w)| w.starts_with('@'))
                && line.contains(" ;; label = @")
            {
                let end = block_end(doc, n);
                let symbol = names.define(Symbol {
                    name: format!("{instruction} {label}"),
                    kind: "block".into(),
                    ty: Some(match instruction {
                        "loop" => "a branch to it starts the loop again".into(),
                        _ => format!("a branch to it goes on after line {}", end),
                    }),
                    place: place(*column, label),
                    lines: n..end,
                    uses: Vec::new(),
                });
                labels.insert(label, symbol);
                continue;
            }
            for (i, (column, word)) in words.iter().enumerate() {
                let before = i.checked_sub(1).map_or("", |i| words[i].1);
                let used = match before {
                    "local.get" | "local.set" | "local.tee" => locals.get(*word),
                    "global.get" | "global.set" | "global" => global.get(&("global", *word)),
                    "call" | "return_call" | "ref.func" | "func" => global.get(&("func", *word)),
                    "type" => global.get(&("type", *word)),
                    _ if word.starts_with('@') && instruction.starts_with("br") => labels.get(word),
                    // A table lists its functions one after the other.
                    _ if instruction == "elem" && i > 3 => global.get(&("func", *word)),
                    _ => None,
                };
                if let Some(symbol) = used {
                    let symbol = &mut names.symbols[*symbol];
                    let place = place(*column, word);
                    if place != symbol.place {
                        symbol.uses.push(place);
                    }
                }
            }
        }
        names.finish()
    }
}

/// The words of a line of bytecode with their columns, without the brackets
/// around them and what is in quotes or, after the code, in a comment. A name
/// with unusual characters, `$".."`, is one word.
fn words(line: &str) -> Vec<(usize, &str)> {
    let mut end = line.len();
    let mut words = Vec::new();
    let mut start = None;
    let mut quoted = false;
    let mut name = false;
    for (column, (at, c)) in line.char_indices().enumerate() {
        if !quoted {
            if line[at..].starts_with("  ;; ") {
                end = at;
                break;
            }
            name = c == '"' && start.is_some_and(|(_, from)| &line[from..at] == "$");
        }
        let separates = !name && (quoted || " ();\"".contains(c));
        if separates && let Some((column, from)) = start.take() {
            words.push((column, &line[from..at]));
        } else if !separates && start.is_none() {
            start = Some((column, at));
        }
        if c == '"' {
            quoted = !quoted;
            // Embedded data can be very long, and names nothing.
            if words.first().is_some_and(|(_, word)| *word == "data") {
                return words;
            }
        }
    }
    if let Some((column, from)) = start {
        words.push((column, &line[from..end]));
    }
    words
}

/// What a line of the module defines, as `(type (;0;) ..`.
fn definition<'a>(words: &[(usize, &'a str)]) -> Option<(&'a str, &'a str, usize)> {
    let mut at = 0;
    if words.first()?.1 == "import" {
        // Its two names are in quotes.
        at = 1;
    }
    let kind = words.get(at)?.1;
    if !["type", "func", "global"].contains(&kind) {
        return None;
    }
    // A name comes first, and `(@name "..")` after it if others have it too.
    let is_name = |word: &str| word.starts_with('$') || word == "@name";
    let mut after = words.iter().skip(at + 1);
    let (column, number) = after.find(|(_, word)| !is_name(word))?;
    let is_number = number.bytes().all(|b| b.is_ascii_digit());
    is_number.then_some((kind, *number, *column))
}

/// The line after the `end` of the block that starts at `line`.
fn block_end(doc: &WatDoc, line: usize) -> usize {
    let indent = |n: usize| {
        let line = &doc.lines[n];
        line.len() - line.trim_start().len()
    };
    let deep = indent(line);
    let ends = |n: &usize| indent(*n) <= deep && doc.lines[*n].trim_start().starts_with("end");
    let end = (line + 1..doc.lines.len()).find(ends);
    end.map_or(line + 1, |end| end + 1)
}

struct Local {
    symbol: usize,
    /// Tokens where the name stands for it.
    scope: Range<usize>,
}

struct Reader<'a> {
    doc: &'a RustDoc,
    code: Code<'a>,
    /// For each token, the bracket that it is in.
    around: Vec<Option<usize>>,
    names: Names,
    /// Tokens that define a symbol.
    defined: HashMap<usize, usize>,
    /// Types, functions, constants and imports.
    items: HashMap<&'a str, usize>,
    /// Fields and variants by their type, and by their own name.
    members: HashMap<&'a str, Vec<(&'a str, usize)>>,
    locals: HashMap<&'a str, Vec<Local>>,
}

impl<'a> Reader<'a> {
    fn is_name(&self, i: usize) -> bool {
        let named = |t: &super::rust_doc::Token| t.kind == TokenKind::Ident;
        self.code.tokens.get(i).is_some_and(named) && !is_keyword(self.code.at(i))
    }

    fn place(&self, i: usize) -> Place {
        let token = self.code.tokens[i];
        let start = self.doc.lines[token.line].start;
        let column = |to: usize| self.code.text[start..to].chars().count();
        Place {
            line: token.line,
            columns: column(token.start)..column(token.end),
        }
    }

    fn line(&self, i: usize) -> usize {
        let last = self.code.tokens.len().saturating_sub(1);
        self.code.tokens.get(i.min(last)).map_or(0, |t| t.line)
    }

    /// The code of some tokens, on one line.
    fn text(&self, tokens: Range<usize>) -> Option<String> {
        let first = self.code.tokens.get(tokens.start)?;
        let last = self.code.tokens.get(tokens.end.checked_sub(1)?)?;
        let text = self.code.text.get(first.start..last.end)?;
        Some(text.split_whitespace().collect::<Vec<_>>().join(" "))
    }

    fn define(
        &mut self,
        i: usize,
        kind: String,
        ty: Option<String>,
        tokens: Range<usize>,
    ) -> usize {
        let symbol = self.names.define(Symbol {
            name: self.code.at(i).into(),
            kind,
            ty,
            place: self.place(i),
            lines: self.line(tokens.start)..self.line(tokens.end.saturating_sub(1)) + 1,
            uses: Vec::new(),
        });
        self.defined.insert(i, symbol);
        symbol
    }

    /// The first of `stops` from `i` on that is not inside brackets.
    fn find(&self, mut i: usize, stops: &[&str]) -> usize {
        while i < self.code.tokens.len() {
            if stops.contains(&self.code.at(i)) {
                return i;
            }
            i = match self.code.at(i) {
                "(" | "[" | "{" => self.code.pairs[i].unwrap_or(i) + 1,
                ")" | "]" | "}" => return i,
                _ => i + 1,
            };
        }
        i
    }

    /// The end of a type, which goes up to a comma outside its `<..>`.
    fn type_end(&self, mut i: usize, stops: &[&str]) -> usize {
        let mut depth = 0;
        while i < self.code.tokens.len() {
            match self.code.at(i) {
                "<" => depth += 1,
                // Not the end of an arrow.
                ">" if self.code.at(i - 1) != "-" => depth -= 1,
                ")" | "]" | "}" => return i,
                "(" | "[" => i = self.code.pairs[i].unwrap_or(i),
                stop if depth == 0 && stops.contains(&stop) => return i,
                _ => {}
            }
            i += 1;
        }
        i
    }

    /// The end of the bracket that `i` is in.
    fn close(&self, i: usize) -> usize {
        let open = self.around.get(i).copied().flatten();
        open.and_then(|open| self.code.pairs[open])
            .unwrap_or(self.code.tokens.len())
    }

    fn items(&mut self) {
        let mut i = 0;
        while i < self.code.tokens.len() {
            let at = i;
            i += 1;
            let word = self.code.at(at);
            if self.code.tokens[at].kind != TokenKind::Ident {
                continue;
            }
            if word == "use" {
                let end = self.find(at, &[";"]);
                let from = self.code.at(at + 1);
                for n in at + 1..end {
                    let last = matches!(self.code.at(n + 1), "," | "}" | ";");
                    if self.is_name(n) && last {
                        let symbol =
                            self.define(n, format!("imported from `{from}`"), None, at..end);
                        self.items.entry(self.code.at(n)).or_insert(symbol);
                    }
                }
                i = end;
                continue;
            }
            if !matches!(
                word,
                "struct" | "enum" | "trait" | "type" | "const" | "static" | "fn" | "mod"
            ) || !self.is_name(at + 1)
                || self.code.at(at - usize::from(at > 0)) == "*"
            {
                continue;
            }
            let body = self.find(at + 1, &["{", ";"]);
            let end = match self.code.at(body) {
                "{" => self.code.pairs[body].unwrap_or(body) + 1,
                _ => body + 1,
            };
            let kind = match word {
                "fn" => "function",
                "const" => "constant",
                word => word,
            };
            let ty = match word {
                "fn" => self.text(at..body),
                "const" | "static" if self.code.at(at + 2) == ":" => {
                    self.text(at + 3..self.type_end(at + 3, &["=", ";"]))
                }
                _ => None,
            };
            let owner = self.code.at(at + 1);
            let symbol = self.define(at + 1, kind.into(), ty, at..end);
            self.items.entry(owner).or_insert(symbol);
            if !matches!(word, "struct" | "enum") || self.code.at(body) != "{" {
                continue;
            }
            let mut n = body + 1;
            while n + 1 < end {
                match self.code.at(n) {
                    "#" => {
                        n = self.code.pairs.get(n + 1).copied().flatten().unwrap_or(n) + 1;
                        continue;
                    }
                    "pub" => {
                        let limited = self.code.at(n + 1) == "(";
                        let after = self.code.pairs.get(n + 1).copied().flatten();
                        n = if limited {
                            after.unwrap_or(n) + 1
                        } else {
                            n + 1
                        };
                        continue;
                    }
                    _ => {}
                }
                let next = self.type_end(n, &[","]);
                if self.is_name(n) {
                    let (kind, ty) = match word {
                        "struct" => ("field", self.text(n + 2..next)),
                        _ => ("variant", self.text(n..next).filter(|_| next > n + 1)),
                    };
                    let kind = format!("{kind} of {owner}");
                    let symbol = self.define(n, kind, ty, n..next);
                    let member = self.code.at(n);
                    self.members
                        .entry(member)
                        .or_default()
                        .push((owner, symbol));
                }
                n = next + 1;
            }
            i = end;
        }
    }

    fn local(
        &mut self,
        i: usize,
        kind: &str,
        ty: Option<String>,
        whole: Range<usize>,
        scope: Range<usize>,
    ) {
        let symbol = self.define(i, kind.into(), ty, whole);
        let locals = self.locals.entry(self.code.at(i)).or_default();
        locals.push(Local { symbol, scope });
    }

    /// The names that a pattern gives to parts of a value.
    fn bindings(&self, pattern: Range<usize>) -> Vec<usize> {
        let words = pattern.clone().filter(|i| self.code.at(*i) != "mut");
        let alone = words.count() == 1;
        let binds = |i: &usize| {
            let i = *i;
            let name = self.code.at(i);
            self.is_name(i)
                && name != "_"
                // A constant or a variant, unless it is all there is.
                && (alone || !name.starts_with(char::is_uppercase))
                && !matches!(self.code.at(i + 1), "(" | "{" | "!")
                // A path, or a field that is given another name.
                && (self.code.at(i + 1) != ":" || i + 1 == pattern.end)
                && !(i >= 2 && self.code.is(i - 2, &[":", ":"]))
        };
        pattern.clone().filter(binds).collect()
    }

    fn locals(&mut self) {
        for i in 0..self.code.tokens.len() {
            match (self.code.at(i), self.code.tokens[i].kind) {
                ("fn", TokenKind::Ident) => self.parameters(i),
                ("let", TokenKind::Ident) => self.variable(i),
                ("for", TokenKind::Ident) => {
                    let end = self.find(i + 1, &["in", "{", ";"]);
                    if self.code.at(end) != "in" {
                        continue;
                    }
                    let block = self.find(end, &["{", ";"]);
                    for n in self.bindings(i + 1..end) {
                        let scope = block
                            ..self
                                .code
                                .pairs
                                .get(block)
                                .copied()
                                .flatten()
                                .unwrap_or(block);
                        self.local(n, "local variable", None, i..block, scope);
                    }
                }
                ("match", TokenKind::Ident) => self.arms(i),
                ("|", _) => {
                    let opens =
                        i > 0 && matches!(self.code.at(i - 1), "(" | "," | "=" | "move" | "{");
                    let end = self.find(i + 1, &["|", ";", "{"]);
                    if opens && self.code.at(end) == "|" {
                        for n in self.closure_bindings(i + 1..end) {
                            let scope = end..self.close(i);
                            self.local(n, "parameter", None, i..end + 1, scope);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn closure_bindings(&self, pattern: Range<usize>) -> Vec<usize> {
        let mut found = Vec::new();
        let mut at = pattern.start;
        while at < pattern.end {
            let end = self.type_end(at, &[",", "|"]).min(pattern.end);
            let ty = (at..end).find(|n| self.code.at(*n) == ":").unwrap_or(end);
            found.extend(self.bindings(at..ty));
            at = end + 1;
        }
        found
    }

    fn parameters(&mut self, i: usize) {
        let open = self.find(i + 1, &["(", "{", ";"]);
        let Some(close) = self.code.pairs.get(open).copied().flatten() else {
            return;
        };
        let body = self.find(close, &["{", ";"]);
        // `find` stops at the closing bracket itself.
        let body = if body == close {
            self.find(close + 1, &["{", ";"])
        } else {
            body
        };
        let end = self.code.pairs.get(body).copied().flatten().unwrap_or(body);
        let mut at = open + 1;
        while at < close {
            let colon = self.type_end(at, &[":", ","]);
            let next = self.type_end(at, &[","]);
            if self.code.at(colon) == ":" {
                for n in self.bindings(at..colon) {
                    let ty = self.text(colon + 1..next);
                    self.local(n, "parameter", ty, at..next, body..end);
                }
            }
            at = next + 1;
        }
    }

    fn variable(&mut self, i: usize) {
        let end = self.find(i + 1, &["=", ":", ";"]);
        // A path in the pattern, such as `Some` or `Key::Admin(x)`.
        let mut end = end;
        while self.code.is(end, &[":", ":"]) {
            end = self.find(end + 2, &["=", ":", ";"]);
        }
        let mut value = end;
        let mut ty = None;
        if self.code.at(end) == ":" {
            value = self.type_end(end + 1, &["=", ";"]);
            ty = self.text(end + 1..value);
        }
        let found = self.bindings(i + 1..end);
        let conditional = i > 0 && matches!(self.code.at(i - 1), "if" | "while" | "&");
        let (whole, scope) = if conditional {
            let block = self.find(value, &["{", ";"]);
            let close = self.code.pairs.get(block).copied().flatten();
            (i..block, block..close.unwrap_or(block))
        } else {
            let stop = self.find(value, &[";"]);
            // What it is read from storage as.
            if ty.is_none() && found.len() == 1 {
                ty = self.value_type(value + 1..stop);
            }
            (i..stop + 1, stop..self.close(i))
        };
        for n in found {
            self.local(
                n,
                "local variable",
                ty.clone(),
                whole.clone(),
                scope.clone(),
            );
        }
    }

    /// The type of a value, where it is written out: `Config { .. }`, or
    /// `get::<_, Config>(..).unwrap()`.
    fn value_type(&self, value: Range<usize>) -> Option<String> {
        let first = value.start;
        if self.is_name(first)
            && self.code.at(first + 1) == "{"
            && self.code.pairs[first + 1].is_some_and(|close| close + 1 == value.end)
        {
            return self.text(first..first + 1);
        }
        let get = value
            .clone()
            .rev()
            .find(|n| self.code.is(*n, &["get", ":", ":", "<", "_", ","]))?;
        let end = self.type_end(get + 6, &[">"]);
        // `type_end` counts the closing `>` of `get::<..>` as one too many.
        let end = (get + 6..=end).find(|n| self.code.is(*n, &[">", "("]))?;
        let close = self.code.pairs.get(end + 1).copied().flatten()?;
        let ty = self.text(get + 6..end)?;
        match self.text(close + 1..value.end) {
            Some(rest) if rest.is_empty() => Some(format!("Option<{ty}>")),
            Some(rest) if rest.starts_with(". unwrap") || rest.starts_with(".unwrap") => {
                // Nothing may follow that makes something else of it.
                let open = self.find(close + 1, &["("]);
                let last = self.code.pairs.get(open).copied().flatten()?;
                (last + 1 == value.end).then_some(ty)
            }
            _ => None,
        }
    }

    fn arms(&mut self, i: usize) {
        let mut open = self.find(i + 1, &["{", ";"]);
        // `match if a { .. } else { .. } { arms }`
        while let Some(close) = self.code.pairs.get(open).copied().flatten()
            && let next @ ("{" | "else") = self.code.at(close + 1)
        {
            open = if next == "else" {
                self.find(close + 2, &["{", ";"])
            } else {
                close + 1
            };
        }
        if self.code.at(open) != "{" {
            return;
        }
        let close = self.code.pairs[open].unwrap_or(open);
        let mut at = open + 1;
        while at < close {
            let mut arrow = self.find(at, &["=", "}"]);
            while arrow < close && !self.code.is(arrow, &["=", ">"]) {
                arrow = self.find(arrow + 1, &["=", "}"]);
            }
            if arrow >= close {
                return;
            }
            let body = arrow + 2;
            let end = match self.code.at(body) {
                "{" => self.code.pairs[body].unwrap_or(body) + 1,
                _ => self.type_end_of_value(body, close),
            };
            let guard = (at..arrow)
                .find(|n| self.code.at(*n) == "if")
                .unwrap_or(arrow);
            for n in self.bindings(at..guard) {
                if self.code.at(n).starts_with(char::is_uppercase) {
                    continue;
                }
                self.local(n, "local variable", None, at..arrow, guard..end);
            }
            at = end + usize::from(self.code.at(end) == ",");
        }
    }

    fn type_end_of_value(&self, from: usize, close: usize) -> usize {
        self.find(from, &[","]).min(close)
    }

    /// Link every name to what it stands for.
    fn uses(&mut self) {
        for i in 0..self.code.tokens.len() {
            if !self.is_name(i) || self.defined.contains_key(&i) {
                continue;
            }
            if let Some(symbol) = self.resolve(i) {
                let place = self.place(i);
                self.names.symbols[symbol].uses.push(place);
            }
        }
    }

    fn resolve(&self, i: usize) -> Option<usize> {
        let name = self.code.at(i);
        let before = i.checked_sub(1).map_or("", |b| self.code.at(b));
        let after = self.code.at(i + 1);
        let member = |owner: &str| {
            let members = self.members.get(name)?;
            members.iter().find(|(o, _)| *o == owner).map(|(_, s)| *s)
        };
        if before == "." {
            if after == "(" || self.code.is(i + 1, &[":", ":"]) {
                return None;
            }
            let members = self.members.get(name)?;
            let fields = |s: &usize| self.names.symbols[*s].kind.starts_with("field");
            let fields: Vec<usize> = members.iter().map(|(_, s)| *s).filter(fields).collect();
            // By the type of the variable, if that is known.
            let value = i.checked_sub(2)?;
            let typed = (self.is_name(value) && self.code.at(value.wrapping_sub(1)) != ".")
                .then(|| self.variable_at(value))
                .flatten()
                .and_then(|s| self.names.symbols[s].ty.as_deref());
            return match typed {
                Some(ty) => member(ty.trim_start_matches(['&', ' ']).trim_start_matches("mut ")),
                None => (fields.len() == 1).then(|| fields[0]),
            };
        }
        if i >= 3 && self.code.is(i - 2, &[":", ":"]) {
            let owner = self.code.at(i - 3);
            let item = self.items.get(name).copied().filter(|s| {
                let own = owner == "Self" || self.items.contains_key(owner);
                own && self.names.symbols[*s].kind == "function"
            });
            return member(owner).or(item);
        }
        let labels = after == ":" && self.code.at(i + 2) != ":";
        if labels && matches!(before, "{" | ",") {
            let open = self.around[i].filter(|open| self.code.at(*open) == "{")?;
            return member(self.code.at(open.checked_sub(1)?));
        }
        self.variable_at(i)
            .or_else(|| self.items.get(name).copied())
    }

    /// The variable that a name stands for: of those by that name, the one
    /// that was brought in last.
    fn variable_at(&self, i: usize) -> Option<usize> {
        let named = self.locals.get(self.code.at(i))?.iter();
        let in_scope = named.filter(|local| local.scope.contains(&i));
        in_scope
            .max_by_key(|local| local.scope.start)
            .map(|l| l.symbol)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::wat_doc::two_functions;

    /// `source` marks a use as `«name»` and its definition as `‹name›`.
    fn check(source: &str) {
        let mut text = String::new();
        let mut marks: Vec<(usize, usize, bool)> = Vec::new();
        let (mut line, mut column) = (0, 0);
        for c in source.chars() {
            match c {
                '«' | '‹' => marks.push((line, column, c == '«')),
                '»' | '›' => {}
                c => {
                    text.push(c);
                    (line, column) = if c == '\n' {
                        (line + 1, 0)
                    } else {
                        (line, column + 1)
                    };
                }
            }
        }
        let names = Names::of_rust(&RustDoc::new(text));
        let at = |line: usize, column: usize| {
            let mut on = names.on(line).iter();
            let name = on.find(|n| n.columns.start == column);
            name.unwrap_or_else(|| panic!("nothing at {line}:{column} of {source}"))
        };
        let (line, column, _) = marks.iter().find(|m| !m.2).unwrap();
        let symbol = &names.symbols[at(*line, *column).symbol];
        assert_eq!(
            (symbol.place.line, symbol.place.columns.start),
            (*line, *column)
        );
        let uses: Vec<(usize, usize)> = symbol
            .uses
            .iter()
            .map(|p| (p.line, p.columns.start))
            .collect();
        let marked = marks.iter().filter(|m| m.2);
        let expected: Vec<(usize, usize)> = marked.map(|m| (m.0, m.1)).collect();
        assert_eq!(uses, expected, "{source}");
    }

    #[test]
    fn rust_names_are_followed_through_scopes() {
        // A later variable by the same name takes over, after its own value.
        check(
            "fn f(‹a›: u32) { let b = «a»; { let a = «a» + 1; g(a); } «a»; }\nfn g(a: u32) { a; }",
        );
        check("fn f() { let mut ‹x›; if c { «x» = 1; } else { let x = 2; x; } vec![&env, «x»]; }");
        check("fn f(v: u32) { for ‹i› in 0..v { «i»; for i in 0..i2 { i; } «i» } i; }");
        check("fn f(o: O) { if let Some(‹x›) = o.x { «x».y(); } else { x; } }");
        check("fn f(k: K) { match k { K::A(‹v›) if «v» > 1 => «v», K::B(v) => { v } _ => v, } }");
        check("fn f() { it.fold(0, |‹sum›: i128, i| «sum» + i); sum; }");
        check("fn f(e: Env) { let (‹a›, b): (u32, u32) = e.get(); (b, «a») }");
        check("fn f(‹é›: u32) { \"é\"; «é»; } // é");
        check("fn f() { let ‹RZ› = 1; match x { A => «RZ», _ => 2 } }");
        check("fn f(p: P) { let P { q: ‹r›, s } = p; q; «r»; }");
    }

    #[test]
    fn rust_items_are_followed_by_type() {
        check("use sdk::{‹Address›, Env};\nfn f(a: «Address») -> Vec<«Address»> { env.Address() }");
        check(
            "enum K { ‹A›(u32), B }\nenum L { A }\nfn f() { «K»; }"
                .replace("«K»", "K::«A»(L::A)")
                .as_str(),
        );
        check("struct ‹S› { a: u32 }\nfn f() -> «S» { «S» { a: 1 } }");
        check("struct S { pub ‹a›: Map<A, B>, b: u32 }\nfn f(a: u32) { S { «a»: a, b }; }");
        // Two types have a field by this name: the variable's type decides.
        let two = "struct S { ‹a›: u32 }\nstruct T { a: u32 }\nfn f(s: S, t: &T, u: U) {\n \
                   let r = e.storage().get::<_, S>(&K::S).unwrap();\n let l = T { a: s.«a» };\n \
                   s.«a»; t.a; r.«a»; l.a; u.a; w.a; s.a(); }";
        check(two);
        check(
            "struct S { ‹a›: u32 }\nfn f() { g().«a» + h.b; }"
                .replace("h.a.b", "h.b")
                .as_str(),
        );
        check("impl C { fn ‹f›() { Self::«f»(); C2::f(); } }");
        check("const ‹KEY›: Symbol = s!(\"KEY\");\nfn f() { get(&«KEY»); }");
    }

    #[test]
    fn a_type_is_known_where_it_is_written() {
        let source = "struct S { a: Vec<(u32, S)>, b: u32 }\nfn f(s: Vec<S>, t: u32) -> S {\n \
                      let x = e.get::<_, Map<S, S>>(&k).unwrap();\n let y = e.get::<_, S>(&k);\n \
                      let z = e.get::<_, S>(&k).unwrap().b;\n let w: S = g(); }";
        let names = Names::of_rust(&RustDoc::new(source.into()));
        let ty = |name: &str| {
            let symbol = names.symbols.iter().find(|s| s.name == name).unwrap();
            symbol.ty.as_deref()
        };
        assert_eq!(ty("a"), Some("Vec<(u32, S)>"));
        assert_eq!(ty("s"), Some("Vec<S>"));
        assert_eq!(ty("f"), Some("fn f(s: Vec<S>, t: u32) -> S"));
        assert_eq!(ty("x"), Some("Map<S, S>"));
        assert_eq!(ty("y"), Some("Option<S>"));
        assert_eq!(ty("z"), None);
        assert_eq!(ty("w"), Some("S"));
    }

    fn fixture(name: &str) -> Vec<u8> {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures");
        std::fs::read(format!("{folder}/{name}.wasm")).unwrap()
    }

    #[test]
    fn calls_of_functions_with_odd_names_are_followed() {
        for called in [["a, b", "c, d"], ["a  ;; b", "c(;0;)"], ["same", "same"]] {
            let doc = WatDoc::new(&two_functions(called)).unwrap();
            let names = Names::of_wat(&doc);
            let call = |line: &String| line.trim_start().starts_with("call ");
            let on = names.on(doc.lines.iter().position(call).unwrap());
            assert_eq!(on.len(), 1, "{called:?}");
            assert_eq!(names.symbols[on[0].symbol].name, "function 1 (again)");
        }
    }

    #[test]
    fn bytecode_names_agree_with_the_code() {
        let doc = WatDoc::new(&fixture("blend")).unwrap();
        let names = Names::of_wat(&doc);
        let text = |place: &Place| {
            let line = doc.lines[place.line].chars();
            let columns = place.columns.clone();
            line.skip(columns.start)
                .take(columns.len())
                .collect::<String>()
        };
        let mut calls = 0;
        for (n, line) in doc.lines.iter().enumerate() {
            let word = line.trim_start().split(' ').next().unwrap();
            let expected = match word {
                "call" | "local.get" | "local.set" | "local.tee" | "global.get" | "br"
                | "br_if" => 1,
                "call_indirect" => 1,
                "br_table" => line.matches('@').count(),
                _ => continue,
            };
            let on = names.on(n);
            assert_eq!(on.len(), expected, "{line}");
            for name in on {
                let symbol = &names.symbols[name.symbol];
                let shown = text(&Place {
                    line: n,
                    columns: name.columns.clone(),
                });
                match word {
                    "call" => {
                        calls += 1;
                        assert!(symbol.name.starts_with(&format!("function {shown}")));
                        assert_eq!(text(&symbol.place), shown);
                    }
                    "br" | "br_if" | "br_table" => {
                        // Inside the block, and it is labeled so.
                        assert!(symbol.lines.contains(&n));
                        assert_eq!(text(&symbol.place), shown);
                    }
                    "global.get" | "call_indirect" => {}
                    _ => {
                        assert_eq!(symbol.name, format!("local {shown}"));
                        let own = doc.function_at(n).unwrap();
                        assert!(own.lines.contains(&symbol.place.line));
                    }
                }
            }
        }
        assert!(calls > 100);
        let deposit = names
            .symbols
            .iter()
            .find(|s| s.name.ends_with("(deposit)"))
            .unwrap();
        assert_eq!(deposit.name, "function 116 (deposit)");
        assert!(doc.lines[deposit.uses[0].line].contains("(export \"deposit\""));
    }

    #[test]
    fn every_name_found_in_real_contracts_is_that_name() {
        for contract in ["blend", "test_udt", "test_auth", "test_liquidity_pool"] {
            let options = soroban_ret::DecompileOptions::default();
            let result = soroban_ret::decompile_with_options(&fixture(contract), &options);
            let doc = RustDoc::new(result.unwrap().source);
            let names = Names::of_rust(&doc);
            for symbol in &names.symbols {
                for place in symbol.uses.iter().chain([&symbol.place]) {
                    let line = doc.line(place.line).chars();
                    let columns = place.columns.clone();
                    let text: String = line.skip(columns.start).take(columns.len()).collect();
                    assert_eq!(text, symbol.name);
                }
            }
        }
    }
}
