//! The type of the value a contract stores under each storage key, from the
//! evidence the bytecode gives (campaign stage 3b).
//!
//! `env.storage().<kind>().get(&key)` is generic over its value type. When the
//! lifter cannot see a typed use of the result, rustc cannot infer it
//! (E0282/E0283/E0284), and when the result flows into a context of another
//! type, rustc infers the WRONG type and the recompiled contract decodes the
//! stored value as something it is not. This module collects, per contract,
//! what each key is proven to hold, and annotates every read of that key with
//! it (`get::<_, T>(&key)`, through the `CastAs { StorageGet, T }` vehicle).
//!
//! Evidence, per (storage kind, key shape):
//!
//! - **Typed writes** (required). `set(&key, &v)` where `v` is a parameter
//!   of a spec type, or a struct / enum literal. Every value the contract
//!   stores under the key is then a `T`, so reading it as `T` succeeds and
//!   fails on the same states as the original's read.
//! - **The decode of a read** (confirms or conflicts). The SDK decodes a
//!   stored struct with `map_unpack_to_linear_memory` over the struct's
//!   field-name array; the lifter records the struct named by that exact
//!   field list when exactly one spec struct has it ([`StoredTypeEvidence`],
//!   collected in `pattern::lifter`). The type is what the original reads,
//!   but the KEY attached to the read is the lifter's recovery, which inside
//!   inlined helpers can name the wrong variant (blend pools: a temporary
//!   auction read keyed `ResConfig`). So a decode never creates an entry on
//!   its own: it only adds its type, which turns a disagreement into a
//!   conflict.
//! - **Typed consumers already proven** (confirm or conflict, same reason):
//!   a read that is `require_auth()`-ed (an `Address`), and reads already
//!   annotated with a concrete type (the storage try-get lowering, the
//!   fallible-getter rebuild).
//!
//! A key whose evidence names two types gets no entry. `Val` is never
//! evidence. A write whose key shape is unknown could have written anything
//! of its storage kind, so it cancels every entry of that kind not also
//! confirmed by a decode.
//!
//! The key shape ignores the payload of an enum variant (`Balance(addr)` is
//! `Balance`): the evidence is pooled over every payload the contract uses,
//! and a variant stored with two types gets no entry.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use stellar_xdr::ScSpecTypeDef;

use super::correctness::{
    for_each_expr_in_stmts, for_each_subexpr, map_exprs_in_stmts, map_subexprs,
};
use super::high_level_ir::FnParam;
use super::soroban_ir::{SorobanExpr, SorobanStmt, StorageType};
use crate::spec::registry::TypeRegistry;

/// What a storage key looks like, independent of the optimizer's rendering:
/// `DataKey::Admin` and `vec![Symbol("Admin")]` are the same key.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KeyShape {
    /// An enum variant key (`vec![Symbol(name), payload..]`), payload ignored.
    Variant(String),
    /// A bare symbol key (`symbol_short!("name")`).
    Symbol(String),
    /// A string key (`String::from_str(&env, "name")`).
    Str(String),
}

/// One stored-type observation made by the lifter at a decode site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredTypeEvidence {
    pub storage_type: StorageType,
    pub key: KeyShape,
    pub type_name: String,
}

fn kind_index(st: StorageType) -> u8 {
    match st {
        StorageType::Persistent => 0,
        StorageType::Temporary => 1,
        StorageType::Instance => 2,
    }
}

/// Immutable single-binding `let`s of a body, for resolving a key or value
/// that is reached through a variable. A name bound twice, or assigned, is
/// left out (it does not denote one value).
pub fn single_lets(stmts: &[SorobanStmt]) -> HashMap<String, SorobanExpr> {
    fn walk(stmts: &[SorobanStmt], seen: &mut HashMap<String, Option<SorobanExpr>>) {
        for s in stmts {
            match s {
                SorobanStmt::Let { name, value, .. } => {
                    seen.entry(name.clone())
                        .and_modify(|v| *v = None)
                        .or_insert_with(|| Some(value.clone()));
                }
                SorobanStmt::Assign { target, .. } => {
                    seen.insert(target.clone(), None);
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk(then_body, seen);
                    walk(else_body, seen);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        walk(&a.body, seen);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => walk(body, seen),
                _ => {}
            }
        }
    }
    let mut seen = HashMap::new();
    walk(stmts, &mut seen);
    seen.into_iter()
        .filter_map(|(k, v)| v.map(|v| (k, v)))
        .collect()
}

fn var_name(e: &SorobanExpr) -> Option<String> {
    match e {
        SorobanExpr::Local(i) => Some(format!("var_{i}")),
        SorobanExpr::NamedLocal(n) => Some(n.clone()),
        _ => None,
    }
}

/// The shape of a storage key expression, following variables and `.clone()`.
pub fn key_shape(key: &SorobanExpr, lets: &HashMap<String, SorobanExpr>) -> Option<KeyShape> {
    key_shape_depth(key, lets, 0)
}

fn key_shape_depth(
    key: &SorobanExpr,
    lets: &HashMap<String, SorobanExpr>,
    depth: u8,
) -> Option<KeyShape> {
    if depth > 8 {
        return None;
    }
    match key {
        SorobanExpr::EnumConstruct { variant, .. } => Some(KeyShape::Variant(variant.clone())),
        SorobanExpr::VecConstruct(items) => match items.first() {
            Some(SorobanExpr::SymbolLiteral(s)) => Some(KeyShape::Variant(s.clone())),
            _ => None,
        },
        SorobanExpr::SymbolLiteral(s) => Some(KeyShape::Symbol(s.clone())),
        SorobanExpr::StringLiteral(s) => Some(KeyShape::Str(s.clone())),
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "clone" && args.is_empty() => key_shape_depth(object, lets, depth + 1),
        e => {
            let name = var_name(e)?;
            key_shape_depth(lets.get(&name)?, lets, depth + 1)
        }
    }
}

/// The Rust type of a written value, when the IR proves it.
fn written_type(
    value: &SorobanExpr,
    params: &[FnParam],
    lets: &HashMap<String, SorobanExpr>,
    registry: &TypeRegistry,
    prior: Option<&StoredTypes>,
    depth: u8,
) -> Option<String> {
    if depth > 8 {
        return None;
    }
    match value {
        SorobanExpr::Param(p) => {
            let param = params.iter().find(|fp| fp.name == *p)?;
            if matches!(param.type_def, ScSpecTypeDef::Val) {
                return None;
            }
            crate::pipeline::spec_type_to_string(&param.type_def)
        }
        SorobanExpr::StructConstruct { type_name, .. }
            if registry.structs.contains_key(type_name) =>
        {
            Some(type_name.clone())
        }
        SorobanExpr::EnumConstruct { type_name, .. }
            if registry.unions.contains_key(type_name)
                || registry.enums.contains_key(type_name) =>
        {
            Some(type_name.clone())
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "clone" && args.is_empty() => {
            written_type(object, params, lets, registry, prior, depth + 1)
        }
        // A value read back unwrapped from a key whose stored type an earlier
        // pass proved (phoenix's `p_admin`, an `AdminChange`).
        SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap: true,
            on_missing: None,
        } => prior?
            .type_of(*storage_type, &key_shape(key, lets)?)
            .map(str::to_string),
        // A field of a value whose struct type is proven has the type the
        // spec gives that field (phoenix's `accept_admin` stores
        // `p_admin.new_admin`, an `AdminChange`'s `Address`).
        SorobanExpr::FieldAccess { object, field } => {
            let owner = written_type(object, params, lets, registry, prior, depth + 1)?;
            let def = registry.structs.get(&owner)?;
            let f = def
                .fields
                .iter()
                .find(|f| f.name.to_utf8_string_lossy() == *field)?;
            if matches!(f.type_, ScSpecTypeDef::Val) {
                return None;
            }
            crate::pipeline::spec_type_to_string(&f.type_)
        }
        e => {
            let name = var_name(e)?;
            written_type(lets.get(&name)?, params, lets, registry, prior, depth + 1)
        }
    }
}

/// A concrete annotation type (not `Val` or a type built over it).
fn is_concrete(ty: &str) -> bool {
    !ty.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|t| t == "Val")
}

#[derive(Default)]
struct Entry {
    types: BTreeSet<String>,
    decoded: bool,
    written: bool,
    /// A write to this key whose value type the IR does not prove (a lost
    /// value, a literal, a `Val`): it may have stored anything, so no read of
    /// the key is annotated, whatever else is known (PR #95 review).
    unknown_write: bool,
}

/// The per-contract table of proven stored-value types.
#[derive(Default)]
pub struct StoredTypes {
    entries: BTreeMap<(u8, KeyShape), Entry>,
    /// Storage kinds that a write with an unknown key may have written to.
    blind_writes: BTreeSet<u8>,
}

impl StoredTypes {
    /// Collect evidence from the lifter's decode observations and from every
    /// function body.
    pub fn collect<'a>(
        decoded: &[StoredTypeEvidence],
        functions: impl IntoIterator<Item = (&'a [SorobanStmt], &'a [FnParam])>,
        registry: &TypeRegistry,
    ) -> Self {
        let functions: Vec<_> = functions.into_iter().collect();
        let first = Self::collect_pass(decoded, &functions, registry, None);
        // A write of a field of a value read from storage is typed by what
        // the first pass proved that key holds; the second pass sees it.
        if first.entries.values().any(|e| e.unknown_write) {
            Self::collect_pass(decoded, &functions, registry, Some(&first))
        } else {
            first
        }
    }

    fn collect_pass(
        decoded: &[StoredTypeEvidence],
        functions: &[(&[SorobanStmt], &[FnParam])],
        registry: &TypeRegistry,
        prior: Option<&StoredTypes>,
    ) -> Self {
        let mut table = StoredTypes::default();
        for ev in decoded {
            let entry = table
                .entries
                .entry((kind_index(ev.storage_type), ev.key.clone()))
                .or_default();
            entry.types.insert(ev.type_name.clone());
            entry.decoded = true;
        }
        for &(body, params) in functions {
            let lets = single_lets(body);
            let mut visit = |e: &SorobanExpr| table.observe(e, params, &lets, registry, prior);
            for_each_expr_in_stmts(body, &mut visit);
        }
        table
    }

    fn add(&mut self, st: StorageType, key: KeyShape, ty: String) {
        if is_concrete(&ty) {
            self.entries
                .entry((kind_index(st), key))
                .or_default()
                .types
                .insert(ty);
        }
    }

    fn observe(
        &mut self,
        e: &SorobanExpr,
        params: &[FnParam],
        lets: &HashMap<String, SorobanExpr>,
        registry: &TypeRegistry,
        prior: Option<&StoredTypes>,
    ) {
        match e {
            SorobanExpr::StorageSet {
                storage_type,
                key,
                value,
            } => match key_shape(key, lets) {
                Some(shape) => {
                    let ty = written_type(value, params, lets, registry, prior, 0)
                        .filter(|ty| is_concrete(ty));
                    let entry = self
                        .entries
                        .entry((kind_index(*storage_type), shape))
                        .or_default();
                    match ty {
                        Some(ty) => {
                            entry.types.insert(ty);
                            entry.written = true;
                        }
                        None => entry.unknown_write = true,
                    }
                }
                None => {
                    self.blind_writes.insert(kind_index(*storage_type));
                }
            },
            SorobanExpr::RequireAuth(inner) => {
                if let SorobanExpr::StorageGet {
                    storage_type, key, ..
                } = inner.as_ref()
                    && let Some(shape) = key_shape(key, lets)
                {
                    self.add(*storage_type, shape, "Address".to_string());
                }
            }
            SorobanExpr::CastAs { value, target_type } => {
                if let SorobanExpr::StorageGet {
                    storage_type, key, ..
                } = value.as_ref()
                    && let Some(shape) = key_shape(key, lets)
                {
                    self.add(*storage_type, shape, target_type.clone());
                }
            }
            _ => {}
        }
        for_each_subexpr(e, &mut |sub| {
            self.observe(sub, params, lets, registry, prior)
        });
    }

    /// The proven type of the value stored under `key`, if exactly one.
    pub fn type_of(&self, st: StorageType, key: &KeyShape) -> Option<&str> {
        let k = kind_index(st);
        let entry = self.entries.get(&(k, key.clone()))?;
        if entry.types.len() != 1 {
            return None;
        }
        if !entry.written || entry.unknown_write {
            return None;
        }
        if !entry.decoded && self.blind_writes.contains(&k) {
            return None;
        }
        entry.types.iter().next().map(String::as_str)
    }

    /// Whether anything the contract proves about `key` names a type other
    /// than `ty`: a typed write, a decode, an `Address` auth target. A read
    /// typed from how its value is consumed must not contradict it (the
    /// lifter may have keyed the read wrongly — stage 3b).
    pub fn contradicts(&self, st: StorageType, key: &KeyShape, ty: &str) -> bool {
        self.entries
            .get(&(kind_index(st), key.clone()))
            .is_some_and(|e| e.types.iter().any(|t| t != ty))
    }

    /// Annotate every bare read of a key with a proven type.
    pub fn annotate(&self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        let lets = single_lets(&stmts);
        map_exprs_in_stmts(stmts, &|e| self.annotate_expr(e, &lets))
    }

    fn annotate_expr(&self, e: SorobanExpr, lets: &HashMap<String, SorobanExpr>) -> SorobanExpr {
        match e {
            // Already typed: only its key may hold a read to annotate.
            SorobanExpr::CastAs { value, target_type }
                if matches!(*value, SorobanExpr::StorageGet { .. }) =>
            {
                SorobanExpr::CastAs {
                    value: Box::new(map_subexprs(*value, &|x| self.annotate_expr(x, lets))),
                    target_type,
                }
            }
            SorobanExpr::StorageGet { .. } => {
                let get = map_subexprs(e, &|x| self.annotate_expr(x, lets));
                let SorobanExpr::StorageGet {
                    storage_type, key, ..
                } = &get
                else {
                    unreachable!()
                };
                match key_shape(key, lets).and_then(|shape| self.type_of(*storage_type, &shape)) {
                    Some(ty) => {
                        cov_mark::hit!(stored_type_read_annotated);
                        SorobanExpr::CastAs {
                            value: Box::new(get),
                            target_type: ty.to_string(),
                        }
                    }
                    None => get,
                }
            }
            other => map_subexprs(other, &|x| self.annotate_expr(x, lets)),
        }
    }
}

/// The Rust type a storage read evaluates to, once annotated: `T` for
/// `get::<_, T>(..).unwrap()`, `Option<T>` for a bare `get::<_, T>(..)`.
/// `None` for anything else (including the defaulting and fallible forms,
/// whose rendering depends on the `on_missing` value).
fn read_value_type(e: &SorobanExpr) -> Option<String> {
    let SorobanExpr::CastAs { value, target_type } = e else {
        return None;
    };
    let SorobanExpr::StorageGet {
        unwrap, on_missing, ..
    } = value.as_ref()
    else {
        return None;
    };
    match (unwrap, on_missing) {
        (true, None) => Some(target_type.clone()),
        (false, None) => Some(format!("Option<{target_type}>")),
        _ => None,
    }
}

/// How many parts the tuple a `Vec<(A, B, ..)>` holds has (`(A,)` has
/// one). `None` for a list of anything else.
fn tuple_element_parts(ty: &str) -> Option<usize> {
    let inner = ty.strip_prefix("Vec<(")?.strip_suffix(")>")?;
    // `filled`: the part being read has something in it.
    let (mut depth, mut parts, mut filled) = (0i32, 0usize, false);
    for c in inner.chars() {
        match c {
            '<' | '(' => depth += 1,
            '>' | ')' => depth -= 1,
            ',' if depth == 0 => {
                if !filled {
                    return None;
                }
                parts += 1;
                filled = false;
                continue;
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
        filled |= !c.is_whitespace();
    }
    let parts = parts + usize::from(filled);
    (depth == 0 && parts > 0).then_some(parts)
}

/// A list of parts pushed onto a stored list of tuples is the tuple of
/// those parts: the SDK encodes a tuple as the `Vec` of its parts, and the
/// lifter reads that `Vec` being built (blend-backstop's `drop` pushes
/// `(e.current_contract_address(), backfilled)` onto its
/// `Vec<(Address, i128)>`). Written as a `vec![..]` it does not compile
/// against the list's type; as a tuple it does, or fails to compile where a
/// part is of another type than the list's.
pub fn tuples_pushed_to_typed_lists(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let lets = single_lets(&stmts);
    map_exprs_in_stmts(stmts, &|e| tuple_pushed(e, &lets))
}

fn tuple_pushed(e: SorobanExpr, lets: &HashMap<String, SorobanExpr>) -> SorobanExpr {
    let e = map_subexprs(e, &|x| tuple_pushed(x, lets));
    let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = e
    else {
        return e;
    };
    let list = var_name(&object)
        .and_then(|n| lets.get(&n))
        .unwrap_or(&object);
    let parts = read_value_type(list)
        .as_deref()
        .and_then(tuple_element_parts);
    let args = match (method.as_str(), <[SorobanExpr; 1]>::try_from(args)) {
        ("push_back" | "push_front", Ok([SorobanExpr::VecConstruct(items)]))
            if parts == Some(items.len()) && items.len() > 1 =>
        {
            cov_mark::hit!(tuple_pushed_to_a_typed_list);
            vec![SorobanExpr::TupleConstruct(items)]
        }
        (_, Ok(one)) => one.into(),
        (_, Err(args)) => args,
    };
    SorobanExpr::MethodCall {
        object,
        method,
        args,
    }
}

/// The value type `V` of `Map<K, V>`, at the top level of the type.
fn map_value_type(ty: &str) -> Option<&str> {
    let inner = ty.strip_prefix("Map<")?.strip_suffix('>')?;
    let mut depth = 0;
    for (i, c) in inner.char_indices() {
        match c {
            '<' | '(' => depth += 1,
            '>' | ')' => depth -= 1,
            ',' if depth == 0 => return Some(inner[i + 1..].trim()),
            _ => {}
        }
    }
    None
}

/// What kind of collection the contract's typed reads say each key holds:
/// a read typed `Vec<..>` somewhere makes the key a vector, `Map<..>` a map.
/// Collected after every function's reads are typed.
#[derive(Default)]
pub struct CollectionKinds {
    kinds: BTreeMap<(u8, KeyShape), BTreeSet<&'static str>>,
    /// The value types the contract's typed reads give a map's elements
    /// (`Map<_, Record>`), `Val` aside.
    elements: BTreeMap<(u8, KeyShape), BTreeSet<String>>,
}

impl CollectionKinds {
    pub fn collect<'a>(bodies: impl IntoIterator<Item = &'a [SorobanStmt]>) -> Self {
        let mut out = Self::default();
        for body in bodies {
            let lets = single_lets(body);
            for_each_expr_in_stmts(body, &mut |e| {
                let SorobanExpr::CastAs { value, target_type } = e else {
                    return;
                };
                let SorobanExpr::StorageGet {
                    storage_type, key, ..
                } = value.as_ref()
                else {
                    return;
                };
                let Some(shape) = key_shape(key, &lets) else {
                    return;
                };
                if let Some(elem) = map_value_type(target_type)
                    && !matches!(elem, "Val" | "soroban_sdk::Val" | "_")
                {
                    out.elements
                        .entry((kind_index(*storage_type), shape.clone()))
                        .or_default()
                        .insert(elem.to_string());
                }
                let kind = if target_type.starts_with("Vec<") {
                    "Vec"
                } else if target_type.starts_with("Map<") {
                    "Map"
                } else if target_type == "Val" {
                    return;
                } else {
                    "other"
                };
                out.kinds
                    .entry((kind_index(*storage_type), shape))
                    .or_default()
                    .insert(kind);
            });
        }
        out
    }

    /// A function that returns an element of a stored map whose elements
    /// the contract's reads prove are another type returns a value it never
    /// had (issue #66): comet's `get_spot_price_sans_fee() -> i128` returned
    /// `records.get(token_out).unwrap()`, a `Record`, where the bytecode
    /// computes the price from two records' fields, which the lift lost.
    /// The element read stays as a statement (it traps when the token is
    /// missing) and the value becomes `todo!()`.
    pub fn hole_map_elements_returned_as_another_type(
        &self,
        stmts: Vec<SorobanStmt>,
        return_type: Option<&ScSpecTypeDef>,
    ) -> Vec<SorobanStmt> {
        let want = match return_type {
            Some(ScSpecTypeDef::Result(r)) => crate::pipeline::spec_type_to_string(&r.ok_type),
            Some(t) => crate::pipeline::spec_type_to_string(t),
            None => None,
        };
        let Some(want) = want.filter(|w| is_concrete(w)) else {
            return stmts;
        };
        if self.elements.is_empty() {
            return stmts;
        }
        let lets = single_lets(&stmts);
        // The maps whose element was holed, and their proven element type:
        // the read binding them takes it, as the contract's other reads do
        // (the returned element was the only use that could type it).
        let holed = std::cell::RefCell::new(HashMap::<String, String>::new());
        let wrong = |e: &SorobanExpr| {
            let Some((map, have)) = self.map_element_type(e, &lets) else {
                return false;
            };
            if have == want {
                return false;
            }
            cov_mark::hit!(map_element_returned_as_another_type_holed);
            holed.borrow_mut().insert(map, have.to_string());
            true
        };
        let stmts = hole_in_stmts(stmts, &wrong, true);
        let holed = holed.into_inner();
        if holed.is_empty() {
            return stmts;
        }
        let mut binds = HashMap::new();
        crate::ir::correctness::count_bindings(&stmts, &mut binds);
        crate::ir::correctness::annotate_bound_map_gets(stmts, &binds, &|name, _| {
            holed.get(name).map(|elem| format!("Map<_, {elem}>"))
        })
    }

    /// The proven type of `m.get(k).unwrap()` for a map `m` bound to a
    /// storage read.
    fn map_element_type(
        &self,
        e: &SorobanExpr,
        lets: &HashMap<String, SorobanExpr>,
    ) -> Option<(String, &str)> {
        let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
        else {
            return None;
        };
        if method != "unwrap" || !args.is_empty() {
            return None;
        }
        let SorobanExpr::MethodCall { object, method, .. } = object.as_ref() else {
            return None;
        };
        if method != "get" {
            return None;
        }
        let map = var_name(object)?;
        let mut read = lets.get(&map)?;
        if let SorobanExpr::CastAs { value, .. } = read {
            read = value;
        }
        let SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap: true,
            on_missing: None,
        } = read
        else {
            return None;
        };
        let elems = self
            .elements
            .get(&(kind_index(*storage_type), key_shape(key, lets)?))?;
        if elems.len() != 1 {
            return None;
        }
        elems.iter().next().map(|t| (map, t.as_str()))
    }

    /// The collection type a read of `key` used only for its length is.
    fn length_read_type(&self, st: StorageType, key: KeyShape) -> Option<&'static str> {
        let kinds = self.kinds.get(&(kind_index(st), key))?;
        if kinds.len() != 1 {
            None
        } else if kinds.contains("Vec") {
            Some("Vec<Val>")
        } else if kinds.contains("Map") {
            Some("Map<Val, Val>")
        } else {
            None
        }
    }

    /// `let m = get(&k).unwrap();` whose element type nothing in the function
    /// gives (E0282; issue #66: comet's `join_pool` stores a record the lift
    /// lost into the map). When every typed read of `k` in the contract is a
    /// map, and the element types they name agree, the read is that map.
    pub fn type_bound_map_reads(&self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        fn go(
            this: &CollectionKinds,
            stmts: Vec<SorobanStmt>,
            lets: &HashMap<String, SorobanExpr>,
            uses: &crate::ir::correctness::MapUses,
        ) -> Vec<SorobanStmt> {
            let map_of = |name: &str, e: &SorobanExpr| -> Option<String> {
                let SorobanExpr::StorageGet {
                    storage_type,
                    key,
                    unwrap,
                    on_missing,
                } = e
                else {
                    return None;
                };
                if !(*unwrap && on_missing.is_none())
                    && !crate::ir::correctness::is_map_or_empty_get(e)
                {
                    return None;
                }
                let k = (kind_index(*storage_type), key_shape(key, lets)?);
                let kinds = this.kinds.get(&k)?;
                let elements = this.elements.get(&k)?;
                (kinds.iter().eq(["Map"].iter()) && elements.len() == 1)
                    .then(|| {
                        // Asked only for lost keys, any key type will do.
                        let key = if uses.asked_only_for_holes(name) {
                            "Val"
                        } else {
                            "_"
                        };
                        elements.first().map(|e| format!("Map<{key}, {e}>"))
                    })
                    .flatten()
            };
            let rec = |b| go(this, b, lets, uses);
            stmts
                .into_iter()
                .map(|st| match st {
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    } => {
                        let value = match map_of(&name, &value) {
                            Some(target_type) => {
                                cov_mark::hit!(bound_map_read_typed_by_its_key);
                                SorobanExpr::CastAs {
                                    value: Box::new(value),
                                    target_type,
                                }
                            }
                            None => value,
                        };
                        SorobanStmt::Let {
                            name,
                            mutable,
                            value,
                        }
                    }
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    } => SorobanStmt::If {
                        condition,
                        then_body: rec(then_body),
                        else_body: rec(else_body),
                    },
                    SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                        scrutinee,
                        arms: arms
                            .into_iter()
                            .map(|a| crate::ir::MatchArm {
                                pattern: a.pattern,
                                body: rec(a.body),
                            })
                            .collect(),
                    },
                    SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
                    SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
                    other => other,
                })
                .collect()
        }
        if self.elements.is_empty() {
            return stmts;
        }
        let lets = single_lets(&stmts);
        let mut uses = crate::ir::correctness::MapUses::default();
        crate::ir::correctness::collect_map_uses(&stmts, &mut uses);
        go(self, stmts, &lets, &uses)
    }

    /// `get(&k).unwrap().len()` (or `.is_empty()`) has nothing to infer the
    /// read's type from (E0282; issue #66: lightecho's
    /// `get_internal_assets`). When every typed read of `k` in the contract
    /// is one kind of collection, the read is that collection of `Val`s:
    /// the SDK decodes a `Vec<T>` or `Map<K, V>` by checking only the
    /// object's kind (elements are decoded when read), so it accepts and
    /// rejects what the original's read did, and the length is the same.
    pub fn type_length_reads(&self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        if self.kinds.is_empty() {
            return stmts;
        }
        let lets = single_lets(&stmts);
        map_exprs_in_stmts(stmts, &|e| self.type_length_read(e, &lets))
    }

    fn type_length_read(&self, e: SorobanExpr, lets: &HashMap<String, SorobanExpr>) -> SorobanExpr {
        let e = map_subexprs(e, &|c| self.type_length_read(c, lets));
        let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
        else {
            return e;
        };
        let ty = match object.as_ref() {
            SorobanExpr::StorageGet {
                storage_type,
                key,
                unwrap: true,
                on_missing: None,
            } if args.is_empty() && matches!(method.as_str(), "len" | "is_empty") => {
                key_shape(key, lets).and_then(|k| self.length_read_type(*storage_type, k))
            }
            _ => None,
        };
        let object = match ty {
            Some(ty) => {
                cov_mark::hit!(length_read_typed_as_its_collection);
                Box::new(SorobanExpr::CastAs {
                    value: object,
                    target_type: ty.to_string(),
                })
            }
            None => object,
        };
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        }
    }
}

/// A function that returns a storage read whose proven type is not its
/// declared return type returns a value it never had: fxdao-oracle
/// `resolution() -> u32` returned `get::<_, CoreData>(..).unwrap()`, where the
/// bytecode returns the `tick` field the lifter lost. Keep the read (it runs,
/// and traps when the key is missing) as a statement and return an honest
/// `todo!()` instead. Applies to the body's tail and to every `return`.
pub fn hole_reads_returned_as_another_type(
    stmts: Vec<SorobanStmt>,
    return_type: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    let want = match return_type {
        Some(ScSpecTypeDef::Result(r)) => crate::pipeline::spec_type_to_string(&r.ok_type),
        Some(t) => crate::pipeline::spec_type_to_string(t),
        None => None,
    };
    let Some(want) = want.filter(|w| is_concrete(w)) else {
        return stmts;
    };
    hole_in_stmts(stmts, &|e| mismatched(e, &want), true)
}

fn mismatched(e: &SorobanExpr, want: &str) -> bool {
    match read_value_type(e) {
        Some(have) => have != want,
        // An unannotated bare read is an `Option<_>` whatever it stores, so it
        // cannot be the value of a function that returns anything else. It is
        // what is left when the lifter loses the value a getter computed from
        // the read: comet `get_swap_fee() -> i128` is `get(..).unwrap_or(0)`,
        // reflector `last_timestamp() -> u64` divides the read by 1000, and
        // both rendered as the bare `get(&key)`.
        None => is_bare_option_read(e) && !want.starts_with("Option<"),
    }
}

/// `get(&key)` with no `.unwrap()` and no recovered default or error.
fn is_bare_option_read(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::StorageGet {
            unwrap: false,
            on_missing: None,
            ..
        }
    )
}

fn hole_in_stmts(
    stmts: Vec<SorobanStmt>,
    wrong: &dyn Fn(&SorobanExpr) -> bool,
    is_tail: bool,
) -> Vec<SorobanStmt> {
    let last = stmts.len().saturating_sub(1);
    let mut out = Vec::with_capacity(stmts.len());
    for (i, stmt) in stmts.into_iter().enumerate() {
        let tail = is_tail && i == last;
        match stmt {
            SorobanStmt::Return(Some(e)) if wrong(&e) => {
                cov_mark::hit!(read_returned_as_another_type_holed);
                out.push(SorobanStmt::Expr(e));
                out.push(SorobanStmt::Return(Some(SorobanExpr::UnknownVal)));
            }
            SorobanStmt::Expr(e) if tail && wrong(&e) => {
                cov_mark::hit!(read_returned_as_another_type_holed);
                out.push(SorobanStmt::Expr(e));
                out.push(SorobanStmt::Expr(SorobanExpr::UnknownVal));
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => out.push(SorobanStmt::If {
                condition,
                then_body: hole_in_stmts(then_body, wrong, tail),
                else_body: hole_in_stmts(else_body, wrong, tail),
            }),
            SorobanStmt::Match { scrutinee, arms } => out.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| super::soroban_ir::MatchArm {
                        pattern: a.pattern,
                        body: hole_in_stmts(a.body, wrong, tail),
                    })
                    .collect(),
            }),
            SorobanStmt::Block(body) => {
                out.push(SorobanStmt::Block(hole_in_stmts(body, wrong, tail)))
            }
            SorobanStmt::Loop { body } => out.push(SorobanStmt::Loop {
                body: hole_in_stmts(body, wrong, false),
            }),
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => out.push(SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: hole_in_stmts(body, wrong, false),
            }),
            other => out.push(other),
        }
    }
    out
}

/// A typed read of a contract struct or union followed by `.get(i)`: the
/// lifter's view of the SDK decoding the value's vec encoding (a union is
/// `vec![Symbol(variant), payload..]`), not anything the source wrote. The
/// type has no `get` method, so the fragment cannot be a value of the
/// original; it becomes an honest `todo!()`. The read itself stays as a
/// statement (it traps when the key is missing). Statement-level only:
/// `let x = read.get(i)`, `x = read.get(i)`, `read.get(i);`, `return
/// read.get(i)`. When the fragment is the body's value (`value_tail`), the
/// value becomes `todo!()` after the read, never the read itself: returning
/// the whole struct from a field getter would be a value the original never
/// returned (PR #95 review).
///
/// The same holds for a parameter of such a type, or a field of one that
/// has such a type (issue #66): soroban-domains `key.get(2)` of a
/// `key: RecordKeys` union parameter, reflector `config.base_asset.get(0)`
/// of an `Asset` field. The SDK decoded the parameter's vec encoding; the
/// source matched on it. A parameter has no read to keep, so only the hole
/// remains. Nor has an element read of a read whose key is itself a hole
/// (soroban-domains' record read under a key the argument names).
pub fn hole_decode_fragments(
    stmts: Vec<SorobanStmt>,
    registry: &TypeRegistry,
    params: &[FnParam],
    value_tail: bool,
) -> Vec<SorobanStmt> {
    let is_udt = |ty: &str| registry.unions.contains_key(ty) || registry.structs.contains_key(ty);
    let udt_name = |t: &ScSpecTypeDef| match t {
        ScSpecTypeDef::Udt(u) => u.name.to_utf8_string().ok(),
        _ => None,
    };
    let param_type = |name: &str| {
        params
            .iter()
            .find(|p| p.name == name)
            .and_then(|p| udt_name(&p.type_def))
    };
    // The type of a parameter, or of a field of a struct parameter.
    let object_type = |e: &SorobanExpr| -> Option<String> {
        match e {
            SorobanExpr::Param(name) => param_type(name),
            SorobanExpr::FieldAccess { object, field } => {
                let SorobanExpr::Param(name) = object.as_ref() else {
                    return None;
                };
                let st = registry.structs.get(&param_type(name)?)?;
                let f = st
                    .fields
                    .iter()
                    .find(|f| f.name.to_utf8_string().ok().as_deref() == Some(field.as_str()))?;
                udt_name(&f.type_)
            }
            _ => None,
        }
    };
    let fragment = |e: &SorobanExpr| -> Option<Option<SorobanExpr>> {
        let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
        else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        if matches!(method.as_str(), "get" | "get_unchecked")
            && object_type(object).is_some_and(|ty| is_udt(&ty))
        {
            cov_mark::hit!(param_decode_fragment_holed);
            return Some(None);
        }
        if method != "get" {
            return None;
        }
        // Off a read whose key is a hole nothing says what is stored, and
        // the key is evaluated first: neither the read nor the element read
        // on it happens.
        if matches!(object.as_ref(),
            SorobanExpr::StorageGet { key, .. } if key.is_never_rooted())
        {
            cov_mark::hit!(hole_keyed_decode_fragment_holed);
            return Some(None);
        }
        let SorobanExpr::CastAs { value, target_type } = object.as_ref() else {
            return None;
        };
        let SorobanExpr::StorageGet {
            unwrap: true,
            on_missing: None,
            ..
        } = value.as_ref()
        else {
            return None;
        };
        is_udt(target_type).then(|| Some((**object).clone()))
    };
    holed_fragments(stmts, &fragment, value_tail)
}

/// `fragment(e)`: `None` when `e` is no decode fragment; `Some(kept)` when it
/// is, with `kept` the read to keep as a statement, if any.
type Fragment<'a> = dyn Fn(&SorobanExpr) -> Option<Option<SorobanExpr>> + 'a;

fn holed_fragments(
    stmts: Vec<SorobanStmt>,
    fragment: &Fragment<'_>,
    is_tail: bool,
) -> Vec<SorobanStmt> {
    let last = stmts.len().saturating_sub(1);
    let mut out = Vec::with_capacity(stmts.len());
    for (i, stmt) in stmts.into_iter().enumerate() {
        let tail = is_tail && i == last;
        match stmt {
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } if let Some(kept) = fragment(&value) => {
                cov_mark::hit!(decode_fragment_holed);
                out.extend(kept.map(SorobanStmt::Expr));
                out.push(SorobanStmt::Let {
                    name,
                    mutable,
                    value: SorobanExpr::UnknownVal,
                });
            }
            SorobanStmt::Assign { target, value } if let Some(kept) = fragment(&value) => {
                cov_mark::hit!(decode_fragment_holed);
                out.extend(kept.map(SorobanStmt::Expr));
                out.push(SorobanStmt::Assign {
                    target,
                    value: SorobanExpr::UnknownVal,
                });
            }
            SorobanStmt::Expr(e) if let Some(kept) = fragment(&e) => {
                cov_mark::hit!(decode_fragment_holed);
                out.extend(kept.map(SorobanStmt::Expr));
                if tail {
                    out.push(SorobanStmt::Expr(SorobanExpr::UnknownVal));
                }
            }
            SorobanStmt::Return(Some(e)) if let Some(kept) = fragment(&e) => {
                cov_mark::hit!(decode_fragment_holed);
                out.extend(kept.map(SorobanStmt::Expr));
                out.push(SorobanStmt::Return(Some(SorobanExpr::UnknownVal)));
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => out.push(SorobanStmt::If {
                condition,
                then_body: holed_fragments(then_body, fragment, tail),
                else_body: holed_fragments(else_body, fragment, tail),
            }),
            SorobanStmt::Match { scrutinee, arms } => out.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| super::soroban_ir::MatchArm {
                        pattern: a.pattern,
                        body: holed_fragments(a.body, fragment, tail),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => out.push(SorobanStmt::Loop {
                body: holed_fragments(body, fragment, false),
            }),
            SorobanStmt::Block(body) => {
                out.push(SorobanStmt::Block(holed_fragments(body, fragment, tail)))
            }
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => out.push(SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: holed_fragments(body, fragment, false),
            }),
            other => out.push(other),
        }
    }
    out
}

/// A local that holds a stored struct, rendered as the struct's first field
/// (issue #73): `let mut vp = ..; if has(&k) { let s = get::<_, S>(&k)
/// .unwrap(); vp = s.adm; } .. vp.col_asset ..`. The SDK decodes `S` into
/// memory and the slot holds the whole struct; the lifter rendered the copy
/// as the field at its base. Every read of `vp` then names a field of `S` the
/// first field's type does not have (soroban-domains `vp.col_asset` of an
/// `Address`, blend-emitter `var_3.new_backstop_token`, E0609).
///
/// When EVERY use of the local is a read of a field of `S`, its value is the
/// whole `S`: `vp = s.f` becomes `vp = s` (`s.clone()` when `s` is read
/// elsewhere). This is right whichever half the lifter got wrong: if the
/// slot did hold `s.f` and the reads were the conflation, `vp.f` on the
/// struct is still `s.f`. Only when:
///
/// - `s` is bound once, by an annotated `get::<_, S>(..).unwrap()` of a spec
///   struct `S`, and `f` is a field of `S` whose type is not a struct (a
///   struct-typed field could carry the fields read);
/// - the local is never used bare (passed, returned, compared, called);
/// - every other value the local takes is a hole, a self-read `vp = vp.g`
///   of the same kind (dropped: the local already holds the struct), or the
///   very key `s` is read with (the slot held the key before the read; as a
///   value it is the wrong type, so it becomes a hole).
pub fn rebind_struct_slots(stmts: Vec<SorobanStmt>, registry: &TypeRegistry) -> Vec<SorobanStmt> {
    // Names bound once in the body, by an annotated unwrapped read of a spec
    // struct: name → (struct, the read's key).
    let mut values: HashMap<String, Vec<SorobanExpr>> = HashMap::new();
    collect_values(&stmts, &mut values);
    let structs: HashMap<String, (String, SorobanExpr)> = values
        .iter()
        .filter_map(|(name, vs)| {
            let [v] = vs.as_slice() else { return None };
            let ty = read_value_type(v)?;
            if !registry.structs.contains_key(&ty) {
                return None;
            }
            let SorobanExpr::CastAs { value, .. } = v else {
                return None;
            };
            let SorobanExpr::StorageGet { key, .. } = value.as_ref() else {
                return None;
            };
            Some((name.clone(), (ty, key.as_ref().clone())))
        })
        .collect();
    if structs.is_empty() {
        return stmts;
    }
    let cx = SlotCx {
        registry,
        structs: &structs,
    };
    cx.block(stmts)
}

#[derive(Default)]
struct Uses {
    fields: BTreeSet<String>,
    bare: bool,
}

fn visit_uses(e: &SorobanExpr, uses: &mut HashMap<String, Uses>) {
    if let SorobanExpr::FieldAccess { object, field } = e
        && let Some(n) = var_name(object)
    {
        let u = uses.entry(n).or_default();
        u.fields.insert(field.clone());
        return;
    }
    if let Some(n) = var_name(e) {
        uses.entry(n).or_default().bare = true;
        return;
    }
    for_each_subexpr(e, &mut |x| visit_uses(x, uses));
}

struct SlotCx<'a> {
    registry: &'a TypeRegistry,
    structs: &'a HashMap<String, (String, SorobanExpr)>,
}

impl SlotCx<'_> {
    fn fields(&self, ty: &str) -> Vec<(String, ScSpecTypeDef)> {
        self.registry.structs.get(ty).map_or_else(Vec::new, |s| {
            s.fields
                .iter()
                .filter_map(|f| Some((f.name.to_utf8_string().ok()?, f.type_.clone())))
                .collect()
        })
    }

    /// `f` is a field of `ty` whose type is not a struct (a struct-typed
    /// field could carry the fields read off the local).
    fn plain_field(&self, ty: &str, f: &str) -> bool {
        self.fields(ty).iter().any(|(n, t)| {
            n == f
                && !matches!(t, ScSpecTypeDef::Udt(u)
                    if u.name.to_utf8_string().is_ok_and(|u| self.registry.structs.contains_key(&u)))
        })
    }

    /// Rebind the locals `let` in `stmts` (and, first, in its nested
    /// bodies). Each `let v` is judged over its own region: the statements
    /// after it up to the next `let v` of this block.
    fn block(&self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        let mut stmts: Vec<SorobanStmt> = stmts.into_iter().map(|s| self.nested(s)).collect();
        let mut i = 0;
        while i < stmts.len() {
            if let SorobanStmt::Let { name, value, .. } = &stmts[i] {
                let name = name.clone();
                let end = stmts[i + 1..]
                    .iter()
                    .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if *n == name))
                    .map_or(stmts.len(), |p| i + 1 + p);
                if let Some(plan) = self.judge(&name, value, &stmts[i + 1..end]) {
                    cov_mark::hit!(struct_slot_rebound);
                    if let SorobanStmt::Let { value, .. } = &mut stmts[i] {
                        if *value == plan.key {
                            *value = SorobanExpr::UnknownVal;
                        } else if matches!(value, SorobanExpr::FieldAccess { object, .. }
                            if var_name(object).as_deref() == Some(plan.source.as_str()))
                        {
                            *value = plan.whole();
                        }
                    }
                    let region: Vec<SorobanStmt> = stmts.drain(i + 1..end).collect();
                    let region = rewrite_region(region, &name, &plan);
                    // The region's own declarations are judged next.
                    stmts.splice(i + 1..i + 1, region);
                }
            }
            i += 1;
        }
        stmts
    }

    fn nested(&self, stmt: SorobanStmt) -> SorobanStmt {
        match stmt {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: self.block(then_body),
                else_body: self.block(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| super::soroban_ir::MatchArm {
                        pattern: a.pattern,
                        body: self.block(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: self.block(body),
            },
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: self.block(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(self.block(body)),
            other => other,
        }
    }

    /// Whether `let local = init;` followed by `region` holds a stored
    /// struct (see [`rebind_struct_slots`]), and which.
    fn judge(&self, local: &str, init: &SorobanExpr, region: &[SorobanStmt]) -> Option<Plan> {
        if self.structs.contains_key(local) {
            return None;
        }
        let region = own_region(region, local);
        let region = region.as_slice();
        let mut uses: HashMap<String, Uses> = HashMap::new();
        for_each_expr_in_stmts(region, &mut |e| visit_uses(e, &mut uses));
        let u = uses.get(local)?;
        if u.bare || u.fields.is_empty() {
            return None;
        }
        let mut values = HashMap::new();
        collect_values(region, &mut values);
        let mut vs = values.remove(local).unwrap_or_default();
        vs.push(init.clone());
        // The one struct binding the local is assigned a field of.
        let mut source: Option<&str> = None;
        for v in &vs {
            if let SorobanExpr::FieldAccess { object, .. } = v
                && let Some(s) = var_name(object)
                && let Some((name, _)) = self.structs.get_key_value(&s)
            {
                if source.is_some_and(|b| b != name) {
                    return None;
                }
                source = Some(name);
            }
        }
        let s = source?;
        let (ty, key) = &self.structs[s];
        let fields = self.fields(ty);
        if !u.fields.iter().all(|g| fields.iter().any(|(n, _)| n == g)) {
            return None;
        }
        let ok = vs.iter().all(|v| match v {
            SorobanExpr::FieldAccess { object, field } => match var_name(object) {
                Some(o) if o == s || o == local => self.plain_field(ty, field),
                _ => false,
            },
            v if v.is_never_rooted() => true,
            v => v == key,
        });
        ok.then(|| Plan {
            source: s.to_string(),
            key: key.clone(),
        })
    }
}

/// How a local that holds a stored struct is rebound.
struct Plan {
    /// The struct binding.
    source: String,
    /// The key the struct is read with.
    key: SorobanExpr,
}

impl Plan {
    /// The whole struct, as the local's value. Always a clone: the source
    /// may be read again, or the assignment may run on every iteration of a
    /// loop the source was bound outside of (spec structs are not `Copy`).
    fn whole(&self) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal(self.source.clone())),
            method: "clone".into(),
            args: vec![],
        }
    }
}

/// The part of `stmts` where `name` still denotes the binding in scope:
/// each nested body is cut at a `let name` of its own (from there on the
/// name is another variable, judged on its own), and a `for name` loop body
/// is dropped.
fn own_region(stmts: &[SorobanStmt], name: &str) -> Vec<SorobanStmt> {
    let mut out = Vec::new();
    for stmt in stmts {
        out.push(match stmt {
            SorobanStmt::Let { name: n, .. } if n == name => break,
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition: condition.clone(),
                then_body: own_region(then_body, name),
                else_body: own_region(else_body, name),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee: scrutinee.clone(),
                arms: arms
                    .iter()
                    .map(|a| super::soroban_ir::MatchArm {
                        pattern: a.pattern.clone(),
                        body: own_region(&a.body, name),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: own_region(body, name),
            },
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => SorobanStmt::For {
                var: var.clone(),
                start: start.clone(),
                end: end.clone(),
                step: *step,
                body: if var == name {
                    Vec::new()
                } else {
                    own_region(body, name)
                },
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(own_region(body, name)),
            other => other.clone(),
        });
    }
    out
}

fn collect_values(stmts: &[SorobanStmt], out: &mut HashMap<String, Vec<SorobanExpr>>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                out.entry(name.clone()).or_default().push(value.clone())
            }
            SorobanStmt::Assign { target, value } => {
                out.entry(target.clone()).or_default().push(value.clone())
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_values(then_body, out);
                collect_values(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    collect_values(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => collect_values(body, out),
            // A loop variable takes values the IR does not list: never rebound.
            SorobanStmt::For { var, body, .. } => {
                out.entry(var.clone())
                    .or_default()
                    .push(SorobanExpr::BoolLiteral(false));
                collect_values(body, out);
            }
            _ => {}
        }
    }
}

/// Rewrite the assignments to `local` in its region (see [`Plan`]).
fn rewrite_region(stmts: Vec<SorobanStmt>, local: &str, plan: &Plan) -> Vec<SorobanStmt> {
    let rec = |b: Vec<SorobanStmt>| rewrite_region(b, local, plan);
    let mut shadowed = false;
    stmts
        .into_iter()
        .filter_map(|stmt| match stmt {
            // From a `let local` of its own on, the name is another variable.
            stmt if shadowed => Some(stmt),
            stmt @ SorobanStmt::Let { .. }
                if matches!(&stmt, SorobanStmt::Let { name, .. } if name == local) =>
            {
                shadowed = true;
                Some(stmt)
            }
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } if var == local => Some(SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            }),
            SorobanStmt::Assign { target, value } if target == local => match &value {
                SorobanExpr::FieldAccess { object, .. } => match var_name(object) {
                    // `local = local.g`: the local already holds the struct.
                    Some(o) if o == local => None,
                    _ => Some(SorobanStmt::Assign {
                        target,
                        value: plan.whole(),
                    }),
                },
                v if *v == plan.key => Some(SorobanStmt::Assign {
                    target,
                    value: SorobanExpr::UnknownVal,
                }),
                _ => Some(SorobanStmt::Assign { target, value }),
            },
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => Some(SorobanStmt::If {
                condition,
                then_body: rec(then_body),
                else_body: rec(else_body),
            }),
            SorobanStmt::Match { scrutinee, arms } => Some(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| super::soroban_ir::MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => Some(SorobanStmt::Loop { body: rec(body) }),
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => Some(SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: rec(body),
            }),
            SorobanStmt::Block(body) => Some(SorobanStmt::Block(rec(body))),
            other => Some(other),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use stellar_xdr::{ScSpecUdtStructFieldV0, ScSpecUdtStructV0, StringM, VecM};

    fn registry() -> TypeRegistry {
        let field = |name: &str| ScSpecUdtStructFieldV0 {
            doc: StringM::default(),
            name: name.try_into().unwrap(),
            type_: ScSpecTypeDef::U32,
        };
        let mut registry = TypeRegistry {
            functions: Default::default(),
            structs: Default::default(),
            unions: Default::default(),
            enums: Default::default(),
            error_enums: Default::default(),
            events: Default::default(),
            meta: Vec::new(),
            spec_entries: Vec::new(),
            synthetic_structs: std::collections::BTreeMap::new(),
        };
        for name in ["Config", "Other"] {
            registry.structs.insert(
                name.into(),
                ScSpecUdtStructV0 {
                    doc: StringM::default(),
                    lib: StringM::default(),
                    name: name.try_into().unwrap(),
                    fields: VecM::try_from(vec![field("a")]).unwrap(),
                },
            );
        }
        registry
    }

    fn key(variant: &str) -> SorobanExpr {
        SorobanExpr::EnumConstruct {
            type_name: "DataKey".into(),
            variant: variant.into(),
            fields: vec![],
        }
    }

    fn get(variant: &str) -> SorobanExpr {
        SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key(variant)),
            unwrap: true,
            on_missing: None,
        }
    }

    fn set(variant: &str, value: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: Box::new(key(variant)),
            value: Box::new(value),
        })
    }

    fn param(name: &str, ty: ScSpecTypeDef) -> FnParam {
        FnParam {
            name: name.into(),
            type_def: ty,
        }
    }

    fn table(
        decoded: &[StoredTypeEvidence],
        body: &[SorobanStmt],
        params: &[FnParam],
    ) -> StoredTypes {
        StoredTypes::collect(decoded, [(body, params)], &registry())
    }

    fn decoded(variant: &str, ty: &str) -> StoredTypeEvidence {
        StoredTypeEvidence {
            storage_type: StorageType::Instance,
            key: KeyShape::Variant(variant.into()),
            type_name: ty.into(),
        }
    }

    fn annotated(t: &StoredTypes, variant: &str) -> Option<String> {
        match t.annotate(vec![SorobanStmt::Expr(get(variant))]).pop() {
            Some(SorobanStmt::Expr(SorobanExpr::CastAs { target_type, .. })) => Some(target_type),
            _ => None,
        }
    }

    // --- rebind_struct_slots ---------------------------------------------

    /// `Core { adm: Address, col: Address }`.
    fn core_registry() -> TypeRegistry {
        let mut registry = registry();
        let field = |name: &str| ScSpecUdtStructFieldV0 {
            doc: StringM::default(),
            name: name.try_into().unwrap(),
            type_: ScSpecTypeDef::Address,
        };
        registry.structs.insert(
            "Core".into(),
            ScSpecUdtStructV0 {
                doc: StringM::default(),
                lib: StringM::default(),
                name: "Core".try_into().unwrap(),
                fields: VecM::try_from(vec![field("adm"), field("col")]).unwrap(),
            },
        );
        registry
    }

    fn local(name: &str) -> SorobanExpr {
        SorobanExpr::NamedLocal(name.into())
    }

    fn field_of(object: &str, field: &str) -> SorobanExpr {
        SorobanExpr::FieldAccess {
            object: Box::new(local(object)),
            field: field.into(),
        }
    }

    /// `let mut vp = DataKey::Core; if c { let s = get::<_, Core>(&DataKey::Core)
    /// .unwrap(); vp = s.adm; } <tail>`
    fn slot_body(tail: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        let mut body = vec![
            SorobanStmt::Let {
                name: "vp".into(),
                mutable: true,
                value: key("Core"),
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![
                    SorobanStmt::Let {
                        name: "s".into(),
                        mutable: false,
                        value: SorobanExpr::CastAs {
                            value: Box::new(get("Core")),
                            target_type: "Core".into(),
                        },
                    },
                    SorobanStmt::Assign {
                        target: "vp".into(),
                        value: field_of("s", "adm"),
                    },
                ],
                else_body: vec![],
            },
        ];
        body.extend(tail);
        body
    }

    fn s_clone() -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(local("s")),
            method: "clone".into(),
            args: vec![],
        }
    }

    fn vp_value(body: &[SorobanStmt]) -> &SorobanExpr {
        let SorobanStmt::If { then_body, .. } = &body[1] else {
            panic!("{body:?}")
        };
        let SorobanStmt::Assign { value, .. } = &then_body[1] else {
            panic!("{body:?}")
        };
        value
    }

    /// Every use of `vp` reads a field of `Core`: it holds the whole struct,
    /// not its first field, and the key left in the slot is a hole.
    #[test]
    fn a_local_read_by_struct_fields_holds_the_struct() {
        let out = rebind_struct_slots(
            slot_body(vec![SorobanStmt::Expr(field_of("vp", "col"))]),
            &core_registry(),
        );
        assert_eq!(vp_value(&out), &s_clone(), "{out:?}");
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::UnknownVal,
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// `let s = get::<_, Core>(..); let mut vp = s.adm; let mut wp = s.adm;
    /// vp.col; wp.col;` — an initializer is rebound like an assignment,
    /// and a second slot in the same block is judged too.
    #[test]
    fn field_initializers_and_later_slots_are_rebound() {
        let s_read = SorobanStmt::Let {
            name: "s".into(),
            mutable: false,
            value: SorobanExpr::CastAs {
                value: Box::new(get("Core")),
                target_type: "Core".into(),
            },
        };
        let slot = |n: &str| SorobanStmt::Let {
            name: n.into(),
            mutable: true,
            value: field_of("s", "adm"),
        };
        let out = rebind_struct_slots(
            vec![
                s_read,
                slot("vp"),
                slot("wp"),
                SorobanStmt::Expr(field_of("vp", "col")),
                SorobanStmt::Expr(field_of("wp", "col")),
            ],
            &core_registry(),
        );
        for i in [1, 2] {
            assert!(
                matches!(&out[i], SorobanStmt::Let { value, .. } if *value == s_clone()),
                "{out:?}"
            );
        }
    }

    #[test]
    fn a_local_used_bare_is_left_alone() {
        let body = slot_body(vec![
            SorobanStmt::Expr(field_of("vp", "col")),
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(local("vp")))),
        ]);
        let out = rebind_struct_slots(body.clone(), &core_registry());
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    #[test]
    fn a_field_the_struct_lacks_is_left_alone() {
        let body = slot_body(vec![SorobanStmt::Expr(field_of("vp", "node"))]);
        let out = rebind_struct_slots(body.clone(), &core_registry());
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    /// A nested `let vp` is another variable: its reads neither block nor
    /// join the outer one's.
    #[test]
    fn a_shadowing_binding_is_judged_on_its_own() {
        let out = rebind_struct_slots(
            slot_body(vec![
                SorobanStmt::Expr(field_of("vp", "col")),
                SorobanStmt::If {
                    condition: SorobanExpr::Param("d".into()),
                    then_body: vec![
                        SorobanStmt::Let {
                            name: "vp".into(),
                            mutable: true,
                            value: SorobanExpr::UnknownVal,
                        },
                        SorobanStmt::Expr(field_of("vp", "node")),
                    ],
                    else_body: vec![],
                },
            ]),
            &core_registry(),
        );
        assert_eq!(vp_value(&out), &s_clone(), "{out:?}");
    }

    /// A read used only for its length takes the collection kind the
    /// contract's other typed reads of the key have.
    #[test]
    fn a_length_read_takes_the_kind_of_the_other_reads() {
        let read = || SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::StringLiteral("assets".into())),
            unwrap: true,
            on_missing: None,
        };
        let typed = vec![SorobanStmt::Expr(SorobanExpr::CastAs {
            value: Box::new(read()),
            target_type: "Vec<Val>".into(),
        })];
        let kinds = CollectionKinds::collect([typed.as_slice()]);
        let len = vec![SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(read()),
            method: "len".into(),
            args: vec![],
        })];
        let out = {
            cov_mark::check!(length_read_typed_as_its_collection);
            kinds.type_length_reads(len.clone())
        };
        let SorobanStmt::Expr(SorobanExpr::MethodCall { object, .. }) = &out[0] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(object.as_ref(), SorobanExpr::CastAs { target_type, .. } if target_type == "Vec<Val>"),
            "{out:?}"
        );
        // With no typed read of the key, nothing is decided.
        let none = CollectionKinds::collect([len.as_slice()]);
        assert_eq!(
            format!("{:?}", none.type_length_reads(len.clone())),
            format!("{len:?}")
        );
    }

    /// A returned element of a map the contract's reads prove holds
    /// another type is a hole, and the map's read takes that type.
    #[test]
    fn a_map_element_returned_as_another_type_is_a_hole() {
        let read = || SorobanExpr::StorageGet {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::StringLiteral("records".into())),
            unwrap: true,
            on_missing: None,
        };
        let typed = vec![SorobanStmt::Expr(SorobanExpr::CastAs {
            value: Box::new(read()),
            target_type: "Map<_, Record>".into(),
        })];
        let kinds = CollectionKinds::collect([typed.as_slice()]);
        let body = vec![
            SorobanStmt::Let {
                name: "records".into(),
                mutable: false,
                value: read(),
            },
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::NamedLocal("records".into())),
                    method: "get".into(),
                    args: vec![SorobanExpr::Param("token".into())],
                }),
                method: "unwrap".into(),
                args: vec![],
            }),
        ];
        let out = {
            cov_mark::check!(map_element_returned_as_another_type_holed);
            kinds.hole_map_elements_returned_as_another_type(
                body.clone(),
                Some(&ScSpecTypeDef::I128),
            )
        };
        assert!(
            matches!(out.last(), Some(SorobanStmt::Expr(SorobanExpr::UnknownVal))),
            "{out:?}"
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                if target_type == "Map<_, Record>"),
            "{out:?}"
        );
        // Returned as the element's own type, it stays.
        let kept = kinds.hole_map_elements_returned_as_another_type(
            body.clone(),
            Some(&ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
                name: "Record".try_into().unwrap(),
            })),
        );
        assert_eq!(format!("{kept:?}"), format!("{body:?}"));
    }

    /// A list of parts pushed onto a typed list of tuples of as many parts
    /// is the tuple; onto anything else it stays the list it was.
    #[test]
    fn a_list_pushed_to_a_typed_list_of_tuples_is_a_tuple() {
        assert_eq!(tuple_element_parts("Vec<(Address, i128)>"), Some(2));
        assert_eq!(
            tuple_element_parts("Vec<(Map<u32, (u32, u32)>, Vec<u32>, i128)>"),
            Some(3)
        );
        // One part, as the type is written and with the comma Rust wants.
        assert_eq!(tuple_element_parts("Vec<(Address)>"), Some(1));
        assert_eq!(tuple_element_parts("Vec<(Address,)>"), Some(1));
        assert_eq!(tuple_element_parts("Vec<(Address, i128,)>"), Some(2));
        assert_eq!(tuple_element_parts("Vec<(, Address)>"), None);
        assert_eq!(tuple_element_parts("Vec<(Address>)>"), None);
        assert_eq!(tuple_element_parts("Vec<Address>"), None);
        assert_eq!(tuple_element_parts("Vec<()>"), None);
        assert_eq!(tuple_element_parts("Map<u32, (Address, i128)>"), None);
        assert_eq!(tuple_element_parts("Option<Vec<(Address, i128)>>"), None);

        let read = |ty: &str, unwrap: bool| SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: Box::new(key("List")),
                unwrap,
                on_missing: None,
            }),
            target_type: ty.into(),
        };
        let parts =
            |n: i32| SorobanExpr::VecConstruct((0..n).map(SorobanExpr::I32Literal).collect());
        let push = |object: SorobanExpr, method: &str, arg: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(object),
                method: method.into(),
                args: vec![arg],
            })
        };
        let pushed = |s: &SorobanStmt| match s {
            SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) => args[0].clone(),
            other => panic!("{other:?}"),
        };
        let pairs = "Vec<(Address, i128)>";
        let local = |n: &str| SorobanExpr::NamedLocal(n.into());
        let body = vec![
            SorobanStmt::Let {
                name: "list".into(),
                mutable: true,
                value: read(pairs, true),
            },
            SorobanStmt::Let {
                name: "twice".into(),
                mutable: true,
                value: read(pairs, true),
            },
            SorobanStmt::Let {
                name: "twice".into(),
                mutable: true,
                value: read("Vec<u32>", true),
            },
            push(read(pairs, true), "push_back", parts(2)),
            push(local("list"), "push_front", parts(2)),
            // Another count of parts, another method, a list of no tuples,
            // a read not unwrapped, a name bound twice, a value that is no
            // list of parts.
            push(read(pairs, true), "push_back", parts(3)),
            push(read(pairs, true), "contains", parts(2)),
            push(read("Vec<Vec<u32>>", true), "push_back", parts(2)),
            push(read(pairs, false), "push_back", parts(2)),
            push(local("twice"), "push_back", parts(2)),
            push(read(pairs, true), "push_back", SorobanExpr::I32Literal(7)),
        ];
        let out = {
            cov_mark::check_count!(tuple_pushed_to_a_typed_list, 2);
            tuples_pushed_to_typed_lists(body)
        };
        for i in [3, 4] {
            assert!(
                matches!(pushed(&out[i]), SorobanExpr::TupleConstruct(p) if p.len() == 2),
                "{:?}",
                out[i]
            );
        }
        for kept in &out[5..10] {
            assert!(
                matches!(pushed(kept), SorobanExpr::VecConstruct(_)),
                "{kept:?}"
            );
        }
        assert!(matches!(pushed(&out[10]), SorobanExpr::I32Literal(7)));
    }

    #[test]
    fn a_typed_write_types_every_read_of_its_key() {
        cov_mark::check!(stored_type_read_annotated);
        let params = [param("admin", ScSpecTypeDef::Address)];
        let t = table(
            &[],
            &[set("Admin", SorobanExpr::Param("admin".into()))],
            &params,
        );
        assert_eq!(annotated(&t, "Admin").as_deref(), Some("Address"));
        assert_eq!(annotated(&t, "Other"), None, "another key is left alone");
    }

    #[test]
    fn a_struct_literal_write_types_its_key() {
        let lit = SorobanExpr::StructConstruct {
            type_name: "Config".into(),
            fields: vec![("a".into(), SorobanExpr::U32Literal(1))],
        };
        let t = table(&[], &[set("Cfg", lit)], &[]);
        assert_eq!(annotated(&t, "Cfg").as_deref(), Some("Config"));
    }

    #[test]
    fn a_decode_alone_types_nothing() {
        // The type is what the original reads, but the key on the read is
        // the lifter's recovery and can be wrong.
        let t = table(&[decoded("Cfg", "Config")], &[], &[]);
        assert_eq!(annotated(&t, "Cfg"), None);
    }

    #[test]
    fn a_decode_of_another_type_cancels_the_write() {
        let params = [param(
            "c",
            ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
                name: "Config".try_into().unwrap(),
            }),
        )];
        let body = [set("Cfg", SorobanExpr::Param("c".into()))];
        assert_eq!(
            annotated(&table(&[decoded("Cfg", "Config")], &body, &params), "Cfg").as_deref(),
            Some("Config"),
            "an agreeing decode keeps the entry"
        );
        assert_eq!(
            annotated(&table(&[decoded("Cfg", "Other")], &body, &params), "Cfg"),
            None,
            "a disagreeing decode cancels it"
        );
    }

    #[test]
    fn two_written_types_give_no_entry() {
        let params = [
            param("a", ScSpecTypeDef::Address),
            param("n", ScSpecTypeDef::U32),
        ];
        let body = [
            set("K", SorobanExpr::Param("a".into())),
            set("K", SorobanExpr::Param("n".into())),
        ];
        assert_eq!(annotated(&table(&[], &body, &params), "K"), None);
    }

    #[test]
    fn a_write_to_an_unknown_key_cancels_unconfirmed_entries() {
        let params = [param("a", ScSpecTypeDef::Address)];
        let blind = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::UnknownVal),
            value: Box::new(SorobanExpr::UnknownVal),
        });
        let body = [set("Admin", SorobanExpr::Param("a".into())), blind];
        assert_eq!(annotated(&table(&[], &body, &params), "Admin"), None);
        assert_eq!(
            annotated(
                &table(&[decoded("Admin", "Address")], &body, &params),
                "Admin"
            )
            .as_deref(),
            Some("Address"),
            "a decode of the same type confirms it"
        );
    }

    #[test]
    fn a_write_of_an_unproven_type_cancels_the_key() {
        let params = [
            param("a", ScSpecTypeDef::Address),
            param("v", ScSpecTypeDef::Val),
        ];
        for other in [
            SorobanExpr::U32Literal(7),
            SorobanExpr::Param("v".into()),
            SorobanExpr::UnknownVal,
        ] {
            let body = [
                set("Admin", SorobanExpr::Param("a".into())),
                set("Admin", other),
            ];
            assert_eq!(annotated(&table(&[], &body, &params), "Admin"), None);
            assert_eq!(
                annotated(
                    &table(&[decoded("Admin", "Address")], &body, &params),
                    "Admin"
                ),
                None,
                "a decode does not vouch for what an unproven write stored"
            );
        }
    }

    #[test]
    fn val_is_never_evidence() {
        let params = [param("v", ScSpecTypeDef::Val)];
        let t = table(&[], &[set("K", SorobanExpr::Param("v".into()))], &params);
        assert_eq!(annotated(&t, "K"), None);
    }

    #[test]
    fn a_key_bound_to_a_variable_has_the_same_shape() {
        let lets: HashMap<String, SorobanExpr> =
            [("vp".to_string(), key("Admin"))].into_iter().collect();
        assert_eq!(
            key_shape(&SorobanExpr::NamedLocal("vp".into()), &lets),
            Some(KeyShape::Variant("Admin".into()))
        );
        assert_eq!(
            key_shape(
                &SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("Admin".into())]),
                &lets
            ),
            Some(KeyShape::Variant("Admin".into())),
            "`vec![Symbol]` is the encoding of the unit variant"
        );
        assert_eq!(
            key_shape(&SorobanExpr::SymbolLiteral("Admin".into()), &lets),
            Some(KeyShape::Symbol("Admin".into())),
            "a bare symbol is a different key"
        );
    }

    #[test]
    fn a_read_returned_as_another_type_becomes_a_hole() {
        cov_mark::check!(read_returned_as_another_type_holed);
        let read = SorobanExpr::CastAs {
            value: Box::new(get("Cfg")),
            target_type: "Config".into(),
        };
        let out = hole_reads_returned_as_another_type(
            vec![SorobanStmt::Expr(read.clone())],
            Some(&ScSpecTypeDef::U32),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Expr(r), SorobanStmt::Expr(SorobanExpr::UnknownVal)] if *r == read
            ),
            "the read stays, the value is a hole: {out:?}"
        );
    }

    #[test]
    fn a_read_returned_as_its_own_type_stays() {
        let read = SorobanExpr::CastAs {
            value: Box::new(get("Cfg")),
            target_type: "u32".into(),
        };
        let body = vec![SorobanStmt::Expr(read)];
        let out = hole_reads_returned_as_another_type(body.clone(), Some(&ScSpecTypeDef::U32));
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    #[test]
    fn a_bare_option_read_returned_as_a_plain_value_becomes_a_hole() {
        cov_mark::check!(read_returned_as_another_type_holed);
        let read = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key("SwapFee")),
            unwrap: false,
            on_missing: None,
        };
        let out = hole_reads_returned_as_another_type(
            vec![SorobanStmt::Expr(read.clone())],
            Some(&ScSpecTypeDef::I128),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Expr(r), SorobanStmt::Expr(SorobanExpr::UnknownVal)] if *r == read
            ),
            "an `Option<_>` is not an `i128`: {out:?}"
        );
    }

    #[test]
    fn a_bare_option_read_returned_as_an_option_stays() {
        let read = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key("Period")),
            unwrap: false,
            on_missing: None,
        };
        let body = vec![SorobanStmt::Expr(read)];
        let option_u64 = ScSpecTypeDef::Option(Box::new(stellar_xdr::ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::U64),
        }));
        let out = hole_reads_returned_as_another_type(body.clone(), Some(&option_u64));
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    #[test]
    fn a_get_on_a_typed_struct_read_is_a_decode_fragment() {
        cov_mark::check!(decode_fragment_holed);
        let read = SorobanExpr::CastAs {
            value: Box::new(get("Cfg")),
            target_type: "Config".into(),
        };
        let out = hole_decode_fragments(
            vec![SorobanStmt::Assign {
                target: "vp".into(),
                value: SorobanExpr::MethodCall {
                    object: Box::new(read.clone()),
                    method: "get".into(),
                    args: vec![SorobanExpr::U32Literal(0)],
                },
            }],
            &registry(),
            &[],
            true,
        );
        assert!(
            matches!(
                out.as_slice(),
                [
                    SorobanStmt::Expr(r),
                    SorobanStmt::Assign { value: SorobanExpr::UnknownVal, .. }
                ] if *r == read
            ),
            "{out:?}"
        );
    }

    /// `p.get(i)` of a parameter of a contract struct or union type is the
    /// SDK decoding its vec encoding: a hole, with no read to keep (issue
    /// #66). A parameter of a scalar type, or a scalar field of a struct
    /// parameter, is left alone.
    #[test]
    fn a_decode_fragment_of_a_udt_param_is_a_hole() {
        let param = |name: &str, ty: ScSpecTypeDef| FnParam {
            name: name.into(),
            type_def: ty,
        };
        let udt = ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
            name: "Config".try_into().unwrap(),
        });
        let params = [param("cfg", udt), param("n", ScSpecTypeDef::U32)];
        let get = |object: SorobanExpr| SorobanExpr::MethodCall {
            object: Box::new(object),
            method: "get".into(),
            args: vec![SorobanExpr::U32Literal(1)],
        };
        let bind = |value: SorobanExpr| SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value,
        };
        let out = hole_decode_fragments(
            vec![bind(get(SorobanExpr::Param("cfg".into())))],
            &registry(),
            &params,
            false,
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Let {
                    value: SorobanExpr::UnknownVal,
                    ..
                }]
            ),
            "{out:?}"
        );
        let kept = vec![
            bind(get(SorobanExpr::Param("n".into()))),
            bind(get(SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::Param("cfg".into())),
                field: "a".into(),
            })),
        ];
        let out = hole_decode_fragments(kept.clone(), &registry(), &params, false);
        assert_eq!(format!("{out:?}"), format!("{kept:?}"));
    }

    #[test]
    fn a_decode_fragment_returned_as_the_value_becomes_a_hole() {
        let read = SorobanExpr::CastAs {
            value: Box::new(get("Cfg")),
            target_type: "Config".into(),
        };
        let fragment = SorobanExpr::MethodCall {
            object: Box::new(read.clone()),
            method: "get".into(),
            args: vec![SorobanExpr::U32Literal(1)],
        };
        let tail = hole_decode_fragments(
            vec![SorobanStmt::Expr(fragment.clone())],
            &registry(),
            &[],
            true,
        );
        assert!(
            matches!(
                tail.as_slice(),
                [SorobanStmt::Expr(r), SorobanStmt::Expr(SorobanExpr::UnknownVal)] if *r == read
            ),
            "{tail:?}"
        );
        let ret = hole_decode_fragments(
            vec![SorobanStmt::Return(Some(fragment.clone()))],
            &registry(),
            &[],
            false,
        );
        assert!(
            matches!(
                ret.as_slice(),
                [SorobanStmt::Expr(r), SorobanStmt::Return(Some(SorobanExpr::UnknownVal))] if *r == read
            ),
            "{ret:?}"
        );
        let stmt =
            hole_decode_fragments(vec![SorobanStmt::Expr(fragment)], &registry(), &[], false);
        assert!(
            matches!(stmt.as_slice(), [SorobanStmt::Expr(r)] if *r == read),
            "a discarded fragment adds no trap: {stmt:?}"
        );
    }
}
