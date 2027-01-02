use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};

use crate::ir::soroban_ir::{MatchArm, MatchPattern, SorobanExpr, SorobanStmt, StorageType};

/// Names that cannot be escaped via `r#` (Rust 2024).
/// `proc_macro2::Ident::new_raw` panics on these.
const RAW_FORBIDDEN: &[&str] = &["self", "Self", "crate", "super"];

/// Build a `proc_macro2::Ident` from a possibly-untrusted name without panicking
/// and without colliding with Rust keywords.
///
/// Lifter-recovered names come from data-section bytes, frame-slot derivation,
/// or symbol decoding. These paths can yield strings that are not valid Rust
/// identifiers (empty, leading digit, embedded punctuation), and `format_ident!`
/// panics inside `proc_macro2` on such input. Furthermore, a spec param literally
/// named `type`, `match`, `move`, `fn`, etc. would emit unparseable Rust.
///
/// Sanitisation: any non-`[A-Za-z0-9_]` character becomes `_`, a leading digit
/// gains a `_` prefix, empty falls back to `_unknown`. After sanitisation, if
/// the result is a Rust keyword, it is raw-escaped (`r#name`); for the four
/// keywords (`self`, `Self`, `crate`, `super`) that cannot be raw-escaped, a
/// trailing underscore is appended.
pub(crate) fn safe_ident(name: &str) -> proc_macro2::Ident {
    let mut sanitised: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if sanitised.is_empty() {
        sanitised.push_str("_unknown");
    } else if sanitised.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        sanitised.insert(0, '_');
    }

    // `_` is the wildcard token. `syn::parse_str::<Ident>("_")` rejects it
    // and `Ident::new_raw("_")` panics, but `format_ident!("_")` works and
    // is exactly the right output in pattern-binding contexts (the only
    // callers that pass a bare `_`).
    if sanitised == "_" {
        return format_ident!("_");
    }

    // `syn::parse_str::<syn::Ident>` rejects all Rust keywords; if parsing
    // fails the sanitised string is a keyword and must be escaped.
    if syn::parse_str::<syn::Ident>(&sanitised).is_ok() {
        format_ident!("{}", sanitised)
    } else if RAW_FORBIDDEN.contains(&sanitised.as_str()) {
        sanitised.push('_');
        format_ident!("{}", sanitised)
    } else {
        proc_macro2::Ident::new_raw(&sanitised, Span::call_site())
    }
}

// Operator precedence levels (Rust standard, higher = tighter binding).
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_CMP: u8 = 3;
const PREC_ADD: u8 = 4;
const PREC_MUL: u8 = 5;
const PREC_NOT: u8 = 6;

/// Check if an expression is a zero literal (any integer type).
fn is_zero_literal_expr(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::U64Literal(0)
            | SorobanExpr::I64Literal(0)
            | SorobanExpr::U32Literal(0)
            | SorobanExpr::I32Literal(0)
    )
}

/// Return the precedence of a binary/unary operator expression, or `None` for atoms.
fn expr_precedence(expr: &SorobanExpr) -> Option<u8> {
    match expr {
        SorobanExpr::Or(..) => Some(PREC_OR),
        SorobanExpr::And(..) => Some(PREC_AND),
        SorobanExpr::Eq(..)
        | SorobanExpr::Ne(..)
        | SorobanExpr::Lt(..)
        | SorobanExpr::Le(..)
        | SorobanExpr::Gt(..)
        | SorobanExpr::Ge(..) => Some(PREC_CMP),
        SorobanExpr::Add(..) | SorobanExpr::Sub(..) => Some(PREC_ADD),
        SorobanExpr::Mul(..) | SorobanExpr::Div(..) | SorobanExpr::Rem(..) => Some(PREC_MUL),
        // Rust slots shift between comparison and additive, but clippy's
        // `precedence` lint wants parens whenever shift mixes with arithmetic
        // in either direction — `generate_expr_prec` renders Shl with forced
        // parens on operator children and on itself when nested, so the
        // precedence value only needs to trigger wrapping (CMP-level works).
        SorobanExpr::Shl(..) => Some(PREC_CMP),
        SorobanExpr::Not(..) => Some(PREC_NOT),
        _ => None,
    }
}

/// Generate the type parameter for invoke_contract/try_invoke_contract.
/// Uses the inferred return type if available, otherwise falls back to `soroban_sdk::Val`.
fn invoke_type_param(return_type: &Option<String>) -> TokenStream {
    if let Some(ty) = return_type {
        let ty_ident: TokenStream = ty.parse().unwrap_or_else(|_| quote! { soroban_sdk::Val });
        ty_ident
    } else {
        quote! { soroban_sdk::Val }
    }
}

/// Rust comparisons are non-associative (`a == b == c` is a compile error).
fn is_comparison(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::Eq(..)
            | SorobanExpr::Ne(..)
            | SorobanExpr::Lt(..)
            | SorobanExpr::Le(..)
            | SorobanExpr::Gt(..)
            | SorobanExpr::Ge(..)
    )
}

/// Whether a binary expression needs parentheses given the parent context.
fn needs_parens(own_prec: u8, parent_prec: u8, is_right: bool, is_cmp: bool) -> bool {
    if own_prec < parent_prec {
        true
    } else if own_prec == parent_prec {
        is_right || is_cmp
    } else {
        false
    }
}

/// Generate a binary/unary expression with precedence-aware parenthesization.
///
/// `parent_prec` is the precedence of the enclosing operator (0 = top-level/tail).
/// `is_right` is true when this is the right operand of a left-associative operator.
/// Non-operator expressions delegate to `generate_expr_base`.
fn generate_expr_prec(expr: &SorobanExpr, parent_prec: u8, is_right: bool) -> TokenStream {
    // A value chosen by a condition (a wasm `select`). An `if` expression is
    // an operand only inside parentheses.
    if let SorobanExpr::Select {
        cond,
        then_val,
        else_val,
    } = expr
    {
        if is_never_rooted(expr) {
            return quote! { todo!("unknown value") };
        }
        let c = generate_expr_prec(cond, 0, false);
        let a = generate_expr_prec(then_val, 0, false);
        let b = generate_expr_prec(else_val, 0, false);
        // A choice among several reads as one chain.
        let inner = if matches!(else_val.as_ref(), SorobanExpr::Select { .. })
            && !is_never_rooted(else_val)
        {
            quote! { if #c { #a } else #b }
        } else {
            quote! { if #c { #a } else { #b } }
        };
        return if parent_prec > 0 {
            quote! { (#inner) }
        } else {
            inner
        };
    }

    let Some(own_prec) = expr_precedence(expr) else {
        return generate_expr_base(expr);
    };

    // An operator with a `!` operand cannot type-check: operator traits on `!`
    // fall back to `()` (E0277 "can't compare `()` with `i32`", "cannot add
    // `()` to `()`", …). The `!` root panics before the operator applies, so
    // the whole expression IS `todo!()` — exact, not lossy. `&&`/`||` are not
    // never-rooted (see `SorobanExpr::is_never_rooted`) and keep their render.
    if is_never_rooted(expr) {
        return quote! { todo!("unknown value") };
    }

    // Not is unary prefix — handle separately (no wrapping logic for Not itself)
    if let SorobanExpr::Not(a) = expr {
        let inner = generate_expr_prec(a, PREC_NOT, false);
        return quote! { !#inner };
    }

    // Shl renders with forced parens on operator children and on itself
    // whenever nested — clippy's `precedence` lint rejects unparenthesized
    // shift/arithmetic mixes in either direction.
    if let SorobanExpr::Shl(a, b) = expr {
        let left = generate_expr_prec(a, PREC_NOT, false);
        // `x as T << n` parses `T<` as the start of generic arguments.
        let left = if matches!(a.as_ref(), SorobanExpr::CastAs { .. }) {
            quote! { (#left) }
        } else {
            left
        };
        let right = generate_expr_prec(b, PREC_NOT, true);
        let inner = quote! { #left << #right };
        return if parent_prec > 0 {
            quote! { (#inner) }
        } else {
            inner
        };
    }

    let wrap = needs_parens(own_prec, parent_prec, is_right, is_comparison(expr));

    let (a, b) = match expr {
        SorobanExpr::Add(a, b)
        | SorobanExpr::Sub(a, b)
        | SorobanExpr::Mul(a, b)
        | SorobanExpr::Shl(a, b)
        | SorobanExpr::Div(a, b)
        | SorobanExpr::Rem(a, b)
        | SorobanExpr::Eq(a, b)
        | SorobanExpr::Ne(a, b)
        | SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b)
        | SorobanExpr::And(a, b)
        | SorobanExpr::Or(a, b) => (a, b),
        _ => unreachable!(),
    };

    let left = generate_expr_prec(a, own_prec, false);
    // `x as T < n` parses `T<` as the start of generic arguments (PR #312
    // review: nothing was written for the contract).
    let left = if matches!(expr, SorobanExpr::Lt(..)) && ends_in_a_cast(a) {
        cov_mark::hit!(cast_before_less_than_in_parentheses);
        quote! { (#left) }
    } else {
        left
    };
    let right = generate_expr_prec(b, own_prec, true);

    let inner = match expr {
        SorobanExpr::Add(..) => quote! { #left + #right },
        SorobanExpr::Sub(..) => {
            // Emit `0 - x` as `-x` for cleaner negation
            if is_zero_literal_expr(a) {
                // `-x as T` negates before the cast.
                if is_as_cast(b) {
                    quote! { -(#right) }
                } else {
                    quote! { -#right }
                }
            } else {
                quote! { #left - #right }
            }
        }
        SorobanExpr::Mul(..) => quote! { #left * #right },
        SorobanExpr::Div(..) => quote! { #left / #right },
        SorobanExpr::Rem(..) => quote! { #left % #right },
        SorobanExpr::Eq(..) => quote! { #left == #right },
        SorobanExpr::Ne(..) => quote! { #left != #right },
        SorobanExpr::Lt(..) => quote! { #left < #right },
        SorobanExpr::Le(..) => quote! { #left <= #right },
        SorobanExpr::Gt(..) => quote! { #left > #right },
        SorobanExpr::Ge(..) => quote! { #left >= #right },
        SorobanExpr::And(..) => quote! { #left && #right },
        SorobanExpr::Or(..) => quote! { #left || #right },
        _ => unreachable!(),
    };

    if wrap {
        quote! { (#inner) }
    } else {
        inner
    }
}

/// Generate a token stream for a Soroban expression.
///
/// Operators get outer parentheses (safe for any context: function args, `&expr`, etc.).
/// Inner sub-expressions use precedence-aware parenthesization to avoid redundant nesting.
/// Whether a `StorageGet.on_missing` expression is an error (renders
/// `.ok_or(err)`) as opposed to a plain default value (renders
/// `.unwrap_or(default)`). The fallible-get recovery always stores a
/// `ContractError` (possibly behind `ErrorFromCode`); the defaulting-getter
/// recovery stores the default literal.
fn is_contract_error_expr(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::ContractError { .. } | SorobanExpr::ErrorFromCode(_)
    )
}

pub fn generate_expr(expr: &SorobanExpr) -> TokenStream {
    generate_expr_prec(expr, u8::MAX, false)
}

/// Generate a token stream for non-operator Soroban expressions.
///
/// Operator variants delegate back to `generate_expr` (which wraps via `generate_expr_prec`).
fn generate_expr_base(expr: &SorobanExpr) -> TokenStream {
    match expr {
        SorobanExpr::EnumPayloadVal {
            param,
            union_name,
            variants,
        } => {
            let p = safe_ident(param);
            let u = safe_ident(union_name);
            let arms = variants.iter().map(|v| {
                let v = safe_ident(v);
                quote! { #u::#v(v) => IntoVal::<Env, Val>::into_val(v, &env) }
            });
            quote! { match &#p { #(#arms),* } }
        }
        // Literals
        SorobanExpr::U32Literal(v) => {
            let lit = proc_macro2::Literal::u32_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::I32Literal(v) => {
            let lit = proc_macro2::Literal::i32_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::U64Literal(v) => {
            let lit = proc_macro2::Literal::u64_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::I64Literal(v) => {
            let lit = proc_macro2::Literal::i64_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::U128Literal(v) => {
            let lit = proc_macro2::Literal::u128_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::I128Literal(v) => {
            let lit = proc_macro2::Literal::i128_unsuffixed(*v);
            quote! { #lit }
        }
        SorobanExpr::BoolLiteral(v) => quote! { #v },
        SorobanExpr::SymbolLiteral(s) => {
            if s.len() <= 9 {
                let sym = proc_macro2::Literal::string(s);
                quote! { symbol_short!(#sym) }
            } else {
                let sym = proc_macro2::Literal::string(s);
                quote! { Symbol::new(&env, #sym) }
            }
        }
        SorobanExpr::StringLiteral(s) => {
            let lit = proc_macro2::Literal::string(s);
            quote! { String::from_str(&env, #lit) }
        }
        SorobanExpr::BytesLiteral(bytes) => {
            let byte_lits = bytes
                .iter()
                .map(|b| proc_macro2::Literal::u8_unsuffixed(*b));
            quote! { Bytes::from_slice(&env, &[#(#byte_lits),*]) }
        }
        SorobanExpr::Void => quote! { () },
        SorobanExpr::None => quote! { None },
        SorobanExpr::Some(inner) => {
            let inner = generate_expr(inner);
            quote! { Some(#inner) }
        }

        // Variables
        SorobanExpr::Param(name) => {
            let ident = safe_ident(name);
            quote! { #ident }
        }
        SorobanExpr::Local(idx) => {
            let ident = format_ident!("var_{}", idx);
            quote! { #ident }
        }
        SorobanExpr::NamedLocal(name) => {
            let ident = safe_ident(name);
            quote! { #ident }
        }
        SorobanExpr::Env => quote! { env },

        SorobanExpr::Select { .. } => generate_expr(expr),
        // Operators — handled by generate_expr_prec via generate_expr
        SorobanExpr::Add(..)
        | SorobanExpr::Sub(..)
        | SorobanExpr::Mul(..)
        | SorobanExpr::Shl(..)
        | SorobanExpr::Div(..)
        | SorobanExpr::Rem(..)
        | SorobanExpr::Eq(..)
        | SorobanExpr::Ne(..)
        | SorobanExpr::Lt(..)
        | SorobanExpr::Le(..)
        | SorobanExpr::Gt(..)
        | SorobanExpr::Ge(..)
        | SorobanExpr::And(..)
        | SorobanExpr::Or(..)
        | SorobanExpr::Not(..) => generate_expr(expr),

        // Storage
        SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap,
            on_missing,
        } => {
            // A `!`-rooted key renders bare with `K` pinned to `Val` (same
            // rule as `StorageSet` below — `&todo!()` is `&!`, and a bare `!`
            // leaves `K` uninferable).
            let turbo = if is_never_rooted(key) {
                quote! { ::<soroban_sdk::Val, _> }
            } else {
                quote! {}
            };
            let key = ref_arg(key);
            let storage = storage_method(*storage_type);
            if let Some(miss) = on_missing {
                let miss_expr = generate_expr(miss);
                if matches!(miss.as_ref(), SorobanExpr::PanicWithError(_)) {
                    // A recovered value-position fallible getter: the
                    // missing-key path panics with the proven contract
                    // error. Must be LAZY (`unwrap_or_else`) — `ok_or`/
                    // `unwrap_or` would evaluate the diverging panic
                    // eagerly and change behavior on the present-key path.
                    quote! { env.storage().#storage().get #turbo (#key).unwrap_or_else(|| #miss_expr) }
                } else if is_contract_error_expr(miss) {
                    quote! { env.storage().#storage().get #turbo (#key).ok_or(#miss_expr) }
                } else {
                    // A recovered defaulting getter: the missing-key path
                    // yields a plain default value, not an error.
                    quote! { env.storage().#storage().get #turbo (#key).unwrap_or(#miss_expr) }
                }
            } else if *unwrap {
                quote! { env.storage().#storage().get #turbo (#key).unwrap() }
            } else {
                quote! { env.storage().#storage().get #turbo (#key) }
            }
        }
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } => {
            let storage = storage_method(*storage_type);
            // `set<K, V>` infers both generics from its arguments, so a lost
            // (`!`-rooted) key or value breaks it twice over: `&todo!()` is
            // `&!` (no coercion, E0308), and even bare it leaves the generic
            // unconstrained (surfacing as E0277 `Val: TryFromVal<Env, !>`).
            // Render the `!` side bare AND pin its generic to `Val` — the one
            // type every stored value has. A set with both sides intact keeps
            // the exact current tokens.
            let k_never = is_never_rooted(key);
            let v_never = is_never_rooted(value);
            let key = ref_arg(key);
            // A freshly built EMPTY collection stored directly: nothing else
            // constrains its element types, so the bare `Map::new(&env)` is
            // always un-inferable (E0283). An empty collection's stored form
            // does not depend on its element types — pin them to `Val`.
            let value = match value.as_ref() {
                SorobanExpr::CollectionNew(c) if c == "Map" => {
                    quote! { &Map::<soroban_sdk::Val, soroban_sdk::Val>::new(&env) }
                }
                SorobanExpr::CollectionNew(c) if c == "Vec" => {
                    quote! { &Vec::<soroban_sdk::Val>::new(&env) }
                }
                // Nothing types a literal stored by itself: bare, a `u64` zero
                // would be stored as an `i32` (issue #66: aqua's
                // `revert_upgrade` clears its deadline).
                SorobanExpr::U32Literal(_)
                | SorobanExpr::U64Literal(_)
                | SorobanExpr::U128Literal(_)
                | SorobanExpr::I128Literal(_) => {
                    let literal = generate_suffixed_scalar(value);
                    quote! { &#literal }
                }
                // Nor one of several literals chosen by a test: bare, `if
                // n == 1 { 2 } else { 3 }` over two `u32`s is stored as an
                // `i32`.
                SorobanExpr::Select { .. } if !v_never => match typed_choice(value) {
                    Some(choice) => quote! { &(#choice) },
                    None => ref_arg(value),
                },
                _ => ref_arg(value),
            };
            match (k_never, v_never) {
                (false, false) => quote! { env.storage().#storage().set(#key, #value) },
                (false, true) => {
                    quote! { env.storage().#storage().set::<_, soroban_sdk::Val>(#key, #value) }
                }
                (true, false) => {
                    quote! { env.storage().#storage().set::<soroban_sdk::Val, _>(#key, #value) }
                }
                (true, true) => quote! {
                    env.storage().#storage().set::<soroban_sdk::Val, soroban_sdk::Val>(#key, #value)
                },
            }
        }
        SorobanExpr::StorageHas { storage_type, key } => {
            let turbo = never_key_turbofish(key);
            let key = ref_arg(key);
            let storage = storage_method(*storage_type);
            quote! { env.storage().#storage().has #turbo (#key) }
        }
        SorobanExpr::StorageRemove { storage_type, key } => {
            let turbo = never_key_turbofish(key);
            let key = ref_arg(key);
            let storage = storage_method(*storage_type);
            quote! { env.storage().#storage().remove #turbo (#key) }
        }
        SorobanExpr::StorageExtendTtl {
            storage_type,
            key,
            threshold,
            extend_to,
        } => {
            let turbo = never_key_turbofish(key);
            let key = ref_arg(key);
            let threshold = generate_expr(threshold);
            let extend_to = generate_expr(extend_to);
            let storage = storage_method(*storage_type);
            quote! { env.storage().#storage().extend_ttl #turbo (#key, #threshold, #extend_to) }
        }
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => {
            let threshold = generate_expr(threshold);
            let extend_to = generate_expr(extend_to);
            quote! { env.storage().instance().extend_ttl(#threshold, #extend_to) }
        }

        // Auth
        SorobanExpr::RequireAuth(addr) => {
            // An address that lifted to a non-address constant (the helper's
            // result slot still holding its `Void` placeholder) or to nothing
            // is unknown: who must authorize is a hole, never `().require_auth()`.
            if is_never_rooted(addr)
                || matches!(
                    **addr,
                    SorobanExpr::Void
                        | SorobanExpr::I32Literal(_)
                        | SorobanExpr::U32Literal(_)
                        | SorobanExpr::I64Literal(_)
                        | SorobanExpr::U64Literal(_)
                )
            {
                quote! { todo!("unknown value") }
            } else {
                let addr = generate_expr(addr);
                quote! { #addr.require_auth() }
            }
        }
        SorobanExpr::RequireAuthForArgs { address, args } => {
            let addr = generate_expr(address);
            let args = generate_expr(args);
            quote! { #addr.require_auth_for_args(#args.into_val(&env)) }
        }
        // A list of nothing but holes panics at its first one, before the
        // call; typed `Vec<Val>` it would be no list of entries (E0308).
        //
        // So does a list of entries the lift read as plain vectors, each
        // the entry's variant name and then a hole (`[Contract, <lost
        // invocation>]`, blend-backstop's deposit into its pool, issue #68):
        // the name is a constant, so the first thing each does is panic,
        // and as a `Vec` of symbols it is no entry either.
        SorobanExpr::AuthorizeAsCurrContract(args)
            if matches!(args.as_ref(), SorobanExpr::VecConstruct(items)
                if !items.is_empty() && items.iter().all(is_a_hole_or_a_lost_auth_entry)) =>
        {
            quote! { env.authorize_as_current_contract(todo!("unknown value")) }
        }
        SorobanExpr::AuthorizeAsCurrContract(args) => {
            let args = generate_expr(args);
            quote! { env.authorize_as_current_contract(#args) }
        }

        // Events
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => {
            if event_name.is_some() {
                // High-level event: data is a complete StructConstruct with all fields
                let data_expr = generate_expr(data);
                quote! { #data_expr.publish(&env) }
            } else {
                let never_data = is_never_rooted(data.as_ref());
                let data = typed_scalar(data).unwrap_or_else(|| generate_expr(data));
                // Flatten: if topics is a single TupleConstruct, use its inner
                // fields. A single one-symbol VecConstruct too: the host takes
                // the topics as a vector, so that vector is the topic list (a
                // helper built it, issue #239).
                let topic_list: Vec<&SorobanExpr> = if topics.len() == 1 {
                    if let SorobanExpr::TupleConstruct(inner) = &topics[0] {
                        inner.iter().collect()
                    } else if let SorobanExpr::VecConstruct(inner) = &topics[0]
                        && let [SorobanExpr::SymbolLiteral(_)] = inner.as_slice()
                    {
                        inner.iter().collect()
                    } else {
                        topics.iter().collect()
                    }
                } else {
                    topics.iter().collect()
                };
                let topic_exprs: Vec<_> = topic_list
                    .iter()
                    .map(|t| typed_scalar(t).unwrap_or_else(|| generate_expr(t)))
                    .collect();
                // The host takes the topics as a `Vec`, so a lone symbol
                // there is its one element (the lift folds a one-element
                // topics vector to that element: aqua's `kill_claim`).
                // `(sym)` is the symbol itself, which is no `Topics`; the
                // one-element tuple `(sym,)` is (issue #73).
                if let [SorobanExpr::SymbolLiteral(_)] = topic_list.as_slice() {
                    let topic = &topic_exprs[0];
                    return if never_data {
                        quote! { env.events().publish::<_, ()>((#topic,), #data) }
                    } else {
                        quote! { env.events().publish((#topic,), #data) }
                    };
                }
                // A lost topic tuple / lost data renders as a bare `todo!()`
                // (`!`). `publish<T: Topics, D: IntoVal<..>>` cannot infer a
                // type from `!`, so rustc falls back to `()` — which the
                // deny-by-default `dependency_on_unit_never_type_fallback`
                // lint rejects (a hard error in edition 2024). Pin exactly
                // that fallback explicitly: the `todo!()` panics before the
                // call either way, so behavior is unchanged and an intact
                // operand keeps its inferred type (`_`).
                let never_topics = matches!(topic_list.as_slice(), [t] if is_never_rooted(t));
                if never_topics || never_data {
                    let t = if never_topics {
                        quote! { () }
                    } else {
                        quote! { _ }
                    };
                    let d = if never_data {
                        quote! { () }
                    } else {
                        quote! { _ }
                    };
                    quote! { env.events().publish::<#t, #d>((#(#topic_exprs),*), #data) }
                } else {
                    quote! { env.events().publish((#(#topic_exprs),*), #data) }
                }
            }
        }

        // Cross-contract calls
        SorobanExpr::InvokeContract {
            address,
            function,
            args,
            return_type,
            site: _,
        } => {
            // A `!`-rooted address/function renders bare (`&todo!()` is `&!`,
            // which does not coerce to `&Address`/`&Symbol` — E0308).
            let addr = ref_arg(address);
            let func = ref_arg(function);
            let arg_exprs: Vec<_> = args
                .iter()
                .map(|a| {
                    let e = generate_expr(a);
                    // A lost arg renders as a bare `todo!()` (`!`), which already
                    // coerces to the element type; `.into_val()` on `!` does not
                    // type-check (`Val: TryFromVal<Env, !>`, E0277). Keep it bare
                    // — for ANY `!`-rooted arg (a never chain also renders as a
                    // bare `todo!()` via the chain husk, so appending `.into_val`
                    // to its tokens would rebuild the same E0277).
                    if is_never_rooted(a) {
                        e
                    } else {
                        let e = typed_scalar(a).unwrap_or_else(|| receiver(a));
                        quote! { #e.into_val(&env) }
                    }
                })
                .collect();
            let type_param = invoke_type_param(return_type);
            quote! { env.invoke_contract::<#type_param>(#addr, #func, vec![&env, #(#arg_exprs),*]) }
        }
        SorobanExpr::TryInvokeContract {
            address,
            function,
            args,
            return_type,
            site: _,
        } => {
            // Same `&!` rule as `InvokeContract` above.
            let addr = ref_arg(address);
            let func = ref_arg(function);
            let arg_exprs: Vec<_> = args
                .iter()
                .map(|a| {
                    let e = generate_expr(a);
                    // A lost arg renders as a bare `todo!()` (`!`), which already
                    // coerces to the element type; `.into_val()` on `!` does not
                    // type-check (`Val: TryFromVal<Env, !>`, E0277). Keep it bare
                    // — for ANY `!`-rooted arg (a never chain also renders as a
                    // bare `todo!()` via the chain husk, so appending `.into_val`
                    // to its tokens would rebuild the same E0277).
                    if is_never_rooted(a) {
                        e
                    } else {
                        let e = typed_scalar(a).unwrap_or_else(|| receiver(a));
                        quote! { #e.into_val(&env) }
                    }
                })
                .collect();
            let type_param = invoke_type_param(return_type);
            // v26 `try_invoke_contract::<T, E>` returns
            // `Result<Result<T, T::Error>, Result<E, InvokeError>>`. Rendered
            // as the bare call: how the original mapped that result is not
            // recovered (`hole_try_invoke_results` holes a value use), and a
            // fixed `.unwrap()` mapping would panic where the original did not.
            quote! {
                env.try_invoke_contract::<#type_param, soroban_sdk::Error>(#addr, #func, vec![&env, #(#arg_exprs),*])
            }
        }

        // Type construction
        SorobanExpr::StructConstruct { type_name, fields } => {
            let ty = safe_ident(type_name);
            // A tuple struct (`struct S(A, B)`) has positional fields named
            // "0", "1", …: construct it positionally, in index order.
            if !fields.is_empty() && fields.iter().all(|(n, _)| n.parse::<u32>().is_ok()) {
                let mut ordered: Vec<&(String, SorobanExpr)> = fields.iter().collect();
                ordered.sort_by_key(|(n, _)| n.parse::<u32>().unwrap_or(u32::MAX));
                let values: Vec<_> = ordered.iter().map(|(_, e)| generate_expr(e)).collect();
                return quote! { #ty(#(#values),*) };
            }
            let field_assigns: Vec<_> = fields
                .iter()
                .map(|(name, expr)| {
                    let field_name = safe_ident(name);
                    // Use field init shorthand when the value is a Param/NamedLocal
                    // with the same name as the field (e.g., `amount` instead of `amount: amount`)
                    if is_ident_expr(expr, name) {
                        quote! { #field_name }
                    } else {
                        let value = generate_expr(expr);
                        quote! { #field_name: #value }
                    }
                })
                .collect();
            quote! { #ty { #(#field_assigns),* } }
        }
        SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields,
        } => {
            let ty = safe_ident(type_name);
            let var = safe_ident(variant);
            if fields.is_empty() {
                quote! { #ty::#var }
            } else {
                let field_exprs: Vec<_> = fields.iter().map(generate_expr).collect();
                quote! { #ty::#var(#(#field_exprs),*) }
            }
        }
        SorobanExpr::TupleConstruct(fields) => {
            if fields.len() == 1 {
                generate_expr(&fields[0])
            } else {
                let field_exprs: Vec<_> = fields.iter().map(generate_expr).collect();
                quote! { (#(#field_exprs),*) }
            }
        }
        SorobanExpr::VecConstruct(elements) => {
            // Elements that are all holes fix no element type, which falls
            // back to `()` (a never-type-fallback lint error, issue #66:
            // comet's `approve` publishes `vec![&env, todo!(), todo!()]`).
            // The first hole panics before the vec is built, so its element
            // type is free: `Val`, the type of every host vector element.
            if !elements.is_empty() && elements.iter().all(is_never_rooted) {
                cov_mark::hit!(all_hole_vec_is_vec_of_val);
                let elem_exprs: Vec<_> = elements.iter().map(generate_expr).collect();
                return quote! { Vec::<Val>::from_array(&env, [#(#elem_exprs),*]) };
            }
            if is_heterogeneous_val_vec(elements) {
                // Mixed element types can't form a homogeneous `Vec<T>` (E0308) —
                // the lost-`DataKey` shape `vec![&env, 14, addr]`, a raw
                // discriminant beside a variable payload. Convert each element to
                // `Val` so the literal types as `Vec<Val>`. Faithful: `into_val`
                // yields the identical per-element ScVal, and `Vec<Val>` is the
                // only type a heterogeneous key vec can have.
                let elem_exprs: Vec<_> = elements.iter().map(generate_val_elem).collect();
                quote! { vec![&env, #(#elem_exprs),*] }
            } else {
                let elem_exprs: Vec<_> = elements.iter().map(generate_expr).collect();
                quote! { vec![&env, #(#elem_exprs),*] }
            }
        }
        SorobanExpr::MapConstruct(entries) => {
            let entry_exprs: Vec<_> = entries
                .iter()
                .map(|(k, v)| {
                    let key = generate_expr(k);
                    let val = generate_expr(v);
                    quote! { (#key, #val) }
                })
                .collect();
            quote! { map![&env, #(#entry_exprs),*] }
        }

        // Collection constructors: Vec::new(&env), Map::new(&env)
        SorobanExpr::CollectionNew(ty_name) => {
            let ty_ident = safe_ident(ty_name);
            quote! { #ty_ident::new(&env) }
        }

        // Field access
        SorobanExpr::FieldAccess { object, field } => {
            // Same as the method-call case: a field of a `!`-rooted object
            // (E0609) panics at the receiver — the access IS `todo!()`.
            if is_never_rooted(object) {
                return quote! { todo!("unknown value") };
            }
            let obj = generate_expr(object);
            if let Ok(idx) = field.parse::<usize>() {
                let index = syn::Index::from(idx);
                quote! { #obj.#index }
            } else {
                let field_ident = safe_ident(field);
                quote! { #obj.#field_ident }
            }
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => {
            // A method on a `!`-rooted receiver cannot type-check (E0599 —
            // rustc refuses method resolution on `!`), and at runtime the
            // receiver panics before the arguments evaluate, so the whole
            // call IS `todo!()` — rendering it as such is exact, not lossy.
            if is_never_rooted(object) {
                return quote! { todo!("unknown value") };
            }
            // A push chain on a fresh `Vec` whose first effect is a hole
            // (see `SorobanExpr::is_never_rooted`).
            if is_never_rooted(expr) {
                cov_mark::hit!(fresh_vec_chain_from_a_hole_is_the_hole);
                return quote! { todo!("unknown value") };
            }
            // A functional `.append(..)` chain on a fresh `Bytes` (the lifter's
            // model of the `bytes_append` host fn, which RETURNS a new Bytes)
            // cannot render as a chain: the SDK's `Bytes::append(&mut self,
            // &Bytes)` returns `()`, so `.append(a).append(b)` is E0599 on the
            // second link. Re-render as a block with a mutable accumulator —
            // the SDK wrapper's own shape, byte-identical semantics.
            if let Some(toks) = try_bytes_append_chain(expr) {
                return toks;
            }
            if let Some(toks) = try_fresh_collection_chain(expr) {
                return toks;
            }
            // A method on the value of a `set`/`push_back` on a local: the
            // host returned a modified copy, the SDK's mutator returns `()`
            // (E0599). Whether the code went on with the copy or with the
            // local changed in place is not decided here: a clone could
            // compile and be wrong. The call is a hole instead, which stops
            // where the lift lost track (issue #66: the blend pools'
            // `vec.push_back(x).first_index_of(y)`, `map.set(k, v)
            // .contains_key(k)`).
            // Only a query on the value (a further mutator is the SDK's
            // in-place reading, kept), and only on a local's chain (a fresh
            // collection's is the accumulator above).
            if !is_collection_mutator(expr) && is_mutated_local_value(object) {
                cov_mark::hit!(method_on_mutator_value_holed);
                return quote! { todo!("unknown value") };
            }
            let obj = receiver(object);
            let method_ident = safe_ident(method);
            // `ToXdr::to_xdr(self, env: &Env)` — the env argument is part of
            // the trait signature, appended here so the IR stays a plain
            // niladic method call on the serialized value.
            if method == "to_xdr" && args.is_empty() {
                return quote! { #obj.to_xdr(&env) };
            }
            // The host's `create_contract_with_constructor` takes a vector
            // of `Val`s, and `Vec<Val>` is the SDK's `ConstructorArgs` for
            // it. An empty one built in place has nothing else to type its
            // elements (E0283, issue #66: aqua-amm's `init_standard_pool`):
            // pin them to `Val`, the type the host reads.
            // The wasm hash the SDK's `deploy` takes is `impl IntoVal<Env,
            // BytesN<32>>`: a lost one (`todo!()`) leaves that type to the
            // never-type fallback, `()`, which implements no such conversion
            // (issue #66: soroswap factory's `create_pair`). The hole is
            // given the hash's type.
            if method == "deploy"
                && let [hash] = args.as_slice()
                && is_never_rooted(hash)
            {
                cov_mark::hit!(lost_deploy_hash_typed);
                let hash = generate_expr(hash);
                return quote! {
                    #obj.deploy({
                        let wasm_hash: soroban_sdk::BytesN<32> = #hash;
                        wasm_hash
                    })
                };
            }
            if method == "deploy_v2"
                && let [hash, SorobanExpr::CollectionNew(c)] = args.as_slice()
                && c == "Vec"
            {
                cov_mark::hit!(empty_constructor_args_typed);
                let hash = generate_expr(hash);
                return quote! { #obj.deploy_v2(#hash, Vec::<soroban_sdk::Val>::new(&env)) };
            }
            // Constructor arguments written out: each is the `Val` the host
            // reads, whatever its type. As a plain `vec![..]` they would
            // have to share one type (E0308, issue #68: Blend's pool
            // factory passes an address, a name, rates and limits).
            if let Some(items) = constructor_args_written_out(method, args) {
                cov_mark::hit!(constructor_args_are_vals);
                let hash = match &args[0] {
                    h if is_never_rooted(h) => {
                        let h = generate_expr(h);
                        quote! { { let wasm_hash: soroban_sdk::BytesN<32> = #h; wasm_hash } }
                    }
                    h => generate_expr(h),
                };
                let items = items.iter().map(generate_val_elem);
                return quote! { #obj.deploy_v2(#hash, vec![&env, #(#items),*]) };
            }
            // The SDK's `append` (`Bytes`, `Vec`) takes the other collection
            // by reference: `append(&mut self, other: &Self)`. A `!`-rooted
            // argument stays bare — it coerces to the reference (issue #73).
            if method == "append"
                && let [a] = args.as_slice()
            {
                let e = generate_expr(a);
                return if is_never_rooted(a) {
                    quote! { #obj.append(#e) }
                } else {
                    quote! { #obj.append(&#e) }
                };
            }
            // The SDK's `Vec<T>` search methods take `impl Borrow<T>`: a bare
            // `todo!()` there falls back to `()`, which is no `Borrow<T>`
            // (E0277, issue #66). Where the receiver is a read typed
            // `Vec<T>`, the hole is pinned to `T` (`todo!() as T`, a cast
            // rustc allows from `!`): the same hole, typed by the SDK
            // signature.
            if matches!(
                method.as_str(),
                "first_index_of" | "last_index_of" | "contains" | "binary_search"
            ) && let [a] = args.as_slice()
                && is_never_rooted(a)
                && let Some(elem) = typed_vec_element(object)
            {
                cov_mark::hit!(borrow_arg_hole_typed);
                let e = generate_expr(a);
                return quote! { #obj.#method_ident(#e as #elem) };
            }
            // A wide integer put in a list says its type: a bare `0` makes a
            // list nothing else types one of `i32`s (issue #66).
            if matches!(method.as_str(), "push_back" | "push_front")
                && let [a] = args.as_slice()
                && matches!(
                    a,
                    SorobanExpr::U64Literal(_)
                        | SorobanExpr::U128Literal(_)
                        | SorobanExpr::I128Literal(_)
                )
            {
                cov_mark::hit!(wide_literal_in_a_list_typed);
                let e = generate_suffixed_scalar(a);
                return quote! { #obj.#method_ident(#e) };
            }
            // The `vec_slice` / `bytes_slice` host functions take `start, end`;
            // the SDK's `Vec::slice` / `Bytes::slice` take one
            // `impl RangeBounds<u32>` (E0061/E0277 with two arguments): the
            // half-open range `start..end` is the same slice. `..` binds
            // looser than any operator an argument holds.
            if method == "slice"
                && let [start, end] = args.as_slice()
            {
                let start = generate_expr(start);
                let end = generate_expr(end);
                return quote! { #obj.slice(#start..#end) };
            }
            // BLS12-381 methods take references for most args
            if is_bls_method_chain(object) && is_bls_ref_method(method) {
                let arg_exprs: Vec<_> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let e = generate_expr(a);
                        // fr_pow: second arg (exp) is u64, not a reference
                        if method == "fr_pow" && i == 1 {
                            e
                        } else {
                            quote! { &#e }
                        }
                    })
                    .collect();
                quote! { #obj.#method_ident(#(#arg_exprs),*) }
            } else {
                let arg_exprs: Vec<_> = args.iter().map(generate_expr).collect();
                quote! { #obj.#method_ident(#(#arg_exprs),*) }
            }
        }

        // Error handling
        SorobanExpr::ContractError {
            error_code,
            error_type,
            variant_name,
        } => {
            if let (Some(ename), Some(vname)) = (error_type, variant_name) {
                let ename_ident = safe_ident(ename);
                let vname_ident = safe_ident(vname);
                quote! { #ename_ident::#vname_ident }
            } else if let Some(ty) = error_type {
                let ty_ident = safe_ident(ty);
                let code = proc_macro2::Literal::u32_unsuffixed(*error_code);
                quote! { #ty_ident::from(#code) }
            } else {
                let code = proc_macro2::Literal::u32_unsuffixed(*error_code);
                quote! { soroban_sdk::Error::from_contract_error(#code) }
            }
        }
        SorobanExpr::ErrorFromCode(expr) => {
            let e = generate_expr(expr);
            quote! { soroban_sdk::Error::from_contract_error(#e) }
        }
        // A lost error is the hole itself: the hole is evaluated before the
        // panic, so the panic never runs, and `panic_with_error!(&env,
        // todo!())` does not type (`!` falls back to `()`, which is no
        // `Into<Error>`, E0277; issue #66: blend-backstop).
        SorobanExpr::PanicWithError(err)
            if is_never_rooted(err)
                && !matches!(
                    err.as_ref(),
                    SorobanExpr::Panic | SorobanExpr::PanicWithError(_)
                ) =>
        {
            cov_mark::hit!(panic_with_lost_error_is_the_hole);
            quote! { todo!("unknown value") }
        }
        SorobanExpr::PanicWithError(err) => {
            let e = generate_expr(err);
            quote! { panic_with_error!(&env, #e) }
        }
        SorobanExpr::Panic => {
            quote! { panic!() }
        }

        // Crypto — all by-ref args go through `ref_arg` (a `!`-rooted arg must
        // render bare; the parameter types here are concrete, so it coerces).
        SorobanExpr::CryptoSha256(data) => {
            let data = ref_arg(data);
            quote! { env.crypto().sha256(#data) }
        }
        SorobanExpr::CryptoKeccak256(data) => {
            let data = ref_arg(data);
            quote! { env.crypto().keccak256(#data) }
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            let pk = ref_arg(public_key);
            let msg = ref_arg(message);
            let sig = ref_arg(signature);
            quote! { env.crypto().ed25519_verify(#pk, #msg, #sig) }
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            let md = ref_arg(msg_digest);
            let sig = ref_arg(signature);
            let rid = generate_expr(recovery_id);
            quote! { env.crypto().secp256k1_recover(#md, #sig, #rid) }
        }

        // Ledger info
        SorobanExpr::LedgerSequence => quote! { env.ledger().sequence() },
        SorobanExpr::LedgerTimestamp => quote! { env.ledger().timestamp() },
        SorobanExpr::LedgerNetworkId => quote! { env.ledger().network_id() },
        SorobanExpr::CurrentContractAddress => quote! { env.current_contract_address() },
        SorobanExpr::MaxLiveUntilLedger => quote! { env.ledger().max_live_until_ledger() },

        // PRNG
        SorobanExpr::PrngReseed(seed) => {
            let seed = ref_arg(seed);
            quote! { env.prng().reseed(#seed) }
        }
        SorobanExpr::PrngBytesNew(len) => {
            let len = generate_expr(len);
            quote! { env.prng().gen_len(#len) }
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            let low = generate_expr(low);
            let high = generate_expr(high);
            quote! { env.prng().gen_range(#low..=#high) }
        }
        SorobanExpr::PrngVecShuffle(vec) => {
            let vec = generate_expr(vec);
            quote! { env.prng().shuffle(#vec) }
        }

        // Address operations
        SorobanExpr::StrkeyToAddress(strkey) => {
            let sk = ref_arg(strkey);
            quote! { Address::from_string(#sk) }
        }
        SorobanExpr::AddressToStrkey(addr) => {
            let a = generate_expr(addr);
            quote! { #a.to_string() }
        }

        // Logging
        SorobanExpr::Log(args) => {
            let arg_exprs: Vec<_> = args.iter().map(generate_expr).collect();
            quote! { log!(&env, #(#arg_exprs),*) }
        }

        // Fallback
        SorobanExpr::RawHostCall {
            module,
            function,
            args,
        } => {
            // Validate that module and function are valid Rust identifiers before
            // using format_ident! (raw WASM import names like "0" would panic).
            let is_valid_ident = |s: &str| {
                !s.is_empty()
                    && s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            };
            // `*_linear_memory` host functions (`map_new_from_linear_memory`,
            // `vec_unpack_to_linear_memory`, …) take guest pointers and have
            // no SDK method: an unlowered one is a hole, not a call.
            // Nor do the host functions this tool names without lowering.
            let has_sdk_method = !function.contains("linear_memory")
                && !crate::wasm::imports::is_unlowered_host_function(function);
            if has_sdk_method && is_valid_ident(&module.to_lowercase()) && is_valid_ident(function)
            {
                let arg_exprs: Vec<_> = args.iter().map(generate_expr).collect();
                let mod_ident = format_ident!("{}", module.to_lowercase());
                let fn_ident = format_ident!("{}", function);
                if arg_exprs.is_empty() {
                    quote! { env.#mod_ident().#fn_ident() }
                } else {
                    quote! { env.#mod_ident().#fn_ident(#(#arg_exprs),*) }
                }
            } else {
                let msg = format!("host call: {}.{}", module, function);
                quote! { todo!(#msg) }
            }
        }

        SorobanExpr::UnknownVal => {
            quote! { todo!("unknown value") }
        }
        // Only meaningful as a `let`'s whole initializer (rendered there as
        // `let mut x;`). Anywhere else it is not a value the output knows.
        SorobanExpr::Deferred => {
            quote! { todo!("unknown value") }
        }

        SorobanExpr::CyclicSlot { frame_id, offset } => {
            let msg = format!("cyclic frame slot ({frame_id}, {offset})");
            quote! { todo!(#msg) }
        }

        // A bare sret discriminant that wasn't consumed by a match: render the
        // underlying call so the value is at least surfaced.
        SorobanExpr::SretResult(inner) => generate_expr(inner),

        SorobanExpr::ValTag(inner) if is_never_rooted(inner) => generate_expr(inner),
        SorobanExpr::ValTag(inner) => {
            let val = generate_expr(inner);
            quote! { #val.get_tag() }
        }
        SorobanExpr::ValTagName(name) => {
            let ident = safe_ident(name);
            quote! { Tag::#ident }
        }

        SorobanExpr::ValConvert {
            value,
            target_type: _,
        } => {
            let val = generate_expr(value);
            quote! { #val }
        }

        // A storage get typed for i128/u128 arithmetic: emit a `get::<_, T>`
        // turbofish rather than an `as` cast — the get's generic value type cannot
        // be `as`-cast and Rust will not infer it from the surrounding arithmetic.
        SorobanExpr::CastAs { value, target_type }
            if matches!(value.as_ref(), SorobanExpr::StorageGet { .. })
                && syn::parse_str::<syn::Type>(target_type).is_ok() =>
        {
            if let SorobanExpr::StorageGet {
                storage_type,
                key,
                unwrap,
                on_missing,
            } = value.as_ref()
            {
                // Same `!`-rooted-key rule as the plain `StorageGet` arm.
                let kt = if is_never_rooted(key) {
                    quote! { soroban_sdk::Val }
                } else {
                    quote! { _ }
                };
                let key = ref_arg(key);
                let storage = storage_method(*storage_type);
                let ty: syn::Type = syn::parse_str(target_type).expect("checked by guard");
                if let Some(miss) = on_missing {
                    // Recovered fallible get: the turbofish pins the value type the
                    // `.ok_or(..)` / `.unwrap_or(..)` return can't infer on its own.
                    let miss_expr = generate_expr(miss);
                    if matches!(miss.as_ref(), SorobanExpr::PanicWithError(_)) {
                        // Lazy: the diverging panic must only run on the
                        // missing-key path (see the plain-render arm).
                        quote! { env.storage().#storage().get::<#kt, #ty>(#key).unwrap_or_else(|| #miss_expr) }
                    } else if is_contract_error_expr(miss) {
                        quote! { env.storage().#storage().get::<#kt, #ty>(#key).ok_or(#miss_expr) }
                    } else {
                        quote! { env.storage().#storage().get::<#kt, #ty>(#key).unwrap_or(#miss_expr) }
                    }
                } else if *unwrap {
                    quote! { env.storage().#storage().get::<#kt, #ty>(#key).unwrap() }
                } else {
                    quote! { env.storage().#storage().get::<#kt, #ty>(#key) }
                }
            } else {
                unreachable!("guarded by matches! on StorageGet")
            }
        }

        // An un-inferable empty collection (`Map::new`/`Vec::new`) whose value
        // type the lifter lost: emit a `Map::<_, T>::new` / `Vec::<T>::new`
        // turbofish pinning only the value param (the key stays inferred). A
        // plain `as` cast (the fallback arm below) cannot annotate a generic
        // constructor, so this must precede it.
        SorobanExpr::CastAs { value, target_type }
            if matches!(value.as_ref(), SorobanExpr::CollectionNew(_))
                && syn::parse_str::<syn::Type>(target_type).is_ok() =>
        {
            let SorobanExpr::CollectionNew(coll) = value.as_ref() else {
                unreachable!("guarded by matches! on CollectionNew")
            };
            let coll_ident = safe_ident(coll);
            let ty: syn::Type = syn::parse_str(target_type).expect("checked by guard");
            // The collection's whole type (`Map<Val, Val>`): every param pinned.
            if let syn::Type::Path(tp) = &ty
                && let Some(last) = tp.path.segments.last()
                && last.ident == coll.as_str()
                && let syn::PathArguments::AngleBracketed(generics) = &last.arguments
            {
                return quote! { #coll_ident::#generics::new(&env) };
            }
            if coll == "Map" {
                quote! { #coll_ident::<_, #ty>::new(&env) }
            } else {
                quote! { #coll_ident::<#ty>::new(&env) }
            }
        }

        // A hole of a type `as` cannot cast to (a contract type, a
        // collection): bind it to that type. It panics as before.
        // A list written out as the `Val`s it holds, and a value as the
        // `Val` it is (`correctness::val_lists_grown_by_pushes`).
        SorobanExpr::CastAs { value, target_type }
            if target_type == "Vec<Val>"
                && matches!(value.as_ref(), SorobanExpr::VecConstruct(_)) =>
        {
            let SorobanExpr::VecConstruct(items) = value.as_ref() else {
                unreachable!("guarded by matches! on VecConstruct")
            };
            let items = items.iter().map(generate_val_elem);
            quote! { vec![&env, #(#items),*] }
        }
        SorobanExpr::CastAs { value, target_type }
            if target_type == "Val"
                && !is_never_rooted(value)
                && !matches!(value.as_ref(), SorobanExpr::StorageGet { .. }) =>
        {
            generate_val_elem(value)
        }

        SorobanExpr::CastAs { value, target_type }
            if is_never_rooted(value) && !is_as_castable(target_type) =>
        {
            match syn::parse_str::<syn::Type>(target_type) {
                Ok(ty) => {
                    cov_mark::hit!(hole_bound_to_its_type);
                    let val = generate_expr(value);
                    quote! { { let typed_hole: #ty = #val; typed_hole } }
                }
                Err(_) => generate_expr(value),
            }
        }

        SorobanExpr::CastAs { value, target_type } => {
            let val = generate_expr(value);
            // `as` binds tighter than every binary operator: a binary
            // operand needs its own parentheses (`(a + b) as u128`).
            let val = if matches!(
                value.as_ref(),
                SorobanExpr::Add(..)
                    | SorobanExpr::Sub(..)
                    | SorobanExpr::Mul(..)
                    | SorobanExpr::Div(..)
                    | SorobanExpr::Rem(..)
                    | SorobanExpr::Shl(..)
                    | SorobanExpr::Eq(..)
                    | SorobanExpr::Ne(..)
                    | SorobanExpr::Lt(..)
                    | SorobanExpr::Le(..)
                    | SorobanExpr::Gt(..)
                    | SorobanExpr::Ge(..)
                    | SorobanExpr::And(..)
                    | SorobanExpr::Or(..)
                    | SorobanExpr::Not(..)
            ) {
                quote! { (#val) }
            } else {
                val
            };
            // `target_type` originates from spec/IR strings and is not guaranteed
            // to parse as a Rust type. Earlier code silently coerced it to a
            // sanitised ident (e.g. `Vec_u32_`), producing valid syntax with
            // the wrong type. Instead, emit a `compile_error!` so the failure
            // surfaces at compile time of the decompiled code rather than as a
            // silent miscast.
            match syn::parse_str::<syn::Type>(target_type) {
                Ok(ty) => quote! { #val as #ty },
                Err(_) => {
                    let msg = format!("decompiler: unsupported cast target `{target_type}`");
                    let msg_lit = proc_macro2::Literal::string(&msg);
                    quote! { { compile_error!(#msg_lit); #val } }
                }
            }
        }

        SorobanExpr::Try(inner) => {
            let inner = generate_expr(inner);
            quote! { #inner? }
        }

        SorobanExpr::VecTryIterFold { vec, init } => {
            let v = generate_expr(vec);
            // Emit the fold init as a suffixed `0i64` to match the SDK source
            // (the closure's accumulator type is i64). Only this call site is
            // suffixed; global `I64Literal` rendering stays unsuffixed.
            let i = match init.as_ref() {
                SorobanExpr::I64Literal(n) => {
                    let lit = proc_macro2::Literal::i64_suffixed(*n);
                    quote! { #lit }
                }
                other => generate_expr(other),
            };
            quote! { #v.try_iter().fold(#i, |sum, i| sum + i.unwrap()) }
        }
    }
}

/// Generate a Soroban expression used as an `if` condition (no outer parentheses).
fn generate_cond_expr(expr: &SorobanExpr) -> TokenStream {
    generate_expr_prec(expr, 0, false)
}

/// Generate a Soroban expression in tail position (no outer parentheses on operators).
fn generate_tail_expr(expr: &SorobanExpr) -> TokenStream {
    generate_expr_prec(expr, 0, false)
}

/// True when a `vec![&env, ...]` literal mixes element types and so cannot type
/// as a homogeneous `Vec<T>` — the lost-`DataKey` shape `vec![&env, 14, addr]`
/// (a raw discriminant beside a variable payload). Conservative: fires only when
/// there are ≥2 *distinct* known scalar types, or a known numeric literal sits
/// beside an element whose type can't be told (`Address`/`Param`/method call/…).
/// A uniform vec, or one whose element types are indistinguishable, is untouched.
///
/// `!`-typed elements (`todo!()`/`panic!()`) are skipped: they coerce to any
/// element type and so never force a heterogeneous vec — forcing `.into_val()`
/// on one would instead *break* a vec that previously compiled via coercion.
pub(crate) fn is_heterogeneous_val_vec(elems: &[SorobanExpr]) -> bool {
    if elems.len() < 2 {
        return false;
    }
    let mut known: std::collections::BTreeSet<&'static str> = std::collections::BTreeSet::new();
    let mut has_unknown = false;
    for e in elems {
        if is_never_typed(e) {
            continue;
        }
        match scalar_class(e) {
            Some(c) => {
                known.insert(c);
            }
            None => has_unknown = true,
        }
    }
    // Two distinct known classes can never unify; a known class beside an
    // unknown-typed element (the keyed-DataKey shape `vec![Symbol, payload]`,
    // where the payload is an Address/Hash/method result) almost never can —
    // and `Vec<Val>` is faithful either way (`into_val` yields the identical
    // per-element ScVal), so the conversion costs nothing when the elements
    // happened to agree.
    known.len() >= 2 || (!known.is_empty() && has_unknown)
}

/// A `!`-typed expression (`todo!()`, `panic!()`, `panic_with_error!()`) — it
/// coerces to any type, so it never participates in a type mismatch.
fn is_never_typed(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::UnknownVal | SorobanExpr::Panic | SorobanExpr::PanicWithError(_)
    )
}

/// The concrete Rust scalar type of an element, when statically known. `None`
/// for elements whose type can't be determined from the IR node alone (variables,
/// addresses, method results) — those are treated as the unknown class.
fn scalar_class(e: &SorobanExpr) -> Option<&'static str> {
    use SorobanExpr as E;
    match e {
        // A binding known to hold a vector (`correctness::mark_vector_elements`).
        E::ValConvert { target_type, .. } if target_type.starts_with("Vec<") => Some("vec"),
        E::ValConvert { target_type, .. } if target_type == "Val" => Some("val"),
        // Renders as the value itself.
        E::ValConvert { value, .. } => scalar_class(value),
        E::U32Literal(_) => Some("u32"),
        E::I32Literal(_) => Some("i32"),
        E::U64Literal(_) => Some("u64"),
        E::I64Literal(_) => Some("i64"),
        E::U128Literal(_) => Some("u128"),
        E::I128Literal(_) => Some("i128"),
        E::BoolLiteral(_) => Some("bool"),
        E::SymbolLiteral(_) => Some("symbol"),
        E::StringLiteral(_) => Some("string"),
        // Host values of a fixed type (issue #66: soroban-domains publishes
        // `vec![&env, caller, .., env.ledger().timestamp()]`).
        E::LedgerTimestamp => Some("u64"),
        E::LedgerSequence => Some("u32"),
        // A `#[contracttype]` struct literal (issue #66: reflector's
        // `set_price` pushes the tuple `(timestamp, PriceUpdate { .. })`,
        // which the host encodes as the vector `[timestamp, update]`). One
        // class for every struct type: two struct literals never count as
        // mixed, whatever their types.
        E::StructConstruct { .. } => Some("struct"),
        // A stored number read with its type (issue #66: blend-backstop's
        // drop list entry `(address, BackfillEmis)`).
        E::CastAs { value, target_type }
            if matches!(value.as_ref(), E::StorageGet { unwrap, on_missing, .. }
                if *unwrap || on_missing.is_some()) =>
        {
            ["u32", "i32", "u64", "i64", "u128", "i128"]
                .into_iter()
                .find(|t| t == target_type)
        }
        _ => None,
    }
}

/// The constructor arguments of a `deploy_v2(hash, vec![..])` that names
/// at least one: its arguments written out as a vector.
pub(crate) fn constructor_args_written_out<'a>(
    method: &str,
    args: &'a [SorobanExpr],
) -> Option<&'a [SorobanExpr]> {
    match args {
        [_, SorobanExpr::VecConstruct(items)] if method == "deploy_v2" && !items.is_empty() => {
            Some(items)
        }
        _ => None,
    }
}

/// Render one heterogeneous-vec element as a `Val` via fully-qualified
/// `IntoVal::<_, Val>::into_val(&elem, &env)`. The explicit `Val` target is
/// required: a bare `elem.into_val(&env)` leaves the conversion target ambiguous
/// inside a `vec!` whose element type isn't otherwise pinned (E0283). Integer
/// literals carry a width suffix so the source type is unambiguous too.
fn generate_val_elem(e: &SorobanExpr) -> TokenStream {
    // A hole coerces to `Val` as it is; `into_val(&todo!())` names no
    // source type (E0277).
    if is_never_rooted(e) {
        return generate_expr(e);
    }
    let inner = generate_suffixed_scalar(e);
    quote! { IntoVal::<_, Val>::into_val(&(#inner), &env) }
}

/// An integer constant where only the constant says what type the value has
/// (a contract call's argument, an event's topic or data): with its type, so
/// `5u64` is not converted as the `i32` a bare `5` is (issue #66). In
/// parentheses, so a method called on it is called on a negative number too.
///
/// An `i32` is what a bare literal already is. An `I64Literal` stays bare as
/// well: it is an `i64` constant, and also every plain number whose type the
/// lift does not know (the half of an `i128` a wrapper takes), so it names no
/// type to claim. Both are `None` unless negative.
fn typed_scalar(e: &SorobanExpr) -> Option<TokenStream> {
    use SorobanExpr as E;
    let e = match e {
        E::ValConvert { value, .. } => value.as_ref(),
        e => e,
    };
    match e {
        E::I32Literal(v) if *v < 0 => {
            let l = generate_expr(e);
            Some(quote! { (#l) })
        }
        E::I64Literal(v) if *v < 0 => {
            let l = generate_expr(e);
            Some(quote! { (#l) })
        }
        E::U32Literal(_) | E::U64Literal(_) | E::U128Literal(_) | E::I128Literal(_) => {
            let l = generate_suffixed_scalar(e);
            Some(quote! { (#l) })
        }
        _ => None,
    }
}

/// A value chosen by a test (a wasm `select`, or a chain of them) with a
/// typed integer constant among the values to choose from: as
/// [`generate_expr`] writes it, with those constants carrying their type.
/// `None` where no arm is such a constant, and the choice is typed by
/// what its arms are.
fn typed_choice(e: &SorobanExpr) -> Option<TokenStream> {
    use SorobanExpr as E;
    fn typed(e: &SorobanExpr) -> bool {
        match e {
            E::U32Literal(_) | E::U64Literal(_) | E::U128Literal(_) | E::I128Literal(_) => true,
            E::Select {
                then_val, else_val, ..
            } => typed(then_val) || typed(else_val),
            _ => false,
        }
    }
    fn arm(e: &SorobanExpr) -> TokenStream {
        match e {
            E::U32Literal(_) | E::U64Literal(_) | E::U128Literal(_) | E::I128Literal(_) => {
                generate_suffixed_scalar(e)
            }
            E::Select { .. } if typed(e) && !is_never_rooted(e) => choice(e),
            _ => generate_expr_prec(e, 0, false),
        }
    }
    fn choice(e: &SorobanExpr) -> TokenStream {
        let E::Select {
            cond,
            then_val,
            else_val,
        } = e
        else {
            return generate_expr_prec(e, 0, false);
        };
        let c = generate_expr_prec(cond, 0, false);
        let a = arm(then_val);
        let b = arm(else_val);
        // A choice among several reads as one chain, as `generate_expr`
        // writes it.
        if matches!(else_val.as_ref(), E::Select { .. }) && !is_never_rooted(else_val) {
            quote! { if #c { #a } else #b }
        } else {
            quote! { if #c { #a } else { #b } }
        }
    }
    (matches!(e, E::Select { .. }) && typed(e) && !is_never_rooted(e)).then(|| choice(e))
}

fn generate_suffixed_scalar(e: &SorobanExpr) -> TokenStream {
    use SorobanExpr as E;
    match e {
        E::U32Literal(v) => {
            let l = proc_macro2::Literal::u32_suffixed(*v);
            quote! { #l }
        }
        E::I32Literal(v) => {
            let l = proc_macro2::Literal::i32_suffixed(*v);
            quote! { #l }
        }
        E::U64Literal(v) => {
            let l = proc_macro2::Literal::u64_suffixed(*v);
            quote! { #l }
        }
        E::I64Literal(v) => {
            let l = proc_macro2::Literal::i64_suffixed(*v);
            quote! { #l }
        }
        E::U128Literal(v) => {
            let l = proc_macro2::Literal::u128_suffixed(*v);
            quote! { #l }
        }
        E::I128Literal(v) => {
            let l = proc_macro2::Literal::i128_suffixed(*v);
            quote! { #l }
        }
        _ => generate_expr(e),
    }
}

/// Generate a token stream for a Soroban statement
pub fn generate_stmt(stmt: &SorobanStmt) -> TokenStream {
    match stmt {
        SorobanStmt::Expr(expr) => {
            let e = generate_expr(expr);
            quote! { #e; }
        }
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => {
            let ident = safe_ident(name);
            if matches!(value, SorobanExpr::Deferred) {
                return if *mutable {
                    quote! { let mut #ident; }
                } else {
                    quote! { let #ident; }
                };
            }
            let value = try_mutator_value(value).unwrap_or_else(|| generate_expr(value));
            if *mutable {
                quote! { let mut #ident = #value; }
            } else {
                quote! { let #ident = #value; }
            }
        }
        SorobanStmt::Assign { target, value } => {
            let ident = safe_ident(target);
            let value = try_mutator_value(value).unwrap_or_else(|| generate_expr(value));
            quote! { #ident = #value; }
        }
        // `Void` is the lifter's explicit exit of a `()` function (see
        // `make_arm_return_explicit`).
        SorobanStmt::Return(None) | SorobanStmt::Return(Some(SorobanExpr::Void)) => {
            quote! { return; }
        }
        SorobanStmt::Return(Some(expr)) => {
            let e = try_mutator_value(expr).unwrap_or_else(|| generate_expr(expr));
            quote! { return #e; }
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            let cond = generate_cond_expr(condition);
            let then_stmts = generate_stmt_list_with(then_body, generate_stmt);
            if else_body.is_empty() {
                quote! { if #cond { #(#then_stmts)* } }
            } else {
                let else_stmts = generate_stmt_list_with(else_body, generate_stmt);
                quote! { if #cond { #(#then_stmts)* } else { #(#else_stmts)* } }
            }
        }
        SorobanStmt::Match { scrutinee, arms } => {
            // When all patterns are unit enum variants (no bindings) or wildcard,
            // emit as if/else if chain for more natural code.
            let all_unit = arms.iter().all(|arm| match &arm.pattern {
                MatchPattern::EnumVariant { bindings, .. } => bindings.is_empty(),
                MatchPattern::Wildcard => true,
                MatchPattern::Literal(_) => false,
            });
            if all_unit && !arms.is_empty() {
                generate_if_else_chain(scrutinee, arms)
            } else {
                let scrut = generate_expr(scrutinee);
                let arm_tokens: Vec<_> = arms
                    .iter()
                    .map(|arm| {
                        let pat = generate_pattern(&arm.pattern);
                        let body_stmts = generate_stmt_list_with(&arm.body, generate_stmt);
                        quote! { #pat => { #(#body_stmts)* } }
                    })
                    .collect();
                quote! { match #scrut { #(#arm_tokens)* } }
            }
        }
        SorobanStmt::Loop { body } => {
            if let Some(while_loop) = try_generate_while(body, generate_stmt) {
                while_loop
            } else {
                let body_stmts = generate_stmt_list_with(body, generate_stmt);
                quote! { loop { #(#body_stmts)* } }
            }
        }
        SorobanStmt::For {
            var,
            start,
            end,
            step,
            body,
        } => {
            let ident = safe_ident(var);
            let start_e = generate_expr(start);
            let end_e = generate_expr(end);
            let body_stmts = generate_stmt_list_with(body, generate_stmt);
            if *step == 1 {
                quote! { for #ident in #start_e..#end_e { #(#body_stmts)* } }
            } else {
                let step_lit = proc_macro2::Literal::usize_unsuffixed(*step as usize);
                quote! { for #ident in (#start_e..#end_e).step_by(#step_lit) { #(#body_stmts)* } }
            }
        }
        SorobanStmt::Block(stmts) => {
            let body_stmts = generate_stmt_list_with(stmts, generate_stmt);
            quote! { { #(#body_stmts)* } }
        }
        SorobanStmt::Comment(text) => {
            let comment = format!("// {}", text);
            comment.parse().unwrap_or_default()
        }
        SorobanStmt::Break => {
            quote! { break; }
        }
        SorobanStmt::Continue => {
            quote! { continue; }
        }
    }
}

/// Like `generate_stmt` but generates the last `Expr(e)` or `Return(e)` without a
/// trailing semicolon / `return` keyword, producing a Rust tail expression. Recurses
/// into If/Match/Block so that all branches have their final expression treated as a
/// tail. Does NOT recurse into Loop — `return` inside a loop must stay explicit.
pub fn generate_stmt_tail(stmt: &SorobanStmt) -> TokenStream {
    match stmt {
        SorobanStmt::Expr(expr) => {
            let e = generate_tail_expr(expr);
            // No semicolon — this is a tail expression
            quote! { #e }
        }
        // Tail return: strip the `return` keyword, emit bare expression
        SorobanStmt::Return(Some(expr)) => {
            let e = generate_tail_expr(expr);
            quote! { #e }
        }
        SorobanStmt::Return(None) => {
            quote! {}
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            let cond = generate_cond_expr(condition);
            let then_stmts = generate_stmts_with_tail(then_body);
            if else_body.is_empty() {
                quote! { if #cond { #(#then_stmts)* } }
            } else {
                let else_stmts = generate_stmts_with_tail(else_body);
                quote! { if #cond { #(#then_stmts)* } else { #(#else_stmts)* } }
            }
        }
        SorobanStmt::Match { scrutinee, arms } => {
            let all_unit = arms.iter().all(|arm| match &arm.pattern {
                MatchPattern::EnumVariant { bindings, .. } => bindings.is_empty(),
                MatchPattern::Wildcard => true,
                MatchPattern::Literal(_) => false,
            });
            if all_unit && !arms.is_empty() {
                generate_if_else_chain_tail(scrutinee, arms)
            } else {
                let scrut = generate_expr(scrutinee);
                let arm_tokens: Vec<_> = arms
                    .iter()
                    .map(|arm| {
                        let pat = generate_pattern(&arm.pattern);
                        let body_stmts = generate_stmts_with_tail(&arm.body);
                        quote! { #pat => { #(#body_stmts)* } }
                    })
                    .collect();
                quote! { match #scrut { #(#arm_tokens)* } }
            }
        }
        // Do NOT use tail form inside loops — `return` inside a loop body must stay
        // explicit because it exits the function, not just the loop iteration.
        SorobanStmt::Loop { body } => {
            if let Some(while_loop) = try_generate_while(body, generate_stmt) {
                while_loop
            } else {
                let body_stmts = generate_stmt_list_with(body, generate_stmt);
                quote! { loop { #(#body_stmts)* } }
            }
        }
        SorobanStmt::Block(stmts) => {
            let body_stmts = generate_stmts_with_tail(stmts);
            quote! { { #(#body_stmts)* } }
        }
        // All other statements: delegate to normal generator
        other => generate_stmt(other),
    }
}

/// Generate a statement list where the last statement uses tail-expression form.
pub fn generate_stmts_with_tail(stmts: &[SorobanStmt]) -> Vec<TokenStream> {
    if stmts.is_empty() {
        return vec![];
    }
    let last_idx = stmts.len() - 1;
    let mut result = generate_stmt_list_with(&stmts[..last_idx], generate_stmt);
    result.push(generate_stmt_tail(&stmts[last_idx]));
    result
}

fn is_error_like_expr(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::ContractError { .. } | SorobanExpr::ErrorFromCode(_)
    )
}

/// A returned pick of which one side is an error, `if c { E::Other } else {
/// () }`: each side is its own `Err(..)` or `Ok(..)`. One `Ok(..)` around
/// the pick does not compile (PR #309 review).
fn result_picked_by_a_test(expr: &SorobanExpr) -> Option<TokenStream> {
    fn has_an_error(e: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::Select {
                then_val, else_val, ..
            } => has_an_error(then_val) || has_an_error(else_val),
            e => is_error_like_expr(e),
        }
    }
    fn side(e: &SorobanExpr) -> TokenStream {
        if let Some(pick) = result_picked_by_a_test(e) {
            return pick;
        }
        if is_error_like_expr(e) {
            let e = generate_expr(e);
            return quote! { Err(#e) };
        }
        match e {
            SorobanExpr::Void => quote! { Ok(()) },
            e if is_never_rooted(e) => generate_tail_expr(e),
            e => {
                let e = generate_expr(e);
                quote! { Ok(#e) }
            }
        }
    }
    let SorobanExpr::Select {
        cond,
        then_val,
        else_val,
    } = expr
    else {
        return None;
    };
    if !has_an_error(expr) || is_never_rooted(expr) {
        return None;
    }
    cov_mark::hit!(returned_pick_of_an_error_written_per_side);
    let (c, a, b) = (generate_tail_expr(cond), side(then_val), side(else_val));
    Some(quote! { if #c { #a } else { #b } })
}

/// Stricter check: true only for ContractError with a known contracterror enum type.
/// Used for PanicWithError → Err conversion: raw error codes (ErrorFromCode) and
/// unresolved errors should stay as panic_with_error!, not be converted to Err.
fn is_typed_contract_error(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::ContractError {
            error_type: Some(_),
            variant_name: Some(_),
            ..
        }
    )
}

/// Like `generate_stmt` but wraps `Return` values in `Ok()`/`Err()` for `Result`-returning
/// functions. Also recurses into `if`/`match`/`loop`/`block` bodies so that early returns
/// nested inside control flow are also wrapped correctly.
pub fn generate_stmt_result_wrapped(stmt: &SorobanStmt) -> TokenStream {
    match stmt {
        SorobanStmt::Return(Some(expr)) => {
            if let Some(pick) = result_picked_by_a_test(expr) {
                return quote! { return #pick; };
            }
            let e = generate_expr(expr);
            if is_error_like_expr(expr) {
                quote! { return Err(#e); }
            } else if matches!(expr, SorobanExpr::Void) {
                quote! { return Ok(()); }
            } else if matches!(
                expr,
                SorobanExpr::UnknownVal | SorobanExpr::CyclicSlot { .. } | SorobanExpr::Panic
            ) {
                quote! { return #e; }
            } else {
                quote! { return Ok(#e); }
            }
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            let cond = generate_cond_expr(condition);
            let then_stmts = generate_stmt_list_with(then_body, generate_stmt_result_wrapped);
            if else_body.is_empty() {
                quote! { if #cond { #(#then_stmts)* } }
            } else {
                let else_stmts = generate_stmt_list_with(else_body, generate_stmt_result_wrapped);
                quote! { if #cond { #(#then_stmts)* } else { #(#else_stmts)* } }
            }
        }
        SorobanStmt::Match { scrutinee, arms } => {
            let all_unit = arms.iter().all(|arm| match &arm.pattern {
                MatchPattern::EnumVariant { bindings, .. } => bindings.is_empty(),
                MatchPattern::Wildcard => true,
                MatchPattern::Literal(_) => false,
            });
            if all_unit && !arms.is_empty() {
                generate_if_else_chain_with(scrutinee, arms, |stmts| {
                    generate_stmt_list_with(stmts, generate_stmt_result_wrapped)
                })
            } else {
                let scrut = generate_expr(scrutinee);
                let arm_tokens: Vec<_> = arms
                    .iter()
                    .map(|arm| {
                        let pat = generate_pattern(&arm.pattern);
                        let body_stmts =
                            generate_stmt_list_with(&arm.body, generate_stmt_result_wrapped);
                        quote! { #pat => { #(#body_stmts)* } }
                    })
                    .collect();
                quote! { match #scrut { #(#arm_tokens)* } }
            }
        }
        SorobanStmt::Loop { body } => {
            if let Some(while_loop) = try_generate_while(body, generate_stmt_result_wrapped) {
                while_loop
            } else {
                let body_stmts = generate_stmt_list_with(body, generate_stmt_result_wrapped);
                quote! { loop { #(#body_stmts)* } }
            }
        }
        SorobanStmt::Block(stmts) => {
            let body_stmts = generate_stmt_list_with(stmts, generate_stmt_result_wrapped);
            quote! { { #(#body_stmts)* } }
        }
        // PanicWithError(ContractError) in a Result-returning function is the
        // compiled form of `Err(variant)` — the SDK macro expands Err returns to
        // fail_with_error host calls. Convert back to idiomatic Err returns.
        SorobanStmt::Expr(SorobanExpr::PanicWithError(err)) if is_typed_contract_error(err) => {
            let e = generate_expr(err);
            quote! { return Err(#e); }
        }
        // All other statement types (Expr, Let, Assign, Comment, Break, Continue)
        // do not contain return statements, so delegate to the plain generator.
        other => generate_stmt(other),
    }
}

/// Like `generate_stmt_result_wrapped` but for the last statement in a function body:
/// strips the `return` keyword while still wrapping in `Ok()`/`Err()`.
/// Does NOT recurse into Loop — `return` inside a loop body must stay explicit.
fn generate_stmt_tail_result_wrapped(stmt: &SorobanStmt) -> TokenStream {
    match stmt {
        SorobanStmt::Return(Some(expr)) => {
            // Ok()/Err() wrapping: the expression is nested inside Ok()/Err(),
            // so use generate_expr (parens needed for correct precedence).
            // Only bare tail expressions (Void/UnknownVal/Panic) use generate_tail_expr.
            if let Some(pick) = result_picked_by_a_test(expr) {
                return pick;
            }
            let e = generate_expr(expr);
            if is_error_like_expr(expr) {
                quote! { Err(#e) }
            } else if matches!(
                expr,
                SorobanExpr::Void
                    | SorobanExpr::UnknownVal
                    | SorobanExpr::CyclicSlot { .. }
                    | SorobanExpr::Panic
            ) {
                let e = generate_tail_expr(expr);
                quote! { #e }
            } else {
                quote! { Ok(#e) }
            }
        }
        SorobanStmt::Return(None) => {
            quote! {}
        }
        // PanicWithError(ContractError) → Err(variant) in tail position
        SorobanStmt::Expr(SorobanExpr::PanicWithError(err)) if is_typed_contract_error(err) => {
            let e = generate_expr(err);
            quote! { Err(#e) }
        }
        SorobanStmt::Expr(expr) => {
            let e = generate_tail_expr(expr);
            // No semicolon — tail expression
            quote! { #e }
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            let cond = generate_cond_expr(condition);
            let then_stmts = generate_stmts_with_tail_result_wrapped(then_body);
            if else_body.is_empty() {
                quote! { if #cond { #(#then_stmts)* } }
            } else {
                let else_stmts = generate_stmts_with_tail_result_wrapped(else_body);
                quote! { if #cond { #(#then_stmts)* } else { #(#else_stmts)* } }
            }
        }
        SorobanStmt::Match { scrutinee, arms } => {
            let all_unit = arms.iter().all(|arm| match &arm.pattern {
                MatchPattern::EnumVariant { bindings, .. } => bindings.is_empty(),
                MatchPattern::Wildcard => true,
                MatchPattern::Literal(_) => false,
            });
            if all_unit && !arms.is_empty() {
                generate_if_else_chain_with(
                    scrutinee,
                    arms,
                    generate_stmts_with_tail_result_wrapped,
                )
            } else {
                let scrut = generate_expr(scrutinee);
                let arm_tokens: Vec<_> = arms
                    .iter()
                    .map(|arm| {
                        let pat = generate_pattern(&arm.pattern);
                        let body_stmts = generate_stmts_with_tail_result_wrapped(&arm.body);
                        quote! { #pat => { #(#body_stmts)* } }
                    })
                    .collect();
                quote! { match #scrut { #(#arm_tokens)* } }
            }
        }
        SorobanStmt::Loop { body } => {
            if let Some(while_loop) = try_generate_while(body, generate_stmt_result_wrapped) {
                while_loop
            } else {
                let body_stmts = generate_stmt_list_with(body, generate_stmt_result_wrapped);
                quote! { loop { #(#body_stmts)* } }
            }
        }
        SorobanStmt::Block(stmts) => {
            let body_stmts = generate_stmts_with_tail_result_wrapped(stmts);
            quote! { { #(#body_stmts)* } }
        }
        other => generate_stmt_result_wrapped(other),
    }
}

/// Generate a statement list for Result-returning functions where the last statement
/// uses tail-expression form (no `return` keyword, but still wraps in `Ok()`/`Err()`).
pub fn generate_stmts_with_tail_result_wrapped(stmts: &[SorobanStmt]) -> Vec<TokenStream> {
    if stmts.is_empty() {
        return vec![];
    }
    let last_idx = stmts.len() - 1;
    let mut result = generate_stmt_list_with(&stmts[..last_idx], generate_stmt_result_wrapped);
    result.push(generate_stmt_tail_result_wrapped(&stmts[last_idx]));
    result
}

// ---------------------------------------------------------------------------
// Let-Match Expression Optimization
// ---------------------------------------------------------------------------

/// Check if a variable name is assigned anywhere in a statement list (recursively).
fn has_assign_to_in(stmts: &[SorobanStmt], name: &str) -> bool {
    stmts.iter().any(|s| stmt_has_assign_to(s, name))
}

fn stmt_has_assign_to(stmt: &SorobanStmt, name: &str) -> bool {
    match stmt {
        SorobanStmt::Assign { target, .. } => target == name,
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => has_assign_to_in(then_body, name) || has_assign_to_in(else_body, name),
        SorobanStmt::Match { arms, .. } => arms.iter().any(|arm| has_assign_to_in(&arm.body, name)),
        SorobanStmt::Loop { body } => has_assign_to_in(body, name),
        SorobanStmt::For { body, .. } => has_assign_to_in(body, name),
        SorobanStmt::Block(stmts) => has_assign_to_in(stmts, name),
        _ => false,
    }
}

/// Try to combine `let mut x = init; match { arms all assign x }` into
/// `let x = match scrutinee { pattern => value, empty_pattern => init }`.
///
/// `remaining` is the statements after the match — used to verify the variable
/// is not re-assigned later (so it's safe to make it immutable).
fn try_combine_let_match(
    let_stmt: &SorobanStmt,
    match_stmt: &SorobanStmt,
    remaining: &[SorobanStmt],
) -> Option<TokenStream> {
    let (name, init) = match let_stmt {
        SorobanStmt::Let {
            name,
            mutable: true,
            value,
        } => (name, value),
        _ => return None,
    };
    let (scrutinee, arms) = match match_stmt {
        SorobanStmt::Match { scrutinee, arms } if !arms.is_empty() => (scrutinee, arms),
        _ => return None,
    };
    // Every arm must be either empty (keeps init) or a single Assign to `name`.
    let mut arm_values: Vec<(&MatchPattern, &SorobanExpr)> = Vec::new();
    for arm in arms {
        if arm.body.is_empty() {
            arm_values.push((&arm.pattern, init));
        } else if arm.body.len() == 1 {
            if let SorobanStmt::Assign { target, value } = &arm.body[0] {
                if target == name {
                    arm_values.push((&arm.pattern, value));
                } else {
                    return None;
                }
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    // Verify the variable is not re-assigned after the match.
    if has_assign_to_in(remaining, name) {
        return None;
    }
    // The scrutinee and the assigned values are evaluated before `x` is
    // bound (see `try_combine_let_if`), so one that reads the binding stops
    // the fold. A parameter of the same name is another matter: the fold is
    // what keeps `match a { .. }` reading it, where `let mut a = 0; match a`
    // would read the new `a` (the optimizer names the binding after the
    // scrutinee counting on this fold). So is a payload the arm's own
    // pattern binds under that name: `UdtC(val) => val as i64` reads the
    // payload, folded or not.
    let reads = |e: &SorobanExpr| crate::ir::correctness::expr_reads_binding(e, name);
    let binds_the_name = |p: &MatchPattern| matches!(p, MatchPattern::EnumVariant { bindings, .. } if bindings.iter().any(|b| b == name));
    if reads(scrutinee)
        || arm_values
            .iter()
            .any(|(p, v)| !std::ptr::eq(*v, init) && !binds_the_name(p) && reads(v))
    {
        return None;
    }

    let ident = safe_ident(name);
    let scrut = generate_expr(scrutinee);
    let arm_tokens: Vec<_> = arm_values
        .iter()
        .map(|(pattern, value)| {
            let pat = generate_pattern(pattern);
            let val = generate_expr(value);
            quote! { #pat => #val, }
        })
        .collect();
    Some(quote! { let #ident = match #scrut { #(#arm_tokens)* }; })
}

/// Try to combine `let mut x = init; if cond { x = val; }` into
/// `let x = if cond { val } else { init };`.
///
/// Also handles the case where both branches assign: `if cond { x = a; } else { x = b; }`.
fn try_combine_let_if(
    let_stmt: &SorobanStmt,
    if_stmt: &SorobanStmt,
    remaining: &[SorobanStmt],
) -> Option<TokenStream> {
    let (name, init) = match let_stmt {
        SorobanStmt::Let {
            name,
            mutable: true,
            value,
        } => (name, value),
        _ => return None,
    };
    let (condition, then_body, else_body) = match if_stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => (condition, then_body, else_body),
        _ => return None,
    };
    // then_body must be a single Assign to `name`.
    let then_value = match then_body.as_slice() {
        [SorobanStmt::Assign { target, value }] if target == name => value,
        _ => return None,
    };
    // else_body: empty → use init, single Assign → use assigned value.
    let else_value = if else_body.is_empty() {
        init
    } else {
        match else_body.as_slice() {
            [SorobanStmt::Assign { target, value }] if target == name => value,
            _ => return None,
        }
    };
    // Don't combine if the variable is re-assigned later.
    if has_assign_to_in(remaining, name) {
        return None;
    }
    // In `let x = if c { a } else { b }` the condition and both values are
    // evaluated before `x` is bound: one that reads `x` would read an outer
    // `x` (or none), not the value `let mut x = init` gave it.
    let reads = |e: &SorobanExpr| crate::ir::correctness::expr_reads_name(e, name);
    if reads(condition) || reads(then_value) || (!else_body.is_empty() && reads(else_value)) {
        cov_mark::hit!(let_if_reading_its_binding_kept);
        return None;
    }

    let ident = safe_ident(name);
    let cond = generate_cond_expr(condition);
    let then_val = generate_expr(then_value);
    let else_val = generate_expr(else_value);
    Some(quote! { let #ident = if #cond { #then_val } else { #else_val }; })
}

/// `local.set(..)`, `local.push_back(..).push_back(..)`, ...: the host's
/// modified copy of a local collection.
pub(crate) fn is_mutated_local_value(expr: &SorobanExpr) -> bool {
    let mut e = expr;
    let mut links = 0;
    while is_collection_mutator(e) {
        let SorobanExpr::MethodCall { object, .. } = e else {
            unreachable!()
        };
        links += 1;
        e = object;
    }
    links > 0
        && matches!(
            e,
            SorobanExpr::NamedLocal(_) | SorobanExpr::Local(_) | SorobanExpr::Param(_)
        )
}

/// Generate a list of statements, combining `let mut + match/if` patterns into
/// expression forms when possible.
fn generate_stmt_list_with(
    stmts: &[SorobanStmt],
    gen_stmt: fn(&SorobanStmt) -> TokenStream,
) -> Vec<TokenStream> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < stmts.len() {
        if i + 1 < stmts.len() {
            let remaining = if i + 2 < stmts.len() {
                &stmts[i + 2..]
            } else {
                &[]
            };
            if let Some(combined) = try_combine_let_match(&stmts[i], &stmts[i + 1], remaining) {
                result.push(combined);
                i += 2;
                continue;
            }
            if let Some(combined) = try_combine_let_if(&stmts[i], &stmts[i + 1], remaining) {
                result.push(combined);
                i += 2;
                continue;
            }
        }
        result.push(gen_stmt(&stmts[i]));
        i += 1;
    }
    result
}

/// Detect `loop { if cond { break; } body... }` → emit as `while !cond { body }`.
/// Returns None if the pattern doesn't match.
fn try_generate_while(
    body: &[SorobanStmt],
    gen_stmt: fn(&SorobanStmt) -> TokenStream,
) -> Option<TokenStream> {
    if body.len() < 2 {
        return None;
    }
    // First statement must be `if cond { break; }` with no else
    if let SorobanStmt::If {
        condition,
        then_body,
        else_body,
    } = &body[0]
        && else_body.is_empty()
        && then_body.len() == 1
        && matches!(then_body[0], SorobanStmt::Break)
    {
        // Negate the condition cleanly: flip comparisons directly instead of wrapping in !()
        let neg_cond = negate_condition(condition);
        let rest: Vec<_> = body[1..].iter().map(gen_stmt).collect();
        return Some(quote! { while #neg_cond { #(#rest)* } });
    }
    None
}

/// Negate a condition for while-loop emission, producing clean output.
/// Flips comparisons directly (Eq→Ne, Lt→Ge, etc.) instead of wrapping in !().
fn negate_condition(cond: &SorobanExpr) -> TokenStream {
    match cond {
        SorobanExpr::Eq(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la != #lb }
        }
        SorobanExpr::Ne(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la == #lb }
        }
        SorobanExpr::Lt(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la >= #lb }
        }
        SorobanExpr::Ge(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la < #lb }
        }
        SorobanExpr::Gt(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la <= #lb }
        }
        SorobanExpr::Le(a, b) => {
            let la = generate_expr(a);
            let lb = generate_expr(b);
            quote! { #la > #lb }
        }
        SorobanExpr::Not(inner) => generate_expr(inner),
        SorobanExpr::BoolLiteral(v) => {
            let neg = !v;
            quote! { #neg }
        }
        _ => {
            let c = generate_expr(cond);
            quote! { !#c }
        }
    }
}

/// Emit a match on unit enum variants as an if/else if chain.
/// Uses `generate_stmt` for each arm body.
fn generate_if_else_chain(scrutinee: &SorobanExpr, arms: &[MatchArm]) -> TokenStream {
    generate_if_else_chain_with(scrutinee, arms, |stmts| {
        generate_stmt_list_with(stmts, generate_stmt)
    })
}

/// `e` is a hole, or an authorization entry read as a plain vector whose
/// payload is one: its variant's name, a constant, and then a hole.
fn is_a_hole_or_a_lost_auth_entry(e: &SorobanExpr) -> bool {
    is_never_rooted(e)
        || matches!(e, SorobanExpr::VecConstruct(parts)
            if matches!(parts.as_slice(), [SorobanExpr::SymbolLiteral(_), rest @ ..]
                if !rest.is_empty() && is_never_rooted(&rest[0])))
}

/// Emit a match on unit enum variants as an if/else if chain, using tail-expression
/// form for the last statement in each arm body.
fn generate_if_else_chain_tail(scrutinee: &SorobanExpr, arms: &[MatchArm]) -> TokenStream {
    generate_if_else_chain_with(scrutinee, arms, generate_stmts_with_tail)
}

/// Emit a match on unit enum variants as an if/else if chain with a custom
/// body generator for arm bodies.
fn generate_if_else_chain_with(
    scrutinee: &SorobanExpr,
    arms: &[MatchArm],
    body_gen: impl Fn(&[SorobanStmt]) -> Vec<TokenStream>,
) -> TokenStream {
    let scrut = generate_expr(scrutinee);
    let mut result = TokenStream::new();

    for (i, arm) in arms.iter().enumerate() {
        let body_stmts = body_gen(&arm.body);

        if matches!(arm.pattern, MatchPattern::Wildcard) {
            // Wildcard becomes the final `else` block (skip empty else)
            if i == 0 {
                // Only a wildcard arm — just emit the body directly
                result.extend(quote! { { #(#body_stmts)* } });
            } else if !arm.body.is_empty() {
                result.extend(quote! { else { #(#body_stmts)* } });
            }
        } else {
            let pat = generate_pattern(&arm.pattern);
            if i == 0 {
                result.extend(quote! { if #scrut == #pat { #(#body_stmts)* } });
            } else {
                result.extend(quote! { else if #scrut == #pat { #(#body_stmts)* } });
            }
        }
    }

    result
}

fn generate_pattern(pattern: &MatchPattern) -> TokenStream {
    match pattern {
        MatchPattern::Literal(expr) => generate_expr(expr),
        MatchPattern::EnumVariant {
            type_name,
            variant,
            bindings,
        } => {
            let ty = safe_ident(type_name);
            let var = safe_ident(variant);
            if bindings.is_empty() {
                quote! { #ty::#var }
            } else {
                let binding_idents: Vec<_> = bindings.iter().map(|b| safe_ident(b)).collect();
                quote! { #ty::#var(#(#binding_idents),*) }
            }
        }
        MatchPattern::Wildcard => quote! { _ },
    }
}

/// A `!`-rooted expression — see [`SorobanExpr::is_never_rooted`] (shared with
/// the IR-level unbound-local pass, which needs the identical judgement).
fn is_never_rooted(e: &SorobanExpr) -> bool {
    e.is_never_rooted()
}

/// Render an argument the call site passes by reference. A `!`-rooted value
/// must render *bare*: `&todo!()` has type `&!`, which does not coerce to the
/// expected `&T` (E0308 "expected `&Address`, found `&!`"), while a bare
/// `todo!()` coerces to any expected type, `&T` included. Only used at sites
/// whose parameter type is concrete (an unconstrained generic would be left
/// uninferable by a bare `!`).
/// The last thing `e`, an operand of a comparison, renders is a cast's type:
/// a cast, or arithmetic with one on the right (`a + b as u64`).
fn ends_in_a_cast(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::Add(_, b)
        | SorobanExpr::Sub(_, b)
        | SorobanExpr::Mul(_, b)
        | SorobanExpr::Div(_, b)
        | SorobanExpr::Rem(_, b) => ends_in_a_cast(b),
        SorobanExpr::ValConvert { value, .. } => ends_in_a_cast(value),
        e => is_as_cast(e),
    }
}

/// `e` renders as an `as` cast (not one of the `CastAs` turbofish forms).
fn is_as_cast(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::CastAs { value, .. } => !matches!(
            value.as_ref(),
            SorobanExpr::StorageGet { .. } | SorobanExpr::CollectionNew(_)
        ),
        // Renders as its value.
        SorobanExpr::ValConvert { value, .. } => is_as_cast(value),
        _ => false,
    }
}

/// The element type `T` of a receiver the IR types `Vec<T>`: a storage read
/// (or a defaulting one) annotated `Vec<T>`.
fn typed_vec_element(e: &SorobanExpr) -> Option<TokenStream> {
    let SorobanExpr::CastAs { value, target_type } = e else {
        return None;
    };
    if !matches!(value.as_ref(), SorobanExpr::StorageGet { .. }) {
        return None;
    }
    let syn::Type::Path(path) = syn::parse_str::<syn::Type>(target_type).ok()? else {
        return None;
    };
    let last = path.path.segments.last()?;
    if path.qself.is_some() || last.ident != "Vec" {
        return None;
    }
    let syn::PathArguments::AngleBracketed(generics) = &last.arguments else {
        return None;
    };
    match generics.args.iter().collect::<Vec<_>>().as_slice() {
        [syn::GenericArgument::Type(t)] if !matches!(t, syn::Type::Infer(_)) => Some(quote! { #t }),
        _ => None,
    }
}

/// `e` as the receiver of a method call: an `as` cast in parentheses, since
/// `x as T.m()` parses as `x as (T.m())`.
fn receiver(e: &SorobanExpr) -> TokenStream {
    let toks = generate_expr(e);
    if is_as_cast(e) {
        quote! { (#toks) }
    } else {
        toks
    }
}

fn ref_arg(e: &SorobanExpr) -> TokenStream {
    let toks = generate_expr(e);
    if is_never_rooted(e) {
        toks
    } else if is_as_cast(e) {
        // `&` binds tighter than `as`: `&x as u128` casts the reference.
        quote! { &(#toks) }
    } else {
        quote! { &#toks }
    }
}

/// Render a functional `.append(..)` chain rooted at a fresh `Bytes` as a
/// block with a mutable accumulator.
///
/// The lifter models the `bytes_append` HOST fn functionally (it returns a
/// new `Bytes`), producing `Bytes::new(&env).append(a).append(b)` — but the
/// SDK's `Bytes::append(&mut self, other: &Bytes)` returns `()`, so the chain
/// form is a guaranteed E0599 on every link after the first. The block form
/// is the SDK wrapper's own reassignment shape — identical semantics:
///
/// ```text
/// { let mut bytes_acc = Bytes::new(&env); bytes_acc.append(&a); …; bytes_acc }
/// ```
///
/// Args: a `Hash<32>` crypto digest coerces via the SDK's own conversions
/// (`Bytes::from(h.to_bytes())`, identical bytes); a `!`-rooted arg renders
/// bare (t14 rule); anything else is passed by reference as-is. Gated to
/// chains whose base is exactly `CollectionNew("Bytes")` — receiver-typed
/// appends on locals are real mutating statements and are left alone.
/// Render a functional push chain rooted at a fresh `Vec` as a block with a
/// mutable accumulator — the same repair as [`try_bytes_append_chain`], for
/// `vec_push_back` / `vec_push_front` (issue #73).
///
/// The lifter models those HOST fns functionally (each returns the new
/// vector), giving `Vec::new(&env).push_front(x).len()`. The SDK's
/// `push_front` takes `&mut self` and returns `()`, so every use of the
/// chain's value is E0599. On a fresh vector the block is exact:
///
/// ```text
/// { let mut vec_acc = Vec::new(&env); vec_acc.push_front(x); vec_acc }
/// ```
///
/// Gated to chains whose base is exactly `CollectionNew("Vec")`: on a local,
/// the host value is a modified copy while the SDK call mutates the local,
/// and which of the two the contract read is not decided here. A `Map` chain
/// (`map_put`) is left alone too: its values' types fix the map's value type
/// (aqua's pool info is a `Map<Symbol, Val>` of a `Symbol` and a `u32`), and
/// the accumulator would take the first value's type instead.
fn try_fresh_collection_chain(e: &SorobanExpr) -> Option<TokenStream> {
    if let Some(toks) = try_fresh_map_chain(e) {
        return Some(toks);
    }
    let mut rev: Vec<(&str, &[SorobanExpr])> = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if matches!(method.as_str(), "push_back" | "push_front") && args.len() == 1 => {
                rev.push((method.as_str(), args.as_slice()));
                cur = object;
            }
            SorobanExpr::CollectionNew(name) if name == "Vec" && !rev.is_empty() => break,
            _ => return None,
        }
    }
    let init = generate_expr(cur);
    let rendered: Vec<(proc_macro2::Ident, Vec<TokenStream>)> = rev
        .iter()
        .rev()
        .map(|(m, args)| (safe_ident(m), args.iter().map(generate_expr).collect()))
        .collect();
    let parts: Vec<&TokenStream> = std::iter::once(&init)
        .chain(rendered.iter().flat_map(|(_, a)| a.iter()))
        .collect();
    let acc = fresh_acc_ident("vec_acc", &parts);
    let links: Vec<TokenStream> = rendered
        .iter()
        .map(|(m, args)| quote! { #acc.#m(#(#args),*); })
        .collect();
    Some(quote! {
        {
            let mut #acc = #init;
            #(#links)*
            #acc
        }
    })
}

/// The `set` links of a chain rooted at a fresh `Map`, innermost first, or
/// `None` when `e` is not such a chain.
pub(super) fn fresh_map_set_chain(e: &SorobanExpr) -> Option<Vec<(&SorobanExpr, &SorobanExpr)>> {
    let mut rev = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "set" && args.len() == 2 => {
                rev.push((&args[0], &args[1]));
                cur = object;
            }
            SorobanExpr::CollectionNew(name) if name == "Map" && !rev.is_empty() => {
                rev.reverse();
                return Some(rev);
            }
            _ => return None,
        }
    }
}

/// A chain of `map_put`s on a fresh `Map` (issue #66): the host fn returns
/// the new map, the SDK's `Map::set(&mut self, ..)` returns `()`, so
/// `Map::new(&env).set(a, x).set(b, y)` is E0599. Rendered as the SDK
/// wrapper's accumulator. The values go in as `Val`: the host stores every
/// value as a `Val`, so the map is the same, and a map built of values of
/// different types (aqua's pool info: a `Symbol` and a `u32`) still
/// type-checks:
///
/// ```text
/// { let mut map_acc: Map<_, Val> = Map::new(&env); map_acc.set(a, x.into_val()); …; map_acc }
/// ```
fn try_fresh_map_chain(e: &SorobanExpr) -> Option<TokenStream> {
    let links = fresh_map_set_chain(e)?;
    let variable = |v: &SorobanExpr| {
        let v = match v {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => object,
            v => v,
        };
        matches!(
            v,
            SorobanExpr::NamedLocal(_) | SorobanExpr::Local(_) | SorobanExpr::Param(_)
        )
    };
    // One variable is no mix of types: the map holds values of its type, and
    // takes another one later (aqua's `withdraw`).
    let one_variable = matches!(links.as_slice(), [(_, v)] if variable(v));
    let rendered: Vec<(TokenStream, TokenStream)> = links
        .iter()
        .map(|(k, v)| {
            let v = if is_never_rooted(v) || one_variable {
                generate_expr(v)
            } else {
                generate_val_elem(v)
            };
            (generate_expr(k), v)
        })
        .collect();
    let parts: Vec<&TokenStream> = rendered.iter().flat_map(|(k, v)| [k, v]).collect();
    let acc = fresh_acc_ident("map_acc", &parts);
    let sets = rendered.iter().map(|(k, v)| quote! { #acc.set(#k, #v); });
    // Lost keys give no key type, and rustc would fall back to `()`.
    let key = if links.iter().all(|(k, _)| is_never_rooted(k)) {
        quote! { Val }
    } else {
        quote! { _ }
    };
    let value = if one_variable {
        quote! { _ }
    } else {
        quote! { Val }
    };
    Some(quote! {
        {
            let mut #acc: Map<#key, #value> = Map::new(&env);
            #(#sets)*
            #acc
        }
    })
}

/// Is `e` a call of an SDK collection mutator (`set`, `push_back`,
/// `push_front`, `insert`)? The SDK's versions take `&mut self` and return
/// `()`; the host fns the lifter read them from return the modified copy.
fn is_collection_mutator(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::MethodCall { object, method, args }
            if !is_never_rooted(object)
                && match method.as_str() {
                    "set" | "insert" => args.len() == 2,
                    "push_back" | "push_front" => args.len() == 1,
                    _ => false,
                }
    )
}

/// The VALUE of a collection mutator call bound by a `let`, an assignment
/// or a return: the host's modified copy of the collection, which the
/// original keeps unchanged (issue #66). The walk binds it to its own name
/// only where the bytecode stored the host's result in another local than
/// the collection's. The SDK's mutators return `()`, so the call cannot render as
/// is (E0599); the exact rendering is a mutated clone:
///
/// ```text
/// { let mut acc = map.clone(); acc.set(k, v); acc }
/// ```
///
/// A chain on a fresh collection is [`try_fresh_collection_chain`]'s.
fn try_mutator_value(e: &SorobanExpr) -> Option<TokenStream> {
    if !is_collection_mutator(e) {
        return None;
    }
    if is_never_rooted(e) {
        cov_mark::hit!(fresh_vec_chain_from_a_hole_is_the_hole);
        return Some(quote! { todo!("unknown value") });
    }
    if let Some(toks) = try_fresh_collection_chain(e) {
        return Some(toks);
    }
    let mut rev: Vec<(&str, &[SorobanExpr])> = Vec::new();
    let mut cur = e;
    while is_collection_mutator(cur) {
        let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = cur
        else {
            unreachable!()
        };
        rev.push((method.as_str(), args.as_slice()));
        cur = object;
    }
    if matches!(cur, SorobanExpr::CollectionNew(_)) {
        return None;
    }
    let init = receiver(cur);
    let rendered: Vec<(proc_macro2::Ident, Vec<TokenStream>)> = rev
        .iter()
        .rev()
        .map(|(m, args)| (safe_ident(m), args.iter().map(generate_expr).collect()))
        .collect();
    let parts: Vec<&TokenStream> = std::iter::once(&init)
        .chain(rendered.iter().flat_map(|(_, a)| a.iter()))
        .collect();
    let acc = fresh_acc_ident("acc", &parts);
    let links = rendered
        .iter()
        .map(|(m, args)| quote! { #acc.#m(#(#args),*); });
    Some(quote! {
        {
            let mut #acc = #init.clone();
            #(#links)*
            #acc
        }
    })
}

/// A name for a block's accumulator that no identifier in `parts` uses: the
/// block's `let` would otherwise hide that name from the arguments rendered
/// inside it (a pushed `vec_acc.len()` would read the accumulator). `base`,
/// else `base_1`, `base_2`, …
fn fresh_acc_ident(base: &str, parts: &[&TokenStream]) -> proc_macro2::Ident {
    fn collect(ts: &TokenStream, out: &mut std::collections::HashSet<String>) {
        for tt in ts.clone() {
            match tt {
                proc_macro2::TokenTree::Ident(i) => {
                    out.insert(i.to_string());
                }
                proc_macro2::TokenTree::Group(g) => collect(&g.stream(), out),
                _ => {}
            }
        }
    }
    let mut used = std::collections::HashSet::new();
    for p in parts {
        collect(p, &mut used);
    }
    let mut name = base.to_string();
    let mut k = 1;
    while used.contains(&name) {
        name = format!("{base}_{k}");
        k += 1;
    }
    proc_macro2::Ident::new(&name, proc_macro2::Span::call_site())
}

fn try_bytes_append_chain(e: &SorobanExpr) -> Option<TokenStream> {
    let mut rev_args: Vec<&SorobanExpr> = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "append" && args.len() == 1 => {
                rev_args.push(&args[0]);
                cur = object;
            }
            SorobanExpr::CollectionNew(name) if name == "Bytes" && !rev_args.is_empty() => break,
            _ => return None,
        }
    }
    let rendered: Vec<(&SorobanExpr, TokenStream)> = rev_args
        .iter()
        .rev()
        .map(|a| (*a, generate_expr(a)))
        .collect();
    let parts: Vec<&TokenStream> = rendered.iter().map(|(_, t)| t).collect();
    let acc = fresh_acc_ident("bytes_acc", &parts);
    let appends: Vec<TokenStream> = rendered
        .iter()
        .map(|(a, toks)| {
            if is_never_rooted(a) {
                // Bare `!` coerces to the expected `&Bytes`.
                quote! { #acc.append(#toks); }
            } else if matches!(
                a,
                SorobanExpr::CryptoSha256(_) | SorobanExpr::CryptoKeccak256(_)
            ) {
                quote! { #acc.append(&Bytes::from(#toks.to_bytes())); }
            } else {
                quote! { #acc.append(&#toks); }
            }
        })
        .collect();
    Some(quote! {
        {
            let mut #acc = Bytes::new(&env);
            #(#appends)*
            #acc
        }
    })
}

/// Turbofish pinning a single-generic storage op's key type to `Val` when the
/// key is `!`-rooted (bare `todo!()` leaves `K` uninferable — E0282/E0277).
/// Empty for an intact key, so the render is token-identical to the legacy one.
fn never_key_turbofish(key: &SorobanExpr) -> TokenStream {
    if is_never_rooted(key) {
        quote! { ::<soroban_sdk::Val> }
    } else {
        quote! {}
    }
}

/// Check if a MethodCall's object chain includes `.bls12_381()`.
fn is_bls_method_chain(object: &SorobanExpr) -> bool {
    match object {
        SorobanExpr::MethodCall { method, object, .. } => {
            if method == "bls12_381" {
                return true;
            }
            is_bls_method_chain(object)
        }
        _ => false,
    }
}

/// BLS12-381 methods that take their arguments by reference.
/// Excluded: g1_msm, g2_msm, pairing_check (take Vec by value).
fn is_bls_ref_method(method: &str) -> bool {
    matches!(
        method,
        "g1_add"
            | "g1_mul"
            | "g2_add"
            | "g2_mul"
            | "g1_is_in_subgroup"
            | "g2_is_in_subgroup"
            | "map_fp_to_g1"
            | "map_fp2_to_g2"
            | "hash_to_g1"
            | "hash_to_g2"
            | "fr_add"
            | "fr_sub"
            | "fr_mul"
            | "fr_pow"
            | "fr_inv"
    )
}

fn storage_method(storage_type: StorageType) -> TokenStream {
    match storage_type {
        StorageType::Persistent => quote! { persistent },
        StorageType::Temporary => quote! { temporary },
        StorageType::Instance => quote! { instance },
    }
}

/// Check if an expression is a simple identifier reference (Param or NamedLocal)
/// whose name matches the given field name — enabling field init shorthand.
/// Unwraps ValConvert wrappers which are transparent in codegen.
fn is_ident_expr(expr: &SorobanExpr, name: &str) -> bool {
    match expr {
        SorobanExpr::Param(n) | SorobanExpr::NamedLocal(n) => n == name,
        SorobanExpr::ValConvert { value, .. } => is_ident_expr(value, name),
        _ => false,
    }
}

/// Whether `x as T` can name `T`: a primitive number or `bool`.
fn is_as_castable(ty: &str) -> bool {
    matches!(
        ty,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "usize"
            | "isize"
            | "f32"
            | "f64"
            | "bool"
            | "char"
    )
}

#[cfg(test)]
mod safe_ident_tests {
    use super::safe_ident;

    #[test]
    fn rejects_leading_digit() {
        assert_eq!(safe_ident("0").to_string(), "_0");
        assert_eq!(safe_ident("123abc").to_string(), "_123abc");
    }

    #[test]
    fn replaces_punctuation() {
        assert_eq!(safe_ident("foo-bar").to_string(), "foo_bar");
        assert_eq!(safe_ident("foo.bar").to_string(), "foo_bar");
        assert_eq!(safe_ident("foo bar").to_string(), "foo_bar");
    }

    #[test]
    fn empty_name_falls_back() {
        assert_eq!(safe_ident("").to_string(), "_unknown");
    }

    #[test]
    fn passes_through_valid_idents() {
        assert_eq!(safe_ident("foo").to_string(), "foo");
        assert_eq!(safe_ident("_x").to_string(), "_x");
        assert_eq!(safe_ident("snake_case_42").to_string(), "snake_case_42");
    }

    #[test]
    fn raw_escapes_strict_and_reserved_keywords() {
        // Strict keywords get the r# prefix and parse cleanly. The exact set
        // depends on the syn version's keyword recognition; we test only
        // keywords syn already treats as non-Ident, so the test tracks the
        // implementation precisely.
        for kw in [
            "fn", "if", "else", "let", "match", "move", "type", "loop", "while", "for", "return",
            "break", "continue", "mut", "ref", "use", "where", "impl", "trait", "pub", "mod",
            "struct", "enum", "true", "false", "as", "in", "const", "static", "async", "await",
            "dyn", "unsafe", "extern", "yield", "abstract", "become", "box", "do", "final",
            "macro", "override", "priv", "typeof", "unsized", "virtual", "try",
        ] {
            if syn::parse_str::<syn::Ident>(kw).is_ok() {
                // This syn version does not classify `kw` as a keyword — skip.
                continue;
            }
            let id = safe_ident(kw);
            assert_eq!(
                id.to_string(),
                format!("r#{kw}"),
                "keyword {kw} did not round-trip to r#{kw}"
            );
            // Round-trips through syn — the produced ident is parseable.
            let parsed = syn::parse_str::<syn::Ident>(&id.to_string());
            assert!(parsed.is_ok(), "r#{kw} did not parse as syn::Ident");
        }
    }

    #[test]
    fn appends_underscore_to_forbidden_raw_keywords() {
        // self/Self/crate/super cannot be raw-escaped: panic in Ident::new_raw.
        // Fall back to underscore suffix.
        assert_eq!(safe_ident("self").to_string(), "self_");
        assert_eq!(safe_ident("Self").to_string(), "Self_");
        assert_eq!(safe_ident("crate").to_string(), "crate_");
        assert_eq!(safe_ident("super").to_string(), "super_");
    }

    #[test]
    fn underscore_passes_through_as_wildcard() {
        // `_` is the wildcard token and is the right output in match-arm
        // binding positions (the only place a bare `_` reaches safe_ident).
        assert_eq!(safe_ident("_").to_string(), "_");
    }
}

#[cfg(test)]
mod generate_expr_tests {
    use super::*;

    fn s(t: TokenStream) -> String {
        t.to_string()
    }
    fn collapse(s: &str) -> String {
        s.split_whitespace().collect::<Vec<_>>().join(" ")
    }
    fn boxed(e: SorobanExpr) -> Box<SorobanExpr> {
        Box::new(e)
    }

    /// `let mut a = 0; match a { .. a = v .. }`, where the scrutinee is the
    /// parameter `a`, is `let a = match a { .. }`: left apart, the `match`
    /// would read the new `a`, an integer (test_udt's `add` stopped compiling
    /// back). A scrutinee that reads the binding itself still stops the fold.
    #[test]
    fn a_let_match_on_a_parameter_of_the_binding_s_name_is_folded() {
        use SorobanExpr as E;
        let stmts = |scrutinee: E| {
            vec![
                SorobanStmt::Let {
                    name: "a".into(),
                    mutable: true,
                    value: E::I64Literal(0),
                },
                SorobanStmt::Match {
                    scrutinee,
                    arms: vec![
                        MatchArm {
                            pattern: MatchPattern::EnumVariant {
                                type_name: "UdtEnum".into(),
                                variant: "UdtC".into(),
                                bindings: vec!["val".into()],
                            },
                            body: vec![SorobanStmt::Assign {
                                target: "a".into(),
                                value: E::NamedLocal("val".into()),
                            }],
                        },
                        MatchArm {
                            pattern: MatchPattern::Wildcard,
                            body: vec![],
                        },
                    ],
                },
            ]
        };
        let render = |v: Vec<SorobanStmt>| {
            collapse(
                &generate_stmt_list_with(&v, generate_stmt)
                    .into_iter()
                    .map(s)
                    .collect::<Vec<_>>()
                    .join(" "),
            )
        };
        let folded = render(stmts(E::Param("a".into())));
        assert!(folded.contains("let a = match a"), "{folded}");
        let kept = render(stmts(E::NamedLocal("a".into())));
        assert!(kept.contains("let mut a = 0"), "{kept}");
        // A parameter called like the payload: the arm's `val` is the
        // payload its pattern binds, not the binding being declared.
        let mut payload = stmts(E::Param("val".into()));
        if let SorobanStmt::Let { name, .. } = &mut payload[0] {
            *name = "val".into();
        }
        if let SorobanStmt::Match { arms, .. } = &mut payload[1]
            && let SorobanStmt::Assign { target, .. } = &mut arms[0].body[0]
        {
            *target = "val".into();
        }
        let folded = render(payload).replace(' ', "");
        assert!(
            folded.contains("letval=matchval{UdtEnum::UdtC(val)=>val,"),
            "{folded}"
        );
    }

    /// `let mut x = init; if c { x = v }` folds to `let x = if c { v } else
    /// { init }` only when `c` and `v` do not read `x`: they are evaluated
    /// before the new `x` is bound (issue #66, soroswap's `create_pair`
    /// tested the value it had just read, `if vp.get_tag() == Tag::Error`).
    #[test]
    fn a_let_if_reading_its_own_binding_is_not_folded() {
        use SorobanExpr as E;
        let stmts = |cond: E| {
            vec![
                SorobanStmt::Let {
                    name: "x".into(),
                    mutable: true,
                    value: E::Param("a".into()),
                },
                SorobanStmt::If {
                    condition: cond,
                    then_body: vec![SorobanStmt::Assign {
                        target: "x".into(),
                        value: E::U32Literal(1),
                    }],
                    else_body: vec![],
                },
            ]
        };
        let render = |v: Vec<SorobanStmt>| {
            collapse(
                &generate_stmt_list_with(&v, generate_stmt)
                    .into_iter()
                    .map(s)
                    .collect::<Vec<_>>()
                    .join(" "),
            )
        };
        let folded = render(stmts(E::Param("c".into())));
        assert!(folded.contains("let x = if c"), "{folded}");
        let kept = {
            cov_mark::check!(let_if_reading_its_binding_kept);
            render(stmts(E::Eq(
                boxed(E::NamedLocal("x".into())),
                boxed(E::U32Literal(0)),
            )))
        };
        assert!(kept.contains("let mut x = a"), "{kept}");
    }

    /// A query on the host's modified copy of a local collection
    /// (`map.set(k, v).contains_key(k)`) is a hole: the SDK's mutator
    /// returns `()`, and whether the code went on with the copy or the local
    /// is not decided (issue #66, the blend pools). A further mutator, and a
    /// chain on a fresh collection, render as before.
    #[test]
    fn a_query_on_a_mutated_local_is_a_hole() {
        use SorobanExpr as E;
        let call = |object: E, method: &str, args: Vec<E>| E::MethodCall {
            object: boxed(object),
            method: method.into(),
            args,
        };
        let set = |object: E| {
            call(
                object,
                "set",
                vec![E::Param("k".into()), E::Param("v".into())],
            )
        };
        let query = |object: E| call(object, "contains_key", vec![E::Param("k".into())]);
        let holed = {
            cov_mark::check!(method_on_mutator_value_holed);
            collapse(&s(generate_expr(&query(set(set(E::NamedLocal(
                "map".into(),
            )))))))
        };
        assert_eq!(holed, "todo ! (\"unknown value\")");
        let chained = collapse(&s(generate_expr(&set(set(E::NamedLocal("map".into()))))));
        assert!(!chained.contains("todo"), "{chained}");
        let fresh = collapse(&s(generate_expr(&call(
            call(
                E::CollectionNew("Vec".into()),
                "push_front",
                vec![E::Param("x".into())],
            ),
            "len",
            vec![],
        ))));
        assert!(fresh.contains("push_front"), "{fresh}");
    }

    #[test]
    fn a_panic_with_a_lost_error_is_the_hole() {
        use SorobanExpr as E;
        let lost = {
            cov_mark::check!(panic_with_lost_error_is_the_hole);
            collapse(&s(generate_expr(&E::PanicWithError(boxed(E::UnknownVal)))))
        };
        assert_eq!(lost, "todo ! (\"unknown value\")");
        let known = collapse(&s(generate_expr(&E::PanicWithError(boxed(
            E::ContractError {
                error_code: 3,
                error_type: Some("Error".into()),
                variant_name: Some("Paused".into()),
            },
        )))));
        assert!(known.contains("panic_with_error"), "{known}");
    }

    #[test]
    fn a_lost_deploy_hash_is_typed() {
        use SorobanExpr as E;
        let deploy = |hash: E| E::MethodCall {
            object: boxed(E::Param("deployer".into())),
            method: "deploy".into(),
            args: vec![hash],
        };
        let lost = {
            cov_mark::check!(lost_deploy_hash_typed);
            collapse(&s(generate_expr(&deploy(E::UnknownVal))))
        };
        assert!(
            lost.contains(
                "let wasm_hash : soroban_sdk :: BytesN < 32 > = todo ! (\"unknown value\")"
            ),
            "{lost}"
        );
        let kept = collapse(&s(generate_expr(&deploy(E::Param("hash".into())))));
        assert_eq!(kept, "deployer . deploy (hash)");
    }

    #[test]
    fn a_hole_of_a_contract_type_is_bound_to_it() {
        use SorobanExpr as E;
        let out = {
            cov_mark::check!(hole_bound_to_its_type);
            collapse(&s(generate_expr(&E::CastAs {
                value: Box::new(E::UnknownVal),
                target_type: "Asset".into(),
            })))
        };
        assert!(out.contains("let typed_hole : Asset = todo !"), "{out}");
        // A primitive keeps its `as` cast.
        let prim = collapse(&s(generate_expr(&E::CastAs {
            value: Box::new(E::UnknownVal),
            target_type: "u32".into(),
        })));
        assert!(prim.contains("as u32"), "{prim}");
    }

    /// A timestamp beside a variable is a `Vec<Val>`; its holes stay bare.
    #[test]
    fn a_timestamp_beside_a_variable_is_a_vec_of_val() {
        use SorobanExpr as E;
        let out = collapse(&s(generate_expr(&E::VecConstruct(vec![
            E::Param("caller".into()),
            E::UnknownVal,
            E::ValConvert {
                value: Box::new(E::LedgerTimestamp),
                target_type: "u64".into(),
            },
        ]))));
        assert!(
            out.contains("IntoVal :: < _ , Val > :: into_val (& (caller) , & env)"),
            "{out}"
        );
        assert!(out.contains(", todo ! (\"unknown value\") ,"), "{out}");
    }

    #[test]
    fn a_vec_of_only_holes_is_a_vec_of_val() {
        use SorobanExpr as E;
        let holes = {
            cov_mark::check!(all_hole_vec_is_vec_of_val);
            collapse(&s(generate_expr(&E::VecConstruct(vec![
                E::UnknownVal,
                E::UnknownVal,
            ]))))
        };
        assert!(
            holes.starts_with("Vec :: < Val > :: from_array (& env , ["),
            "{holes}"
        );
        let mixed = collapse(&s(generate_expr(&E::VecConstruct(vec![
            E::Param("a".into()),
            E::UnknownVal,
        ]))));
        assert!(mixed.starts_with("vec ! [& env"), "{mixed}");
    }

    #[test]
    fn empty_constructor_args_are_a_vec_of_val() {
        use SorobanExpr as E;
        let deploy = E::MethodCall {
            object: boxed(E::Param("deployer".into())),
            method: "deploy_v2".into(),
            args: vec![E::Param("hash".into()), E::CollectionNew("Vec".into())],
        };
        let out = {
            cov_mark::check!(empty_constructor_args_typed);
            collapse(&s(generate_expr(&deploy)))
        };
        assert_eq!(
            out,
            "deployer . deploy_v2 (hash , Vec :: < soroban_sdk :: Val > :: new (& env))"
        );
    }

    // ----- Heterogeneous key vecs -> Vec<Val> -----

    #[test]
    fn heterogeneous_vec_detection() {
        use SorobanExpr as E;
        let addr = || E::Param("address".into());
        // numeric literal beside a variable payload (the lost-DataKey shape)
        assert!(is_heterogeneous_val_vec(&[E::I64Literal(14), addr()]));
        // two distinct known scalar types
        assert!(is_heterogeneous_val_vec(&[
            E::I32Literal(1),
            E::U64Literal(2)
        ]));
        // uniform: same int type / same symbol kind / single element
        assert!(!is_heterogeneous_val_vec(&[
            E::I32Literal(1),
            E::I32Literal(2)
        ]));
        assert!(!is_heterogeneous_val_vec(&[
            E::SymbolLiteral("a".into()),
            E::SymbolLiteral("b".into())
        ]));
        assert!(!is_heterogeneous_val_vec(&[E::I64Literal(14)]));
        // A struct literal beside a value of another type (reflector's
        // cached `(timestamp, PriceUpdate { .. })`), and two struct
        // literals, which never count as mixed.
        let update = || E::StructConstruct {
            type_name: "PriceUpdate".into(),
            fields: vec![],
        };
        assert!(is_heterogeneous_val_vec(&[
            E::Param("timestamp".into()),
            update()
        ]));
        assert!(!is_heterogeneous_val_vec(&[update(), update()]));
        // A typed read of a stored number beside an address.
        let amount = E::CastAs {
            value: Box::new(E::StorageGet {
                storage_type: crate::ir::StorageType::Persistent,
                key: Box::new(E::SymbolLiteral("k".into())),
                unwrap: false,
                on_missing: Some(Box::new(E::I128Literal(0))),
            }),
            target_type: "i128".into(),
        };
        assert!(is_heterogeneous_val_vec(&[addr(), amount]));
        // `!`-typed (todo!()/panic!()) elements coerce — they do not force a wrap
        assert!(!is_heterogeneous_val_vec(&[
            E::I64Literal(14),
            E::UnknownVal
        ]));
        assert!(!is_heterogeneous_val_vec(&[
            E::U32Literal(1),
            E::UnknownVal,
            E::UnknownVal
        ]));
        // …but a real concrete unknown beside a numeric still wraps, todo ignored
        assert!(is_heterogeneous_val_vec(&[
            E::I64Literal(14),
            E::UnknownVal,
            addr()
        ]));
    }

    #[test]
    fn heterogeneous_vec_renders_into_val() {
        use SorobanExpr as E;
        let v = E::VecConstruct(vec![E::I64Literal(14), E::Param("address".into())]);
        let out = collapse(&s(generate_expr(&v)));
        assert!(
            out.contains("IntoVal :: < _ , Val > :: into_val (& (14i64)"),
            "numeric element should be suffixed + Val-pinned: {out}"
        );
        assert!(
            out.contains("into_val (& (address) , & env)"),
            "variable element should be Val-pinned: {out}"
        );
    }

    #[test]
    fn homogeneous_vec_unchanged() {
        use SorobanExpr as E;
        let v = E::VecConstruct(vec![E::I32Literal(1), E::I32Literal(2)]);
        let out = collapse(&s(generate_expr(&v)));
        assert_eq!(out, "vec ! [& env , 1 , 2]", "got: {out}");
    }

    // ----- Literals & basic atoms -----

    #[test]
    fn literals_emit_unsuffixed() {
        assert_eq!(s(generate_expr(&SorobanExpr::U32Literal(7))), "7");
        assert_eq!(s(generate_expr(&SorobanExpr::I32Literal(-3))), "- 3");
        assert_eq!(s(generate_expr(&SorobanExpr::U64Literal(42))), "42");
        assert_eq!(s(generate_expr(&SorobanExpr::I64Literal(-1))), "- 1");
        assert_eq!(s(generate_expr(&SorobanExpr::U128Literal(1))), "1");
        assert_eq!(s(generate_expr(&SorobanExpr::I128Literal(-1))), "- 1");
        assert_eq!(s(generate_expr(&SorobanExpr::BoolLiteral(true))), "true");
        assert_eq!(s(generate_expr(&SorobanExpr::BoolLiteral(false))), "false");
        assert_eq!(s(generate_expr(&SorobanExpr::Void)), "()");
        assert_eq!(s(generate_expr(&SorobanExpr::None)), "None");
    }

    #[test]
    fn short_symbol_uses_symbol_short_macro() {
        let out = collapse(&s(generate_expr(&SorobanExpr::SymbolLiteral("foo".into()))));
        assert_eq!(out, "symbol_short ! (\"foo\")");
    }

    #[test]
    fn long_symbol_uses_symbol_new() {
        // 10+ chars uses Symbol::new(&env, ...)
        let out = collapse(&s(generate_expr(&SorobanExpr::SymbolLiteral(
            "very_long_symbol".into(),
        ))));
        assert!(out.contains("Symbol :: new (& env"), "got: {out}");
        assert!(out.contains("\"very_long_symbol\""), "got: {out}");
    }

    #[test]
    fn string_literal_emits_from_str() {
        let out = collapse(&s(generate_expr(&SorobanExpr::StringLiteral(
            "hello".into(),
        ))));
        assert_eq!(out, "String :: from_str (& env , \"hello\")");
    }

    #[test]
    fn variables_emit_safe_idents() {
        assert_eq!(s(generate_expr(&SorobanExpr::Param("a".into()))), "a");
        assert_eq!(s(generate_expr(&SorobanExpr::Local(3))), "var_3");
        assert_eq!(
            s(generate_expr(&SorobanExpr::NamedLocal("foo_bar".into()))),
            "foo_bar"
        );
        assert_eq!(s(generate_expr(&SorobanExpr::Env)), "env");
        // Untrusted name gets sanitised.
        assert_eq!(
            s(generate_expr(&SorobanExpr::Param("123-bad".into()))),
            "_123_bad"
        );
    }

    // ----- Arithmetic & precedence -----

    #[test]
    fn add_two_literals() {
        // Top-level operators always get outer parens for safety in any context.
        let e = SorobanExpr::Add(
            boxed(SorobanExpr::U32Literal(1)),
            boxed(SorobanExpr::U32Literal(2)),
        );
        assert_eq!(collapse(&s(generate_expr(&e))), "(1 + 2)");
    }

    #[test]
    fn precedence_mul_binds_tighter_than_add() {
        // `a + b * c` — inner mul does NOT get parens (higher precedence).
        let mul = SorobanExpr::Mul(
            boxed(SorobanExpr::Param("b".into())),
            boxed(SorobanExpr::Param("c".into())),
        );
        let add = SorobanExpr::Add(boxed(SorobanExpr::Param("a".into())), boxed(mul));
        assert_eq!(collapse(&s(generate_expr(&add))), "(a + b * c)");
    }

    #[test]
    fn precedence_add_inside_mul_gets_parens() {
        // (a + b) * c — inner lower-precedence add requires explicit parens.
        let add = SorobanExpr::Add(
            boxed(SorobanExpr::Param("a".into())),
            boxed(SorobanExpr::Param("b".into())),
        );
        let mul = SorobanExpr::Mul(boxed(add), boxed(SorobanExpr::Param("c".into())));
        let out = collapse(&s(generate_expr(&mul)));
        assert!(out.contains("(a + b) * c"), "got: {out}");
    }

    #[test]
    fn left_associative_add_no_inner_parens() {
        // (a + b) + c — left associative same precedence, inner no parens.
        let inner = SorobanExpr::Add(
            boxed(SorobanExpr::Param("a".into())),
            boxed(SorobanExpr::Param("b".into())),
        );
        let outer = SorobanExpr::Add(boxed(inner), boxed(SorobanExpr::Param("c".into())));
        // Outer wrap is unconditional; inner pair is on the left so no parens needed.
        assert_eq!(collapse(&s(generate_expr(&outer))), "(a + b + c)");
    }

    #[test]
    fn right_associative_sub_gets_parens() {
        // a - (b - c) — right side of same-precedence binop needs parens.
        let inner = SorobanExpr::Sub(
            boxed(SorobanExpr::Param("b".into())),
            boxed(SorobanExpr::Param("c".into())),
        );
        let outer = SorobanExpr::Sub(boxed(SorobanExpr::Param("a".into())), boxed(inner));
        let out = collapse(&s(generate_expr(&outer)));
        assert!(out.contains("a - (b - c)"), "got: {out}");
    }

    #[test]
    fn sub_div_rem_codegen() {
        for (op, sym) in [
            (
                SorobanExpr::Sub(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "-",
            ),
            (
                SorobanExpr::Div(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "/",
            ),
            (
                SorobanExpr::Rem(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "%",
            ),
        ] {
            assert_eq!(collapse(&s(generate_expr(&op))), format!("(a {sym} b)"));
        }
    }

    #[test]
    fn comparison_operators() {
        for (op, sym) in [
            (
                SorobanExpr::Eq(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "==",
            ),
            (
                SorobanExpr::Ne(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "!=",
            ),
            (
                SorobanExpr::Lt(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "<",
            ),
            (
                SorobanExpr::Le(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                "<=",
            ),
            (
                SorobanExpr::Gt(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                ">",
            ),
            (
                SorobanExpr::Ge(
                    boxed(SorobanExpr::Param("a".into())),
                    boxed(SorobanExpr::Param("b".into())),
                ),
                ">=",
            ),
        ] {
            assert_eq!(collapse(&s(generate_expr(&op))), format!("(a {sym} b)"));
        }
    }

    #[test]
    fn logical_and_or_not() {
        let a = SorobanExpr::Param("a".into());
        let b = SorobanExpr::Param("b".into());
        let and = SorobanExpr::And(boxed(a.clone()), boxed(b.clone()));
        let or = SorobanExpr::Or(boxed(a.clone()), boxed(b));
        let not = SorobanExpr::Not(boxed(a));
        assert_eq!(collapse(&s(generate_expr(&and))), "(a && b)");
        assert_eq!(collapse(&s(generate_expr(&or))), "(a || b)");
        // Unary `!` is highest precedence; codegen emits it without outer parens.
        assert_eq!(collapse(&s(generate_expr(&not))), "! a");
    }

    // ----- Storage operations -----

    #[test]
    fn storage_get_with_and_without_unwrap() {
        let key = SorobanExpr::SymbolLiteral("k".into());
        let g = SorobanExpr::StorageGet {
            storage_type: StorageType::Persistent,
            key: boxed(key.clone()),
            unwrap: true,
            on_missing: None,
        };
        let out = collapse(&s(generate_expr(&g)));
        assert!(out.contains(". persistent ()"), "got: {out}");
        assert!(out.contains(". get (&"), "got: {out}");
        assert!(out.ends_with(". unwrap ()"), "got: {out}");

        let g = SorobanExpr::StorageGet {
            storage_type: StorageType::Temporary,
            key: boxed(key),
            unwrap: false,
            on_missing: None,
        };
        let out = collapse(&s(generate_expr(&g)));
        assert!(out.contains(". temporary ()"), "got: {out}");
        assert!(!out.contains("unwrap"), "got: {out}");
    }

    #[test]
    fn storage_set_has_remove() {
        let k = SorobanExpr::SymbolLiteral("k".into());
        let v = SorobanExpr::U64Literal(7);
        let set = SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: boxed(k.clone()),
            value: boxed(v),
        };
        let out = collapse(&s(generate_expr(&set)));
        assert!(out.contains(". instance ()"), "got: {out}");
        assert!(out.contains(". set (&"), "got: {out}");
        // A literal keeps its width: nothing else in the call has it.
        let clear = SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: boxed(k.clone()),
            value: boxed(SorobanExpr::U64Literal(0)),
        };
        let out = collapse(&s(generate_expr(&clear)));
        assert!(out.contains("& 0u64)"), "got: {out}");

        let has = SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: boxed(k.clone()),
        };
        assert!(collapse(&s(generate_expr(&has))).contains(". has (&"));

        let rm = SorobanExpr::StorageRemove {
            storage_type: StorageType::Persistent,
            key: boxed(k),
        };
        assert!(collapse(&s(generate_expr(&rm))).contains(". remove (&"));
    }

    #[test]
    fn storage_extend_ttl() {
        let e = SorobanExpr::StorageExtendTtl {
            storage_type: StorageType::Persistent,
            key: boxed(SorobanExpr::SymbolLiteral("k".into())),
            threshold: boxed(SorobanExpr::U32Literal(100)),
            extend_to: boxed(SorobanExpr::U32Literal(1000)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains(". extend_ttl (&"), "got: {out}");
        assert!(out.contains("100"));
        assert!(out.contains("1000"));
    }

    #[test]
    fn extend_instance_and_code_ttl() {
        let e = SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold: boxed(SorobanExpr::U32Literal(50)),
            extend_to: boxed(SorobanExpr::U32Literal(500)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . storage () . instance () . extend_ttl"));
        assert!(out.contains("50") && out.contains("500"));
    }

    // ----- Auth -----

    #[test]
    fn auth_require_and_for_args() {
        let r = SorobanExpr::RequireAuth(boxed(SorobanExpr::Param("a".into())));
        assert_eq!(collapse(&s(generate_expr(&r))), "a . require_auth ()");

        let f = SorobanExpr::RequireAuthForArgs {
            address: boxed(SorobanExpr::Param("a".into())),
            args: boxed(SorobanExpr::TupleConstruct(vec![
                SorobanExpr::U32Literal(1),
                SorobanExpr::U32Literal(2),
            ])),
        };
        let out = collapse(&s(generate_expr(&f)));
        assert!(out.contains("require_auth_for_args"));
        assert!(out.contains("(1 , 2) . into_val (& env)"));
    }

    #[test]
    fn authorize_as_curr_contract() {
        let e = SorobanExpr::AuthorizeAsCurrContract(boxed(SorobanExpr::VecConstruct(vec![])));
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . authorize_as_current_contract"));
    }

    // ----- Events -----

    #[test]
    fn publish_event_high_level_uses_struct_publish() {
        let e = SorobanExpr::PublishEvent {
            event_name: Some("Transfer".into()),
            topics: vec![],
            data: boxed(SorobanExpr::StructConstruct {
                type_name: "Transfer".into(),
                fields: vec![("amount".into(), SorobanExpr::U64Literal(1))],
            }),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("Transfer { amount : 1 } . publish (& env)"));
    }

    #[test]
    fn publish_event_low_level_uses_env_events_publish() {
        let e = SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![SorobanExpr::SymbolLiteral("t".into())],
            data: boxed(SorobanExpr::U64Literal(7)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . events () . publish"));
        assert!(out.contains("symbol_short ! (\"t\")"));
    }

    /// A lone symbol topic is the one element of the topics vector: a
    /// one-element tuple, not the bare symbol (no `Topics`; issue #73).
    #[test]
    fn publish_event_single_symbol_topic_is_a_one_tuple() {
        let e = SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![SorobanExpr::SymbolLiteral("kill_claim".into())],
            data: boxed(SorobanExpr::Void),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(
            out.contains("publish ((Symbol :: new (& env , \"kill_claim\") ,) ,"),
            "{out}"
        );
        let lost_data = SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![SorobanExpr::SymbolLiteral("t".into())],
            data: boxed(SorobanExpr::UnknownVal),
        };
        let out = collapse(&s(generate_expr(&lost_data)));
        assert!(
            out.contains("publish :: < _ , () > ((symbol_short ! (\"t\") ,) ,"),
            "{out}"
        );
    }

    #[test]
    fn publish_event_flattens_tuple_topics() {
        // Single TupleConstruct topic gets unwrapped into the publish tuple.
        let e = SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![SorobanExpr::TupleConstruct(vec![
                SorobanExpr::SymbolLiteral("a".into()),
                SorobanExpr::SymbolLiteral("b".into()),
            ])],
            data: boxed(SorobanExpr::U64Literal(7)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . events () . publish"));
        assert!(out.contains("symbol_short ! (\"a\")"));
        assert!(out.contains("symbol_short ! (\"b\")"));
    }

    // ----- Cross-contract calls -----

    #[test]
    fn invoke_contract_with_typed_return() {
        let e = SorobanExpr::InvokeContract {
            address: boxed(SorobanExpr::Param("addr".into())),
            function: boxed(SorobanExpr::SymbolLiteral("add".into())),
            args: vec![SorobanExpr::Param("x".into())],
            return_type: Some("u64".into()),
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . invoke_contract :: < u64 >"));
        assert!(out.contains("symbol_short ! (\"add\")"));
        assert!(out.contains("x . into_val (& env)"));
    }

    /// Blend's pool factory passes an address, a name, rates and limits to
    /// the pool's constructor (issue #68).
    #[test]
    fn constructor_arguments_are_written_as_vals() {
        cov_mark::check!(constructor_args_are_vals);
        let deploy = |hash: SorobanExpr| SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::Param("deployer".into())),
            method: "deploy_v2".into(),
            args: vec![
                hash,
                SorobanExpr::VecConstruct(vec![
                    SorobanExpr::Param("admin".into()),
                    SorobanExpr::Param("name".into()),
                    SorobanExpr::UnknownVal,
                ]),
            ],
        };
        let out = s(generate_expr(&deploy(SorobanExpr::Param("hash".into()))));
        assert!(
            out.contains("IntoVal :: < _ , Val > :: into_val (& (admin) , & env)")
                && out.contains("IntoVal :: < _ , Val > :: into_val (& (name) , & env)"),
            "{out}"
        );
        // A hole is the `Val` it is asked to be.
        assert_eq!(out.matches("into_val").count(), 2, "{out}");
        // A lost hash still has its type.
        let out = s(generate_expr(&deploy(SorobanExpr::UnknownVal)));
        assert!(
            out.contains("let wasm_hash : soroban_sdk :: BytesN < 32 >"),
            "{out}"
        );
    }

    /// blend-backstop authorizes its deposit into its pool: the entry is
    /// read as `[Contract, <lost invocation>]` (issue #68).
    #[test]
    fn a_lost_authorization_entry_is_a_hole() {
        let entry = |payload: SorobanExpr| {
            SorobanExpr::AuthorizeAsCurrContract(boxed(SorobanExpr::VecConstruct(vec![
                SorobanExpr::VecConstruct(vec![
                    SorobanExpr::SymbolLiteral("Contract".into()),
                    payload,
                ]),
            ])))
        };
        assert_eq!(
            collapse(&s(generate_expr(&entry(SorobanExpr::UnknownVal)))),
            "env . authorize_as_current_contract (todo ! (\"unknown value\"))"
        );
        let out = s(generate_expr(&entry(SorobanExpr::Param("x".into()))));
        assert!(out.contains("vec !"), "{out}");
    }

    #[test]
    fn a_value_cast_to_val_is_converted() {
        let one = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::Param("token".into())),
            target_type: "Val".into(),
        };
        assert_eq!(
            collapse(&s(generate_expr(&one))),
            "IntoVal :: < _ , Val > :: into_val (& (token) , & env)"
        );
        let list = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral(
                "deposit".into(),
            )])),
            target_type: "Vec<Val>".into(),
        };
        let out = s(generate_expr(&list));
        assert!(
            out.starts_with("vec ! [& env , IntoVal :: < _ , Val > :: into_val"),
            "{out}"
        );
        // A read with a default keeps the default's type, and its result
        // is converted (PR #293 review: `get::<_, Val>(..).unwrap_or(0)` is
        // no Rust).
        let read = |own: &str, miss: SorobanExpr| SorobanExpr::CastAs {
            value: boxed(SorobanExpr::CastAs {
                value: boxed(SorobanExpr::StorageGet {
                    storage_type: StorageType::Instance,
                    key: boxed(SorobanExpr::SymbolLiteral("K".into())),
                    unwrap: false,
                    on_missing: Some(boxed(miss)),
                }),
                target_type: own.into(),
            }),
            target_type: "Val".into(),
        };
        assert_eq!(
            collapse(&s(generate_expr(&read("_", SorobanExpr::U32Literal(0))))),
            "IntoVal :: < _ , Val > :: into_val (& (env . storage () . instance () . get :: < _ , _ > (& symbol_short ! (\"K\")) . unwrap_or (0)) , & env)"
        );
        let out = collapse(&s(generate_expr(&read(
            "Vec<Val>",
            SorobanExpr::CollectionNew("Vec".into()),
        ))));
        assert!(
            out.contains("get :: < _ , Vec < Val > >") && out.starts_with("IntoVal"),
            "{out}"
        );
        assert!(
            SorobanExpr::CyclicSlot {
                frame_id: 0,
                offset: 16
            }
            .is_never_rooted()
        );
    }

    #[test]
    fn invoke_contract_lost_arg_stays_bare_todo() {
        // A lost invoke arg (`UnknownVal`) renders as a bare `todo!()` (`!`), which
        // coerces to the element type; `.into_val()` on `!` is E0277, so it must NOT
        // be appended. A real arg still gets `.into_val(&env)`.
        let e = SorobanExpr::InvokeContract {
            address: boxed(SorobanExpr::Param("addr".into())),
            function: boxed(SorobanExpr::SymbolLiteral("f".into())),
            args: vec![SorobanExpr::UnknownVal, SorobanExpr::Param("x".into())],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert_eq!(
            out.matches("into_val").count(),
            1,
            "only the real arg should get .into_val(): {out}"
        );
        assert!(
            out.contains("todo !"),
            "lost arg should stay a bare todo!(): {out}"
        );
    }

    #[test]
    fn invoke_contract_never_chain_arg_stays_bare_todo() {
        // A `!`-rooted CHAIN arg (not a literal UnknownVal) renders as a bare
        // `todo!()` via the chain husk — appending `.into_val(&env)` to those
        // tokens would rebuild the E0277 the husk exists to avoid.
        let e = SorobanExpr::InvokeContract {
            address: boxed(SorobanExpr::Param("addr".into())),
            function: boxed(SorobanExpr::SymbolLiteral("f".into())),
            args: vec![SorobanExpr::MethodCall {
                object: boxed(SorobanExpr::UnknownVal),
                method: "clone".into(),
                args: vec![],
            }],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert_eq!(
            out.matches("into_val").count(),
            0,
            "never-chain arg must stay bare: {out}"
        );
        assert!(out.contains("todo !"), "got: {out}");
    }

    #[test]
    fn invoke_contract_untyped_falls_back_to_val() {
        let e = SorobanExpr::InvokeContract {
            address: boxed(SorobanExpr::Param("addr".into())),
            function: boxed(SorobanExpr::SymbolLiteral("f".into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . invoke_contract :: < soroban_sdk :: Val >"));
    }

    #[test]
    fn tuple_struct_is_constructed_positionally() {
        let e = SorobanExpr::StructConstruct {
            type_name: "Admin".into(),
            fields: vec![
                ("1".into(), SorobanExpr::Param("b".into())),
                ("0".into(), SorobanExpr::Param("a".into())),
            ],
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "Admin (a , b)");
    }

    #[test]
    fn require_auth_on_a_non_address_is_a_hole() {
        for addr in [SorobanExpr::Void, SorobanExpr::UnknownVal] {
            let out = collapse(&s(generate_expr(&SorobanExpr::RequireAuth(boxed(addr)))));
            assert_eq!(out, "todo ! (\"unknown value\")");
        }
        let real = SorobanExpr::RequireAuth(boxed(SorobanExpr::Param("admin".into())));
        assert_eq!(
            collapse(&s(generate_expr(&real))),
            "admin . require_auth ()"
        );
    }

    #[test]
    fn unlowered_linear_memory_host_call_is_a_hole() {
        let e = SorobanExpr::RawHostCall {
            module: "Map".into(),
            function: "map_new_from_linear_memory".into(),
            args: vec![SorobanExpr::U32Literal(1048664)],
        };
        assert!(e.is_never_rooted());
        assert_eq!(
            collapse(&s(generate_expr(&e))),
            "todo ! (\"host call: Map.map_new_from_linear_memory\")"
        );
    }

    #[test]
    fn try_invoke_contract_emits_try_variant() {
        let e = SorobanExpr::TryInvokeContract {
            address: boxed(SorobanExpr::Param("addr".into())),
            function: boxed(SorobanExpr::SymbolLiteral("f".into())),
            args: vec![],
            return_type: Some("i32".into()),
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        // v26: two generic params; the bare call, with no fabricated mapping
        // of its nested `Result`.
        assert!(
            out.contains("env . try_invoke_contract :: < i32 , soroban_sdk :: Error >"),
            "got: {out}"
        );
        assert!(
            !out.contains("unwrap") && !out.contains("map_err"),
            "the result mapping is not recovered and must not be invented: {out}"
        );
    }

    // ----- Type constructors -----

    #[test]
    fn struct_construct_uses_shorthand_when_field_eq_param() {
        let e = SorobanExpr::StructConstruct {
            type_name: "Transfer".into(),
            fields: vec![
                ("from".into(), SorobanExpr::Param("from".into())),
                ("amount".into(), SorobanExpr::U64Literal(1)),
            ],
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("Transfer { from , amount : 1 }"), "got: {out}");
    }

    #[test]
    fn enum_construct_unit_and_tuple_variants() {
        let unit = SorobanExpr::EnumConstruct {
            type_name: "Flag".into(),
            variant: "A".into(),
            fields: vec![],
        };
        assert_eq!(collapse(&s(generate_expr(&unit))), "Flag :: A");

        let tup = SorobanExpr::EnumConstruct {
            type_name: "DataKey".into(),
            variant: "Persistent".into(),
            fields: vec![SorobanExpr::U32Literal(7)],
        };
        assert_eq!(
            collapse(&s(generate_expr(&tup))),
            "DataKey :: Persistent (7)"
        );
    }

    #[test]
    fn tuple_construct_single_unwraps_paren() {
        // 1-element TupleConstruct should not emit `(x,)` — it unwraps.
        let e = SorobanExpr::TupleConstruct(vec![SorobanExpr::U32Literal(5)]);
        assert_eq!(collapse(&s(generate_expr(&e))), "5");

        let multi = SorobanExpr::TupleConstruct(vec![
            SorobanExpr::U32Literal(1),
            SorobanExpr::U32Literal(2),
        ]);
        assert_eq!(collapse(&s(generate_expr(&multi))), "(1 , 2)");
    }

    #[test]
    fn vec_and_map_construct() {
        let v =
            SorobanExpr::VecConstruct(vec![SorobanExpr::U32Literal(1), SorobanExpr::U32Literal(2)]);
        let out = collapse(&s(generate_expr(&v)));
        assert!(out.contains("vec ! [& env , 1 , 2]"));

        let m = SorobanExpr::MapConstruct(vec![(
            SorobanExpr::SymbolLiteral("k".into()),
            SorobanExpr::U32Literal(1),
        )]);
        let out = collapse(&s(generate_expr(&m)));
        assert!(out.contains("map ! [& env ,"));
    }

    #[test]
    fn collection_new() {
        let v = SorobanExpr::CollectionNew("Vec".into());
        assert_eq!(collapse(&s(generate_expr(&v))), "Vec :: new (& env)");
    }

    #[test]
    fn cast_collection_emits_value_turbofish() {
        // Map pins only the value param, leaving the key inferred.
        let m = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::CollectionNew("Map".into())),
            target_type: "Val".into(),
        };
        let out = collapse(&s(generate_expr(&m)));
        assert!(out.contains("Map :: < _ , Val > :: new"), "got: {out}");
        // Vec has a single element param.
        let v = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::CollectionNew("Vec".into())),
            target_type: "Val".into(),
        };
        let out = collapse(&s(generate_expr(&v)));
        assert!(out.contains("Vec :: < Val > :: new"), "got: {out}");
        // The whole type pins every param (issue #66).
        let full = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::CollectionNew("Map".into())),
            target_type: "Map<Val, Val>".into(),
        };
        assert_eq!(
            collapse(&s(generate_expr(&full))),
            "Map :: < Val , Val > :: new (& env)"
        );
    }

    #[test]
    fn field_access_named_and_indexed() {
        let named = SorobanExpr::FieldAccess {
            object: boxed(SorobanExpr::Param("s".into())),
            field: "amount".into(),
        };
        assert_eq!(collapse(&s(generate_expr(&named))), "s . amount");

        // Numeric field becomes tuple index.
        let idx = SorobanExpr::FieldAccess {
            object: boxed(SorobanExpr::Param("t".into())),
            field: "0".into(),
        };
        assert_eq!(collapse(&s(generate_expr(&idx))), "t . 0");
    }

    #[test]
    fn method_call_simple() {
        let e = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::Param("a".into())),
            method: "to_string".into(),
            args: vec![],
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "a . to_string ()");
    }

    // ----- Error handling -----

    #[test]
    fn contract_error_with_enum_variant() {
        let e = SorobanExpr::ContractError {
            error_code: 1,
            error_type: Some("Error".into()),
            variant_name: Some("AnError".into()),
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "Error :: AnError");
    }

    #[test]
    fn contract_error_with_type_only_uses_from() {
        let e = SorobanExpr::ContractError {
            error_code: 9,
            error_type: Some("Error".into()),
            variant_name: None,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("Error :: from (9)"), "got: {out}");
    }

    #[test]
    fn contract_error_raw_code() {
        let e = SorobanExpr::ContractError {
            error_code: 9,
            error_type: None,
            variant_name: None,
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(
            out.contains("soroban_sdk :: Error :: from_contract_error (9)"),
            "got: {out}"
        );
    }

    #[test]
    fn error_from_code_panic_with_error_and_panic() {
        let efc = SorobanExpr::ErrorFromCode(boxed(SorobanExpr::U32Literal(5)));
        let out = collapse(&s(generate_expr(&efc)));
        assert!(out.contains("Error :: from_contract_error (5)"));

        let pwe = SorobanExpr::PanicWithError(boxed(SorobanExpr::ContractError {
            error_code: 0,
            error_type: Some("Error".into()),
            variant_name: Some("Bad".into()),
        }));
        let out = collapse(&s(generate_expr(&pwe)));
        assert!(out.contains("panic_with_error ! (& env , Error :: Bad)"));

        assert_eq!(
            collapse(&s(generate_expr(&SorobanExpr::Panic))),
            "panic ! ()"
        );
    }

    // ----- Crypto -----

    #[test]
    fn crypto_sha256_keccak256() {
        let data = SorobanExpr::Param("d".into());
        let sha = SorobanExpr::CryptoSha256(boxed(data.clone()));
        let kec = SorobanExpr::CryptoKeccak256(boxed(data));
        assert!(collapse(&s(generate_expr(&sha))).contains("env . crypto () . sha256 (& d)"));
        assert!(collapse(&s(generate_expr(&kec))).contains("env . crypto () . keccak256 (& d)"));
    }

    #[test]
    fn crypto_ed25519_verify() {
        let e = SorobanExpr::CryptoEd25519Verify {
            public_key: boxed(SorobanExpr::Param("pk".into())),
            message: boxed(SorobanExpr::Param("m".into())),
            signature: boxed(SorobanExpr::Param("sig".into())),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . crypto () . ed25519_verify (& pk , & m , & sig)"));
    }

    #[test]
    fn crypto_secp256k1_recover() {
        let e = SorobanExpr::CryptoSecp256k1Recover {
            msg_digest: boxed(SorobanExpr::Param("md".into())),
            signature: boxed(SorobanExpr::Param("sig".into())),
            recovery_id: boxed(SorobanExpr::U32Literal(0)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . crypto () . secp256k1_recover (& md , & sig , 0)"));
    }

    // ----- Ledger info -----

    #[test]
    fn ledger_atoms() {
        for (e, want) in [
            (SorobanExpr::LedgerSequence, "env . ledger () . sequence ()"),
            (
                SorobanExpr::LedgerTimestamp,
                "env . ledger () . timestamp ()",
            ),
            (
                SorobanExpr::LedgerNetworkId,
                "env . ledger () . network_id ()",
            ),
            (
                SorobanExpr::CurrentContractAddress,
                "env . current_contract_address ()",
            ),
            (
                SorobanExpr::MaxLiveUntilLedger,
                "env . ledger () . max_live_until_ledger ()",
            ),
        ] {
            assert_eq!(collapse(&s(generate_expr(&e))), want);
        }
    }

    // ----- PRNG -----

    #[test]
    fn prng_variants() {
        let r = SorobanExpr::PrngReseed(boxed(SorobanExpr::Param("seed".into())));
        assert!(collapse(&s(generate_expr(&r))).contains("env . prng () . reseed (& seed)"));

        let b = SorobanExpr::PrngBytesNew(boxed(SorobanExpr::U32Literal(32)));
        assert!(collapse(&s(generate_expr(&b))).contains("env . prng () . gen_len (32)"));

        let u = SorobanExpr::PrngU64InRange {
            low: boxed(SorobanExpr::U64Literal(1)),
            high: boxed(SorobanExpr::U64Literal(10)),
        };
        assert!(collapse(&s(generate_expr(&u))).contains("env . prng () . gen_range (1 ..= 10)"));

        let sh = SorobanExpr::PrngVecShuffle(boxed(SorobanExpr::Param("v".into())));
        assert!(collapse(&s(generate_expr(&sh))).contains("env . prng () . shuffle (v)"));
    }

    // ----- Address & log -----

    #[test]
    fn strkey_address_and_log() {
        let sk = SorobanExpr::StrkeyToAddress(boxed(SorobanExpr::Param("s".into())));
        assert!(collapse(&s(generate_expr(&sk))).contains("Address :: from_string (& s)"));

        let to = SorobanExpr::AddressToStrkey(boxed(SorobanExpr::Param("a".into())));
        assert_eq!(collapse(&s(generate_expr(&to))), "a . to_string ()");

        let l = SorobanExpr::Log(vec![
            SorobanExpr::StringLiteral("x".into()),
            SorobanExpr::Param("n".into()),
        ]);
        let out = collapse(&s(generate_expr(&l)));
        assert!(out.starts_with("log ! (& env ,"), "got: {out}");
    }

    // ----- Never-rooted chains & to_xdr (issue #34 t12) -----

    #[test]
    fn never_rooted_chains_render_as_todo() {
        // `todo!().contains_key(k)` — rustc refuses method resolution on `!`
        // (E0599), and the receiver panics before args evaluate, so the
        // whole chain IS todo!().
        let call = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::UnknownVal),
            method: "contains_key".into(),
            args: vec![SorobanExpr::Param("k".into())],
        };
        assert_eq!(
            collapse(&s(generate_expr(&call))),
            "todo ! (\"unknown value\")"
        );
        // Transitive through chains and bare ValConvert wrappers.
        let chained = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::ValConvert {
                value: boxed(call),
                target_type: "u32".into(),
            }),
            method: "len".into(),
            args: vec![],
        };
        assert_eq!(
            collapse(&s(generate_expr(&chained))),
            "todo ! (\"unknown value\")"
        );
        let field = SorobanExpr::FieldAccess {
            object: boxed(SorobanExpr::Panic),
            field: "admin".into(),
        };
        assert_eq!(
            collapse(&s(generate_expr(&field))),
            "todo ! (\"unknown value\")"
        );
        // A type-pinning cast breaks never-rootedness: `(todo!() as u128)`
        // has a real type, methods on it resolve.
        let cast = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::CastAs {
                value: boxed(SorobanExpr::UnknownVal),
                target_type: "u128".into(),
            }),
            method: "checked_add".into(),
            args: vec![SorobanExpr::U128Literal(1)],
        };
        assert!(collapse(&s(generate_expr(&cast))).contains("checked_add"));
    }

    /// A hole passed to a `Vec<T>` search method of a read typed `Vec<T>`
    /// is pinned to `T`: the SDK's `impl Borrow<T>` parameter leaves a bare
    /// `todo!()` to fall back to `()` (E0277, issue #66). An untyped
    /// receiver is left alone.
    #[test]
    fn a_hole_searched_for_in_a_typed_vec_is_typed() {
        let read = |target: &str| SorobanExpr::CastAs {
            value: boxed(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: boxed(SorobanExpr::SymbolLiteral("assets".into())),
                unwrap: true,
                on_missing: None,
            }),
            target_type: target.into(),
        };
        let search = |object| SorobanExpr::MethodCall {
            object: boxed(object),
            method: "first_index_of".into(),
            args: vec![SorobanExpr::UnknownVal],
        };
        let typed = {
            cov_mark::check!(borrow_arg_hole_typed);
            collapse(&s(generate_expr(&search(read("Vec < Asset >")))))
        };
        assert!(
            typed.contains("first_index_of (todo ! (\"unknown value\") as Asset)"),
            "{typed}"
        );
        let untyped = collapse(&s(generate_expr(&search(read("Val")))));
        assert!(
            untyped.contains("first_index_of (todo ! (\"unknown value\"))"),
            "{untyped}"
        );
    }

    #[test]
    fn never_operand_operators_render_as_todo() {
        // Operator traits on `!` fall back to `()` (E0277 "can't compare `()`
        // with `i32`"), so an operator with a `!` operand IS todo!().
        let eq = SorobanExpr::Eq(
            boxed(SorobanExpr::UnknownVal),
            boxed(SorobanExpr::I32Literal(0)),
        );
        assert_eq!(
            collapse(&s(generate_expr(&eq))),
            "todo ! (\"unknown value\")"
        );
        // Nested: `(todo!() + 4) < (todo!() + todo!())`.
        let lt = SorobanExpr::Lt(
            boxed(SorobanExpr::Add(
                boxed(SorobanExpr::UnknownVal),
                boxed(SorobanExpr::I32Literal(4)),
            )),
            boxed(SorobanExpr::Add(
                boxed(SorobanExpr::UnknownVal),
                boxed(SorobanExpr::UnknownVal),
            )),
        );
        assert_eq!(
            collapse(&s(generate_expr(&lt))),
            "todo ! (\"unknown value\")"
        );
        // Right-operand `!` with an effect-free left operand: still todo!().
        let sub = SorobanExpr::Sub(
            boxed(SorobanExpr::Param("a".into())),
            boxed(SorobanExpr::UnknownVal),
        );
        assert_eq!(
            collapse(&s(generate_expr(&sub))),
            "todo ! (\"unknown value\")"
        );
        // Right-operand `!` with an EFFECTFUL left operand: the left side's
        // side effect must not be skipped, so the render is left as-is.
        let effectful = SorobanExpr::Sub(
            boxed(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: boxed(SorobanExpr::SymbolLiteral("K".into())),
                unwrap: true,
                on_missing: None,
            }),
            boxed(SorobanExpr::UnknownVal),
        );
        assert!(collapse(&s(generate_expr(&effectful))).contains("get"));
        // `&&`/`||` type-check with a `!` operand (plain bool coercion, no
        // operator trait) — their render stands.
        let and = SorobanExpr::And(
            boxed(SorobanExpr::UnknownVal),
            boxed(SorobanExpr::Param("b".into())),
        );
        assert!(collapse(&s(generate_expr(&and))).contains("&&"));
        // Unary Not on `!` (E0600 after unit fallback) husks too.
        let not = SorobanExpr::Not(boxed(SorobanExpr::UnknownVal));
        assert_eq!(
            collapse(&s(generate_expr(&not))),
            "todo ! (\"unknown value\")"
        );
    }

    #[test]
    fn never_by_ref_args_render_bare() {
        // `&todo!()` is `&!` — no coercion under a reference (E0308); the bare
        // `todo!()` coerces to any expected `&T`.
        let invoke = SorobanExpr::InvokeContract {
            address: boxed(SorobanExpr::UnknownVal),
            function: boxed(SorobanExpr::SymbolLiteral("deposit".into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&invoke)));
        assert!(out.contains("(todo ! (\"unknown value\") , & symbol_short ! (\"deposit\")"));
        let sha = SorobanExpr::CryptoSha256(boxed(SorobanExpr::UnknownVal));
        assert_eq!(
            collapse(&s(generate_expr(&sha))),
            "env . crypto () . sha256 (todo ! (\"unknown value\"))"
        );
        // Non-`!` args keep their reference.
        let sha_ok = SorobanExpr::CryptoSha256(boxed(SorobanExpr::Param("data".into())));
        assert_eq!(
            collapse(&s(generate_expr(&sha_ok))),
            "env . crypto () . sha256 (& data)"
        );
    }

    #[test]
    fn storage_set_never_value_pins_val_and_renders_bare() {
        // `set<K, V>` infers V from its argument; a `!` value renders bare and
        // pins `V = Val` (E0277 `Val: TryFromVal<Env, !>` otherwise).
        let set = SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: boxed(SorobanExpr::EnumConstruct {
                type_name: "DataKey".into(),
                variant: "Admin".into(),
                fields: vec![],
            }),
            value: boxed(SorobanExpr::UnknownVal),
        };
        let out = collapse(&s(generate_expr(&set)));
        assert!(
            out.contains("set :: < _ , soroban_sdk :: Val > (& DataKey :: Admin , todo ! (\"unknown value\"))"),
            "got: {out}"
        );
        // Both sides intact → exact legacy tokens (snapshot-stable).
        let clean = SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: boxed(SorobanExpr::SymbolLiteral("K".into())),
            value: boxed(SorobanExpr::Param("v".into())),
        };
        let out = collapse(&s(generate_expr(&clean)));
        assert!(
            out.contains("set (& symbol_short ! (\"K\") , & v)"),
            "got: {out}"
        );
    }

    #[test]
    fn an_as_cast_is_parenthesized_where_something_follows_it() {
        // Issue #68: `&x as u128` casts the reference and `x as i128.m()`
        // does not parse.
        let cast = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::Param("x".into())),
            target_type: "u128".into(),
        };
        assert_eq!(collapse(&s(ref_arg(&cast))), "& (x as u128)");
        let call = SorobanExpr::MethodCall {
            object: boxed(cast.clone()),
            method: "to_xdr".into(),
            args: vec![],
        };
        assert_eq!(
            collapse(&s(generate_expr(&call))),
            "(x as u128) . to_xdr (& env)"
        );
        // A read annotated with its type is not a cast.
        let read = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: boxed(SorobanExpr::Param("k".into())),
                unwrap: true,
                on_missing: None,
            }),
            target_type: "u128".into(),
        };
        assert!(!collapse(&s(ref_arg(&read))).starts_with("& ("));
    }

    #[test]
    fn storage_never_keys_render_bare_with_val_pin() {
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Temporary,
            key: boxed(SorobanExpr::UnknownVal),
            unwrap: false,
            on_missing: None,
        };
        let out = collapse(&s(generate_expr(&get)));
        assert!(
            out.contains("get :: < soroban_sdk :: Val , _ > (todo ! (\"unknown value\"))"),
            "got: {out}"
        );
        let has = SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: boxed(SorobanExpr::UnknownVal),
        };
        let out = collapse(&s(generate_expr(&has)));
        assert!(
            out.contains("has :: < soroban_sdk :: Val > (todo ! (\"unknown value\"))"),
            "got: {out}"
        );
        // The typed-get turbofish vehicle keeps its value type and pins K.
        let cast = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::StorageGet {
                storage_type: StorageType::Temporary,
                key: boxed(SorobanExpr::UnknownVal),
                unwrap: false,
                on_missing: None,
            }),
            target_type: "Val".into(),
        };
        let out = collapse(&s(generate_expr(&cast)));
        assert!(
            out.contains("get :: < soroban_sdk :: Val , Val > (todo ! (\"unknown value\"))"),
            "got: {out}"
        );
        // Intact keys keep the legacy tokens.
        let clean = SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: boxed(SorobanExpr::Param("k".into())),
        };
        assert_eq!(
            collapse(&s(generate_expr(&clean))),
            "env . storage () . persistent () . has (& k)"
        );
    }

    #[test]
    fn bytes_append_chain_renders_as_accumulator_block() {
        // `Bytes::new(&env).append(keccak(a)).append(b.to_xdr(&env))` — the
        // SDK's `append` is `&mut self → ()`, so the chain form can never
        // compile; it re-renders as a mutable-accumulator block. A Hash<32>
        // digest arg coerces via the SDK's own `Bytes::from(h.to_bytes())`.
        let chain = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::MethodCall {
                object: boxed(SorobanExpr::CollectionNew("Bytes".into())),
                method: "append".into(),
                args: vec![SorobanExpr::CryptoKeccak256(boxed(SorobanExpr::Param(
                    "tld".into(),
                )))],
            }),
            method: "append".into(),
            args: vec![SorobanExpr::MethodCall {
                object: boxed(SorobanExpr::Param("token".into())),
                method: "to_xdr".into(),
                args: vec![],
            }],
        };
        let out = collapse(&s(generate_expr(&chain)));
        assert!(
            out.contains("let mut bytes_acc = Bytes :: new (& env)"),
            "got: {out}"
        );
        assert!(
            out.contains(
                "bytes_acc . append (& Bytes :: from (env . crypto () . keccak256 (& tld) . to_bytes ()))"
            ),
            "hash arg should coerce via Bytes::from(h.to_bytes()): {out}"
        );
        assert!(
            out.contains("bytes_acc . append (& token . to_xdr (& env))"),
            "Bytes-typed arg passes by reference: {out}"
        );
        assert!(out.ends_with("bytes_acc }"), "got: {out}");
        // A single-link chain gets the same treatment (its value is used —
        // `append` returning `()` would break the consumer).
        let single = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::CollectionNew("Bytes".into())),
            method: "append".into(),
            args: vec![SorobanExpr::UnknownVal],
        };
        let out = collapse(&s(generate_expr(&single)));
        assert!(
            out.contains("bytes_acc . append (todo ! (\"unknown value\"))"),
            "never arg renders bare: {out}"
        );
        // A receiver-typed append on a local is a REAL mutating statement —
        // kept as one, its argument by reference (`append(&mut self, &Self)`).
        let local_append = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::NamedLocal("salt".into())),
            method: "append".into(),
            args: vec![SorobanExpr::Param("x".into())],
        };
        let out = collapse(&s(generate_expr(&local_append)));
        assert_eq!(out, "salt . append (& x)");
    }

    /// The `vec_slice` / `bytes_slice` host functions' `start, end` is the
    /// SDK's one range argument (issue #66): `b.slice(1, n)` does not compile.
    #[test]
    fn a_two_argument_slice_renders_as_a_range() {
        let slice = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::Param("b".into())),
            method: "slice".into(),
            args: vec![
                SorobanExpr::U32Literal(1),
                SorobanExpr::Add(
                    boxed(SorobanExpr::Param("n".into())),
                    boxed(SorobanExpr::U32Literal(1)),
                ),
            ],
        };
        let out = collapse(&s(generate_expr(&slice)));
        assert_eq!(out, "b . slice (1 .. (n + 1))");
    }

    /// A functional push chain on a fresh `Vec` is a block with a mutable
    /// accumulator (the SDK's `push_*` return `()`); on a local it is left
    /// as it was (issue #73). A `Map` chain is a `Map<_, Val>` accumulator
    /// (issue #66).
    #[test]
    fn a_fresh_vec_chain_whose_first_push_is_a_hole_is_the_hole() {
        let push = |object, arg| SorobanExpr::MethodCall {
            object: boxed(object),
            method: "push_back".into(),
            args: vec![arg],
        };
        let fresh = || SorobanExpr::CollectionNew("Vec".into());
        let holed = {
            cov_mark::check!(fresh_vec_chain_from_a_hole_is_the_hole);
            collapse(&s(generate_expr(&push(fresh(), SorobanExpr::UnknownVal))))
        };
        assert_eq!(holed, "todo ! (\"unknown value\")");
        // Pushing a parameter first is unobservable: still the hole.
        let after_param = collapse(&s(generate_expr(&push(
            push(fresh(), SorobanExpr::Param("a".into())),
            SorobanExpr::UnknownVal,
        ))));
        assert_eq!(after_param, "todo ! (\"unknown value\")");
        // A first push with an effect (a contract call) runs before the
        // hole, so the chain is kept.
        let call = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::Param("token".into())),
            method: "balance".into(),
            args: vec![],
        };
        let kept = collapse(&s(generate_expr(&push(
            push(fresh(), call),
            SorobanExpr::UnknownVal,
        ))));
        assert!(
            kept.contains("vec_acc . push_back (token . balance ())"),
            "{kept}"
        );
    }

    #[test]
    fn fresh_vec_push_chain_renders_as_an_accumulator() {
        let push = |object, method: &str, x: &str| SorobanExpr::MethodCall {
            object: boxed(object),
            method: method.into(),
            args: vec![SorobanExpr::Param(x.into())],
        };
        let chain = push(
            push(SorobanExpr::CollectionNew("Vec".into()), "push_back", "a"),
            "push_front",
            "b",
        );
        let len = SorobanExpr::MethodCall {
            object: boxed(chain),
            method: "len".into(),
            args: vec![],
        };
        let out = collapse(&s(generate_expr(&len)));
        assert_eq!(
            out,
            "{ let mut vec_acc = Vec :: new (& env) ; vec_acc . push_back (a) ; vec_acc . push_front (b) ; vec_acc } . len ()"
        );
        // An argument naming `vec_acc` keeps reading its own value: the
        // accumulator takes a name the arguments do not use.
        let collide = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::CollectionNew("Vec".into())),
            method: "push_back".into(),
            args: vec![SorobanExpr::MethodCall {
                object: boxed(SorobanExpr::Param("vec_acc".into())),
                method: "len".into(),
                args: vec![],
            }],
        };
        assert_eq!(
            collapse(&s(generate_expr(&collide))),
            "{ let mut vec_acc_1 = Vec :: new (& env) ; vec_acc_1 . push_back (vec_acc . len ()) ; vec_acc_1 }"
        );
        let local = push(SorobanExpr::NamedLocal("v".into()), "push_back", "a");
        assert_eq!(collapse(&s(generate_expr(&local))), "v . push_back (a)");
        let map = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::CollectionNew("Map".into())),
            method: "set".into(),
            args: vec![
                SorobanExpr::Param("k".into()),
                SorobanExpr::Param("x".into()),
            ],
        };
        assert_eq!(
            collapse(&s(generate_expr(&map))),
            "{ let mut map_acc : Map < _ , _ > = Map :: new (& env) ; map_acc . set (k , x) ; map_acc }"
        );
        // A second value may be of another type.
        let two = SorobanExpr::MethodCall {
            object: boxed(map),
            method: "set".into(),
            args: vec![
                SorobanExpr::Param("l".into()),
                SorobanExpr::Param("y".into()),
            ],
        };
        assert!(
            collapse(&s(generate_expr(&two)))
                .contains("map_acc . set (l , IntoVal :: < _ , Val > :: into_val (& (y) , & env))")
        );
    }

    /// The value of a `set` on a local, bound by a `let`, is the host's
    /// modified copy: a mutated clone, the local unchanged. A discarded
    /// `set` on a local stays as it was, and a query on such a value is a
    /// hole: whether the code changed the local in place is not decided
    /// there (issue #66).
    #[test]
    fn a_bound_collection_mutator_is_a_mutated_clone() {
        let set = |object| SorobanExpr::MethodCall {
            object: boxed(object),
            method: "set".into(),
            args: vec![
                SorobanExpr::Param("k".into()),
                SorobanExpr::Param("x".into()),
            ],
        };
        let bound = SorobanStmt::Let {
            name: "m2".into(),
            mutable: false,
            value: set(SorobanExpr::NamedLocal("m".into())),
        };
        assert_eq!(
            collapse(&s(generate_stmt(&bound))),
            "let m2 = { let mut acc = m . clone () ; acc . set (k , x) ; acc } ;"
        );
        let returned = SorobanStmt::Return(Some(set(set(SorobanExpr::Param("m".into())))));
        assert_eq!(
            collapse(&s(generate_stmt(&returned))),
            "return { let mut acc = m . clone () ; acc . set (k , x) ; acc . set (k , x) ; acc } ;"
        );
        let discarded = SorobanStmt::Expr(set(SorobanExpr::NamedLocal("m".into())));
        assert_eq!(collapse(&s(generate_stmt(&discarded))), "m . set (k , x) ;");
        let read = SorobanExpr::MethodCall {
            object: boxed(set(SorobanExpr::NamedLocal("m".into()))),
            method: "len".into(),
            args: vec![],
        };
        assert_eq!(
            collapse(&s(generate_expr(&read))),
            "todo ! (\"unknown value\")"
        );
    }

    #[test]
    fn to_xdr_appends_env_argument() {
        let e = SorobanExpr::MethodCall {
            object: boxed(SorobanExpr::Param("token".into())),
            method: "to_xdr".into(),
            args: vec![],
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "token . to_xdr (& env)");
    }

    // ----- Fallbacks -----

    #[test]
    fn raw_host_call_valid_idents_emits_method() {
        let e = SorobanExpr::RawHostCall {
            module: "Ctx".into(),
            function: "do_thing".into(),
            args: vec![SorobanExpr::U32Literal(7)],
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . ctx () . do_thing (7)"));
    }

    #[test]
    fn raw_host_call_invalid_falls_back_to_todo() {
        let e = SorobanExpr::RawHostCall {
            module: "0bad".into(),
            function: "f".into(),
            args: vec![],
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("todo ! ("), "got: {out}");
    }

    #[test]
    fn unknown_val_emits_todo() {
        let out = collapse(&s(generate_expr(&SorobanExpr::UnknownVal)));
        assert!(out.contains("todo ! (\"unknown value\")"));
    }

    #[test]
    fn val_convert_pass_through() {
        let e = SorobanExpr::ValConvert {
            value: boxed(SorobanExpr::U64Literal(7)),
            target_type: "u64".into(),
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "7");
    }

    /// `x as T < n` is the start of generic arguments to Rust, and `-x as T`
    /// negates before the cast (PR #312 review).
    #[test]
    fn a_cast_operand_is_in_parentheses_where_it_reads_otherwise() {
        cov_mark::check!(cast_before_less_than_in_parentheses);
        let n = || SorobanExpr::Param("n".into());
        let m = || boxed(SorobanExpr::Param("m".into()));
        let cast = || {
            boxed(SorobanExpr::CastAs {
                value: boxed(n()),
                target_type: "u32".into(),
            })
        };
        let text = |e: SorobanExpr| collapse(&s(generate_expr(&e)));
        let compare = |e: SorobanExpr| {
            let t = text(e);
            t.strip_prefix('(')
                .and_then(|t| t.strip_suffix(')'))
                .map_or(t.clone(), String::from)
        };
        assert_eq!(compare(SorobanExpr::Lt(cast(), m())), "(n as u32) < m");
        let sum = SorobanExpr::Add(m(), cast());
        assert_eq!(
            compare(SorobanExpr::Lt(boxed(sum), m())),
            "(m + n as u32) < m"
        );
        assert_eq!(compare(SorobanExpr::Gt(cast(), m())), "n as u32 > m");
        assert_eq!(
            compare(SorobanExpr::Sub(boxed(SorobanExpr::I64Literal(0)), cast())),
            "- (n as u32)"
        );
    }

    /// Nothing else types the elements of a list only `0`s are put in.
    #[test]
    fn a_wide_literal_put_in_a_list_says_its_type() {
        cov_mark::check!(wide_literal_in_a_list_typed);
        let push = |a: SorobanExpr| {
            collapse(&s(generate_expr(&SorobanExpr::MethodCall {
                object: boxed(SorobanExpr::NamedLocal("v".into())),
                method: "push_back".into(),
                args: vec![a],
            })))
        };
        assert_eq!(push(SorobanExpr::U128Literal(0)), "v . push_back (0u128)");
        assert_eq!(
            push(SorobanExpr::I128Literal(-1)),
            "v . push_back (- 1i128)"
        );
        assert_eq!(push(SorobanExpr::U32Literal(3)), "v . push_back (3)");
    }

    #[test]
    fn cast_as_valid_type() {
        let e = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::Param("n".into())),
            target_type: "i64".into(),
        };
        assert_eq!(collapse(&s(generate_expr(&e))), "n as i64");
    }

    #[test]
    fn cast_as_invalid_type_emits_compile_error() {
        let e = SorobanExpr::CastAs {
            value: boxed(SorobanExpr::Param("n".into())),
            target_type: "not a type".into(),
        };
        let out = collapse(&s(generate_expr(&e)));
        // The emitted Rust must contain a compile_error! so the failure is
        // visible at compile time of the decompiled output rather than as a
        // silent miscast to a sanitised identifier.
        assert!(
            out.contains("compile_error !"),
            "expected compile_error fallback, got: {out}"
        );
        assert!(
            out.contains("not a type"),
            "expected target_type in error message, got: {out}"
        );
    }
}

#[cfg(test)]
mod generate_stmt_tests {
    use super::*;

    fn s(t: TokenStream) -> String {
        t.to_string()
    }
    fn collapse(s: &str) -> String {
        s.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn expr_stmt_has_semicolon() {
        let stmt = SorobanStmt::Expr(SorobanExpr::U32Literal(7));
        assert_eq!(collapse(&s(generate_stmt(&stmt))), "7 ;");
    }

    #[test]
    fn let_immutable_and_mutable() {
        let im = SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value: SorobanExpr::U32Literal(1),
        };
        assert_eq!(collapse(&s(generate_stmt(&im))), "let x = 1 ;");

        let mu = SorobanStmt::Let {
            name: "y".into(),
            mutable: true,
            value: SorobanExpr::U32Literal(2),
        };
        assert_eq!(collapse(&s(generate_stmt(&mu))), "let mut y = 2 ;");
    }

    #[test]
    fn deferred_let_has_no_initializer() {
        let d = SorobanStmt::Let {
            name: "z".into(),
            mutable: true,
            value: SorobanExpr::Deferred,
        };
        assert_eq!(collapse(&s(generate_stmt(&d))), "let mut z ;");
        // Anywhere but a whole `let` initializer it is not a known value.
        assert_eq!(
            collapse(&s(generate_expr(&SorobanExpr::Deferred))),
            "todo ! (\"unknown value\")"
        );
    }

    #[test]
    fn assign_stmt() {
        let stmt = SorobanStmt::Assign {
            target: "x".into(),
            value: SorobanExpr::U32Literal(3),
        };
        assert_eq!(collapse(&s(generate_stmt(&stmt))), "x = 3 ;");
    }

    #[test]
    fn return_with_and_without_value() {
        let r = SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)));
        assert_eq!(collapse(&s(generate_stmt(&r))), "return 7 ;");
        let r = SorobanStmt::Return(None);
        assert_eq!(collapse(&s(generate_stmt(&r))), "return ;");
    }

    #[test]
    fn if_with_and_without_else() {
        let no_else = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))],
            else_body: vec![],
        };
        let out = collapse(&s(generate_stmt(&no_else)));
        assert_eq!(out, "if true { 1 ; }");

        let with_else = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(false),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))],
            else_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(2))],
        };
        let out = collapse(&s(generate_stmt(&with_else)));
        assert_eq!(out, "if false { 1 ; } else { 2 ; }");
    }

    #[test]
    fn match_with_literal_arms_uses_match() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("n".into()),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(10))],
                },
                MatchArm {
                    pattern: MatchPattern::Wildcard,
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(20))],
                },
            ],
        };
        let out = collapse(&s(generate_stmt(&stmt)));
        assert!(out.starts_with("match n {"), "got: {out}");
        assert!(out.contains("0 => { 10 ; }"));
        assert!(out.contains("_ => { 20 ; }"));
    }

    #[test]
    fn match_with_only_unit_enum_variants_uses_if_else_chain() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("k".into()),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "DK".into(),
                        variant: "A".into(),
                        bindings: vec![],
                    },
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))],
                },
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "DK".into(),
                        variant: "B".into(),
                        bindings: vec![],
                    },
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(2))],
                },
            ],
        };
        let out = collapse(&s(generate_stmt(&stmt)));
        // Unit-only arms are collapsed into an if/else if chain.
        assert!(out.contains("if k == DK :: A"), "got: {out}");
        assert!(out.contains("else if k == DK :: B"), "got: {out}");
    }

    #[test]
    fn loop_block_break_continue_comment() {
        let loop_stmt = SorobanStmt::Loop {
            body: vec![SorobanStmt::Break],
        };
        let out = collapse(&s(generate_stmt(&loop_stmt)));
        assert!(out.contains("loop { break ; }"), "got: {out}");

        let block = SorobanStmt::Block(vec![SorobanStmt::Continue]);
        assert!(collapse(&s(generate_stmt(&block))).contains("continue ;"));

        assert_eq!(collapse(&s(generate_stmt(&SorobanStmt::Break))), "break ;");
        assert_eq!(
            collapse(&s(generate_stmt(&SorobanStmt::Continue))),
            "continue ;"
        );

        // Comments don't survive TokenStream parsing (proc_macro2 strips them);
        // codegen falls back to empty. Asserts the no-panic contract.
        let c = SorobanStmt::Comment("hi".into());
        assert_eq!(collapse(&s(generate_stmt(&c))), "");
    }

    // ----- Tail variants -----

    #[test]
    fn stmt_tail_strips_trailing_semicolon() {
        let e = SorobanStmt::Expr(SorobanExpr::U32Literal(7));
        let out = collapse(&s(generate_stmt_tail(&e)));
        assert_eq!(out, "7");
    }

    #[test]
    fn stmt_tail_return_drops_keyword() {
        let r = SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)));
        let out = collapse(&s(generate_stmt_tail(&r)));
        assert_eq!(out, "7");
        let r = SorobanStmt::Return(None);
        assert_eq!(collapse(&s(generate_stmt_tail(&r))), "");
    }

    #[test]
    fn stmts_with_tail_keeps_only_last_as_tail() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::U32Literal(1),
            },
            SorobanStmt::Expr(SorobanExpr::Add(
                Box::new(SorobanExpr::NamedLocal("x".into())),
                Box::new(SorobanExpr::U32Literal(2)),
            )),
        ];
        let tokens = generate_stmts_with_tail(&stmts);
        let joined: String = tokens.iter().map(|t| t.to_string()).collect();
        let out = joined.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(out.contains("let x = 1 ;"), "got: {out}");
        assert!(out.ends_with("x + 2"), "got: {out}");
    }

    #[test]
    fn stmts_with_tail_empty_returns_empty() {
        let tokens = generate_stmts_with_tail(&[]);
        assert!(tokens.is_empty());
    }

    #[test]
    fn stmt_result_wrapped_wraps_naked_return() {
        // Naked Return(Expr) gets wrapped as Ok(Expr) in result-returning fns.
        let stmt = SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("return Ok (7) ;"), "got: {out}");
    }

    #[test]
    fn stmt_result_wrapped_typed_error_becomes_err() {
        let stmt = SorobanStmt::Return(Some(SorobanExpr::ContractError {
            error_code: 1,
            error_type: Some("Error".into()),
            variant_name: Some("Bad".into()),
        }));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("return Err (Error :: Bad) ;"), "got: {out}");
    }

    // -------- generate_stmt_tail with control flow --------

    #[test]
    fn stmt_tail_if_recurses_with_tail_form() {
        let stmt = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))],
            else_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(2))],
        };
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        // No trailing `;` on the tail expressions.
        assert_eq!(out, "if true { 1 } else { 2 }");
    }

    #[test]
    fn stmt_tail_if_no_else() {
        let stmt = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(7))],
            else_body: vec![],
        };
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        assert_eq!(out, "if true { 7 }");
    }

    #[test]
    fn stmt_tail_match_literal_keeps_match_form() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("n".into()),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(10))],
                },
                MatchArm {
                    pattern: MatchPattern::Wildcard,
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(20))],
                },
            ],
        };
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        // Tail form: no `;` on the inner expressions.
        assert!(out.starts_with("match n {"), "got: {out}");
        assert!(out.contains("0 => { 10 }"));
        assert!(out.contains("_ => { 20 }"));
    }

    #[test]
    fn stmt_tail_match_unit_enum_collapses_to_if_else_chain() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("k".into()),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "DK".into(),
                        variant: "A".into(),
                        bindings: vec![],
                    },
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))],
                },
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "DK".into(),
                        variant: "B".into(),
                        bindings: vec![],
                    },
                    body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(2))],
                },
            ],
        };
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        assert!(out.contains("if k == DK :: A"));
        assert!(out.contains("else if k == DK :: B"));
    }

    #[test]
    fn stmt_tail_loop_uses_standard_stmt_form() {
        let stmt = SorobanStmt::Loop {
            body: vec![SorobanStmt::Break],
        };
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        assert!(out.contains("loop { break ; }"));
    }

    #[test]
    fn stmt_tail_block_recurses_with_tail() {
        let stmt = SorobanStmt::Block(vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::U32Literal(1),
            },
            SorobanStmt::Expr(SorobanExpr::NamedLocal("x".into())),
        ]);
        let out = collapse(&s(generate_stmt_tail(&stmt)));
        // Block's last stmt is tail (no `;`).
        assert!(out.contains("let x = 1 ;"));
        assert!(out.ends_with("x }"), "got: {out}");
    }

    #[test]
    fn stmt_tail_other_delegates_to_generate_stmt() {
        // A Comment is delegated to generate_stmt (which emits the parsed comment text or empty).
        let stmt = SorobanStmt::Comment("hi".into());
        assert_eq!(collapse(&s(generate_stmt_tail(&stmt))), "");
    }

    // -------- generate_stmt_result_wrapped with control flow --------

    #[test]
    fn stmt_result_wrapped_void_return_is_ok_unit() {
        let stmt = SorobanStmt::Return(Some(SorobanExpr::Void));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        // An early `return ();` does not compile in a `Result` function.
        assert_eq!(out, "return Ok (()) ;");
    }

    #[test]
    fn stmt_result_wrapped_panic_passes_through() {
        let stmt = SorobanStmt::Return(Some(SorobanExpr::Panic));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert_eq!(out, "return panic ! () ;");
    }

    #[test]
    fn stmt_result_wrapped_if_propagates_wrapping_into_branches() {
        let stmt = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(1)))],
            else_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(2)))],
        };
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        // Both arms wrap their returns in Ok().
        assert!(out.contains("return Ok (1) ;"), "got: {out}");
        assert!(out.contains("return Ok (2) ;"), "got: {out}");
    }

    #[test]
    fn stmt_result_wrapped_if_no_else() {
        let stmt = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(false),
            then_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(1)))],
            else_body: vec![],
        };
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("return Ok (1) ;"));
        assert!(!out.contains("else"), "stray else: {out}");
    }

    #[test]
    fn stmt_result_wrapped_match_unit_enum_collapses_to_chain() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("k".into()),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "K".into(),
                        variant: "A".into(),
                        bindings: vec![],
                    },
                    body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(1)))],
                },
                MatchArm {
                    pattern: MatchPattern::Wildcard,
                    body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(2)))],
                },
            ],
        };
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("if k == K :: A"), "got: {out}");
        assert!(out.contains("Ok (1)"));
        assert!(out.contains("Ok (2)"));
    }

    #[test]
    fn stmt_result_wrapped_match_with_literal_keeps_match_form() {
        let stmt = SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("n".into()),
            arms: vec![MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(99)))],
            }],
        };
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("match n {"), "got: {out}");
        assert!(out.contains("Ok (99)"));
    }

    #[test]
    fn stmt_result_wrapped_loop_body_returns_get_wrapped() {
        let stmt = SorobanStmt::Loop {
            body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)))],
        };
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("loop {"), "got: {out}");
        assert!(out.contains("return Ok (7) ;"), "got: {out}");
    }

    #[test]
    fn stmt_result_wrapped_block_recurses() {
        let stmt = SorobanStmt::Block(vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(5)))]);
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("{ return Ok (5) ; }"), "got: {out}");
    }

    #[test]
    fn stmt_result_wrapped_panic_with_error_becomes_err() {
        // PanicWithError(ContractError with type+variant) in a Result-returning fn
        // converts back to `return Err(variant);`.
        let stmt = SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
            SorobanExpr::ContractError {
                error_code: 1,
                error_type: Some("E".into()),
                variant_name: Some("Bad".into()),
            },
        )));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert_eq!(out, "return Err (E :: Bad) ;");
    }

    #[test]
    fn stmt_result_wrapped_panic_with_error_untyped_stays_as_call() {
        // Untyped (raw code) PanicWithError stays as a statement, not Err.
        let stmt = SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
            SorobanExpr::ErrorFromCode(Box::new(SorobanExpr::U32Literal(5))),
        )));
        let out = collapse(&s(generate_stmt_result_wrapped(&stmt)));
        assert!(out.contains("panic_with_error !"), "got: {out}");
        assert!(
            !out.contains("return Err"),
            "should not wrap raw codes: {out}"
        );
    }

    // -------- generate_stmts_with_tail_result_wrapped --------

    fn render_stmts_with_tail_result_wrapped(stmts: &[SorobanStmt]) -> String {
        let toks = generate_stmts_with_tail_result_wrapped(stmts);
        let joined: String = toks.iter().map(|t| t.to_string()).collect();
        joined.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn stmts_with_tail_result_wrapped_empty_returns_empty() {
        assert!(generate_stmts_with_tail_result_wrapped(&[]).is_empty());
    }

    #[test]
    fn stmts_with_tail_result_wrapped_wraps_only_last_return() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::U32Literal(1),
            },
            SorobanStmt::Return(Some(SorobanExpr::NamedLocal("x".into()))),
        ];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert!(out.contains("let x = 1 ;"));
        assert!(out.ends_with("Ok (x)"), "got: {out}");
    }

    #[test]
    fn stmts_with_tail_result_wrapped_typed_error_tail() {
        let stmts = vec![SorobanStmt::Return(Some(SorobanExpr::ContractError {
            error_code: 1,
            error_type: Some("E".into()),
            variant_name: Some("X".into()),
        }))];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert_eq!(out, "Err (E :: X)");
    }

    #[test]
    fn stmts_with_tail_result_wrapped_void_return_empty() {
        let stmts = vec![SorobanStmt::Return(None)];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert_eq!(out, "");
    }

    /// PR #309 review: `Ok(if a == b { E::Other } else { () })` does not
    /// compile.
    #[test]
    fn a_returned_pick_of_an_error_is_written_per_side() {
        cov_mark::check!(returned_pick_of_an_error_written_per_side);
        let error = || SorobanExpr::ContractError {
            error_type: Some("E".into()),
            error_code: 2,
            variant_name: Some("Other".into()),
        };
        let pick = |then_val: SorobanExpr, else_val: SorobanExpr| {
            SorobanStmt::Return(Some(SorobanExpr::Select {
                cond: Box::new(SorobanExpr::Param("c".into())),
                then_val: Box::new(then_val),
                else_val: Box::new(else_val),
            }))
        };
        let unit = pick(error(), SorobanExpr::Void);
        assert_eq!(
            collapse(&s(generate_stmt_tail_result_wrapped(&unit))),
            "if c { Err (E :: Other) } else { Ok (()) }"
        );
        assert_eq!(
            collapse(&s(generate_stmt_result_wrapped(&unit))),
            "return if c { Err (E :: Other) } else { Ok (()) } ;"
        );
        let value = pick(SorobanExpr::U32Literal(5), error());
        assert_eq!(
            collapse(&s(generate_stmt_tail_result_wrapped(&value))),
            "if c { Ok (5) } else { Err (E :: Other) }"
        );
        // No error on either side: one value, as before.
        let plain = pick(SorobanExpr::U32Literal(5), SorobanExpr::U32Literal(6));
        let plain = collapse(&s(generate_stmt_tail_result_wrapped(&plain)));
        assert!(
            plain.starts_with("Ok (") && plain.matches("Ok").count() == 1,
            "{plain}"
        );
    }

    #[test]
    fn stmts_with_tail_result_wrapped_panic_with_error_tail() {
        // tail-position PanicWithError(typed) → Err(...) without trailing semicolon.
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
            SorobanExpr::ContractError {
                error_code: 1,
                error_type: Some("E".into()),
                variant_name: Some("X".into()),
            },
        )))];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert_eq!(out, "Err (E :: X)");
    }

    #[test]
    fn stmts_with_tail_result_wrapped_if_propagates_into_branches() {
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(1)))],
            else_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(2)))],
        }];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        // Tail context: both branches wrap returns as tail expressions.
        assert!(out.contains("Ok (1)"));
        assert!(out.contains("Ok (2)"));
        assert!(out.contains("if true"));
    }

    #[test]
    fn stmts_with_tail_result_wrapped_match_literal_keeps_match() {
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::Param("n".into()),
            arms: vec![MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)))],
            }],
        }];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert!(out.starts_with("match n {"));
        assert!(out.contains("Ok (7)"));
    }

    #[test]
    fn stmts_with_tail_result_wrapped_loop_uses_standard_form() {
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::Break],
        }];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        assert!(out.contains("loop { break ; }"));
    }

    #[test]
    fn stmts_with_tail_result_wrapped_block_recurses() {
        let stmts = vec![SorobanStmt::Block(vec![SorobanStmt::Return(Some(
            SorobanExpr::U32Literal(7),
        ))])];
        let out = render_stmts_with_tail_result_wrapped(&stmts);
        // Block in tail position recurses; inner Return tail-wraps as Ok(7).
        assert!(out.contains("Ok (7)"), "got: {out}");
    }

    // -------- Misc smaller branches in generate_expr_base --------

    #[test]
    fn invoke_contract_multi_args_each_into_val() {
        let e = SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("a".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("f".into())),
            args: vec![
                SorobanExpr::Param("x".into()),
                SorobanExpr::Param("y".into()),
            ],
            return_type: Some("u64".into()),
            site: crate::ir::CallSite::NONE,
        };
        let out = collapse(&s(generate_expr(&e)));
        // Both args go through .into_val(&env).
        assert!(
            out.contains("x . into_val (& env)") && out.contains("y . into_val (& env)"),
            "got: {out}"
        );
    }

    #[test]
    fn raw_host_call_no_args_emits_no_paren_arg_list() {
        let e = SorobanExpr::RawHostCall {
            module: "Ctx".into(),
            function: "f".into(),
            args: vec![],
        };
        let out = collapse(&s(generate_expr(&e)));
        // Should be `env.ctx().f()` without an arg list.
        assert_eq!(out, "env . ctx () . f ()");
    }

    #[test]
    fn publish_event_multiple_topics_emits_tuple() {
        let e = SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![
                SorobanExpr::SymbolLiteral("a".into()),
                SorobanExpr::SymbolLiteral("b".into()),
            ],
            data: Box::new(SorobanExpr::U64Literal(7)),
        };
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("env . events () . publish"));
        assert!(out.contains("symbol_short ! (\"a\")"));
        assert!(out.contains("symbol_short ! (\"b\")"));
    }

    #[test]
    fn val_tag_check_renders_get_tag_and_named_tag() {
        // `arg.get_tag() != Tag::VecObject` — a recovered tag guard (issue #4).
        let e = SorobanExpr::Ne(
            Box::new(SorobanExpr::ValTag(Box::new(SorobanExpr::Param(
                "arg".into(),
            )))),
            Box::new(SorobanExpr::ValTagName("VecObject".into())),
        );
        let out = collapse(&s(generate_expr(&e)));
        assert!(out.contains("arg . get_tag ()"), "got: {out}");
        assert!(out.contains("Tag :: VecObject"), "got: {out}");
        assert!(out.contains("!="), "got: {out}");
        assert!(!out.contains("todo !"), "got: {out}");
    }

    #[test]
    fn on_missing_renders_ok_or_for_errors_and_unwrap_or_for_defaults() {
        // The fallible-get recovery stores a ContractError → `.ok_or(err)`;
        // the defaulting-getter recovery stores the default → `.unwrap_or(d)`.
        let get = |miss: SorobanExpr| SorobanExpr::StorageGet {
            storage_type: crate::ir::soroban_ir::StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("K".to_string())),
            unwrap: false,
            on_missing: Some(Box::new(miss)),
        };
        let err_out = generate_expr(&get(SorobanExpr::ContractError {
            error_code: 7,
            error_type: Some("Error".to_string()),
            variant_name: Some("Missing".to_string()),
        }))
        .to_string();
        assert!(err_out.contains("ok_or"), "got: {err_out}");
        assert!(!err_out.contains("unwrap_or"), "got: {err_out}");

        let default_out = generate_expr(&get(SorobanExpr::U128Literal(0))).to_string();
        assert!(default_out.contains("unwrap_or"), "got: {default_out}");
        assert!(!default_out.contains("ok_or"), "got: {default_out}");

        // The turbofish vehicle keeps the same split.
        let cast = SorobanExpr::CastAs {
            value: Box::new(get(SorobanExpr::U128Literal(0))),
            target_type: "u128".to_string(),
        };
        let cast_out = generate_expr(&cast).to_string();
        assert!(
            cast_out.contains("get :: < _ , u128 >") && cast_out.contains("unwrap_or"),
            "got: {cast_out}"
        );
    }
    /// A wasm `select` renders as the conditional it computes, in parentheses
    /// wherever it is an operand, and as one hole when its condition is lost.
    #[test]
    fn a_select_renders_as_a_conditional_value() {
        let sel = |cond: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(cond),
            then_val: Box::new(SorobanExpr::Param("a".into())),
            else_val: Box::new(SorobanExpr::Param("b".into())),
        };
        let flag = || SorobanExpr::Param("flag".into());
        assert_eq!(
            generate_expr_prec(&sel(flag()), 0, false).to_string(),
            "if flag { a } else { b }"
        );
        let sum = SorobanExpr::Add(Box::new(sel(flag())), Box::new(SorobanExpr::I64Literal(1)));
        assert_eq!(
            generate_expr_prec(&sum, 0, false).to_string(),
            "(if flag { a } else { b }) + 1"
        );
        assert_eq!(
            generate_expr(&sel(SorobanExpr::UnknownVal)).to_string(),
            "todo ! (\"unknown value\")"
        );
    }

    /// Typed integer constants chosen by a test and stored keep their
    /// type: nothing else types the stored value, and bare they are stored
    /// as an `i32` (PR #283 review's contract, on a `u32` and an `i32`
    /// parameter alike).
    #[test]
    fn stored_constants_chosen_by_a_test_keep_their_type() {
        let sel = |cond: SorobanExpr, a: SorobanExpr, b: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(cond),
            then_val: Box::new(a),
            else_val: Box::new(b),
        };
        let flag = || SorobanExpr::Param("flag".into());
        let other = || SorobanExpr::Param("other".into());
        let set = |value: SorobanExpr| {
            generate_expr(&SorobanExpr::StorageSet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
                value: Box::new(value),
            })
            .to_string()
        };
        let two = sel(
            flag(),
            SorobanExpr::U32Literal(2),
            SorobanExpr::U32Literal(3),
        );
        assert!(
            set(two.clone()).ends_with(", & (if flag { 2u32 } else { 3u32 }))"),
            "got: {}",
            set(two)
        );
        // A chain of choices reads as one, every constant typed; an arm
        // that is no constant is written as it is.
        let chain = sel(
            flag(),
            SorobanExpr::U64Literal(2),
            sel(
                other(),
                SorobanExpr::U64Literal(3),
                SorobanExpr::Param("n".into()),
            ),
        );
        assert!(
            set(chain.clone())
                .ends_with(", & (if flag { 2u64 } else if other { 3u64 } else { n }))"),
            "got: {}",
            set(chain)
        );
        // No typed constant among the arms: the choice is typed by them.
        let plain = sel(
            flag(),
            SorobanExpr::I32Literal(8),
            SorobanExpr::Param("i".into()),
        );
        assert_eq!(typed_choice(&plain).map(|t| t.to_string()), None);
        assert!(
            set(plain.clone()).ends_with(", & (if flag { 8 } else { i }))"),
            "got: {}",
            set(plain)
        );
        // A lost test is still one hole, and the store says so.
        let lost = sel(
            SorobanExpr::UnknownVal,
            SorobanExpr::U32Literal(2),
            SorobanExpr::U32Literal(3),
        );
        assert_eq!(typed_choice(&lost).map(|t| t.to_string()), None);
        assert!(
            set(lost.clone()).contains("set :: < _ , soroban_sdk :: Val >")
                && set(lost.clone()).ends_with("todo ! (\"unknown value\"))"),
            "got: {}",
            set(lost)
        );
    }
}
