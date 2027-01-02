/// Integration tests for the soroban-ret pipeline.
///
/// Smoke tests that the full decompilation pipeline produces correct output
/// for the 18 deliverable fixtures (Levels 1-4): simple arithmetic, basic
/// storage, custom types, events, auth, and cross-contract calls.
use soroban_ret::{DecompileOptions, decompile, decompile_with_options};

// -------------------------------------------------------------------------
// Assertion helpers
//
// `assert!(source.contains("x"))` catches missing content but accepts any
// arrangement. The helpers below enforce ordering and scoping so that
// rearranged or cross-pollinated output (e.g. a body fragment leaking into
// a sibling function) fails the test.
// -------------------------------------------------------------------------

/// Find `needle` in `haystack`; return its end offset on success.
fn find_after(haystack: &str, needle: &str, from: usize) -> Option<usize> {
    haystack[from..].find(needle).map(|rel| from + rel)
}

/// Locate every `needle` (in order) inside `haystack`. Returns (start_offset,
/// end_offset) for the matched span, panicking with a precise diagnostic on
/// the first item that is missing or appears out of order.
#[track_caller]
fn assert_ordered(haystack: &str, label: &str, needles: &[&str]) -> (usize, usize) {
    let mut cursor = 0usize;
    let mut start = None;
    let mut last_seen: Option<&str> = None;
    for &needle in needles {
        match find_after(haystack, needle, cursor) {
            Some(at) => {
                if start.is_none() {
                    start = Some(at);
                }
                cursor = at + needle.len();
                last_seen = Some(needle);
            }
            None => {
                let context = last_seen
                    .map(|p| format!(" (previous match: {p:?})"))
                    .unwrap_or_default();
                panic!(
                    "{label}: expected {needle:?} after previous matches but it was missing\
                     {context}\n\n--- source ---\n{haystack}"
                );
            }
        }
    }
    (start.unwrap_or(0), cursor)
}

/// Assert that each item in `needles` appears within the same function body
/// (the brace-delimited region following `fn_signature`), in the given order.
/// Function body extraction uses a tiny brace counter rather than regex.
#[track_caller]
fn assert_in_fn(source: &str, fn_signature: &str, needles: &[&str]) {
    let sig_pos = source.find(fn_signature).unwrap_or_else(|| {
        panic!("missing fn signature {fn_signature:?}\n--- source ---\n{source}")
    });
    let open = source[sig_pos..]
        .find('{')
        .map(|r| sig_pos + r)
        .unwrap_or_else(|| panic!("no opening brace after {fn_signature:?}"));
    let body_start = open + 1;
    let mut depth = 1i32;
    let mut idx = body_start;
    let bytes = source.as_bytes();
    while idx < bytes.len() && depth > 0 {
        match bytes[idx] {
            b'{' => depth += 1,
            b'}' => depth -= 1,
            _ => {}
        }
        idx += 1;
    }
    assert!(
        depth == 0,
        "unbalanced braces after {fn_signature:?}: {}",
        &source[sig_pos..]
    );
    let body = &source[body_start..idx - 1];
    assert_ordered(body, &format!("fn {fn_signature:?} body"), needles);
}

// -------------------------------------------------------------------------
// Level 1: simple arithmetic + empty contracts
// -------------------------------------------------------------------------

#[test]
fn test_decompile_empty() {
    let wasm = include_bytes!("../../../tests/fixtures/test_empty.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("#![no_std]"), "missing no_std");
    assert!(source.contains("#[contract]"), "missing contract attr");
}

#[test]
fn test_decompile_empty2() {
    let wasm = include_bytes!("../../../tests/fixtures/test_empty2.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("#![no_std]"), "missing no_std");
    assert!(source.contains("#[contract]"), "missing contract attr");
}

#[test]
fn test_decompile_zero() {
    let wasm = include_bytes!("../../../tests/fixtures/test_zero.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("#![no_std]"), "missing no_std");
    assert!(source.contains("#[contract]"), "missing contract attr");
}

#[test]
fn test_decompile_add_u64() {
    // `add` is lifted, not guessed: the sum the bytecode computes (`b + a`),
    // written in the order the parameters are declared.
    cov_mark::check!(two_param_arithmetic_not_guessed);
    cov_mark::check!(param_sum_written_in_declared_order);
    let wasm = include_bytes!("../../../tests/fixtures/test_add_u64.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Top-level order: prelude (no_std), contract attr, impl block, then add fn signature.
    assert_ordered(
        &source,
        "test_add_u64",
        &[
            "#![no_std]",
            "#[contract]",
            "#[contractimpl]",
            "pub fn add",
            "a: u64",
            "b: u64",
            "-> u64",
        ],
    );
    // `a + b` must live inside `pub fn add`, not leak into another fn.
    assert_in_fn(&source, "pub fn add", &["a + b"]);
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
    // `safe_add`/`safe_add_two` must recover the overflow-checked form, NOT the
    // unsafe `Ok(a + b)` (which traps on overflow under `overflow-checks`).
    assert!(
        source.contains("checked_add") && source.contains(".ok_or("),
        "safe_add not recovered to checked_add().ok_or(): {source}"
    );
    assert!(
        !source.contains("Ok(a + b)"),
        "checked_add collapsed to unsafe Ok(a + b)"
    );
    // Per-function error scoping: the UDT-typed `safe_add_two` renders its enum.
    assert!(
        source.contains("MyError::Overflow"),
        "safe_add_two error not scoped to MyError"
    );
}

#[test]
fn test_decompile_sub_u64() {
    let wasm = include_bytes!("../../../tests/fixtures/test_sub_u64.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // `checked_sub` recovery reads op + operand order from the bytecode (the
    // arithmetic shortcut's fallback would otherwise hard-code `Add`).
    assert!(
        source.contains("checked_sub") && source.contains(".ok_or("),
        "safe_sub not recovered to checked_sub().ok_or(): {source}"
    );
    assert!(
        source.contains("MyError::Underflow"),
        "safe_sub_two error not scoped to MyError"
    );
    assert!(
        !source.contains("Ok(a + b)") && !source.contains("Ok(a - b)"),
        "checked_sub collapsed to an unsafe wrapping op"
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

/// Collapse every run of whitespace to a single space, so an assertion about a
/// whole statement does not depend on the renderer's indentation or line
/// breaks. Asserting the guard as one contiguous unit is what makes the
/// issue-#80 tests below fail for a guard whose condition and error were paired
/// up wrongly — checking for the two halves separately passes either way.
fn squashed(source: &str) -> String {
    source.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn test_decompile_guard_panic_small_contract() {
    // Issue #80 silent-wrong: a `panic_with_error!` validation guard vanished
    // from a SMALL contract with no `todo!()` marker. With nothing to inline
    // into, the SDK leaves `Env::fail_with_error` as a two-level wrapper chain
    // and passes `&self` as frame-pointer arithmetic whose `Val` result is
    // dropped — so the error tail is a 7-node sequence reached through two
    // wrappers, and both `fail_with_error` tail recognizers missed it.
    let wasm = include_bytes!("../../../tests/fixtures/test_guard_panic.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let flat = squashed(&source);
    // The WHOLE guard, in both entrypoints: the condition decoded to the u32
    // domain (`7`, not the raw `U32Val` constant `7 << 32`), holding just its
    // own error. A wrong value is as unfaithful as a dropped guard.
    assert_eq!(
        flat.matches("if decimals != 7 { panic_with_error!(&env, Error::BadDecimals); }")
            .count(),
        2,
        "guard dropped, mispaired or left in Val space in one or both entrypoints: {source}"
    );
    assert!(
        !source.contains("30064771072"),
        "raw Val-space constant leaked into the guard: {source}"
    );
    // `check_other` returns an unrelated parameter, so no constant fold can
    // stand in for the guard there. Anchoring the return to the guard before it
    // also proves no stray error tail sits between them.
    assert!(
        flat.contains("Error::BadDecimals); } amount }"),
        "check_other lost its returned parameter, or a stray tail precedes it: {source}"
    );
    assert!(
        !source.contains("todo!("),
        "unexpected todo! artifact: {source}"
    );
}

#[test]
fn test_decompile_select_folds() {
    // Issue #80: a wasm `select` used to render its first operand whatever
    // the condition. An `i128` `<= 0` guard is a `select` over the two limbs
    // (it read `== 0`), and `min` picks each limb with a `select` on one
    // two-limb compare (it returned one argument).
    let wasm = include_bytes!("../../../tests/fixtures/test_select_folds.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let flat = squashed(&source);
    assert!(
        flat.contains("if amount <= 0 { panic_with_error!(&env, Error::NotPositive); }"),
        "the i128 sign guard lost its order: {source}"
    );
    assert!(
        flat.contains("if b < a { b } else { a }") || flat.contains("if a < b { a } else { b }"),
        "the i128 min is not a choice between both arguments: {source}"
    );
    assert!(
        !source.contains("todo!("),
        "unexpected todo! artifact: {source}"
    );
}

#[test]
fn test_decompile_guard_multi_small_contract() {
    // Issue #80: several `panic_with_error!` guards before a storage write,
    // each a `br_if` to a different block depth. The guards used to be paired
    // with the wrong errors, the write was dropped, and one inlined error tail
    // survived as an unconditional panic after the body.
    let wasm = include_bytes!("../../../tests/fixtures/test_guard_multi.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let flat = squashed(&source);
    // Each guard as ONE unit, so its own condition and its own error have to
    // sit together. The length guard also keeps the contract's own polarity:
    // the original fails on an EMPTY name, so it must not read `> 0`.
    assert!(
        flat.contains("if name.len() <= 0 { panic_with_error!(&env, Error::BadName); }")
            || flat.contains("if name.len() == 0 { panic_with_error!(&env, Error::BadName); }"),
        "length guard lost, inverted or mispaired: {source}"
    );
    assert!(
        flat.contains("if decimals != 7 { panic_with_error!(&env, Error::BadDecimals); }"),
        "decimals guard lost or mispaired: {source}"
    );
    // The body after the guards survives, and no inlined error tail is left
    // over behind it — that leftover is what made the function always fail.
    let set_at = flat
        .find(".instance().set(")
        .unwrap_or_else(|| panic!("storage write dropped: {source}"));
    let last_panic = flat
        .rfind("panic_with_error!")
        .unwrap_or_else(|| panic!("every guard lost: {source}"));
    assert!(
        last_panic < set_at,
        "an inlined error tail survived after the body: {source}"
    );
    assert_eq!(
        flat.matches("panic_with_error!").count(),
        2,
        "a guard was duplicated or an error tail survived: {source}"
    );
    assert!(
        !source.contains("todo!("),
        "unexpected todo! artifact: {source}"
    );
}

#[test]
fn test_decompile_unknown_oracle_fallible_gets() {
    // A mainnet oracle whose getters were lifting to a lossy
    // `if has(k){extend_ttl} todo!()` husk — dropping the value AND the
    // missing-key contract error. The fallible-storage-get recovery restores
    // `env.storage().<dur>().get(&key).ok_or(Error::Variant)` with the error code
    // read from the helper's bytecode (named variants from the spec).
    let wasm = include_bytes!("../../../benchmark-data/mainnet/unknown-oracle-CAWGFKEL.wasm");
    let source = decompile(wasm).expect("decompilation failed");

    // Direct getters: the recovered `get(..).ok_or(..)` IS the return value.
    assert_in_fn(
        &source,
        "pub fn get_admin",
        &[".instance()", "Admin", ".ok_or(Error::Uninitialized)"],
    );
    assert_in_fn(
        &source,
        "pub fn get_price",
        &[
            ".temporary()",
            "&chain_id",
            ".ok_or(Error::NoGasDataForChain)",
        ],
    );
    // `get_gas_price` returns the UDT `ChainData`: the `get::<_, ChainData>`
    // turbofish pins the value type the `.ok_or` can't infer.
    assert_in_fn(
        &source,
        "pub fn get_gas_price",
        &["get::<_, ChainData>", ".ok_or(Error::NoGasDataForChain)"],
    );

    // Computed getter: the leading fallible read is recovered as a `?` early-return
    // guard (faithful on the empty-storage path); the lost arithmetic stays `todo!()`.
    // The key is the helper's own argument — NOT a fabricated literal.
    assert_in_fn(
        &source,
        "pub fn get_transaction_gas_cost_in_usd",
        &[
            "&other_chain_id",
            ".ok_or(Error::NoGasDataForChain)?",
            "todo!(",
        ],
    );
}

#[test]
fn test_lost_collections_render_honest_holes() {
    // Issue #36: a LOST `Map`/`Vec` used to render as a fabricated EMPTY one
    // (`Map::new(&env)`), which compiles and reads as an intentional empty
    // collection — silent-wrong output the soundness ratchet cannot see.
    //
    // digicus `get_repos` was the canonical collapse: the helper is
    // `get("repos").unwrap_or_else(|| Map::new(&env))`, and branch-sequential
    // lifting made the default arm the extracted value, fabricating
    // `Map::new(&env).keys()` (always-empty). Issue #36 turned that into an
    // honest `todo!()`; issue #69 recovers the real expression by executing
    // the helper. So the empty map may appear ONLY as the read's own default
    // — never as a stand-alone value.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let source = decompile(wasm).expect("decompilation failed");

    let sig = source.find("pub fn get_repos(").unwrap();
    let end = sig
        + source[sig..]
            .find("\n    pub fn ")
            .unwrap_or(source.len() - sig);
    let body = &source[sig..end];
    assert_in_fn(
        &source,
        "pub fn get_repos(",
        &[
            ".get::<_, Map<String, Map<String, String>>>(&String::from_str(&env, \"repos\"))",
            ".unwrap_or(Map::new(&env))",
            ".keys()",
        ],
    );
    assert_eq!(
        body.matches("Map::new(&env)").count(),
        1,
        "the only empty map is the storage read's default:\n{body}"
    );
    assert!(
        !body.contains("Map::new(&env).keys()") && !body.contains("Map::<_, Val>::new(&env)"),
        "get_repos must not fabricate an empty map as the value:\n{body}"
    );

    // The FAITHFUL counterpart: blend-backstop's `reward_zone` returns the
    // stored list, an empty one when there is none.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn reward_zone",
        &[
            ".get::<_, Vec<Address>>(&symbol_short!(\"RZ\"))",
            ".unwrap_or(Vec::new(&env))",
        ],
    );
}

#[test]
fn test_option_decode_trap_guard_folds_to_clean_getter() {
    // Issue #35: blend-emitter's storage getters go through a void decode
    // helper writing `[disc@0, value@8]` (`0 = missing`); the caller's
    // `if disc == 0 { unreachable }` is the `.unwrap()`'s None-panic
    // re-encoded. Before, the unmodeled disc slot rendered as
    // `if todo!("unknown value") == 0 { panic!(); }` after every getter and
    // the value was lost. With the discriminant seeded, the bare-trap guard
    // folds and the loaded value flows to the return.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm");
    let source = decompile(wasm).expect("decompilation failed");

    let sig = source.find("pub fn get_backstop(").unwrap();
    let end = sig
        + source[sig..]
            .find("\n    pub fn ")
            .unwrap_or(source.len() - sig);
    let body = &source[sig..end];
    assert!(
        body.contains(".get::<_, Address>(&symbol_short!(\"Backstop\"))")
            && body.contains(".unwrap()"),
        "get_backstop must recover the clean `get(..).unwrap()` getter:\n{body}"
    );
    assert!(
        !body.contains("todo!("),
        "get_backstop's decode-status guard must fold away, not render as todo:\n{body}"
    );

    // Negative control: `initialize`'s guard carries REAL logic (the
    // AlreadyInitialized panic_with_error path) — it must NOT fold; the
    // discriminant stays an honest hole.
    let sig = source.find("pub fn initialize(").unwrap();
    let end = sig
        + source[sig..]
            .find("\n    pub fn ")
            .unwrap_or(source.len() - sig);
    let body = &source[sig..end];
    assert!(
        body.contains("AlreadyInitializedError"),
        "initialize's already-initialized guard is real control flow and must survive:\n{body}"
    );
}

#[test]
fn test_decompile_blend_backstop_user_balance_body() {
    // `user_balance` is a fallible storage getter: `if has(k) { get + unpack +
    // extend_ttl } else { default }`. `detect_map_unpack_decode_wrapper` used to
    // mis-claim its `get_user_balance` helper as a pure decode wrapper, emitting
    // wrong-layout field accesses and dropping the whole protocol, so the body
    // collapsed to a bare, misleading `panic!()`. Three fixes restore it: the
    // detector now refuses fallible getters (they inline generically), the SDK
    // multi-param tag-guard `if` is spliced so the then-branch survives, and a
    // value-returning body that collapsed to a lone `panic!()` is stubbed honest.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm");
    let source = decompile(wasm).expect("decompilation failed");

    // The real persistent-storage protocol is recovered, NOT a bare `panic!()`,
    // under the key the contract builds: the variant the caller stores in the
    // key record, with the `PoolUserKey` struct the encoder makes of the
    // record's two addresses (issue #68). Before the struct was followed the
    // key was a hole; before that it rendered as `UserBalance(todo!())`, the
    // enum's first variant, right here and wrong at `deposit`'s emissions
    // keys (issue #80).
    let flat = fn_body_squashed(&source, "user_balance");
    let key =
        "&BackstopDataKey::UserBalance(PoolUserKey { pool: pool.clone(), user: user.clone(), })";
    for call in [
        format!(".persistent() .has({key})"),
        format!(".persistent() .get::<_, Val>({key})"),
        format!(".persistent().extend_ttl( {key}, 1728000, 2073600, )"),
    ] {
        assert!(flat.contains(&call), "no `{call}` in:\n{flat}");
    }

    // The misleading `panic!()` is gone: a lost value is an honest `todo!()`
    // hole, never a fabricated diverging panic. (`panic!()` as a substring would
    // also match `panic_with_error!`, so check the exact bare-panic statement.)
    // Bound the slice at the *next* `pub fn` so the test is not coupled to which
    // sibling function happens to follow `user_balance`.
    let sig = source.find("pub fn user_balance").unwrap();
    let end = source[sig + 1..]
        .find("pub fn ")
        .map(|r| sig + 1 + r)
        .unwrap_or(source.len());
    let body = &source[sig..end];
    assert!(
        !body.contains("panic!()"),
        "user_balance must not collapse to a bare panic!() — lost content is todo!():\n{body}"
    );
}

#[test]
fn test_decompile_add_u128() {
    let wasm = include_bytes!("../../../tests/fixtures/test_add_u128.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn add"), "missing add function");
    assert!(source.contains("u128"), "missing u128 type");
    assert!(source.contains("a + b"), "missing add expression");
}

#[test]
fn test_decompile_add_i128() {
    let wasm = include_bytes!("../../../tests/fixtures/test_add_i128.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn add"), "missing add function");
    assert!(source.contains("i128"), "missing i128 type");
    assert!(source.contains("a + b"), "missing add expression");
}

#[test]
fn test_decompile_tuples() {
    let wasm = include_bytes!("../../../tests/fixtures/test_tuples.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn tuple1"), "missing tuple1 function");
    assert!(source.contains("pub fn tuple2"), "missing tuple2 function");
    assert!(
        source.contains("(u32, i64)"),
        "missing 2-element tuple type"
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

// -------------------------------------------------------------------------
// Level 2: basic storage, mutability, logging, generics
// -------------------------------------------------------------------------

#[test]
fn test_decompile_contract_data() {
    let wasm = include_bytes!("../../../tests/fixtures/test_contract_data.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Each storage op must live inside its dedicated fn — assert by scope,
    // not by raw substring (which would pass even if `.set` leaked into `get`).
    assert_in_fn(
        &source,
        "pub fn put",
        &["env.storage()", ".persistent()", ".set(&key, &val)"],
    );
    assert_in_fn(
        &source,
        "pub fn get",
        &["env.storage()", ".persistent()", ".get(&key)"],
    );
    assert_in_fn(
        &source,
        "pub fn del",
        &["env.storage()", ".persistent()", ".remove(&key)"],
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_mutability() {
    let wasm = include_bytes!("../../../tests/fixtures/test_mutability.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn calc"), "missing calc function");
    assert!(source.contains("-> u32"), "missing return type");
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_logging() {
    let wasm = include_bytes!("../../../tests/fixtures/test_logging.wasm");
    // Logging contract should at least decompile cleanly. The log! macro is
    // stripped at compile time so body recovery is best-effort.
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn hello"), "missing hello function");
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_mutability_expression() {
    let wasm = include_bytes!("../../../tests/fixtures/test_mutability.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Body has `b * 2 + a` — exercises operator precedence (binary `*` inside `+`).
    // Require the canonical form: a loose fallback (any "b * 2" plus any "+ a")
    // accepted wrong operand orders like `c + a + b * 2`.
    assert!(
        source.contains("b * 2 + a"),
        "missing canonical precedence-sensitive expression `b * 2 + a`: {source}"
    );
}

#[test]
fn test_decompile_generics() {
    let wasm = include_bytes!("../../../tests/fixtures/test_generics.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn exec"), "missing exec function");
    assert!(source.contains("-> u32"), "missing return type");
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

// -------------------------------------------------------------------------
// Level 3: custom types, errors, events, constructor
// -------------------------------------------------------------------------

#[test]
fn test_decompile_udt() {
    let wasm = include_bytes!("../../../tests/fixtures/test_udt.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub struct UdtTuple"), "missing UdtTuple");
    assert!(source.contains("pub struct UdtStruct"), "missing UdtStruct");
    assert!(source.contains("pub enum UdtEnum"), "missing UdtEnum");
    assert!(source.contains("pub enum UdtEnum2"), "missing UdtEnum2");
    assert!(source.contains("contracttype"), "missing contracttype");
    // Regression guard for #14: `add`'s UdtD arm must recover the Vec-fold idiom
    // (VecTryIterFold / recover_vec_iter_fold pass), and the post-match
    // composition must be the faithful `a + b` — not the spurious `a.a + a + b`
    // that wasm-opt's hoisted `tup.0` leaks into the return.
    assert_in_fn(
        &source,
        "fn add",
        &[
            "tup.0 + tup.1.try_iter().fold(0i64, |sum, i| sum + i.unwrap())",
            "a + b",
        ],
    );
    assert!(
        !source.contains("a.a + a + b"),
        "regressed: spurious a.a leak in udt::add (#14)"
    );
    // Each sum is bound by the `match` on the parameter it is named after.
    // `let mut a = 0; match a { .. }` reads the new `a` and does not compile.
    assert_in_fn(
        &source,
        "fn add",
        &["let a = match a {", "let b = match b {", "a + b"],
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_errors() {
    let wasm = include_bytes!("../../../tests/fixtures/test_errors.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Top-level declaration order: Flag is `#[contracttype]`, Error is
    // `#[contracterror]`, then the impl block. Each variant of Flag must
    // appear in its declared order (A=0, B=1, C=2, D=3, E=4); a reordered
    // discriminant list would be a regression.
    assert_ordered(
        &source,
        "test_errors top-level",
        &[
            "#[contracttype]",
            "pub enum Flag",
            "A = 0",
            "B = 1",
            "C = 2",
            "D = 3",
            "E = 4",
            "#[contracterror]",
            "pub enum Error",
            "AnError = 1",
            "#[contract]",
            "#[contractimpl]",
            "pub fn hello",
            "Result<Symbol, Error>",
        ],
    );
    // The hello body must perform a `set("persisted", &1)` BEFORE the
    // if-chain dispatches over Flag. Verify the if-arm order matches the
    // source (A → C → D → fallthrough) — a reordered chain would silently
    // change the contract's semantics.
    assert_in_fn(
        &source,
        "pub fn hello",
        &[
            "env.storage()",
            ".persistent()",
            ".set(&symbol_short!(\"persisted\")",
            "if flag == Flag::A",
            "Ok(symbol_short!",
            "else if flag == Flag::C",
            "Err(Error::AnError)",
            "else if flag == Flag::D",
            "panic!()",
            "panic_with_error!",
            "from_contract_error",
        ],
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_events() {
    // The muxed id's `Option` tag is `None` on the fall-through and the id's
    // on the `br` path, so the lift leaves it unknown (issue #80) before the
    // `lost_muxed_id_is_a_hole` pass would turn the constant into a hole.
    cov_mark::check!(block_exit_local_differs);
    let wasm = include_bytes!("../../../tests/fixtures/test_events.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Event struct + field order matters: `from` and `to` are topics; `amount`
    // and `to_muxed_id` are payload fields. A reordered struct breaks ABI.
    assert_ordered(
        &source,
        "test_events Transfer event",
        &[
            // Built with SDK 26, whose map events write every field. The
            // generated source targets SDK 30, where map events are sparse by
            // default, so it opts out to publish the same data.
            "#[contractevent(topics = [\"transfer\"], sparse = false)]",
            "pub struct Transfer",
            "#[topic]",
            "pub from: Address",
            "#[topic]",
            "pub to: Address",
            "pub amount: i128",
            "pub to_muxed_id: Option<u64>",
        ],
    );
    // failed_transfer constructs Transfer then publishes then panics — in that order.
    assert_in_fn(
        &source,
        "pub fn failed_transfer",
        &[
            "Transfer {",
            "from,",
            "to,",
            "amount,",
            "to_muxed_id: None,",
            ".publish(&env)",
            "panic!()",
        ],
    );
    // transfer extracts the MuxedAddress before constructing the event. The
    // original publishes `to_muxed_id: to.id()`; which field the id reaches
    // is not tracked, and the former constant `None` was wrong for every
    // muxed address (found by comparing published events, campaign stage
    // 1d). An honest hole until the id is threaded through.
    assert_in_fn(
        &source,
        "pub fn transfer",
        &[
            "Transfer {",
            "to: to.address()",
            "to_muxed_id: todo!(\"unknown value\")",
            ".publish(&env)",
        ],
    );
    assert_eq!(source.matches("todo!(").count(), 1, "{source}");
}

#[test]
fn test_decompile_events_ref() {
    let wasm = include_bytes!("../../../tests/fixtures/test_events_ref.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Mirror of test_events — events_ref is the by-reference event API variant.
    assert!(source.contains("pub struct Transfer"));
    assert!(source.contains("contractevent"));
    assert!(source.contains("#[topic]"));
    assert!(source.contains(".publish(&env)"));
    // The by-reference variant passes the optional id as a nullable pointer,
    // which is not followed: the field's value is unknown in both functions.
    // It used to be rendered `None` (an unknown value in an `Option` slot was
    // read as `None`; right for `failed_transfer` by luck, wrong for
    // `transfer`), and must not be filled with the only spare parameter.
    assert_eq!(
        source
            .matches("to_muxed_id: todo!(\"unknown value\")")
            .count(),
        2,
        "{source}"
    );
    assert!(!source.contains("to_muxed_id: amount"), "{source}");
    assert_eq!(source.matches("todo!(").count(), 2, "{source}");
}

#[test]
fn test_decompile_constructor() {
    let wasm = include_bytes!("../../../tests/fixtures/test_constructor.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("__constructor"), "missing constructor");
    assert!(source.contains("pub enum DataKey"), "missing DataKey type");
    // Regression guard for #16: the storage-dispatch match arms must be filled
    // (each tier's StorageGet), not recovered as `()`. Fixed by dd80099's
    // fill_empty_storage_dispatch_arms. The match returns Option<i64>.
    assert_in_fn(
        &source,
        "fn get_data",
        &[
            "DataKey::Persistent(_) => env.storage().persistent().get(&key)",
            "DataKey::Temp(_) => env.storage().temporary().get(&key)",
            "DataKey::Instance(_) => env.storage().instance().get(&key)",
        ],
    );
    // The constructor stores `init_value`, `init_value * 2` and
    // `init_value * 3`. The first two are decoded (issue #80: the encode's
    // error arm no longer leaks into its small-value arm); the third is a
    // lost Val encoding, a hole, not a guessed `&init_value` (issue #73).
    assert_in_fn(
        &source,
        "pub fn __constructor",
        &[
            "DataKey::Persistent(init_key), &init_value)",
            "&(init_value * 2))",
            "todo!(",
        ],
    );
    assert_eq!(source.matches("todo!(").count(), 1, "{source}");
    assert_eq!(source.matches("&init_value)").count(), 1, "{source}");
}

// -------------------------------------------------------------------------
// Level 4: auth, account check-auth, cross-contract calls
// -------------------------------------------------------------------------

#[test]
fn test_decompile_auth() {
    let wasm = include_bytes!("../../../tests/fixtures/test_auth.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // fn1: require_auth on the parameter, then return 2.
    assert_in_fn(&source, "pub fn fn1", &["a.require_auth()", "2"]);
    // fn2: require_auth_for_args MUST come before invoke_contract — that's the
    // contract's whole point (authorise *then* dispatch).
    assert_in_fn(
        &source,
        "pub fn fn2",
        &[
            "a.require_auth_for_args(",
            ".into_val(&env)",
            "env.invoke_contract::<u64>",
            "&sub",
            "symbol_short!(\"fn1\")",
        ],
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_account() {
    let wasm = include_bytes!("../../../tests/fixtures/test_account.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        source.contains("__check_auth"),
        "missing __check_auth function"
    );
    assert!(
        source.contains("auth::Context"),
        "missing auth::Context import"
    );
    assert!(
        source.contains("Vec<Context>"),
        "missing Vec<Context> parameter"
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_invoke_contract() {
    let wasm = include_bytes!("../../../tests/fixtures/test_invoke_contract.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // add: simple a + b body.
    assert_in_fn(&source, "pub fn add", &["a + b"]);
    // add_with: the cross-contract call must dispatch to `add` with x and y
    // marshalled in that order via `vec![&env, x..., y...]`. If the argument
    // order is rearranged the contract semantics break.
    assert_in_fn(
        &source,
        "pub fn add_with",
        &[
            "env.invoke_contract::<i32>",
            "&contract_id",
            "symbol_short!(\"add\")",
            "vec![&env",
            "x.into_val(&env)",
            "y.into_val(&env)",
        ],
    );
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

// -------------------------------------------------------------------------
// Extended scope: token-adjacent + multi-impl patterns
//
// These fixtures exercise wrapper detectors that are not reached by the
// Levels 1-4 fixtures (keyed-storage dispatch, multi-impl merging, panic
// bodies, alternate cross-contract param naming). They give us a smoke
// signal that the ported lifter still handles the broader pattern space.
// -------------------------------------------------------------------------

#[test]
fn test_decompile_liquidity_pool_keys() {
    let wasm = include_bytes!("../../../tests/fixtures/test_liquidity_pool.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Constructor must produce distinct DataKey variants for each storage set;
    // this exercises the keyed-storage wrapper detector + enum key construction.
    assert!(
        source.contains("DataKey::TokenA"),
        "missing DataKey::TokenA"
    );
    assert!(
        source.contains("DataKey::TokenB"),
        "missing DataKey::TokenB"
    );
    assert!(
        source.contains("DataKey::TotalShares"),
        "missing DataKey::TotalShares"
    );
}

/// Issue #74: the liquidity pool's `deposit` and `get_rsrvs`.
#[test]
fn liquidity_pool_deposit_paths_and_reserves() {
    let wasm = include_bytes!("../../../tests/fixtures/test_liquidity_pool.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let compact = |s: &str| s.split_whitespace().collect::<String>();
    let body_of = |name: &str| {
        let start = source
            .find(&format!("pub fn {name}("))
            .unwrap_or_else(|| panic!("{name} not found"));
        let end = source[start..]
            .find("\n    pub fn ")
            .unwrap_or(source.len() - start);
        compact(&source[start..start + end])
    };

    // The reserve getters' `let`s escape through the caller's frame slots;
    // named after the helper's own local they collided, and the pair came
    // back swapped.
    let reserves = body_of("get_rsrvs");
    let a = reserves.find("DataKey::ReserveA").expect("ReserveA");
    let b = reserves.find("DataKey::ReserveB").expect("ReserveB");
    assert!(
        a < b,
        "get_rsrvs returns (reserve_a, reserve_b):\n{reserves}"
    );

    let deposit = body_of("deposit");
    // Each reserve is read once, where `get_reserve_*` runs.
    assert!(
        deposit.starts_with("pubfndeposit(env:Env,to:Address,desired_a:i128,min_a:i128,desired_b:i128,min_b:i128,){to.require_auth();letreserve_a=env.storage().instance().get::<_,i128>(&DataKey::ReserveA).unwrap();letreserve_b=env.storage().instance().get::<_,i128>(&DataKey::ReserveB).unwrap();"),
        "{deposit}"
    );
    assert_eq!(deposit.matches("DataKey::ReserveA").count(), 2, "{deposit}");
    // Both reserves zero: the desired amounts. Otherwise one of two computed
    // pairs. The choice is a branch, not the first path's value.
    assert!(
        deposit.contains("if!(reserve_a==0&&reserve_b==0)"),
        "deposit branches on both reserves being zero:\n{deposit}"
    );
    // `amount_b < min_b` / `amount_a > desired_a` / `amount_a < min_a`: the
    // guards are there.
    assert!(deposit.contains("<min_b{panic!();}"), "{deposit}");
    assert!(deposit.contains(">desired_a{panic!();}"), "{deposit}");
    assert!(deposit.contains("<min_a{panic!();}"), "{deposit}");
    // The multiply helper's overflow flag is not the product.
    assert!(
        deposit.contains(".checked_mul(") && deposit.contains(".is_none(){panic!();}"),
        "{deposit}"
    );
    assert!(!deposit.contains("unwrap(){panic!();}"), "{deposit}");
    // The signed divide's overflow guard, `dividend == i128::MIN` (read off
    // `eqz(lo | (hi ^ i64::MIN))`) and `divisor == -1`, in both of the forms
    // the compiler emits. `1 << 127` is `i128::MIN`.
    assert!(
        deposit.contains("==1<<127{panic!();}"),
        "dividend == MIN guard:\n{deposit}"
    );
    assert!(
        deposit.contains("!=1<<127{}else{ifreserve_b==-1{panic!();}}"),
        "dividend != MIN, else divisor == -1:\n{deposit}"
    );
    assert_eq!(deposit.matches("1<<127").count(), 2, "{deposit}");
    // Token B is sent the merged amount, not `desired_a * reserve_b /
    // reserve_a` on every path.
    let transfer_b = deposit
        .split("&symbol_short!(\"transfer\")")
        .nth(2)
        .expect("second transfer");
    assert!(
        !transfer_b.starts_with(
            ",vec![&env,to.into_val(&env),env.current_contract_address().into_val(&env),(desired_a*"
        ),
        "{deposit}"
    );
    // The minted share balance is the user's own balance, read once with its
    // default (`get_shares` is `get(&Shares(user)).unwrap_or(0)`), not the
    // total-share count an earlier read left in the result slot; the mint
    // checks the addition before it writes.
    assert!(
        deposit.contains("letshares=env.storage().persistent().get::<_,i128>(&DataKey::Shares(to.clone())).unwrap_or(0);"),
        "{deposit}"
    );
    assert!(
        deposit.contains("ifshares.checked_add(var_2097167-total_shares).is_none(){panic!();}"),
        "{deposit}"
    );
    assert!(
        deposit
            .contains(".set(&DataKey::Shares(to.clone()),&(shares+(var_2097167-total_shares)),);"),
        "{deposit}"
    );
    // The first deposit mints `sqrt(balance_a * balance_b)` shares; the
    // root is `num-integer`'s, a recursive helper the lifter used to inline
    // to a fixed depth, which left five holes. Both paths that reach it read
    // the root, after the sign check `Roots::sqrt` makes.
    assert!(!deposit.contains("todo!"), "{deposit}");
    assert_eq!(
        deposit
            .matches("=(balance*balance_1048593).isqrt();")
            .count(),
        2,
        "{deposit}"
    );
    assert_eq!(
        deposit
            .matches("ifbalance*balance_1048593<=-1{panic!();}")
            .count(),
        2,
        "{deposit}"
    );
    let withdraw = body_of("withdraw");
    // The share total is read once, before the burn lowers it, and the
    // amounts paid out divide by that read (they used to read the total again
    // after the burn). The inlined burn reads the total again for its own
    // write, as the source's `burn_shares` does.
    let (before, after) = withdraw
        .split_once(".set(&DataKey::TotalShares,")
        .expect("burn");
    assert!(
        before.contains("lettotal_shares=env.storage().instance().get::<_,i128>(&DataKey::TotalShares).unwrap();"),
        "{withdraw}"
    );
    assert!(!after.contains("DataKey::TotalShares"), "{withdraw}");
    // Two transfers, two reserve overflow checks, two reserve writes and the
    // returned pair.
    assert_eq!(
        after.matches("*share_amount/total_shares").count(),
        8,
        "{withdraw}"
    );
    assert!(!withdraw.contains("/total_shares_"), "{withdraw}");
    // Its guards (they used to be dropped: a function with no join had its
    // multi-level `br_if`s to a trap consumed as no-ops). The user's shares
    // are checked before anything else is read, and both minimum amounts
    // before the burn.
    let (head, _) = withdraw.split_once("lettoken_a=").expect("token_a");
    assert!(
        head.ends_with("if env.storage().persistent().get::<_,i128>(&DataKey::Shares(to.clone())).unwrap_or(0)<share_amount{panic!();}".replace(' ', "").as_str()),
        "{withdraw}"
    );
    let (pre_burn, burn) = withdraw.split_once(".set(").expect("burn");
    for min in ["<min_a{panic!();}", "<min_b{panic!();}"] {
        assert_eq!(pre_burn.matches(min).count(), 1, "{min}:\n{withdraw}");
        assert!(!burn.contains(min), "{min}:\n{withdraw}");
    }
    assert!(
        pre_burn.contains("ifbalance*share_amount/total_shares<min_a{panic!();}"),
        "{withdraw}"
    );
    assert!(
        pre_burn.ends_with("ifshares<share_amount{panic!();}lettotal_shares_1048591=env.storage().instance().get::<_,i128>(&DataKey::TotalShares).unwrap();ifshares.checked_sub(share_amount).is_none(){panic!();}env.storage().persistent()"),
        "{withdraw}"
    );
    assert!(
        burn.starts_with("&DataKey::Shares(to.clone()),&(shares-share_amount));"),
        "{withdraw}"
    );
    // `swap` branches on `buy_a` (it used to run both arms on one path and
    // send `out` of both tokens).
    let swap = body_of("swap");
    let sell = swap
        .split("letmutvar_2097155;ifbuy_a{")
        .nth(1)
        .expect("swap branches on buy_a");
    assert!(
        sell.starts_with(
            "lettoken_b=env.storage().instance().get::<_,Address>(&DataKey::TokenB).unwrap();"
        ),
        "buying A sells token B:\n{swap}"
    );
    // The amount sold in: `reserve_sell * out * 1000 / ((reserve_buy - out)
    // * 997) + 1`, the `+ 1` included.
    assert!(
        swap.contains("((ifbuy_a{reserve_b}else{reserve_a})*out*1000/(((ifbuy_a{reserve_a}else{reserve_b})-out)*997)+1).into_val(&env)"),
        "sell amount:\n{swap}"
    );
    // `(out_a, out_b)` merge as whole `i128`s, declared without a value to
    // run (both arms assign them).
    assert!(
        swap.contains("letmutvar_2097153;letmutvar_2097154;"),
        "{swap}"
    );
    assert!(swap.contains("var_2097153=0;var_2097154=out;"), "{swap}");
    assert!(swap.contains("var_2097153=out;var_2097154=0;"), "{swap}");
    assert!(!swap.contains("todo!"), "{swap}");
    // One token goes out, in its own arm; the arm does not end in the
    // inlined transfer's result-check trap.
    assert!(
        swap.contains("to.into_val(&env),out.into_val(&env),],);}else{lettoken_b_2="),
        "{swap}"
    );
    assert!(
        swap.contains(
            "to.into_val(&env),out.into_val(&env),],);}ifbalance.checked_sub(var_2097154)"
        ),
        "{swap}"
    );
    // The new reserves are the balances read before the transfer out, less
    // what went out (no second `balance` call).
    assert!(
        swap.contains(".set(&DataKey::ReserveA,&(balance-var_2097154));"),
        "{swap}"
    );
    assert!(swap.ends_with("-var_2097153));}"), "{swap}");
    // The contract's own guards, which branch straight to the panic (they
    // used to vanish): not enough to buy, the sell amount over `in_max`,
    // the constant-product invariant, and strictly positive new reserves.
    let (ra, rb) = ("reserve_a", "reserve_b");
    assert!(
        swap.contains(&format!("ififbuy_a{{{ra}}}else{{{rb}}}<out{{panic!();}}")),
        "reserve_buy < out:\n{swap}"
    );
    assert!(swap.contains("*997)+1>in_max{panic!();}"), "{swap}");
    assert!(
        swap.contains(&format!(
            "if(1000*{ra}+var_2097156)*(1000*{rb}+var_2097157)<{ra}*1000*({rb}*1000){{panic!();}}"
        )),
        "invariant:\n{swap}"
    );
    assert_eq!(swap.matches("<=0{panic!();}").count(), 2, "{swap}");
    // `new_invariant_factor`'s `if delta > 0 { 997 * delta } else { 1000 *
    // delta }` (an inlined closure) keeps both arms.
    for v in ["var_2097156", "var_2097157"] {
        let arms = swap
            .split(&format!("letmut{v};if"))
            .nth(1)
            .expect("adj_delta");
        let (then, rest) = arms.split_once(&format!("{v}=997*(")).expect("997 arm");
        assert!(then.contains(">0{"), "{swap}");
        assert!(rest.contains("}else{"), "{swap}");
        assert!(rest.contains(&format!("{v}=1000*(")), "{swap}");
    }
    // The compiler's own overflow checks read as `checked_*`, not
    // `if todo!() { panic!() }` (which would make every call trap).
    assert!(
        swap.contains(".checked_add(1).is_none(){panic!();}"),
        "{swap}"
    );
    assert!(
        swap.contains(".checked_sub(out).is_none(){panic!();}"),
        "{swap}"
    );
    // Each token's `balance` is asked once and read through its binding,
    // typed by the `i128` decode the call goes through (every use used to
    // render the whole call again, typed `Val` where nothing forced `i128`).
    for (name, body) in [
        ("deposit", &deposit),
        ("swap", &swap),
        ("withdraw", &withdraw),
    ] {
        assert_eq!(
            body.matches("&symbol_short!(\"balance\")").count(),
            2,
            "{name} asks each token once:\n{body}"
        );
        assert!(
            body.contains("letbalance=env.invoke_contract::<i128>(&token_a"),
            "{name}:\n{body}"
        );
        assert!(
            !body.contains(
                "invoke_contract::<soroban_sdk::Val>(&token_a,&symbol_short!(\"balance\")"
            ),
            "{name}:\n{body}"
        );
    }
    let balance = body_of("balance_shares");
    assert!(
        balance.ends_with(".get::<_,i128>(&DataKey::Shares(user.clone())).unwrap_or(0)}"),
        "{balance}"
    );
}

#[test]
fn test_decompile_import_contract() {
    let wasm = include_bytes!("../../../tests/fixtures/test_import_contract.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        source.contains("pub fn add_with"),
        "missing add_with function"
    );
    assert!(
        source.contains("invoke_contract"),
        "missing invoke_contract call"
    );
    assert!(
        source.contains("contract_id: Address"),
        "missing contract_id parameter"
    );
    assert!(source.contains("x: u64"), "missing x parameter");
    assert!(source.contains("y: u64"), "missing y parameter");
    // Regression guards for #15 (SDK v26.0.1 invoke_contract codegen):
    // - infallible call carries the return-type generic `::<u64>`
    // - fallible call uses the two-generic form, rendered bare: the mapping
    //   of its nested Result is not recovered, so the value is a hole.
    assert_in_fn(&source, "fn add_with", &["env.invoke_contract::<u64>("]);
    assert_in_fn(
        &source,
        "fn safe_add_with",
        &[
            "env.try_invoke_contract::<u64, soroban_sdk::Error>(",
            "todo!(\"unknown value\")",
        ],
    );
}

#[test]
fn test_decompile_modular() {
    let wasm = include_bytes!("../../../tests/fixtures/test_modular.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Each fn returns its name's value — scope the literal check per-body so
    // `one` returning `2` or `zero` returning `1` cannot pass.
    assert_in_fn(&source, "pub fn one", &["1"]);
    assert_in_fn(&source, "pub fn two", &["2"]);
    assert_in_fn(&source, "pub fn zero", &["0"]);
}

#[test]
fn test_decompile_multiimpl() {
    let wasm = include_bytes!("../../../tests/fixtures/test_multiimpl.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Fixture has three exported empty fns that are merged into one impl block.
    assert!(source.contains("pub fn empty(") || source.contains("pub fn empty "));
    assert!(source.contains("pub fn empty2"));
    assert!(source.contains("pub fn empty3"));
    assert!(source.contains("#[contractimpl]"));
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_macros() {
    let wasm = include_bytes!("../../../tests/fixtures/test_macros.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn empty(") || source.contains("pub fn empty "));
    assert!(source.contains("pub fn empty2"));
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn inlined_pure_helper_accumulator_loop_is_adopted() {
    // A host-call-free internal helper whose value is a recovered loop
    // accumulator: the caller must ADOPT the helper's statements (issue #38
    // t19) instead of discarding them (the pre-t19 `content: None` path) and
    // feeding the one-iteration artifact onward — the xycloans `&14`
    // fabrication class.
    let decomp = |wat: &str| {
        let wasm = wat::parse_str(wat).expect("wat assembles");
        decompile(&wasm).expect("decompile must not error")
    };
    let src = decomp(
        r#"(module
            (func $sum (param $n i64) (result i64)
                (local $i i64) (local $acc i64)
                (local.set $acc (i64.const 0)) (local.set $i (i64.const 0))
                (block $e (loop $t
                  (br_if $e (i64.ge_u (local.get $i) (local.get $n)))
                  (local.set $acc (i64.add (local.get $acc) (local.get $i)))
                  (local.set $i (i64.add (local.get $i) (i64.const 1))) (br $t)))
                (local.get $acc))
            (func (export "f") (param $n i64) (result i64)
                (call $sum (local.get $n))))"#,
    );
    assert!(
        src.contains("let mut") && src.contains("while"),
        "helper accumulator loop must be adopted into the caller:\n{src}"
    );
    assert!(
        !src.contains("todo!"),
        "fully-recovered helper accumulator must not degrade to todo!:\n{src}"
    );
}

#[test]
fn test_decompile_alloc() {
    // `num_list(count)` builds `[0, 1, …, count-1]` by pushing each index of
    // a std-alloc scratch vec into an SDK Vec. The full recovery arc: issue
    // #36 stopped the fabricated always-empty `Vec::new(&env)` return, t19
    // surfaced the loop with holed pushes, t21 recovered the vec accumulator,
    // and t23's populate→push value relay recovers the pushed VALUE itself —
    // the populate loop provably writes its counter at `buf + 4*i` (RawVec
    // idiom), so the push loop's element is its own push ordinal, rendered
    // as a synthesized index variable. The function is now hole-free.
    let wasm = include_bytes!("../../../tests/fixtures/test_alloc.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn num_list"), "missing num_list fn");
    assert!(
        source.contains("-> Vec<u32>"),
        "missing Vec<u32> return type"
    );
    assert!(source.contains("count: u32"), "missing count param");
    // t19 carried-recovery renders the loop as a real counted `while` against
    // the promoted counter (`while count != var_N`); older shapes rendered
    // `while count != 0` or a bare `loop`. Any of those keeps the iteration
    // structure visible — the assertion is that the loop is NOT dropped.
    assert!(
        source.contains("while count != ") || source.contains("loop"),
        "the vec-building loop must not be dropped:\n{source}"
    );
    // Issue #38 t21: the vec ACCUMULATOR recovers end-to-end — seeded from
    // the empty constructor, mutated through the SDK's `push_back`, and
    // returned.
    assert!(
        source.contains("vec.push_back(") && source.contains("= Vec::new(&env)"),
        "num_list's vec accumulator must recover as a push_back loop:\n{source}"
    );
    // Issue #38 t23: the pushed value is the synthesized push-ordinal index,
    // 0-seeded and incremented after the push — never a hole, never a
    // fabricated constant.
    assert!(
        source.contains("vec.push_back(var_"),
        "num_list's pushed value must recover as the relay index:\n{source}"
    );
    assert!(
        !source.contains("todo!("),
        "num_list must be fully recovered, hole-free:\n{source}"
    );
    assert!(
        !source.contains("Vec::new(&env)\n    }"),
        "num_list must not fabricate an empty-vec return:\n{source}"
    );
}

#[test]
fn test_decompile_plain_contract() {
    // The minimal `contract.wasm` fixture exercises the basic happy path
    // with a single `add(u64, u64) -> u64` export.
    let wasm = include_bytes!("../../../tests/fixtures/contract.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn add"), "missing add function");
    assert!(source.contains("a + b"), "missing addition expression");
    assert!(source.contains("u64"), "missing u64 type");
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
}

#[test]
fn test_decompile_contract_with_constructor() {
    // contract_with_constructor.wasm exercises:
    //  - all three storage durabilities (persistent, temporary, instance)
    //  - DataKey enum with tuple variants
    //  - match expression dispatch over DataKey
    //  - __constructor host function
    // The stored values are computed from `init_value`; a Val-encoding
    // artifact one leaves is a hole, not `&init_value` (issue #73).
    let wasm = include_bytes!("../../../tests/fixtures/contract_with_constructor.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // DataKey variants must appear in declared order.
    assert_ordered(
        &source,
        "DataKey enum",
        &[
            "pub enum DataKey",
            "Persistent(u32)",
            "Temp(u32)",
            "Instance(u32)",
        ],
    );
    // Constructor body: each storage tier is written once, in source order
    // (persistent, then temporary, then instance), each on its own DataKey
    // variant. A swap would point the writes at the wrong storage tier.
    assert_in_fn(
        &source,
        "pub fn __constructor",
        &[
            "env.storage()",
            ".persistent()",
            "DataKey::Persistent(init_key), &init_value",
            "env.storage()",
            ".temporary()",
            // `* 2` compiled to a bare (wrapping) i32.shl; the wrapping-exact
            // render is `<< 1` — `* 2` would trap on overflow under the
            // canonical checked rebuild where the original wrapped (issue #38
            // t24). `* 3` below is a genuine multiply and keeps its render.
            "DataKey::Temp(init_key << 1), &(init_value * 2)",
            "env.storage()",
            ".instance()",
            "DataKey::Instance(init_key * 3)",
            "todo!(\"unknown value\")",
        ],
    );
    // The bytecode stores `init_value`, `init_value << 1` (overflow-checked)
    // and `init_value * 3` (overflow-checked). Naming the parameter in each
    // place read back two wrong values, so a value whose encoding is lost is
    // a hole (issue #73). The first two are decoded (issue #80: the encode's
    // error arm no longer leaks into its small-value arm); the third is not.
    assert_eq!(
        source.matches("&init_value)").count(),
        1,
        "the parameter named for another stored value:\n{source}"
    );
    // get_data: match-arm order mirrors the enum declaration.
    assert_in_fn(
        &source,
        "pub fn get_data",
        &[
            "match key",
            "DataKey::Persistent(_)",
            ".persistent()",
            ".get(&key)",
            "DataKey::Temp(_)",
            ".temporary()",
            ".get(&key)",
            "DataKey::Instance(_)",
            ".instance()",
            ".get(&key)",
        ],
    );
    // The constructor's one hole, nothing else.
    assert_eq!(source.matches("todo!(").count(), 1, "{source}");
}

#[test]
fn test_decompile_fuzz() {
    let wasm = include_bytes!("../../../tests/fixtures/test_fuzz.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains("pub fn run"), "missing run function");
    assert!(source.contains("if"), "missing conditional in run function");
    assert!(source.contains("panic!()"), "missing panic in run function");
}

// -------------------------------------------------------------------------
// Crypto patterns
//
// Exercises `pattern/host_calls.rs::lift_crypto_call` and the crypto type
// alias generation in `codegen/types.rs::generate_type_ident_crypto`.
// -------------------------------------------------------------------------

#[test]
fn test_decompile_bls() {
    let wasm = include_bytes!("../../../tests/fixtures/test_bls.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    // Type aliases for BLS12-381 must resolve via generate_type_ident_crypto.
    assert!(
        source.contains("Bls12381"),
        "missing BLS12-381 type alias: {source}"
    );
    assert!(
        source.contains("soroban_sdk::crypto::bls12_381"),
        "missing bls12_381 module import"
    );
    // Host calls dispatched through env.crypto().bls12_381().
    assert!(
        source.contains("env.crypto().bls12_381()"),
        "missing crypto().bls12_381() dispatch"
    );
    // Regression guard for #19 defect 1 (shared with #20): Vec::get must keep
    // its .unwrap() panic-guard so the Option<Bls12381Fr> result type-checks
    // against the element return type. Fixed by the wrap_tail_vec_get_unwrap
    // pipeline pass (pipeline.rs).
    assert_in_fn(&source, "fn fr_vec_get", &["values.get(index).unwrap()"]);
    // Regression guard for #19 defect 2: the proof.fp2 struct-field argument must
    // be recovered (not a raw linear-memory load). Fixed by the Stage 4b4
    // struct-field re-attribution pass (pipeline.rs).
    // The inlined helper binds the field to a local of its own (issue #66:
    // a helper's bindings are its own, not the caller's slots).
    assert_in_fn(
        &source,
        "fn dummy_verify",
        &["let fp2 = proof.fp2;", "map_fp2_to_g2(&fp2)"],
    );
    // Negative: no decompiler artifacts.
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
    assert!(
        !source.contains("RawHostCall"),
        "unexpected RawHostCall artifact"
    );
    assert!(
        !source.contains("env.buf("),
        "regressed: bogus env.buf() artifact (#19 defect 2)"
    );
    assert!(
        !source.contains("bytes_new_from_linear_memory"),
        "regressed: raw linear-memory load leaked into output (#19 defect 2)"
    );
}

#[test]
fn test_decompile_bn254() {
    let wasm = include_bytes!("../../../tests/fixtures/test_bn254.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        source.contains("Bn254"),
        "missing BN254 type alias: {source}"
    );
    assert!(
        source.contains("soroban_sdk::crypto::bn254"),
        "missing bn254 module import"
    );
    assert!(
        source.contains("env.crypto().bn254()"),
        "missing crypto().bn254() dispatch"
    );
    // Regression guard for #20: Vec::get must keep its .unwrap() panic-guard so
    // the Option<Fr> result type-checks against the Fr return type. Fixed by the
    // wrap_tail_vec_get_unwrap pipeline pass (pipeline.rs).
    assert_in_fn(&source, "fn fr_vec_get", &["values.get(index).unwrap()"]);
    assert!(!source.contains("todo!("), "unexpected todo! artifact");
    assert!(
        !source.contains("RawHostCall"),
        "unexpected RawHostCall artifact"
    );
}

// -------------------------------------------------------------------------
// Control flow reconstruction
//
// `test_decompile_auth` covers the positive in-order shape of fn2's body.
// This test adds the complementary *negative* claim that structurize +
// `collapse_trivial_loops` left no residual `loop { ... break; }` wrapping.
// None of the canonical Level 1-4 fixtures should emit a bare `loop {`
// block — real iteration codegens to `while` (see `codegen/functions.rs`
// while-loop emission).
// -------------------------------------------------------------------------

#[test]
fn test_decompile_auth_control_flow() {
    let wasm = include_bytes!("../../../tests/fixtures/test_auth.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        !source.contains("loop {"),
        "expected control flow collapsed; residual `loop {{` block present:\n{source}"
    );
}

// -------------------------------------------------------------------------
// Option / api surface
// -------------------------------------------------------------------------

#[test]
fn test_decompile_spec_only() {
    let wasm = include_bytes!("../../../tests/fixtures/test_contract_data.wasm");
    let mut options = DecompileOptions::default();
    options.spec_only = true;
    let result = decompile_with_options(wasm, &options).expect("decompilation failed");
    assert!(
        result.source.contains("todo!"),
        "spec-only should have todo! in body"
    );
}

// -------------------------------------------------------------------------
// Smoke tests covering all 30 fixtures (18 deliverable + 10 extended + 2 crypto)
// -------------------------------------------------------------------------

const ALL_FIXTURES: &[(&str, &[u8])] = &[
    (
        "test_empty",
        include_bytes!("../../../tests/fixtures/test_empty.wasm"),
    ),
    (
        "test_empty2",
        include_bytes!("../../../tests/fixtures/test_empty2.wasm"),
    ),
    (
        "test_zero",
        include_bytes!("../../../tests/fixtures/test_zero.wasm"),
    ),
    (
        "test_add_u64",
        include_bytes!("../../../tests/fixtures/test_add_u64.wasm"),
    ),
    (
        "test_sub_u64",
        include_bytes!("../../../tests/fixtures/test_sub_u64.wasm"),
    ),
    (
        "test_guard_panic",
        include_bytes!("../../../tests/fixtures/test_guard_panic.wasm"),
    ),
    (
        "test_guard_multi",
        include_bytes!("../../../tests/fixtures/test_guard_multi.wasm"),
    ),
    (
        "test_select_folds",
        include_bytes!("../../../tests/fixtures/test_select_folds.wasm"),
    ),
    (
        "test_has_guard",
        include_bytes!("../../../tests/fixtures/test_has_guard.wasm"),
    ),
    (
        "test_add_u128",
        include_bytes!("../../../tests/fixtures/test_add_u128.wasm"),
    ),
    (
        "test_add_i128",
        include_bytes!("../../../tests/fixtures/test_add_i128.wasm"),
    ),
    (
        "test_tuples",
        include_bytes!("../../../tests/fixtures/test_tuples.wasm"),
    ),
    (
        "test_contract_data",
        include_bytes!("../../../tests/fixtures/test_contract_data.wasm"),
    ),
    (
        "test_mutability",
        include_bytes!("../../../tests/fixtures/test_mutability.wasm"),
    ),
    (
        "test_logging",
        include_bytes!("../../../tests/fixtures/test_logging.wasm"),
    ),
    (
        "test_generics",
        include_bytes!("../../../tests/fixtures/test_generics.wasm"),
    ),
    (
        "test_udt",
        include_bytes!("../../../tests/fixtures/test_udt.wasm"),
    ),
    (
        "test_errors",
        include_bytes!("../../../tests/fixtures/test_errors.wasm"),
    ),
    (
        "test_events",
        include_bytes!("../../../tests/fixtures/test_events.wasm"),
    ),
    (
        "test_constructor",
        include_bytes!("../../../tests/fixtures/test_constructor.wasm"),
    ),
    (
        "test_auth",
        include_bytes!("../../../tests/fixtures/test_auth.wasm"),
    ),
    (
        "test_account",
        include_bytes!("../../../tests/fixtures/test_account.wasm"),
    ),
    (
        "test_invoke_contract",
        include_bytes!("../../../tests/fixtures/test_invoke_contract.wasm"),
    ),
    // Extended scope (Tranche 2 fixture broadening)
    (
        "contract",
        include_bytes!("../../../tests/fixtures/contract.wasm"),
    ),
    (
        "contract_with_constructor",
        include_bytes!("../../../tests/fixtures/contract_with_constructor.wasm"),
    ),
    // NOTE: test_alloc is intentionally NOT here. Its `num_list` builds a vec
    // in a loop; the loop's pushes are still lost, and before issue #36 the
    // output fabricated a bare `Vec::new(&env)` return — deceptively clean,
    // silently wrong (always-empty). The honest output carries `todo!()`
    // holes, so it cannot pass the no-artifacts gate until loop-carried
    // collection recovery lands (issue #38).
    (
        "test_events_ref",
        include_bytes!("../../../tests/fixtures/test_events_ref.wasm"),
    ),
    (
        "test_fuzz",
        include_bytes!("../../../tests/fixtures/test_fuzz.wasm"),
    ),
    (
        "test_import_contract",
        include_bytes!("../../../tests/fixtures/test_import_contract.wasm"),
    ),
    (
        "test_liquidity_pool",
        include_bytes!("../../../tests/fixtures/test_liquidity_pool.wasm"),
    ),
    (
        "test_macros",
        include_bytes!("../../../tests/fixtures/test_macros.wasm"),
    ),
    (
        "test_modular",
        include_bytes!("../../../tests/fixtures/test_modular.wasm"),
    ),
    (
        "test_multiimpl",
        include_bytes!("../../../tests/fixtures/test_multiimpl.wasm"),
    ),
    (
        "test_bls",
        include_bytes!("../../../tests/fixtures/test_bls.wasm"),
    ),
    (
        "test_bn254",
        include_bytes!("../../../tests/fixtures/test_bn254.wasm"),
    ),
    // Level 5: trait-based contracts, associated types, workspace (Tranche 3)
    (
        "test_associated_types",
        include_bytes!("../../../tests/fixtures/test_associated_types.wasm"),
    ),
    (
        "test_associated_types_contracttrait",
        include_bytes!("../../../tests/fixtures/test_associated_types_contracttrait.wasm"),
    ),
    (
        "test_contracttrait_impl_full",
        include_bytes!("../../../tests/fixtures/test_contracttrait_impl_full.wasm"),
    ),
    (
        "test_contracttrait_impl_partial",
        include_bytes!("../../../tests/fixtures/test_contracttrait_impl_partial.wasm"),
    ),
    (
        "test_contracttrait_path_crate",
        include_bytes!("../../../tests/fixtures/test_contracttrait_path_crate.wasm"),
    ),
    (
        "test_contracttrait_path_global",
        include_bytes!("../../../tests/fixtures/test_contracttrait_path_global.wasm"),
    ),
    (
        "test_contracttrait_path_relative",
        include_bytes!("../../../tests/fixtures/test_contracttrait_path_relative.wasm"),
    ),
    (
        "test_contracttrait_path_self",
        include_bytes!("../../../tests/fixtures/test_contracttrait_path_self.wasm"),
    ),
    (
        "test_contracttrait_path_super",
        include_bytes!("../../../tests/fixtures/test_contracttrait_path_super.wasm"),
    ),
    (
        "test_workspace_contract",
        include_bytes!("../../../tests/fixtures/test_workspace_contract.wasm"),
    ),
];

#[test]
fn test_all_fixtures_decompile() {
    for (name, wasm) in ALL_FIXTURES {
        let result = decompile(wasm);
        assert!(result.is_ok(), "{name} failed: {:?}", result.err());
    }
}

// Fixtures with a known, tracked `todo!("unknown value")` gap that is NOT a
// truncation artifact.
//
// `test_liquidity_pool` (issue #74): `deposit`'s branches, guards (the
// division overflow guards included), amounts and share balances are
// recovered, but its integer square root (a self-recursive helper, for the
// first deposit's shares) is a hole. `swap`'s values are recovered; its user
// guards (`reserve_buy < out`, `sell_amount > in_max`, the constant-product
// check) branch straight to the trap tail and are not rendered yet.
//
// `import_contract`: `safe_add_with` / `safe_add_with_two` map a `try_call`
// result by hand (callee error 1 → `Err(Overflow)`, anything else →
// `Err(Abort)`). That mapping is not recovered, and the former fixed
// `.unwrap()` rendering diverged from the original under execution, so the
// result is an honest hole (`hole_try_invoke_results`) until the mapping is
// lifted.
//
// `events` / `events_ref`: the muxed id published by `transfer` (and, in the
// by-reference variant, the optional id in both functions) is not recovered;
// see `test_decompile_events` / `test_decompile_events_ref`.
//
// `constructor` / `contract_with_constructor`: the three values the
// constructor stores (`init_value`, `* 2`, `* 3`) are lost Val encodings, and
// `import_contract`'s `x` / `y` arguments are re-encoded `u64`s; each is a
// hole rather than the unused parameter guessed in its place, which read the
// computed values back wrong (issue #73).
const KNOWN_I128_TODO_FIXTURES: &[&str] = &[
    "test_constructor",
    "contract_with_constructor",
    "test_import_contract",
    "test_events",
    "test_events_ref",
    "test_liquidity_pool",
];

#[test]
fn test_all_fixtures_no_artifacts() {
    for (name, wasm) in ALL_FIXTURES {
        let source = decompile(wasm).unwrap_or_else(|e| panic!("{name} failed: {e}"));
        if !KNOWN_I128_TODO_FIXTURES.contains(name) {
            assert!(
                !source.contains("todo!(\"unknown value\")"),
                "{name} has todo!(\"unknown value\") artifact"
            );
        }
        assert!(
            !source.contains("todo!(\"host call"),
            "{name} has unresolved host call artifact"
        );
        // No fixture should fall back to a whole-empty-body placeholder. This guards
        // the enum-variants identity round-trip recovery (the data-carrying-enum
        // `fn f(v: E) -> E` decode→match→re-encode that previously stripped to an
        // empty body); applies to every fixture, including the known-i128 one.
        assert!(
            !source.contains("todo!(\"decompiled function body\")"),
            "{name} has an empty-body todo!(\"decompiled function body\") artifact"
        );
        // Check for unresolved var_N temporary names. Skipped for the known i128
        // fixtures: the unreconstructed share-math leaves intermediate `var_N`
        // operands (same root cause as the todo!() gap above).
        if !KNOWN_I128_TODO_FIXTURES.contains(name) {
            for word in source.split(|c: char| !c.is_alphanumeric() && c != '_') {
                assert!(
                    !(word.starts_with("var_")
                        && word.len() > 4
                        && word[4..].chars().all(|c| c.is_ascii_digit())),
                    "{name} has unresolved variable '{word}'"
                );
            }
        }
    }
}

// -------------------------------------------------------------------------
// Real-contract regression fixtures (issue #7)
//
// Large real Soroban DeFi contracts (Aquarius AMM, Blend lending) that spill
// aggregates to the shadow stack and dispatch on cross-contract `Result`s.
// They exercise the points-to model, dynamic offsets, and cycle handling at a
// scale the synthetic fixtures don't. Asserted to decompile without panicking —
// a frame-slot cycle or unbounded recursion here would have crashed the lifter.
// (They are intentionally NOT in ALL_FIXTURES: full reconstruction still leaves
// `todo!()` placeholders, so they can't pass the no-artifacts gate yet.)
// -------------------------------------------------------------------------

#[test]
fn aquarius_decompiles_without_panicking() {
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");
    assert!(
        src.contains("fn estimate_swap"),
        "estimate_swap should be emitted"
    );
}

// An inlined helper's bindings are named after its own WASM locals, and the
// caller's locals have the same indices. Spliced as they were, aqua's
// `apply_upgrade` read its deadline as `if has(&vp) { vp = get(&vp).unwrap() }`:
// the key and the value read under it were one variable. Each helper binding
// now gets its own id, so no read stores its value into its own key.
#[test]
fn aquarius_reads_never_overwrite_their_own_key() {
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");
    for line in src.lines() {
        let line = line.trim();
        let Some((lhs, rhs)) = line.split_once(" = env.storage()") else {
            continue;
        };
        let Some(key) = rhs
            .split_once(".get(&")
            .and_then(|(_, k)| k.split_once(')'))
            .map(|(k, _)| k)
        else {
            continue;
        };
        let lhs = lhs.trim_start_matches("let ").trim_start_matches("mut ");
        assert_ne!(lhs, key, "a read overwrites its own key: `{line}`");
    }
}

// Layer B (issue #12): the token-sort validation guard inlined into
// `estimate_swap` reaches its error via a multi-level `br_if` to a
// `fail_with_error` tail. Without recovery the condition surfaces as a bare
// `break` and the specific `TokensNotSorted` contract error is lost (the panic
// leaks out as a sibling stray that the optimizer drops). Assert the nested
// `if cond { panic_with_error!(…TokensNotSorted) }` is reconstructed, scoped to
// the `estimate_swap` body so an unrelated occurrence can't satisfy it.
#[test]
fn aquarius_estimate_swap_recovers_tokens_not_sorted_guard() {
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");
    let start = src
        .find("fn estimate_swap")
        .expect("estimate_swap should be emitted");
    let body = &src[start..];
    let end = body[1..]
        .find("\n    fn ")
        .map(|rel| rel + 1)
        .unwrap_or(body.len());
    let body = &body[..end];
    assert!(
        body.contains("TokensNotSorted"),
        "estimate_swap should recover the TokensNotSorted validation panic, got:\n{body}"
    );
    assert!(
        body.contains("panic_with_error!"),
        "TokensNotSorted should surface as a nested panic_with_error!, got:\n{body}"
    );
}

// `estimate_swap` looks up `token_in`/`token_out` with `Vec::first_index_of`, whose
// `Option<u32>` result the SDK decodes with a tiny helper and `br_table`s on the
// tag (`None`/object → unreachable, `Some(small)` → continue, i.e. `.unwrap()`).
// The tag load used to degrade to `UnknownVal`, discarding the match and rendering
// `if todo!("unknown value") == LiquidityPoolType::ConstantProduct { ... }`. Assert
// the decode is recovered to clean `.first_index_of(..).unwrap()` and the mislabeled
// enum comparison is gone, scoped to the `estimate_swap` body.
#[test]
fn aquarius_estimate_swap_recovers_first_index_of_unwrap() {
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");
    let start = src
        .find("fn estimate_swap(")
        .expect("estimate_swap should be emitted");
    let after = &src[start..];
    let brace_start = after.find('{').expect("no { after fn estimate_swap");
    let mut depth = 0i32;
    let mut end = after.len();
    for (i, c) in after[brace_start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = brace_start + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &after[..end];
    let body = &squashed(body).replace(' ', "");
    assert!(
        body.contains("first_index_of(token_in.clone()).unwrap()")
            && body.contains("first_index_of(token_out.clone()).unwrap()"),
        "estimate_swap should recover both first_index_of Option decodes as .unwrap(), got:\n{body}"
    );
    assert!(
        !body.contains("LiquidityPoolType::ConstantProduct"),
        "the first_index_of tag must not be mislabeled as a LiquidityPoolType match, got:\n{body}"
    );
    // Narrowed from a body-wide no-todo assert (issue #36): the body now
    // legitimately carries honest holes where an always-empty
    // `Map::<_, Val>::new(&env)` receiver used to be fabricated. The #12
    // regression this guards is the first_index_of RECEIVER/dispatch decaying
    // back to a lost value.
    assert!(
        !body.contains("first_index_of(todo!") && !body.contains("match todo!"),
        "the recovered first_index_of dispatch should leave no unknown-value todo!, got:\n{body}"
    );
}

#[test]
fn aquarius_recovers_tokens_sorted_validation_loop() {
    // The router's sorted+unique token validation is inlined into ~27 accessors and
    // lifts to a structurally-mangled loop (lost induction/bound, unconditional
    // mid-loop break) leaving ~4 todo!() each. Its intent is recovered from the
    // unique TokensNotSorted + DuplicatesNotAllowed error-code pair, and lifted to a
    // clean `for i in 0..(tokens.len() - 1) { ... }`.
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");

    let start = src
        .find("fn get_total_outstanding_reward")
        .expect("get_total_outstanding_reward should be emitted");
    let after = &src[start..];
    let brace_start = after.find('{').expect("no { after fn");
    let mut depth = 0i32;
    let mut end = brace_start;
    for (i, c) in after[brace_start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = brace_start + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &after[..end];
    assert!(
        body.contains("for i in 0..(tokens.len() - 1)"),
        "validation should lift to a clean for-loop, got:\n{body}"
    );
    assert!(
        body.contains("TokensNotSorted") && body.contains("DuplicatesNotAllowed"),
        "recovered validation must keep both panic conditions, got:\n{body}"
    );
    // The mangled loop's todo!()s (induction/bound) must be gone from the
    // recovered validation for-loop. Extract exactly the for-loop block by brace
    // matching (a robust boundary, independent of whatever code follows it).
    let val_start = body
        .find("for i in 0..(tokens.len() - 1)")
        .expect("for-loop present");
    let val = &body[val_start..];
    let vbrace = val.find('{').expect("no { after for");
    let mut d = 0i32;
    let mut vend = vbrace;
    for (i, c) in val[vbrace..].char_indices() {
        match c {
            '{' => d += 1,
            '}' => {
                d -= 1;
                if d == 0 {
                    vend = vbrace + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    assert!(
        !val[..vend].contains("todo!"),
        "recovered validation loop must have no todo!, got:\n{}",
        &val[..vend]
    );
}

#[test]
fn aquarius_recovers_invoke_return_types_and_drops_tag_assert_husks() {
    // A cross-contract `invoke_contract` whose result feeds the SDK's `Val -> T`
    // type assertion lifts as `invoke::<Val>(...); if todo!() != 69 { panic!() }`.
    // The tag (69 = I128Object) names the return type, so the invoke is typed
    // `::<i128>` and the husk is dropped — but only genuine type tags in bare-
    // panic assertion form; ambiguous tags (Tag::True == 1) stay untouched.
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");

    let start = src
        .find("fn get_total_outstanding_reward")
        .expect("get_total_outstanding_reward should be emitted");
    let after = &src[start..];
    let brace_start = after.find('{').expect("no { after fn");
    let mut depth = 0i32;
    let mut end = brace_start;
    for (i, c) in after[brace_start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = brace_start + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &after[..end];

    // The balance invoke's I128Object assertion recovers an `i128` return type.
    assert!(
        body.contains("invoke_contract::<i128>"),
        "i128 invoke return type should be recovered, got:\n{body}"
    );
    // The bare-panic type-tag assertion husks (I128Object / VecObject) are gone.
    assert!(
        !body.contains("!= 69 {") && !body.contains("!= 75 {"),
        "SDK Val->T type-assertion husks should be dropped, got:\n{body}"
    );
    // The `== 1` guards after the reward invokes are not ambiguous: they are
    // the typed invoke wrapper's test of its decoder's status (`i64.load;
    // i64.const 1; i64.eq; if unreachable`), which `decode_failure_traps`
    // proves is a failed decode's trap (issue #66). The calls are
    // `invoke_contract::<u128>`, which traps on that failure itself, and no
    // guard is left behind as a hole.
    assert!(
        body.contains("invoke_contract::<u128>"),
        "the decoded u128 invoke results should be typed, got:\n{body}"
    );
    assert!(
        !body.contains("if todo!(\"unknown value\") {\n            panic!();"),
        "a proven decode-failure trap should not be left as a hole, got:\n{body}"
    );
}

/// Issue #69: digicus's `for x in vec.iter()` loops are rebuilt from the
/// proven iterator protocol, with each exit where the bytecode puts it —
/// the duplicate check fails INSIDE the loop, the size limit is checked
/// once AFTER it — and the `repos` map read through its proven
/// `unwrap_or(Map::new(&env))` default.
#[test]
fn digicus_rebuilds_vec_iterator_loops() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let src = decompile(wasm).expect("digicus should decompile");
    assert_in_fn(
        &src,
        "pub fn add_repos",
        &[
            ".unwrap_or(Map::new(&env))",
            "in 0..repos.len()",
            "repos.get(",
            ".unwrap()",
            ".contains_key(",
            "panic_with_error!(&env, Error::RepoAlreadyExists)",
            ".set(",
            "Map::new(&env)",
            // after the loop
            ".len() < 256",
            "panic_with_error!(&env, Error::RepoLimitExceeded)",
            ".set(&String::from_str(&env, \"repos\")",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn remove_repos",
        &[
            "in 0..repos.len()",
            ".contains_key(",
            ".remove(",
            "panic_with_error!(&env, Error::RepoMissing)",
            ".set(&String::from_str(&env, \"repos\")",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn get_repos(",
        &[".unwrap_or(Map::new(&env))", ".keys()"],
    );
    assert_in_fn(
        &src,
        "pub fn get_issues_for_repo",
        &[
            // The missing repo's error is a guard before the read.
            ".contains_key(",
            "panic_with_error!(&env, Error::RepoMissing)",
            ".unwrap()",
        ],
    );
    for f in [
        "pub fn add_repos",
        "pub fn add_issues",
        "pub fn remove_repos",
        "pub fn remove_issues",
    ] {
        let start = src.find(f).unwrap();
        let end = start + src[start..].find("\n    pub fn ").unwrap();
        assert!(
            !src[start..end].contains("todo!("),
            "{f}:\n{}",
            &src[start..end]
        );
    }
}

/// Issue #69: digicus `version()` is a looped parse of a static version
/// string — a constant — and `clear_repos`'s admin check fails with the
/// contract's own error when no admin is stored (it rendered `.unwrap()`,
/// and the `repos` reset that follows was dropped).
#[test]
fn digicus_recovers_constant_version_and_auth_guard() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let src = decompile(wasm).expect("digicus should decompile");
    assert_in_fn(&src, "pub fn version", &["0"]);
    let start = src.find("pub fn version").unwrap();
    let end = start + src[start..].find("\n    pub fn ").unwrap();
    assert!(!src[start..end].contains("todo!("), "{}", &src[start..end]);
    assert_in_fn(
        &src,
        "pub fn clear_repos",
        &[
            ".get::<_, Address>(&String::from_str(&env, \"admin\"))",
            ".unwrap_or_else(|| panic_with_error!(&env, Error::Unauthorized))",
            ".require_auth()",
            ".set(",
            "&String::from_str(&env, \"repos\")",
            "Map::<soroban_sdk::Val, soroban_sdk::Val>::new(&env)",
        ],
    );
}

/// Issue #67: the aquarius fallible storage getters
/// (`get::<_, T>(&KEY).unwrap_or_else(|| panic_with_error!(e, ValueNotInitialized))`)
/// are recovered by EXECUTING the helper along every path, in the shapes the
/// tranche-6 window detector could not see: the Option decode fused into a
/// selector-keyed getter, and the `u32` payload getter over an sret helper.
/// Before, each rendered `if todo!("unknown value") { panic_with_error!(..) }`
/// with the value lost.
#[test]
fn aqua_rewards_recovers_fallible_getters_by_execution() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let src = decompile(wasm).expect("aqua-rewards should decompile");
    for (sig, ty, key) in [
        ("pub fn get_fee_fraction", "u32", "DataKey::FeeFraction"),
        ("pub fn get_pools_plane", "Address", "DataKey::Plane"),
    ] {
        let get = format!(".get::<_, {ty}>(&{key})");
        assert_in_fn(
            &src,
            sig,
            &[
                ".extend_ttl(2592000, 3110400)",
                &get,
                ".unwrap_or_else(|| panic_with_error!(&env, StorageError::ValueNotInitialized))",
            ],
        );
        let start = src.find(sig).unwrap();
        let end = start + src[start..].find("\n    pub fn ").unwrap();
        assert!(
            !src[start..end].contains("todo!("),
            "{sig} must be fully recovered:\n{}",
            &src[start..end]
        );
    }
}

/// Issue #73: xycloans's cross-contract calls carry what its bytecode
/// passes, or a hole.
///
/// - `transfer_from` is longer than a small symbol, so the SDK builds it
///   with `symbol_new_from_linear_memory`; executing the builder on its
///   static string proves the name.
/// - `borrow_erc` builds `exec_op`'s arguments `[self, token_id,
///   i128(amount), i128(fee)]` in a temporary array and copies it into the
///   call's buffer; the copy is read in address order (it read `[self, self,
///   token_id, ..]` before); `amount` is the decoded argument, and the fee,
///   whose limbs the lift does not know, is a hole (it read `true`).
/// - the SDK's `i128` encoder encodes exactly its limbs (`shares` and
///   `matured` returned `11`, the encoding of a leftover `0`, before they
///   read their balance).
#[test]
fn xycloans_calls_carry_their_bytecode_arguments() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/xycloans-CBV4OSTR.wasm");
    cov_mark::check!(symbol_new_call_executed);
    let src = decompile(wasm).expect("xycloans should decompile");
    assert_in_fn(
        &src,
        "pub fn borrow(",
        &[
            "&Symbol::new(&env, \"transfer_from\"),",
            "env.current_contract_address().into_val(&env),\n                    receiver_id.into_val(&env),\n                    env.current_contract_address().into_val(&env),\n                    todo!(\"unknown value\"),",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn borrow_erc(",
        &[
            "env.current_contract_address().into_val(&env),\n                    token_id.into_val(&env),\n                    amount.into_val(&env),\n                    todo!(\"unknown value\"),",
        ],
    );
    for sig in ["pub fn shares(", "pub fn matured("] {
        let start = src.find(sig).unwrap();
        let end = start + src[start..].find("\n    pub fn ").unwrap();
        assert!(
            !src[start..end].contains("\n        11\n"),
            "{sig} must not return the encoding of a leftover:\n{}",
            &src[start..end]
        );
    }
    assert!(!src.contains("&267"), "no encoding of a leftover is stored");
    assert!(
        !src.contains("true.into_val(&env)"),
        "no leftover is passed as `true`"
    );
}

/// Issue #66: the SDK's `invoke_contract::<()>` wrapper tests the call's
/// result for `Void` with `i64.ne; if; unreachable`, often inside a stack
/// frame. Its trap lifted as `if todo!() { panic!() }` after an
/// `invoke_contract::<Val>`; the call is now `invoke_contract::<()>` and the
/// trap is gone. A `()` call at the end of a value-returning function whose
/// value is lost is not that value (aqua-amm's `swap_chained`).
#[test]
fn unit_invoke_traps_fold_into_the_call() {
    cov_mark::check!(unit_invoke_check_folded);
    let backstop = include_bytes!("../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm");
    let src = decompile(backstop).expect("blend-backstop should decompile");
    assert_in_fn(
        &src,
        "pub fn drop(",
        &["env.invoke_contract::<()>(", "&symbol_short!(\"drop\"),"],
    );
    let amm = include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm");
    let src = decompile(amm).expect("aqua-amm should decompile");
    assert_in_fn(
        &src,
        "pub fn swap_chained(",
        &[
            "env.invoke_contract::<()>(",
            "&symbol_short!(\"transfer\"),",
            "        );\n        todo!(\"decompiled return value\")\n",
        ],
    );
}

/// Issue #66: a typed invoke wrapper decodes the call's `Val` through a
/// separate decoder and traps when its status says the decode failed, with
/// an `if` around the trap. The call is now `invoke_contract::<i128>`, the
/// trap goes, and the decoded value reaches its readers (blend pools'
/// `gulp_emissions` threshold). Two calls in a row stay two calls, and a
/// typed call whose binding nothing reads is not the function's value.
#[test]
fn typed_invoke_decode_traps_fold_into_the_call() {
    cov_mark::check!(decode_failure_if_traps);
    cov_mark::check!(lost_value_kept_after_typed_call);
    let backstop = include_bytes!("../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm");
    let src = decompile(backstop).expect("blend-backstop should decompile");
    assert_in_fn(
        &src,
        "pub fn pool_data(",
        &[
            "env.invoke_contract::<i128>(&b_token, &Symbol::new(&env, \"get_total_supply\"), vec![&env]);",
            "env.invoke_contract::<i128>(\n            &b_token,\n            &Symbol::new(&env, \"get_balance\"),",
            "        );\n        env.invoke_contract::<i128>(\n            &b_token,\n            &Symbol::new(&env, \"get_balance\"),",
            "        );\n        todo!(\"unknown value\")\n",
        ],
    );
    let pool = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    let src = decompile(pool).expect("blend-fixed-pool should decompile");
    assert!(src.contains("let gulp_emissions = env.invoke_contract::<i128>("));
    assert!(src.contains("if gulp_emissions >= 10000000 {"));
}

/// Issue #66: library arithmetic that goes through 256-bit host integers
/// (`soroban-fixed-point-math`'s `fixed_mul_floor` / `fixed_mul_ceil` with
/// the 256-bit retry, the SDK's `I256::to_i128`) is known by its exact
/// compiled code, and a call leaves its result unknown. Inlined, each call
/// was a run of holes around `while !todo!(..)` byte-copy loops: 277 of
/// them in a Blend pool, 28 in comet.
///
/// - a mul-div fails by itself for a product or a quotient out of range,
///   so its call stays a check: `if todo!(..) { panic!() }`;
/// - `gulp`'s `balance` call is made although nothing reads the amount
///   computed from it (an unread value leaves the calls inside it);
/// - `get_reserve` returns a `Reserve`, not the timestamp its accrual
///   reads last.
#[test]
fn fixed_point_helper_calls_are_holes_not_loops() {
    let pool = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    let src = {
        cov_mark::check!(math_helper_result_unknown);
        decompile(pool).expect("blend-fixed-pool should decompile")
    };
    let loops = src.matches("while !todo!(").count();
    // One of them stands in code after an array fill, dropped before
    // issue #68.
    assert!(loops <= 10, "{loops} loops over a hole");
    assert_in_fn(
        &src,
        "pub fn gulp",
        &[
            "env.invoke_contract::<i128>(\n            &asset,\n            &symbol_short!(\"balance\"),",
            "        if todo!(\"unknown value\") {\n            panic!();\n        }\n        env.storage().persistent().set::<_, soroban_sdk::Val>(",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn get_reserve(",
        &["        env.ledger().timestamp();\n        todo!(\"decompiled return value\")\n"],
    );
    let comet = include_bytes!("../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm");
    let src = decompile(comet).expect("comet should decompile");
    assert!(!src.contains("while !todo!("), "a loop over a hole:\n{src}");
}

/// Issue #73: xycloans's `i128` reads default to `0` and its `Result`
/// exits come from a table of `Val`s indexed by a code each path writes. The
/// reads were `get::<_, Val>(..).unwrap()` (a trap where the contract reads
/// `0`, with an unconditional TTL bump), the decoded `amount` a leftover, the
/// `amount <= 0` and `AlreadyInitialized` exits gone, and every path past a
/// token transfer cut by the transfer's result check read as `panic!()`.
#[test]
fn xycloans_reads_and_exits_are_recovered() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/xycloans-CBV4OSTR.wasm");
    cov_mark::check!(proto_defaulting_i128_getter_recovered);
    cov_mark::check!(proto_i128_option_getter_recovered);
    cov_mark::check!(unit_invoke_check_folded);
    cov_mark::check!(return_tail_copied_into_exact_arms);
    cov_mark::check!(block_guard_preset_error_returned);
    let src = decompile(wasm).expect("xycloans should decompile");
    assert_in_fn(
        &src,
        "pub fn shares(",
        &[
            ".has(&DataKey::Balance(addr.clone()))",
            ".get::<_, i128>(&DataKey::Balance(addr.clone()))\n            .unwrap_or(0)\n",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn initialize(",
        &[
            "if env.storage().instance().has(&DataKey::TokenId) {\n            return Err(Error::AlreadyInitialized);",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn deposit(",
        &[
            "if amount > 0 {",
            "env.invoke_contract::<()>(",
            ".set(&DataKey::TotSupply, &(tot_supply + amount));",
            "return Err(Error::InvalidAmount);",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn withdraw(",
        &[
            "if balance < amount {\n                return Err(Error::InvalidShareBalance);",
            ".set(&DataKey::TotSupply, &(tot_supply - amount));",
            "symbol_short!(\"withdrawn\")",
            "return Err(Error::InvalidAmount);",
        ],
    );
    assert_in_fn(
        &src,
        "pub fn update_fee_rewards(",
        &[".get::<_, i128>(&DataKey::FeePerShareParticular(addr.clone()))\n            .is_some()"],
    );
    for leftover in [
        ".get::<_, Val>(&DataKey::Balance",
        ".get::<_, Val>(&DataKey::FeePerShareParticular",
    ] {
        assert!(
            !src.contains(leftover),
            "no trapping read of a defaulting key: {leftover}"
        );
    }
    assert!(
        !src.contains("panic!()"),
        "no transfer result check read as a bare panic"
    );
}

/// Issue #73: `borrow_erc`'s `[Val; 4]` argument buffer is filled by a loop
/// whose exit arm runs the rest of the function and keeps the result code
/// in the loop counter. The lift ran the loop once and read the counter's
/// first value, `0`, as the code: `Err(Error::AlreadyInitialized)` on
/// success.
#[test]
fn xycloans_borrow_erc_returns_its_own_result() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/xycloans-CBV4OSTR.wasm");
    cov_mark::check!(fill_loop_unrolled);
    cov_mark::check!(block_loop_kept_whole);
    let src = decompile(wasm).expect("xycloans should decompile");
    assert_in_fn(
        &src,
        "pub fn borrow_erc(",
        &[
            "symbol_short!(\"exec_op\")",
            "env.current_contract_address().into_val(&env),\n                    token_id.into_val(&env),\n                    amount.into_val(&env),",
            "symbol_short!(\"borrow\")",
            "Ok(())\n",
        ],
    );
    let body = &src[src.find("pub fn borrow_erc(").unwrap()..];
    let body = &body[..body.find("pub fn borrow(").unwrap()];
    assert!(!body.contains("AlreadyInitialized"), "{body}");
}

/// Issue #73: `borrow` and `borrow_erc` return `Err(LoanNotRepaid)` when the
/// loan's repayment (`try_call(token, "transfer_from", ..)`) fails. The
/// inlined repayment check tests the call's `Val` tag for `Void`, sets its
/// result code to 4 or 7, and the caller returns `table[code]` unless it is
/// 7. The lift read the tag as unknown, dropped the test, and returned
/// `Ok(())` after a failed repayment, publishing the `borrow` event too.
#[test]
fn xycloans_borrow_returns_loan_not_repaid() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/xycloans-CBV4OSTR.wasm");
    cov_mark::check!(try_invoke_void_test_bound);
    cov_mark::check!(guarded_result_code_selected);
    cov_mark::check!(select_compare_folded);
    cov_mark::check!(select_refined_in_arm);
    let src = decompile(wasm).expect("xycloans should decompile");
    for f in ["pub fn borrow(", "pub fn borrow_erc("] {
        let start = src.find(f).unwrap();
        let end = start
            + 1
            + src[start + 1..]
                .find("\n    pub fn ")
                .unwrap_or(src.len() - start - 1);
        let body = &src[start..end];
        // One call, read through its binding.
        assert_eq!(body.matches("\"transfer_from\"").count(), 1, "{body}");
        assert!(
            body.contains("let transfer_from = env.try_invoke_contract::<(), soroban_sdk::Error>("),
            "{body}"
        );
        // The updates and the event run only after a repayment; a failed one
        // returns the error and publishes nothing.
        let repaid = "if transfer_from == Result::Ok(Result::Ok(())) {";
        let failed = "if transfer_from != Result::Ok(Result::Ok(())) {";
        let ok = body.find(repaid).expect(body);
        let event = body.find("symbol_short!(\"borrow\")").expect(body);
        let err = body.find("return Err(Error::LoanNotRepaid);").expect(body);
        // `if failed { error } else { event }`, or the other way round.
        let publish = match body.find(failed) {
            Some(at) => {
                assert!(at < err && err < event, "{body}");
                assert!(body[err..event].contains("} else {"), "{body}");
                at
            }
            None => {
                let at = body.rfind(repaid).expect(body);
                assert!(at < event && event < err, "{body}");
                assert!(body[event..err].contains("} else {"), "{body}");
                at
            }
        };
        assert!(ok < publish, "{body}");
        assert!(
            body[ok..publish].contains("DataKey::FeePerShareUniversal"),
            "{body}"
        );
    }
}

/// Issue #67 (and the class-A symptom of issue #80): a key-constructor fold
/// must never claim a storage GETTER. `i32.const <descriptor>; call $getter`
/// used to fold to the getter's own key, so the storage KEY was rendered
/// where the stored value belongs, with no `todo!()` to flag it.
#[test]
fn key_constructor_folds_do_not_claim_storage_getters() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm");
    let src = decompile(wasm).expect("aqua-amm should decompile");
    assert_in_fn(
        &src,
        "pub fn get_plane",
        &[
            ".get::<_, Address>(&vec![&env, symbol_short!(\"PoolPlane\")])",
            "panic_with_error!(&env, StorageError::ValueNotInitialized)",
        ],
    );
    let start = src.find("pub fn get_plane").unwrap();
    let end = start + src[start..].find("\n    pub fn ").unwrap();
    assert!(
        !src[start..end].contains("{\n        vec![&env"),
        "get_plane must not return its storage key:\n{}",
        &src[start..end]
    );
}

/// Issue #66 / #80: the plain `.unwrap()` storage getter is recovered by
/// execution too. Soroswap factory's setter guard is
/// `get::<_, Address>(&DataKey::FeeToSetter).unwrap().require_auth()`; it
/// used to render `DataKey::PairWasmHash.require_auth()` — a storage KEY
/// (and the wrong variant) where the stored signer belongs.
#[test]
fn soroswap_factory_recovers_unwrap_getter_and_its_key() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let src = decompile(wasm).expect("soroswap factory should decompile");
    assert_in_fn(
        &src,
        "pub fn set_fee_to",
        &[
            ".get::<_, Address>(&DataKey::FeeToSetter)",
            ".unwrap()",
            ".require_auth()",
        ],
    );
    assert!(
        !src.contains("DataKey::PairWasmHash.require_auth()"),
        "a storage key must never be the require_auth receiver:\n{src}"
    );
}

/// Issue #80 item 4 + the never-typed event publish: the two constructs
/// that kept soroswap factory from compiling after its getters were
/// recovered. A raw `U32Val`-space length constant decodes to the u32
/// length (`len() != 32`, not `!= 137438953472`), and no `publish` has
/// topics that are a bare `todo!()` with nothing to say its type.
///
/// The topics themselves are read since the fill loop in the helper that
/// publishes is unrolled (issue #68): `("SoroswapFactory", "init")`, a
/// text and a symbol. They are not the contract's `Pair`, a tuple struct
/// of two addresses that has their length and nothing else.
#[test]
fn soroswap_factory_decodes_len_compare_and_reads_event_topics() {
    cov_mark::check!(tuple_struct_ruled_out_by_a_constant);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let src = decompile(wasm).expect("soroswap factory should decompile");
    assert_in_fn(&src, "pub fn initialize", &["pair_wasm_hash.len() != 32"]);
    assert!(
        !src.contains("137438953472"),
        "raw Val length constant:\n{src}"
    );
    assert!(
        !src.contains(".publish(todo!("),
        "a never-typed publish must pin its type parameters:\n{src}"
    );
    assert_in_fn(
        &src,
        "pub fn initialize",
        &[
            "String::from_str(&env, \"SoroswapFactory\")",
            "symbol_short!(\"init\")",
            "InitializedEvent { setter }",
        ],
    );
    let packed: String = src.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(
        !packed.contains("publish(Pair("),
        "topics named as a struct:\n{src}"
    );
}

/// Issue #80: soroswap factory's `Result` exports keep their not-initialized
/// error path, in all three shapes the SDK lowers it to, and read the keys
/// the constructor really builds (`TotalPairs`, not its body-order successor
/// `PairAddressesNIndexed`).
#[test]
fn soroswap_factory_keeps_not_initialized_error_paths() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let src = decompile(wasm).expect("soroswap factory should decompile");
    // Tail value-`if`: `if init { Ok(v) } else { Err(E) }`, value recovered.
    assert_in_fn(
        &src,
        "pub fn all_pairs_length",
        &[
            ".has(&DataKey::TotalPairs)",
            ".get::<_, u32>(&DataKey::TotalPairs)",
            ".unwrap_or(0)",
            "Err(FactoryError::NotInitialized)",
        ],
    );
    // Error preset in a local, overwritten on the success path.
    assert_in_fn(
        &src,
        "pub fn set_fees_enabled",
        &[
            ".has(&DataKey::TotalPairs)",
            "return Err(FactoryError::NotInitialized)",
        ],
    );
    // Error carried out of a value block by `br_if`.
    assert_in_fn(
        &src,
        "pub fn all_pairs(",
        &[
            "!env.storage().instance().has(&DataKey::TotalPairs)",
            "return Err(FactoryError::NotInitialized)",
        ],
    );
    assert!(
        !src.contains("PairAddressesNIndexed\")"),
        "shifted key:\n{src}"
    );
}

/// Issue #80: a loop body is lifted once, so a read of a local the body
/// writes, before the write, holds its entry value on the first pass only.
/// fxdao's `migrate_deposits` walks `depositors` with a `U32Val` index that
/// is `4` (`U32Val(0)`) on entry, and band's `relay` walks `symbol_rates` with
/// a raw counter: every pass rendered element 0. The index is a hole now.
#[test]
fn a_loop_index_read_at_its_entry_value_is_a_hole() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    assert_in_fn(
        &src,
        "pub fn migrate_deposits",
        &["depositors.get_unchecked(todo!(\"unknown value\"))"],
    );
    assert!(
        !src.contains("depositors.get(0)") && !src.contains("depositors.get_unchecked(0)"),
        "a loop index read as its entry value:\n{src}"
    );
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("band should decompile");
    assert!(
        !src.contains("symbol_rates.get(0)") && !src.contains("symbol_rates.get_unchecked(0)"),
        "a loop index read as its entry value:\n{src}"
    );
    // The loop's test is the per-symbol getter's `Ok` tag (issue #80), not a
    // field of a `symbol_rates` element read at an unknown index.
    assert!(!src.contains("symbol_rates.get_unchecked("));
}

/// Issue #73: a union variant whose payload is a tuple is built from the
/// tuple, not from the `vec!` that encodes it. fxdao's
/// `DepositsStorageKeys::Deposit((Address, Address))` rendered as
/// `Deposit(vec![&env, asset, caller])` (E0308).
#[test]
fn a_tuple_payload_is_built_as_a_tuple() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    assert_in_fn(
        &src,
        "pub fn deposit",
        &["DepositsStorageKeys::Deposit((deposit_asset.clone(), caller.clone()))"],
    );
    assert!(
        !src.contains("Deposit(vec!"),
        "a tuple payload built as a vec:\n{src}"
    );
}

/// Issue #80: a token `transfer` made through the SDK's argument array is
/// called with its arguments. The array is filled with `Void` by a loop whose
/// exit copies the arguments in and calls; lifted once from the loop's entry,
/// the call read the `from` address as its amount too.
#[test]
fn a_transfer_through_the_argument_array_keeps_its_arguments() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    assert_in_fn(
        &src,
        "pub fn deposit",
        &[
            "&symbol_short!(\"transfer\")",
            "caller.into_val(&env),",
            "env.current_contract_address().into_val(&env),",
            "todo!(\"unknown value\"),",
        ],
    );
    let deposit = &src[src.find("pub fn deposit").unwrap()..];
    let deposit = &deposit[..deposit[1..]
        .find("pub fn ")
        .map_or(deposit.len(), |e| e + 1)];
    let flat: String = deposit.split_whitespace().collect();
    assert!(
        !flat.contains("env.current_contract_address().into_val(&env),caller.into_val(&env),]"),
        "the transfer's amount is its `from`:\n{deposit}"
    );
    assert!(
        !deposit.contains("loop {"),
        "the argument fill is still a loop:\n{deposit}"
    );
}

/// Issue #80: `if token.try_transfer(..).is_err() { panic_with_error!(..) }`.
/// The SDK's helper stores `2` for a result that is not an `Error`, and the
/// caller tests the status against it; it rendered as the call compared with
/// `2` (E0369), the call made twice. The call is bound and then tested: a
/// contract call is not written inside a condition (PR #274 review).
#[test]
fn a_try_call_status_test_is_is_err() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    assert_in_fn(
        &src,
        "pub fn deposit",
        &[
            "let transfer = env.try_invoke_contract::<soroban_sdk::Val, soroban_sdk::Error>(",
            "if transfer.is_err() {",
            "panic_with_error!(&env, ContractErrors::FundsDepositFailed);",
        ],
    );
    assert!(!src.contains(") != 2"), "a status compared with 2:\n{src}");
    assert_eq!(
        src.matches("try_invoke_contract").count(),
        4,
        "each transfer is made once:\n{src}"
    );
}

/// Issue #80: a value-producing `if` whose two arms the lifter cannot join
/// still leaves one value on the stack. Nothing was pushed, so the store of
/// the result read the operand below it: fxdao's deposit getter stored its
/// found flag where the caller then read the pool's `asset`, and
/// `deposit`'s `DepositAlreadyExists` guard tested `pool.asset`. The flag
/// is the getter's `if has(k) { ..; 1 } else { 0 }`, which is now joined as
/// the `has` test itself (issue #66).
#[test]
fn an_unjoined_if_value_keeps_the_stack_aligned() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    assert_in_fn(
        &src,
        "pub fn deposit",
        &[
            "if exists {\n            panic_with_error!(&env, ContractErrors::DepositAlreadyExists);",
        ],
    );
    assert!(
        !src.contains(".asset\n                    == 0"),
        "a deposit's existence read as its pool's asset:\n{src}"
    );
}

/// Issue #80: an inlined `if c { ..; return v } panic!()` is `if !c { panic!() }`
/// with `v` as the call's value, and a multiply's overflow-flag pointer holds
/// no limb of the product. comet's `join_pool` multiplies through an
/// overflow-checked helper whose flag is computed in a value-`if`: the flag
/// read as the product's low word (`if amount * 100000000000 != 0
/// { panic!() }`), or the helper's `return` ended the caller in `panic!()`.
#[test]
fn a_guarded_helper_return_before_its_trap_is_its_value() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm");
    let src = decompile(wasm).expect("comet should decompile");
    assert!(
        !src.contains("100000000000 != 0") && !src.contains("100000000000 == 0"),
        "an overflow flag read as the product:\n{src}"
    );
    assert_in_fn(
        &src,
        "pub fn join_pool",
        &[
            "extend_ttl(&DataKey::TotalShares",
            "panic_with_error!(&env, Error::ErrMathApprox);",
            ".set(&DataKey::AllRecordData, &",
            "&DataKeyToken::Balance(user.clone()),",
            "panic_with_error!(&env, Error::ErrFreezeOnlyWithdrawals);",
        ],
    );
}

/// A loop body is lifted once, so a comparison of two constants in it reads
/// a local the body updates at its entry value. blend's `[u8; 16]` decode
/// loop rendered `if 0 != 16`; the comparison is unknown.
#[test]
fn a_loop_compare_of_entry_constants_is_unknown() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    let src = decompile(wasm).expect("blend pool should decompile");
    assert!(!src.contains("if 0 != 16"), "a stale loop compare:\n{src}");
}

/// Issue #80: an inlined helper that returns a call's result and then traps
/// on the SDK's type check of it is a value, not the caller's `return`.
/// phoenix's `simulate_swap` returned its pool lookup.
#[test]
fn a_helper_return_before_its_type_trap_is_its_value() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm");
    let src = decompile(wasm).expect("phoenix multihop should decompile");
    assert_in_fn(
        &src,
        "pub fn simulate_swap",
        &["let query_for_pool_by_token_pair = env.invoke_contract::<soroban_sdk::Val>("],
    );
    assert!(
        !src.contains(
            "return env.invoke_contract::<soroban_sdk::Val>(\n                &factory_key,"
        ),
        "a pool lookup is returned:\n{src}"
    );
}

/// Issue #80: soroswap factory's `fees_enabled` returns its stored flag.
/// Its value block carries `false` out when the flag was never stored, then
/// returns the SDK's `bool` decode of the read, whose non-`bool` case leaves
/// to a trap. It rendered a discarded read and `todo!()`.
#[test]
fn soroswap_factory_fees_enabled_returns_its_flag() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let src = decompile(wasm).expect("soroswap factory should decompile");
    assert_in_fn(
        &src,
        "pub fn fees_enabled",
        &[
            "return Err(FactoryError::NotInitialized)",
            "if !env.storage().instance().has(&DataKey::FeesEnabled) {",
            "return Ok(false);",
            ".get::<_, bool>(&DataKey::FeesEnabled)",
            ".unwrap())",
        ],
    );
    let start = src.find("pub fn fees_enabled").unwrap();
    let end = start + src[start..].find("pub fn get_pair").unwrap();
    assert!(
        !src[start..end].contains("todo!("),
        "fees_enabled keeps a hole:\n{}",
        &src[start..end]
    );
}

#[test]
fn aquarius_recovers_descriptor_pointer_datakey_storage_keys() {
    // Long-symbol storage keys built via a constant descriptor-pointer chain
    // (`126 → 270 → 66 → 64 → encoder`): the `(i32 desc_ptr) -> i64` key
    // constructor reads a 1-byte enum discriminant from static data and builds the
    // key Symbol. Previously these accessors degraded to `get(&todo!())` because the
    // recovered symbol never reached the storage op; now the constructor resolves the
    // variant name from its own ordered string table, indexed by the discriminant.
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");

    let start = src
        .find("fn get_conc_pool_payment_amount")
        .expect("get_conc_pool_payment_amount should be emitted");
    let after = &src[start..];
    // Extract exactly the function body by matching braces.
    let brace_start = after.find('{').expect("no { after fn get_conc");
    let mut depth = 0i32;
    let mut end = brace_start;
    for (i, c) in after[brace_start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = brace_start + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &after[..end];
    assert!(
        body.contains(r#"Symbol::new(&env, "InitConcentratedPoolPaymentAmt")"#),
        "get_conc should recover the long-symbol DataKey, got:\n{body}"
    );
    assert!(
        !body.contains("todo!"),
        "get_conc should have no todo! after key recovery, got:\n{body}"
    );

    // Sibling accessors through the same constructor resolve their own discriminants.
    // `get_init_pool_payment_token` must READ storage under that key — before
    // issue #67 the key fold claimed the whole getter and the bare key symbol
    // was returned where the stored Address belongs, which also satisfied a
    // plain `contains` on the symbol.
    assert_in_fn(
        &src,
        "pub fn get_init_pool_payment_token",
        &[
            ".get::<_, Address>(&vec![&env, Symbol::new(&env, \"InitPoolPaymentToken\")])",
            "panic_with_error!(&env, StorageError::ValueNotInitialized)",
        ],
    );
    assert!(
        src.contains(r#"Symbol::new(&env, "InitStablePoolPaymentAmount")"#),
        "get_stable_pool_payment_amount should recover its key symbol"
    );
}

// TODO(#11): inspection harness for the still-truncated `estimate_swap` case.
// The locus-1 CFG-of-safety-net-unreachable fix landed but does not address
// estimate_swap, whose truncation is driven by a top-level `PanicWithError`
// from an inlined `call $fail_with_error` (separate follow-up).
#[test]
#[ignore]
fn _dump_aquarius_estimate_swap() {
    let wasm = include_bytes!("../../../tests/fixtures/aquarius.wasm");
    let src = decompile(wasm).expect("aquarius.wasm should decompile");
    let Some(start) = src.find("fn estimate_swap") else {
        panic!("estimate_swap not found in output");
    };
    let after = &src[start..];
    let brace_start = after.find('{').expect("no { after fn estimate_swap");
    let mut depth = 0i32;
    let mut end = brace_start;
    for (i, c) in after[brace_start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = brace_start + i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    eprintln!("--- estimate_swap body ---\n{}\n--- end ---", &after[..end]);
}

// TODO(#11): same as above for the test_fuzz `run` function — kept as a
// canary for any future regression that might confuse user-explicit `panic!()`
// (which compiles to `call $rust_panic_helper; unreachable`) with a safety-net
// trap.
#[test]
#[ignore]
fn _dump_test_fuzz_run() {
    let wasm = include_bytes!("../../../tests/fixtures/test_fuzz.wasm");
    let src = decompile(wasm).expect("test_fuzz.wasm should decompile");
    eprintln!("--- full test_fuzz source ---\n{}\n--- end ---", src);
}

// TODO(#11): count todo!() occurrences in aquarius/blend to track progress.
// Note: this count is a *surface* metric, not a quality one. Fixing truncation
// elsewhere typically EXPOSES previously-hidden code that contains more
// `todo!()` placeholders, so the number can go up while decompilation quality
// improves. Compare against the body shape (see _dump_*) when interpreting.
//
// Phase-3 baseline (constant-`br_table` dispatch folding landed): aquarius 726,
// blend 74 — down from aquarius 1118 after `fold_constant_matches` learned to
// evaluate mixed-literal-type constant selectors (`i64(2) - i32(1)`) via
// `const_eval_i128`, collapsing inlined storage-key builders to their single
// live arm. The remaining tail is the hard class: host-call results / frame-slot
// values the lifter degrades to `UnknownVal` across control-flow boundaries
// (~252 in guards, ~171 in runtime-discriminant dispatches, ~28 loop-carry
// inits). Recovering those needs lifter SSA/loop-carry propagation, not an
// optimizer rewrite.
#[test]
#[ignore]
fn _count_aquarius_blend_todos() {
    let aquarius = decompile(include_bytes!("../../../tests/fixtures/aquarius.wasm"))
        .expect("aquarius decompile");
    let blend =
        decompile(include_bytes!("../../../tests/fixtures/blend.wasm")).expect("blend decompile");
    eprintln!(
        "[#11 progress] aquarius todo!() count = {}",
        aquarius.matches("todo!(").count()
    );
    eprintln!(
        "[#11 progress] blend todo!() count = {}",
        blend.matches("todo!(").count()
    );
}

#[test]
fn blend_decompiles_without_panicking() {
    let wasm = include_bytes!("../../../tests/fixtures/blend.wasm");
    let src = decompile(wasm).expect("blend.wasm should decompile");
    assert!(!src.is_empty(), "blend should produce output");
}

// -------------------------------------------------------------------------
// Snapshot tests
//
// Substring assertions (`assert_ordered` / `assert_in_fn`) catch missing
// content but accept any whitespace, attribute order, or trailing junk.
// Snapshot the three most attribute-heavy fixtures so the full decompiled
// shape (line breaks, attribute order, trailing newlines) is regression-
// protected end-to-end. Run `cargo insta review` to accept intentional
// changes.
// -------------------------------------------------------------------------

#[test]
fn snapshot_test_errors() {
    let wasm = include_bytes!("../../../tests/fixtures/test_errors.wasm");
    let source = decompile(wasm).expect("decompile test_errors");
    insta::assert_snapshot!("test_errors", source);
}

#[test]
fn snapshot_test_events() {
    let wasm = include_bytes!("../../../tests/fixtures/test_events.wasm");
    let source = decompile(wasm).expect("decompile test_events");
    insta::assert_snapshot!("test_events", source);
}

#[test]
fn snapshot_contract_with_constructor() {
    let wasm = include_bytes!("../../../tests/fixtures/contract_with_constructor.wasm");
    let source = decompile(wasm).expect("decompile contract_with_constructor");
    insta::assert_snapshot!("contract_with_constructor", source);
}

/// Issue #38 t22 (#61): fully-static symbol-builder loops are EVALUATED at
/// lift time, so fxdao-oracle's storage keys are real symbols instead of the
/// fabricated tag-only `vec![&env, 14]` (an empty `SymbolSmall`).
///
/// Issue #80 follow-up: WHICH symbol is decided by executing the key
/// constructor, not by indexing its variant strings in body order. This
/// constructor niche-encodes its enum (`AssetRecord`'s payload occupies
/// discriminants 0/1, so the unit variant `AssetsData` is discriminant 2 and
/// its arm comes FIRST); the body-order shortcut read these keys as
/// `AssetRecord`, a payload variant with no payload.
#[test]
fn fxdao_oracle_recovers_real_symbol_keys() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm");
    let source = decompile(wasm).expect("decompile fxdao-oracle");
    assert!(
        source.contains(".get::<_, AssetsData>(&AssetsKeys::AssetsData)"),
        "the executed constructor yields the AssetsData key:\n{}",
        &source[..source.len().min(4000)]
    );
    assert!(
        !source.contains("Symbol::new(&env, \"AssetRecord\")"),
        "a payload variant must not appear as a bare unit key"
    );
    assert!(
        !source.contains("vec![&env, 14]"),
        "the fabricated tag-only SymbolSmall key must be gone"
    );
}

/// Regression for issue #6 (iterative/fixpoint dataflow over loops). A bounded
/// loop with a loop-carried accumulator must recover the accumulation as a
/// mutable variable the loop updates, instead of dropping the loop body and
/// emitting `todo!()`. The fixture computes `sum(0..5)`.
#[test]
fn loop_carried_accumulator_is_recovered() {
    // The accumulator seeds from a PARAM so the const-loop evaluator (issue
    // #38 t22) cannot fold the whole loop — this test pins the carried
    // PROMOTION rendering; `fully_static_loop_folds_to_constant` pins the
    // fold.
    let wat = r#"(module
      (func (export "accumulate") (param $base i64) (result i64)
        (local $i i64) (local $acc i64)
        (local.set $i (i64.const 0))
        (local.set $acc (local.get $base))
        (block $exit
          (loop $top
            (br_if $exit (i64.eq (local.get $i) (i64.const 5)))
            (local.set $acc (i64.add (local.get $acc) (local.get $i)))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $top)))
        (local.get $acc)))"#;
    let wasm = wat::parse_str(wat).expect("assemble wat");
    let source = decompile(&wasm).expect("decompilation failed");

    // The loop body is recovered, not dropped to a stub.
    assert!(
        !source.contains("todo!"),
        "loop dropped to todo!():\n{source}"
    );
    // The accumulator (var_1) becomes a `let mut` declared before the loop.
    assert!(
        source.contains("let mut var_2 = arg0"),
        "accumulator not recovered as a param-seeded `let mut`:\n{source}"
    );
    // The counter is dead after the loop, so the counted loop renders as a
    // `for` over the recovered range (DoD #2) rather than a `while`.
    assert!(
        source.contains("for var_1 in 0..5"),
        "counted loop not rendered as a `for` range:\n{source}"
    );
    // The accumulation `acc = acc + i` runs in the loop body, and the explicit
    // counter step is gone (the range steps it).
    assert!(
        source.contains("var_2 = (var_2 + var_1)"),
        "accumulation not recovered:\n{source}"
    );
    assert!(
        !source.contains("var_1 = (var_1 + 1)"),
        "counter step should be subsumed by the `for` range:\n{source}"
    );
    // The function returns the accumulated value.
    assert!(
        source.contains("var_2\n") || source.contains("var_2 }"),
        "missing tail return of accumulator:\n{source}"
    );
}

/// Regression for issue #6 — the headline aquarius case: a loop-carried
/// accumulator spilled to the shadow-stack frame (the Rust SDK's
/// `global.get 0; i32.sub; local.tee; global.set 0` frame) round-trips through
/// linear memory each iteration. Baseline degraded the self-referential slot to
/// `UnknownVal` and the function returned nothing (`todo!`). It must now be
/// promoted to a `let mut` scalar the loop mutates, and the post-loop load must
/// return it. The fixture computes `sum(0..5)` through a frame slot.
#[test]
fn loop_carried_frame_slot_accumulator_is_recovered() {
    let wat = r#"(module
      (memory (export "memory") 1)
      (global (mut i32) (i32.const 65536))
      (func (export "sum_spilled") (result i64)
        (local $fp i32) (local $i i64)
        (global.set 0 (local.tee $fp (i32.sub (global.get 0) (i32.const 16))))
        (i64.store offset=8 (local.get $fp) (i64.const 0))
        (local.set $i (i64.const 0))
        (block $exit
          (loop $top
            (br_if $exit (i64.eq (local.get $i) (i64.const 5)))
            (i64.store offset=8 (local.get $fp)
              (i64.add (i64.load offset=8 (local.get $fp)) (local.get $i)))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $top)))
        (global.set 0 (i32.add (local.get $fp) (i32.const 16)))
        (i64.load offset=8 (local.get $fp))))"#;
    let wasm = wat::parse_str(wat).expect("assemble wat");
    let source = decompile(&wasm).expect("decompilation failed");

    // The spilled value is recovered: no dropped body, a `while`, and the
    // accumulator + counter both become mutable variables the loop updates.
    assert!(
        !source.contains("todo!"),
        "spilled accumulator dropped to todo!():\n{source}"
    );
    // The promoted frame slot becomes a `let mut` and the counted loop renders
    // as a `for` over the recovered range with the counter scoped to it.
    assert!(
        source.contains("let mut") && source.contains("for var_1 in 0..5"),
        "frame-slot loop not recovered as a `for` range:\n{source}"
    );
    // The accumulator (promoted frame slot var_2) is summed across iterations
    // and returned.
    assert!(
        source.contains("var_2 = (var_2 + var_1)"),
        "spilled accumulation not recovered:\n{source}"
    );
}

/// Issue #6 robustness: step, direction, and liveness variants of recovered
/// counted loops, plus a never-crash check for unhandled shapes.
#[test]
fn loop_recovery_loop_variants() {
    let decomp = |wat: &str| {
        let wasm = wat::parse_str(wat).expect("wat assembles");
        decompile(&wasm).expect("decompile must not error")
    };

    // Non-unit step renders a `.step_by` range (param-seeded accumulator so
    // the const-loop evaluator cannot fold the loop away).
    let step2 = decomp(
        r#"(module (func (export "f") (param $b i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $i (i64.const 0)) (local.set $acc (local.get $b))
            (block $e (loop $t
              (br_if $e (i64.eq (local.get $i) (i64.const 6)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.add (local.get $i) (i64.const 2))) (br $t)))
            (local.get $acc)))"#,
    );
    assert!(
        step2.contains("for var_1 in (0..6).step_by(2)"),
        "non-unit step not rendered as step_by range:\n{step2}"
    );
    assert!(
        !step2.contains("todo!"),
        "step2 regressed to todo!:\n{step2}"
    );

    // A descending counter is recovered but stays a `while` (a `for` range can't
    // count down), not dropped to `todo!`.
    let down = decomp(
        r#"(module (func (export "f") (param $b i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $i (i64.const 5)) (local.set $acc (local.get $b))
            (block $e (loop $t
              (br_if $e (i64.eq (local.get $i) (i64.const 0)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.sub (local.get $i) (i64.const 1))) (br $t)))
            (local.get $acc)))"#,
    );
    assert!(
        down.contains("while var_1 != 0") && !down.contains("for var_1"),
        "descending counter should stay a while, not a for:\n{down}"
    );
    assert!(
        !down.contains("todo!"),
        "countdown regressed to todo!:\n{down}"
    );

    // A counter read after the loop is live-out: `for` would scope it away, so
    // the loop must stay a `while`.
    let live = decomp(
        r#"(module (func (export "f") (param $b i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $i (i64.const 0)) (local.set $acc (local.get $b))
            (block $e (loop $t
              (br_if $e (i64.eq (local.get $i) (i64.const 5)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.add (local.get $i) (i64.const 1))) (br $t)))
            (i64.add (local.get $i) (local.get $acc))))"#,
    );
    assert!(
        live.contains("while var_1 != 5") && !live.contains("for var_1"),
        "live-out counter must keep the loop a while:\n{live}"
    );

    // Unhandled shapes must degrade gracefully (no panic, no error) — nested
    // counted loops and an infinite loop with no counter.
    let _ = decomp(
        r#"(module (func (export "f") (result i64)
            (local $i i64) (local $j i64) (local $acc i64)
            (local.set $acc (i64.const 0)) (local.set $i (i64.const 0))
            (block $eo (loop $to
              (br_if $eo (i64.eq (local.get $i) (i64.const 3)))
              (local.set $j (i64.const 0))
              (block $ei (loop $ti
                (br_if $ei (i64.eq (local.get $j) (i64.const 3)))
                (local.set $acc (i64.add (local.get $acc) (local.get $j)))
                (local.set $j (i64.add (local.get $j) (i64.const 1))) (br $ti)))
              (local.set $i (i64.add (local.get $i) (i64.const 1))) (br $to)))
            (local.get $acc)))"#,
    );
    let _ = decomp(r#"(module (func (export "f") (loop $t (br $t))))"#);

    // A step that does not evenly reach the `== end` bound must NOT become a
    // `for` range (it would change the iteration count); it stays a `while`.
    let nondiv = decomp(
        r#"(module (func (export "f") (param $b i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $i (i64.const 0)) (local.set $acc (local.get $b))
            (block $e (loop $t
              (br_if $e (i64.eq (local.get $i) (i64.const 5)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.add (local.get $i) (i64.const 2))) (br $t)))
            (local.get $acc)))"#,
    );
    assert!(
        !nondiv.contains("for var_1"),
        "non-dividing step must not become a for range:\n{nondiv}"
    );

    // An accumulator initialized from a parameter (non-literal seed) IS
    // recovered (issue #38 seed-admissibility widening): the seed is
    // effect-free, so `let mut var_N = arg0` is a faithful initializer. The
    // mutable let must keep its `var_N` name — renaming it onto the param
    // (`let mut arg0 = arg0`) would be dropped by `remove_self_assignments`,
    // leaving an assignment to the immutable param (the hazard the old
    // literal-only gate guarded against, now closed in
    // `propagate_variable_names` itself).
    let param_init = decomp(
        r#"(module (func (export "f") (param $base i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $acc (local.get $base)) (local.set $i (i64.const 0))
            (block $e (loop $t
              (br_if $e (i64.eq (local.get $i) (i64.const 5)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.add (local.get $i) (i64.const 1))) (br $t)))
            (local.get $acc)))"#,
    );
    assert!(
        !param_init.contains("arg0 = ") && !param_init.contains("arg0 +="),
        "must not emit assignment to an immutable parameter:\n{param_init}"
    );
    assert!(
        param_init.contains("= arg0;") && param_init.contains("let mut"),
        "param-seeded accumulator must recover as a mutable let seeded from the param:\n{param_init}"
    );
    assert!(
        !param_init.contains("todo!"),
        "param-seeded accumulator regressed to todo!:\n{param_init}"
    );

    // A variable exit bound (`i < n` against another local — here a param)
    // is a bounded index walk like any constant bound (issue #38 exit-shape
    // widening): the accumulator recovers, and the loop renders as a `while`
    // against the bound.
    let var_bound = decomp(
        r#"(module (func (export "f") (param $base i64) (param $n i64) (result i64)
            (local $i i64) (local $acc i64)
            (local.set $acc (local.get $base)) (local.set $i (i64.const 0))
            (block $e (loop $t
              (br_if $e (i64.ge_u (local.get $i) (local.get $n)))
              (local.set $acc (i64.add (local.get $acc) (local.get $i)))
              (local.set $i (i64.add (local.get $i) (i64.const 1))) (br $t)))
            (local.get $acc)))"#,
    );
    assert!(
        var_bound.contains("while") && var_bound.contains("arg1"),
        "variable-bound accumulator loop must render as a while against the bound:\n{var_bound}"
    );
    assert!(
        var_bound.contains("= arg0;") && var_bound.contains("let mut"),
        "variable-bound accumulator must recover its param seed:\n{var_bound}"
    );
    assert!(
        !var_bound.contains("todo!"),
        "variable-bound accumulator regressed to todo!:\n{var_bound}"
    );
}

/// `spec_only` skips body lifting entirely, so grading the resulting empty
/// bodies would report a fully-recovered contract as mostly "logic lost". The
/// report must therefore be absent, not zeroed — an unmeasured result must not
/// be mistakable for a measured one.
#[test]
fn spec_only_yields_no_recovery_report() {
    let wasm = include_bytes!("../../../tests/fixtures/test_add_u64.wasm");

    let full = soroban_ret::decompile_with_options(wasm, &soroban_ret::DecompileOptions::default())
        .expect("decompile");
    let report = full.recovery.expect("recovery present without spec_only");
    assert_eq!(report.lost(), 0, "fixture is fully recovered");
    assert_eq!(report.fully_recovered(), report.spec_functions());

    let mut opts = soroban_ret::DecompileOptions::default();
    opts.spec_only = true;
    let spec = soroban_ret::decompile_with_options(wasm, &opts).expect("decompile spec_only");
    assert!(
        spec.recovery.is_none(),
        "spec_only must not produce a recovery report"
    );
}

/// Issue #81: a function whose last line is `todo!("decompiled return value")`
/// traps where it should return, and a function that never reads one of its
/// parameters has lost the logic that used it. Neither is "recovered", and
/// the report says which sign it saw.
#[test]
fn incomplete_functions_are_not_graded_recovered() {
    let grade = |wasm: &[u8], name: &str| {
        let result =
            soroban_ret::decompile_with_options(wasm, &soroban_ret::DecompileOptions::default())
                .expect("decompile");
        let report = result.recovery.expect("recovery report");
        let f = report
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("{name} in report"))
            .clone();
        (f, report.artifacts)
    };

    let emitter = include_bytes!("../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm");
    let (f, artifacts) = grade(emitter, "get_queued_swap");
    assert!(!f.status.is_fully_recovered(), "{f:?}");
    assert!(
        f.incomplete.iter().any(|s| s.contains("return value")),
        "{f:?}"
    );
    assert!(artifacts.return_value > 0, "the marker is counted");

    let factory = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let (f, _) = grade(factory, "create_pair");
    assert!(!f.status.is_fully_recovered(), "{f:?}");
    assert!(!f.incomplete.is_empty(), "{f:?}");

    // band's relayer loop reads `addresses` since issue #139, but its loop
    // test and index are still holes. (Until #139 the loop was lost and
    // `addresses` was never read; before that, xycloans's `withdraw` was
    // the example until its decoded `amount` was recovered.)
    let band = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let (f, _) = grade(band, "add_relayers");
    assert!(!f.status.is_fully_recovered(), "{f:?}");
}

/// No function graded fully recovered has a `todo!` in its emitted body, in
/// any corpus contract or fixture. The grader walks the IR and codegen can
/// add holes of its own; this ties the two together.
#[test]
fn no_fully_recovered_function_contains_a_hole() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<std::path::PathBuf> = ["benchmark-data/mainnet", "tests/fixtures"]
        .iter()
        .flat_map(|dir| std::fs::read_dir(root.join(dir)).expect("read dir"))
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "wasm"))
        .collect();
    paths.sort();

    // The name a spec function is emitted under (codegen's `safe_ident`).
    let emitted_name = |name: &str| -> String {
        let mut out: String = name
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            out.insert(0, '_');
        }
        out
    };
    // Both spellings: `prettyplease` writes `todo !(` in some positions.
    let has_hole = |body: &str| body.contains("todo!") || body.contains("todo !");

    // (functions checked, offenders) for one contract. Nothing is skipped:
    // a contract that does not decompile, has no report, or a function that
    // cannot be found in the source fails the test by name.
    let check = |path: &std::path::PathBuf| -> (usize, Vec<String>) {
        let contract = path.file_stem().unwrap().to_string_lossy().to_string();
        let wasm = std::fs::read(path).expect("read wasm");
        let result =
            soroban_ret::decompile_with_options(&wasm, &soroban_ret::DecompileOptions::default())
                .unwrap_or_else(|e| panic!("{contract} does not decompile: {e:?}"));
        let report = result
            .recovery
            .unwrap_or_else(|| panic!("{contract} has no recovery report"));
        let mut checked = 0;
        let mut offenders = Vec::new();
        for f in report
            .functions
            .iter()
            .filter(|f| f.status.is_fully_recovered())
        {
            let name = emitted_name(&f.name);
            // Plain, raw (`r#type`) or suffixed (`self_`) for keywords.
            let start = [
                format!("fn {name}("),
                format!("fn r#{name}("),
                format!("fn {name}_("),
            ]
            .iter()
            .find_map(|needle| result.source.find(needle))
            .unwrap_or_else(|| panic!("{contract}::{} is not in the source", f.name));
            let rest = &result.source[start + 1..];
            let end = rest.find("\n    pub fn ").unwrap_or(rest.len());
            checked += 1;
            if has_hole(&rest[..end]) {
                offenders.push(format!("{contract}::{}", f.name));
            }
        }
        (checked, offenders)
    };

    // The large contracts dominate; decompile them side by side.
    let results: Vec<(usize, Vec<String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = paths
            .iter()
            .map(|path| scope.spawn(|| check(path)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("decompile thread"))
            .collect()
    });
    let checked: usize = results.iter().map(|r| r.0).sum();
    let offenders: Vec<&String> = results.iter().flat_map(|r| &r.1).collect();
    assert!(checked > 200, "only {checked} functions checked");
    assert!(
        offenders.is_empty(),
        "graded fully recovered but the body has a hole: {offenders:?}"
    );
}

/// Wrong values that only surfaced as compile errors (campaign stage 3a).
/// Each would compile, silently wrong, once the errors around it were fixed.
#[test]
fn wrong_values_exposed_by_compile_errors_are_gone() {
    let source = |wasm: &[u8]| {
        soroban_ret::decompile_with_options(wasm, &soroban_ret::DecompileOptions::default())
            .expect("decompile")
            .source
    };
    let compact = |s: &str| s.split_whitespace().collect::<String>();

    // The SDK `storage.get` helper writes `{present, value}`; inlining kept
    // the KEY in the value slot, so the token contract was "called" at the
    // storage key. The value read under the key is the address.
    let emitter = compact(&source(include_bytes!(
        "../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm"
    )));
    assert!(
        !emitter.contains(r#"invoke_contract::<soroban_sdk::Val>(&symbol_short!("BToken")"#),
        "the storage key is called as a contract"
    );
    assert!(emitter.contains(
        r#"letb_token=env.storage().instance().get::<_,Address>(&symbol_short!("BToken"));"#
    ));
    // The call's decoded `i128` result is typed (issue #66).
    assert!(emitter.contains(r#"invoke_contract::<i128>(&b_token.clone().unwrap()"#));

    // An `Address` compared with an integer: a tag check on a lost operand.
    let pool = source(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ));
    assert!(!pool.contains("current_contract_address() != 0"));

    // `extend_to` built in Val space: `sequence() + U32Val(483840)`.
    let vault = source(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm"
    ));
    assert!(!vault.contains("2078076976496644"));
    assert!(vault.contains("env.ledger().sequence() + 483840"));

    // `return 0` in `-> Address`.
    let amm = source(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ));
    let start = amm.find("pub fn get_future_address(").expect("function");
    let body = &amm[start..start + amm[start..].find("\n    pub fn ").unwrap()];
    assert!(!body.contains("return 0;"), "{body}");
}

/// Campaign stage 3b: a storage read gets the type the contract writes under
/// its key (`get::<_, T>(&key)`), and only that. A decode alone does not type
/// a key: inside inlined helpers the lifter can attach the wrong key to it.
#[test]
fn storage_reads_get_the_type_the_contract_writes() {
    let source = |wasm: &[u8]| {
        soroban_ret::decompile_with_options(wasm, &soroban_ret::DecompileOptions::default())
            .expect("decompile")
            .source
    };
    let compact = |s: &str| s.split_whitespace().collect::<String>();
    let body_of = |src: &str, name: &str| {
        let start = src.find(&format!("pub fn {name}(")).expect("function");
        let end = src[start..]
            .find("\n    pub fn ")
            .unwrap_or(src.len() - start);
        src[start..start + end].to_string()
    };

    // `CoreData` is written from a `CoreData` parameter.
    let oracle = source(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ));
    assert!(compact(&oracle).contains("get::<_,CoreData>(&vp).unwrap().adm"));
    // `resolution() -> u32` returned the whole stored struct; the bytecode
    // returns its `tick` field, which the lifter lost. Same for the other
    // single-field getters.
    for (name, read) in [
        // An `Option` getter's read: missing is not a trap there.
        ("resolution", "get::<_,CoreData>(&vp);todo!("),
        ("decimals", "get::<_,CoreData>(&vp);todo!("),
        (
            "base",
            "get::<_,AssetsData>(&AssetsKeys::AssetsData).unwrap();todo!(",
        ),
        (
            "assets",
            "get::<_,AssetsData>(&AssetsKeys::AssetsData).unwrap();todo!(",
        ),
    ] {
        let body = compact(&body_of(&oracle, name));
        assert!(body.contains(read), "{name}: {body}");
    }

    // `Admin` / `FactoryKey` are written from `Address` parameters.
    let phoenix = compact(&source(include_bytes!(
        "../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm"
    )));
    assert!(phoenix.contains("get::<_,Address>(&DataKey::FactoryKey)"));
    assert!(!phoenix.contains(".get(&DataKey::Admin)"));

    // blend-backstop decodes a `{q4w, shares}` struct from a read the lifter
    // keyed `PoolBalance(pool)`; nothing writes that key with that type, so
    // the read is not typed from the decode.
    let backstop = compact(&source(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    )));
    assert!(!backstop.contains("get::<_,UserBalance>(&BackstopDataKey::PoolBalance"));
    let pool = source(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ));
    assert!(!compact(&pool).contains("get::<_,AuctionData>(&PoolDataKey::ResConfig"));
    // `accept_admin` started from the storage KEY as the admin's default.
    assert!(
        !body_of(&pool, "accept_admin").contains(r#"let mut var_0 = symbol_short!("PropAdmin")"#)
    );
}

/// Stage 3c: one wasm slot carries several values, and each gets its own name.
///
/// The inner `let` used to take the outer binding's name, so the assignment that
/// follows wrote the immutable inner binding across types (`vp = vp.adm`), and
/// later reads of the slot took the wrong value.
#[test]
fn each_value_of_a_reused_slot_gets_its_own_name() {
    let source = |wasm: &[u8]| {
        soroban_ret::decompile_with_options(wasm, &soroban_ret::DecompileOptions::default())
            .expect("decompile")
            .source
    };
    let compact = |s: &str| s.split_whitespace().collect::<String>();
    // `x = x.field`: a write to a slot whose value is read through a binding of
    // the same name — the shadow this stage splits. 19 sites on main, in four
    // contracts.
    let self_field_assigns = |src: &str| {
        src.lines()
            .filter(|line| {
                let line = line.trim().trim_end_matches(';');
                match line.split_once(" = ") {
                    Some((target, value)) => value
                        .strip_prefix(target)
                        .is_some_and(|rest| rest.starts_with('.')),
                    None => false,
                }
            })
            .count()
    };

    let domains = source(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ));
    // 10 on main. The last one (`node = vp.col_asset` after `vp = vp.adm`)
    // was an inlined getter's binding sharing the caller's slot name; helper
    // bindings are namespaced now (issue #66), so `CoreData` is read into a
    // `core_data` of its own and its fields are read off that.
    assert_eq!(
        self_field_assigns(&domains),
        0,
        "soroban-domains: 10 on main"
    );
    // `init`: the key, the struct read under it, and the admin field of that
    // struct are three values of one slot.
    let compacted = compact(&domains);
    let body_of = |src: &str, name: &str| {
        let start = src.find(&format!("pub fn {name}(")).expect("function");
        let end = src[start..]
            .find("\n    pub fn ")
            .unwrap_or(src.len() - start);
        compact(&src[start..start + end])
    };
    let init = body_of(&domains, "init");
    assert!(
        init.contains("letcore_data=env.storage().instance().get::<_,CoreData>(&CoreDataKeys::CoreData).unwrap();"),
        "{init}"
    );
    // Nothing reads the slot after the admin field is put in it: that
    // assignment is gone (issue #68).
    assert!(!init.contains("vp=core_data.adm;"), "{init}");
    // The slot's own init was the KEY of that read — the lost default arm — and
    // is a hole, not a `CoreDataKeys` value (stage 4m6 through a bound read).
    assert!(!init.contains("letmutvp=CoreDataKeys::CoreData;"), "{init}");

    // blend-emitter's swap functions read the queued `Swap` the same way.
    let emitter = source(include_bytes!(
        "../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm"
    ));
    assert_eq!(self_field_assigns(&emitter), 0, "blend-emitter: 5 on main");
    assert!(compact(&emitter).contains(
        "letswap=env.storage().persistent().get::<_,Swap>(&symbol_short!(\"Swap\")).unwrap();"
    ));

    // fxdao-vault's `CoreState` admin read: the same three values in one slot.
    let vault = source(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm"
    ));
    assert_eq!(self_field_assigns(&vault), 0, "fxdao-vault: 2 on main");

    // soroswap's `create_pair` builds the `PairWasmHash` key in a slot, writes
    // over it when the key is absent, and then reads the slot as its read's
    // key. That merge needs ONE mutable variable, so the slot is not split.
    // What it writes is the code of the lost `Err(FactoryError::
    // NotInitialized)` exit, 201, which a `DataKey` cannot hold: a hole.
    let factory = compact(&source(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    )));
    assert!(factory.contains("letmutvp=DataKey::PairWasmHash;"));
    assert!(factory.contains("vp=todo!(\"unknownvalue\");"));
    assert!(!factory.contains("vp=201;"));

    // A literal written into a local whose type a read pins is a hole, not a
    // fabricated value (`oracle = 10` where `oracle` is an `Address`).
    assert!(compacted.contains(
        "letmutoracle=env.storage().instance().get::<_,Address>(&CoreDataKeys::Oracle).unwrap();"
    ));
    assert!(!compacted.contains("oracle=10;"));
}

/// `errors::hello` dispatches on a five-variant enum with a `br_table`; the
/// `Flag::B` target is *outside* the switch (it falls through to the shared
/// `return Err(AnError)`), while the default target is a case body. Dropping
/// the escaping arm sent `Flag::B` to the default's code (`panic_with_error!`
/// with code 9) — found by the equivalence gate once it generated enum
/// arguments. The arm must stay, empty, so `B` reaches the fall-through.
#[test]
fn switch_arm_that_leaves_the_switch_is_not_folded_into_the_default() {
    cov_mark::check!(switch_escape_arm_kept_out_of_default);
    let wasm = include_bytes!("../../../tests/fixtures/test_errors.wasm");
    let src = soroban_ret::decompile(wasm).expect("decompile");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains("else if flag == Flag::B { } else {"),
        "Flag::B must have its own (empty) arm ahead of the default:\n{src}"
    );
    assert!(
        flat.contains("} Err(Error::AnError) }"),
        "the fall-through after the switch returns Err(AnError):\n{src}"
    );
}

/// `import_contract::safe_add_with` maps a `try_call` result by hand (callee
/// error 1 → `Err(Overflow)`, any other failure → `Err(Abort)`). That mapping
/// is not recovered, so the call is rendered bare and its result is an honest
/// hole — not a fixed `.unwrap()` mapping, which panicked on the failures the
/// original turned into an error value.
#[test]
fn try_invoke_result_mapping_is_a_hole_not_an_unwrap() {
    cov_mark::check!(try_invoke_result_mapping_holed);
    let wasm = include_bytes!("../../../tests/fixtures/test_import_contract.wasm");
    let src = soroban_ret::decompile(wasm).expect("decompile");
    assert!(
        src.contains("env.try_invoke_contract::<u64, soroban_sdk::Error>("),
        "the call itself is kept:\n{src}"
    );
    assert!(
        !src.contains(".unwrap()"),
        "no fabricated unwrap of the try result:\n{src}"
    );
    // One hole per try-invoking function's result. The `x` / `y` arguments
    // of the three calls are the re-encoded `u64` parameters, decoded
    // (issue #80: the encode's error arm no longer leaks into its
    // small-value arm), where they were holes rather than guesses (#73).
    assert_eq!(src.matches("todo!(\"unknown value\")").count(), 2, "{src}");
    assert_eq!(
        src.matches("vec![&env, x.into_val(&env), y.into_val(&env)]")
            .count(),
        3,
        "{src}"
    );
}

/// A `Result` getter whose value block a `br` leaves from a nested block is
/// lifted path by path (issue #80). band's per-symbol `RefDatum` read
/// returns a constant rate for `USD` by branching out of two blocks; walked
/// in order, that branch vanished and every stored record read as a panic
/// (`get(..).unwrap(); panic!();`), its `Ok` tag lost. The missing-record
/// path is now its own arm and the tag a joined flag the caller tests.
#[test]
fn a_result_getter_left_from_a_nested_block_keeps_its_paths() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("decompile band");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        !flat.contains("RefData(symbols_elem)) .unwrap(); panic!();"),
        "a stored record no longer always panics:\n{src}"
    );
    assert!(
        flat.contains(".has(&DataKey::RefData(symbols_elem)) {"),
        "the missing-record path is its own arm:\n{src}"
    );
    let oracle = include_bytes!("../../../benchmark-data/mainnet/unknown-oracle-CAWGFKEL.wasm");
    let src = decompile(oracle).expect("decompile unknown-oracle");
    let init = src
        .split("pub fn initialize(")
        .nth(1)
        .and_then(|r| r.split("pub fn ").next())
        .expect("initialize");
    assert!(
        init.contains(" != 0 {") && !init.contains("if todo!()"),
        "initialize tests the admin getter's joined tag against zero:\n{init}"
    );
}

/// A fallible getter that also extends the lifetime of the entry it reads
/// keeps doing so when its read is rebuilt. unknown-oracle's getters bump the
/// entry (or the instance) on every successful read; dropping that would let
/// the data expire.
#[test]
fn rebuilt_fallible_getter_keeps_its_lifetime_extension() {
    cov_mark::check!(fallible_get_rebuild_keeps_lifetime_extension);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/unknown-oracle-CAWGFKEL.wasm");
    let src = decompile(wasm).expect("decompile unknown-oracle");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains(
            "pub fn get_gas_price(env: Env, chain_id: u32) -> Result<ChainData, Error> { \
             if env.storage().temporary().has(&chain_id) { \
             env.storage() .temporary() .extend_ttl(&chain_id, 34560, 34560); } \
             env.storage() .temporary() .get::<_, ChainData>(&chain_id) \
             .ok_or(Error::NoGasDataForChain) }"
        ),
        "get_gas_price extends the entry, then reads it:\n{src}"
    );
    assert!(
        flat.contains(
            "pub fn get_admin(env: Env) -> Result<Address, Error> { \
             if env.storage().instance().has(&symbol_short!(\"Admin\")) { \
             env.storage().instance().extend_ttl(103680, 120960); }"
        ),
        "get_admin extends the instance before reading the admin:\n{src}"
    );
}

/// A getter that unpacks the stored struct and returns one of its fields is
/// not a direct read of that field's type. unknown-oracle stores `ChainData`
/// per chain and `Admin(Address)`: `get_price` returns `ChainData.price` and
/// `get_admin` the `Admin` payload. Rebuilt as `get::<_, u128>` /
/// `get::<_, Address>` they failed on every stored value (found by the
/// equivalence gate once it ran getters against real state). Only the
/// missing-key check is recovered; the value is an honest hole.
#[test]
fn getter_returning_a_field_of_a_stored_struct_is_not_a_direct_read() {
    cov_mark::check!(fallible_get_of_a_struct_field_is_not_direct);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/unknown-oracle-CAWGFKEL.wasm");
    let src = decompile(wasm).expect("decompile unknown-oracle");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains(
            ".get::<_, soroban_sdk::Val>(&chain_id) .ok_or(Error::NoGasDataForChain)?; \
             todo!(\"decompiled return value\") } pub fn get_gas_cost_in_native_token("
        ),
        "get_price keeps the missing-key error and holes the value:\n{src}"
    );
    assert!(
        flat.contains(
            ".get::<_, soroban_sdk::Val>(&symbol_short!(\"Admin\")) \
             .ok_or(Error::Uninitialized)?; todo!(\"decompiled return value\") }"
        ),
        "get_admin keeps the missing-key error and holes the value:\n{src}"
    );
    assert!(
        !flat.contains(".get::<_, u128>(&chain_id)")
            && !flat.contains(".get::<_, Address>(&symbol_short!(\"Admin\"))"),
        "no scalar read of a stored struct:\n{src}"
    );
}

/// `if cond { panic_with_error!(..) }` lowered with the error path as the
/// fall-through and a `br_if` skipping it. The branch used to be lost and the
/// stray panic dropped, so the guard vanished: digicus `config` could be
/// called twice (the original fails with `AlreadyInitialized`). Found by the
/// equivalence gate once it called `config` in an initialised state.
#[test]
fn guard_whose_error_path_is_skipped_by_a_branch_is_kept() {
    cov_mark::check!(skipped_fail_with_error_guard_recovered);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let src = decompile(wasm).expect("decompile digicus");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        flat.contains(
            "config.admin.require_auth(); if env .storage() .instance() \
             .has(&String::from_str(&env, \"admin\")) { \
             panic_with_error!(&env, Error::AlreadyInitialized); }"
        ),
        "config refuses a second initialisation:\n{src}"
    );
    // Inside the loop the same shape is the loop's exit and is left to the
    // loop recognizer: the repo limit keeps its polarity.
    assert!(
        flat.contains("if var_1048580.len() < 256 { } else { panic_with_error!(&env, Error::RepoLimitExceeded); }"),
        "repo limit check is unchanged:\n{src}"
    );
}

/// unknown-oracle `set_admin` is `check_admin()?; storage.set(Admin, new);
/// Ok(())`, where the check is a helper returning a status code (401 = ok).
/// Three faults used to reduce it to an unconditional `Ok(())`, found by the
/// equivalence gate once it generated `Address` arguments:
///
/// - the helper's status came out of a two-exit value block as ONE exit's
///   constant, so `if status == 401 { write }` folded away;
/// - the inlined getter's `return` read as the caller returning, cutting off
///   everything after the call;
/// - `set_price` / `initialize` were replaced wholesale by a storage read,
///   because they call the same fallible getter a real getter does.
///
/// The status is not recovered, so the write now sits behind an honest hole.
#[test]
fn status_helper_caller_keeps_its_write_behind_a_hole() {
    cov_mark::check!(value_block_join_constant_not_guessed);
    cov_mark::check!(inlined_return_before_effects_dropped);
    cov_mark::check!(fallible_get_rebuild_declined_for_effectful_function);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/unknown-oracle-CAWGFKEL.wasm");
    let src = decompile(wasm).expect("decompile unknown-oracle");
    let flat: String = src.split_whitespace().collect::<Vec<_>>().join(" ");
    let body = |name: &str| -> String {
        let start = flat
            .find(&format!("pub fn {name}("))
            .expect("function present");
        let end = flat[start + 1..]
            .find("pub fn ")
            .map_or(flat.len(), |e| start + 1 + e);
        flat[start..end].to_string()
    };
    let b = body("set_admin");
    assert!(
        b.contains("if todo!(\"unknown value\") { env.storage() .instance() .set(&symbol_short!(\"Admin\"), &Admin("),
        "set_admin: the admin write is kept, behind the unrecovered status:\n{b}"
    );
    // `initialize` writes when the admin getter returned `Err` (tag 1): the
    // getter's value block is lifted per path (issue #80), so its tag is known.
    let b = body("initialize");
    assert!(
        b.contains(" != 0 { env.storage() .instance() .set(&symbol_short!(\"Admin\"), &Admin("),
        "initialize: the admin write is behind the getter's `Err` tag:\n{b}"
    );
    let set_price = body("set_price");
    assert!(
        set_price.contains(".temporary()") && set_price.contains(".set::<"),
        "set_price keeps its write:\n{set_price}"
    );
    assert!(
        !set_price.contains(".ok_or(Error::Uninitialized); Ok(())"),
        "set_price is not a discarded read:\n{set_price}"
    );
    // A real getter through the same helper is still rebuilt as a read.
    let get_admin = body("get_admin");
    assert!(
        get_admin.contains(
            ".get::<_, soroban_sdk::Val>(&symbol_short!(\"Admin\")) .ok_or(Error::Uninitialized)?;"
        ),
        "get_admin stays a fallible read:\n{get_admin}"
    );
}

/// A constant handed straight to `put_contract_data` is a `Val`, where 0 and 1
/// are `false` and `true`. It used to be rendered as the integer `1`, which
/// stores an `i32` where the original stores a `bool` (found by comparing the
/// ledger after the call, campaign stage 1d).
#[test]
fn stored_val_constant_keeps_its_bool_type() {
    let wasm = include_bytes!("../../../tests/fixtures/test_errors.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        source
            .split_whitespace()
            .collect::<String>()
            .contains(".set(&symbol_short!(\"persisted\"),&true)"),
        "{source}"
    );
}

/// The other side of the same question: a wrapper that takes the value before
/// encoding it (here the two halves of an `i128`) is given an integer.
#[test]
fn unencoded_wrapper_constant_stays_an_integer() {
    cov_mark::check!(unencoded_wrapper_constant_is_an_integer);
    let wasm = include_bytes!("../../../tests/fixtures/test_liquidity_pool.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(
        source
            .split_whitespace()
            .collect::<String>()
            .contains(".set(&DataKey::TotalShares,&0)"),
        "{source}"
    );
}

#[test]
fn test_decompile_soroban_domains_slot_type_conflicts() {
    // Campaign stage 3d. One wasm local is a slot that carries several values,
    // and soroban-domains reuses one for values of different types inside a
    // single scope. Two of those slots are fixed here.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm");
    let source = decompile(wasm).expect("decompilation failed");

    let body_of = |name: &str| {
        let sig = source
            .find(&format!("pub fn {name}("))
            .unwrap_or_else(|| panic!("{name} not found"));
        let end = sig
            + source[sig..]
                .find("\n    pub fn ")
                .unwrap_or(source.len() - sig);
        source[sig..end].to_string()
    };

    // `update_tlds` reads `CoreData` into a `core_data` of its own in two
    // sibling branches, which the "a name bound twice is ambiguous" rule used
    // to drop — so the slot kept the read's own KEY as its value and the write
    // of the admin `Address` over it was an E0308 naming the slot's two types.
    // Both branches read the SAME key, so the adoption is proven either way and
    // the lost default arm is an honest hole.
    let body = body_of("update_tlds");
    assert!(
        body.contains("let mut vp = todo!(\"unknown value\");"),
        "update_tlds' key-adopted default must be a hole, not `CoreDataKeys::CoreData`:\n{body}"
    );
    assert!(
        body.contains("vp = core_data.clone();") && body.contains("vp.adm.require_auth();"),
        "the admin read must survive the hole:\n{body}"
    );

    // `update_address` holds a slot whose BOTH live ranges are holes: it is
    // read as the `BytesN<32>` key of `RecordKeys::SubRecord` and then for the
    // `Record` fields `.node` / `.owner` / `.collateral`, which one variable
    // cannot type (E0609 on whichever rustc picks). A slot with no value in it
    // needs no name: each read is the hole it is.
    let body = body_of("update_address");
    // A `var_<n>` binding read for a field (`var_1048582.node`).
    let var_field_read = |field: &str| {
        body.match_indices(field).any(|(at, _)| {
            let before = body[..at].trim_end_matches(|c: char| c.is_ascii_digit() || c == '_');
            before.ends_with("var") && body[..at].ends_with(|c: char| c.is_ascii_digit())
        })
    };
    for field in [".node", ".owner", ".collateral", ".exp_date", ".snapshot"] {
        assert!(
            !var_field_read(field),
            "an all-hole slot must not be read for `{field}`:\n{body}"
        );
    }
    assert!(
        body.contains("let mut var_") && body.contains(" = todo!(\"unknown value\");"),
        "the slot's own binding stays — only its reads collapse:\n{body}"
    );
}

/// Issue #80: a cross-contract call runs once. The lifter left a call's value
/// on the stack as the call itself, so every consumer rendered the whole call
/// again, and each copy is a real call when the output runs.
#[test]
fn contract_call_value_is_read_through_one_binding() {
    let compact = |s: &str| s.split_whitespace().collect::<String>();
    let body_of = |src: &str, name: &str| {
        let start = src.find(&format!("pub fn {name}(")).expect("function");
        let end = src[start..]
            .find("\n    pub fn ")
            .unwrap_or(src.len() - start);
        compact(&src[start..start + end])
    };

    // ybx's `refund` asks its token for `balance` once, then tests it and
    // transfers it (it asked three times).
    let ybx = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/ybx-claim-contract-CBBM3WOK.wasm"
    ))
    .expect("decompilation failed");
    let refund = body_of(&ybx, "refund");
    assert_eq!(
        refund.matches("&symbol_short!(\"balance\")").count(),
        1,
        "{refund}"
    );
    assert!(
        refund.contains("letbalance=env.invoke_contract"),
        "{refund}"
    );
    assert!(refund.contains("ifbalance>0{"), "{refund}");
    assert!(refund.contains("balance.into_val(&env),"), "{refund}");

    // soroswap factory's `create_pair` calls the new pair's `initialize`
    // once (it called `initialize` again). The tokens it passes are the
    // pair in order (see `a_sorted_pair_is_not_read_unsorted`).
    let factory = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    ))
    .expect("decompilation failed");
    let create_pair = body_of(&factory, "create_pair");
    assert_eq!(
        create_pair
            .matches(
                "self_addr.into_val(&env),\
                 (iftoken_a>=token_b{token_b.clone()}else{token_a.clone()}).into_val(&env),\
                 (iftoken_a>=token_b{token_a.clone()}else{token_b.clone()}).into_val(&env)"
            )
            .count(),
        1,
        "{create_pair}"
    );
    assert_eq!(
        create_pair.matches("\"initialize\"").count(),
        1,
        "{create_pair}"
    );

    // soroswap router's `remove_liquidity` keeps the pair's `withdraw`: the
    // call's single use is an unpack of its result, which the optimizer drops
    // as marshalling, and the call used to go with it.
    let router = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("decompilation failed");
    let remove = body_of(&router, "remove_liquidity");
    assert!(
        remove.contains("&var_10,vec![&env,deadline.into_val(&env)],);"),
        "{remove}"
    );
}

/// The body of the function whose signature starts with `sig`, up to the
/// next `pub fn` (or the end of the source).
fn body_after<'a>(src: &'a str, sig: &str) -> &'a str {
    let start = src
        .find(sig)
        .unwrap_or_else(|| panic!("missing {sig:?}\n{src}"));
    let end = src[start + sig.len()..]
        .find("\n    pub fn ")
        .map_or(src.len(), |e| start + sig.len() + e);
    &src[start..end]
}

/// Issue #73: lightecho's `initialize(admin, base: Asset, ..)` decodes its
/// `contracttype` enum argument in the `#[contractimpl]` wrapper (an SDK
/// `Vec` iterator over the argument, a switch on the variant symbol), then
/// refuses a second initialization and stores everything. The decode read
/// as a user `match base { .. }` whose every arm panicked, so the function
/// rendered as always-panic. Now the decode is absorbed, the re-encode of
/// the decoded parts is proven (by execution) to be `base` itself, and the
/// "already initialized" guard keeps its failing branch.
#[test]
fn lightecho_initialize_recovers_enum_argument_and_guard() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = decompile(wasm).expect("lightecho should decompile");
    let body = body_after(&src, "pub fn initialize(");
    for needle in [
        // A presence test: the value is never read, but the getter traps on
        // anything that is no `Address`.
        ".get::<_, Address>(&String::from_str(&env, \"admin\"))",
        ".is_none()",
        ".set(&String::from_str(&env, \"admin\"), &admin)",
        ".set(&String::from_str(&env, \"base_asset\"), &base)",
        ".set(&String::from_str(&env, \"decimals\"), &decimals)",
        ".set(&String::from_str(&env, \"resolution\"), &resolution)",
        "} else {",
        "panic!()",
    ] {
        assert!(body.contains(needle), "missing {needle:?}\n{body}");
    }
    assert!(!body.contains("match base"), "{body}");
    assert!(!body.contains("todo!("), "{body}");
}

/// Issue #73: a helper that reads storage keyed by a decoded enum argument's
/// payload, the same way for every variant, renders as that one read with
/// the payload as the key — not as a `match` on the argument whose arms
/// all panic.
#[test]
fn lightecho_asset_index_read_keyed_by_the_payload() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = decompile(wasm).expect("lightecho should decompile");
    let body = body_after(&src, "pub fn get_asset_as_u32(");
    for needle in [
        "env.storage().instance().get::<_, u32>(&match &asset {",
        "Asset::Stellar(v) => IntoVal::<Env, Val>::into_val(v, &env),",
        "Asset::Other(v) => IntoVal::<Env, Val>::into_val(v, &env),",
    ] {
        assert!(body.contains(needle), "missing {needle:?}\n{body}");
    }
    for absent in ["panic!", "unwrap", "is_some", "todo!("] {
        assert!(!body.contains(absent), "unexpected {absent:?}\n{body}");
    }
}

/// Issue #73: lightecho's `price` / `price_by_source` read the asset's
/// index, then the `PriceData` stored in temporary storage under a `u128`
/// built from the source, that index and the timestamp — both proven by
/// execution; `lastprice` / `lastprice_by_source` do the same at the stored
/// `last_timestamp`. They were a `match asset` whose arms all panic.
#[test]
fn lightecho_price_reads_the_indexed_price() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = decompile(wasm).expect("lightecho should decompile");
    let last_ts = ".get::<_, u64>(&String::from_str(&env, \"last_timestamp\")) .unwrap() as u128";
    for (sig, source, ts) in [
        ("pub fn price(", "(0 as u64) << 32", "+ timestamp as u128"),
        (
            "pub fn price_by_source(",
            "(source as u64) << 32",
            "+ timestamp as u128",
        ),
        ("pub fn lastprice(", "(0 as u64) << 32", last_ts),
        (
            "pub fn lastprice_by_source(",
            "(source as u64) << 32",
            last_ts,
        ),
    ] {
        let body = body_after(&src, sig);
        let flat: String = body.split_whitespace().collect::<Vec<_>>().join(" ");
        for needle in [
            "env.storage().temporary().get::<_, PriceData>(",
            source,
            ".get::<_, u32>(&match &asset {",
            ".unwrap() as u64) as u128) << 64)",
            ts,
        ] {
            assert!(flat.contains(needle), "missing {needle:?}\n{body}");
        }
        for absent in ["panic!", "todo!(", "match asset"] {
            assert!(!body.contains(absent), "unexpected {absent:?}\n{body}");
        }
    }
}

/// Issue #73: lightecho's `prices` and `prices_by_source` walk back from
/// the last timestamp by the resolution, at most `min(records, 20)` steps,
/// collecting the prices found. The loop leaves itself from two places and
/// its exit joins the early `None` (no timestamp yet): it is lifted as one
/// exact loop with its carried variables, and each path returns its own
/// `Option`.
#[test]
fn lightecho_prices_walk_the_price_history() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = decompile(wasm).expect("lightecho should decompile");
    for (sig, source) in [
        ("pub fn prices(", "(0 as u64) << 32"),
        ("pub fn prices_by_source(", "(source as u64) << 32"),
    ] {
        let body = body_after(&src, sig);
        let flat: String = body.split_whitespace().collect::<Vec<_>>().join(" ");
        for needle in [
            ".get::<_, u64>(&String::from_str(&env, \"last_timestamp\")) .unwrap();",
            ".get::<_, u32>(&String::from_str(&env, \"resolution\")) .unwrap();",
            "let mut vec = Vec::new(&env);",
            "if records < 20 { records } else { 20 };",
            "loop {",
            "env.storage().temporary().get::<_, PriceData>(",
            source,
            "vec.push_back(",
            ".unwrap());",
            "as u64 { break; }",
            "- 1;",
            "continue;",
            "None",
            "Some(vec)",
        ] {
            assert!(flat.contains(needle), "missing {needle:?}\n{body}");
        }
        for absent in ["panic!", "todo!(", "match asset", "{ () }"] {
            assert!(!flat.contains(absent), "unexpected {absent:?}\n{body}");
        }
    }
}

/// Issue #73: an output-pointer `Option` storage getter is lowered to one
/// read; the wrapper's `Void`-or-value re-encode folds back to the `Option`,
/// and the value half is never unwrapped before its test (that would panic
/// where the contract returns `None`).
#[test]
fn digicus_option_getter_returns_the_option() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let src = decompile(wasm).expect("digicus should decompile");
    let body = body_after(&src, "pub fn admin(");
    assert!(
        body.contains(".get::<_, Address>(&String::from_str(&env, \"admin\"))"),
        "{body}"
    );
    assert!(!body.contains("unwrap"), "{body}");
    assert!(!body.contains("is_some"), "{body}");
}

/// Issue #73: a guard whose passing body returns at the top level keeps its
/// failing tail as the `else` (digicus `remove_issues`: the repo's map is
/// read with `.unwrap()`), and the map update inside it is applied to a
/// clone of the outer binding, as the host's functional `map_put` leaves it.
#[test]
fn digicus_remove_issues_keeps_failing_branch() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/digicus-CCZLARB4.wasm");
    let src = decompile(wasm).expect("digicus should decompile");
    let body = body_after(&src, "pub fn remove_issues(");
    assert!(
        body.contains("panic_with_error!(&env, Error::RepoMissing)"),
        "{body}"
    );
    assert!(body.contains("} else {\n            panic!();"), "{body}");
    assert!(body.contains(".clone();"), "{body}");
    // `Map::set` returns `()`: never stored as the value.
    assert!(!body.contains("&var_1048579.set("), "{body}");
}

/// Issue #139: a `block` in a loop body whose `br` returns to the loop
/// header is lifted with the loop's label depth. band's relayer loops
/// rendered `loop { if .. { panic!() } break; ..remove(..); break }`: the
/// per-element write sat behind the `break` (unreachable), keyed by the
/// wrong slot (`DataKey::Admin`). It now runs for each element, and the
/// loop continues after it.
#[test]
fn a_block_that_continues_its_loop_keeps_the_loop_body() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("band should decompile");
    let body = body_after(&src, "pub fn remove_relayers(");
    let remove = body
        .find(".remove(&DataKey::Relayer(addresses_elem))")
        .unwrap_or_else(|| panic!("{body}"));
    let brk = body.find("break;").unwrap_or_else(|| panic!("{body}"));
    assert!(
        remove < brk,
        "the remove sits behind the loop exit:\n{body}"
    );
    assert!(body[remove..].contains("continue;"), "{body}");
    let body = body_after(&src, "pub fn add_relayers(");
    assert!(
        body.contains(".set(&DataKey::Relayer(addresses_elem), &())"),
        "{body}"
    );
    assert!(!body.contains("DataKey::Admin, &()"), "{body}");
}

/// ybx-claim's `refund`: `if env.ledger().sequence() > deadline` (the
/// sequence is the host's `U32Val` shifted down, and was a hole), asks its
/// token for `balance` as an `i128` (the call's out-of-line decode, with the
/// `Result` of an 8-aligned build, traps on a failed decode as the typed
/// call does), transfers it when positive and returns it. The arm's
/// `return` was dropped, so every refund fell into `DeadlineError`. The
/// returned value reads the one `balance` call. A guard the lift drops
/// silently keeps the arm's return implicit: band's `is_relayer` traps first
/// when it has no admin, so its value stays a hole rather than a clean
/// `has(..)` with the guard gone.
#[test]
fn an_if_arm_returns_the_call_it_made() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/ybx-claim-contract-CBBM3WOK.wasm"
    ))
    .expect("ybx-claim should decompile");
    let refund = body_after(&src, "pub fn refund(");
    assert_in_fn(
        refund,
        "refund",
        &[
            "if env.ledger().sequence()",
            "let balance = env.invoke_contract::<i128>(",
            "if balance > 0 {",
            "return balance;",
            "panic_with_error!(&env, ContractError::DeadlineError)",
        ],
    );
    assert_eq!(
        refund.matches("symbol_short!(\"balance\")").count(),
        1,
        "{refund}"
    );
    let claim = body_after(&src, "pub fn claim(");
    assert!(
        claim.contains(".get::<_, Val>(&DistributorKey::Dist(user.clone()))"),
        "an unread get takes `Val`, not the `!` fallback:\n{claim}"
    );

    let band = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm"
    ))
    .expect("band should decompile");
    let relayer = body_after(&band, "pub fn is_relayer(");
    assert!(relayer.contains("todo!("), "{relayer}");
}

/// A local that the two arms of an `if` leave different, with no variable
/// to hold it, kept its value from before the `if`. fxdao-llp's pool getter
/// leaves the `Option` tag `2` there and the decoded flag in the found arm:
/// every caller's `tag == 2` check read `2 == 2`, the `PoolDoesntExist`
/// guard folded to an unconditional panic or was dropped, and `withdraw`
/// lost everything after it. The tag is the getter's `Option` niche: `2`
/// unless the pool was found, and the found pool's flag is never `2` (that
/// decode traps). So `tag == 2` is `!has(key)`, and the guards are the
/// contract's own check. `withdraw` keeps its rewards transfer
/// (`.is_ok() == 0` is `!..is_ok()`). `clone_pool` reads the pool before the
/// guard: a missing pool reaches the guard, so nothing before it is
/// unwrapped (the read itself, whose value nothing uses, need not be
/// rendered); nor is `set_pool`'s read, which makes a new pool where none is
/// stored.
/// `set_pool`'s getter result is a value block whose `if` exits it early:
/// the pool is written under its own asset, not one read back from storage.
#[test]
fn an_unjoined_branch_local_is_unknown_after_the_if() {
    let wasm = include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-liquidity-locking-pool-CDCART6W.wasm"
    );
    let src = decompile(wasm).expect("fxdao liquidity pool should decompile");
    for (f, asset) in [
        ("pub fn clone_pool(", "existing_asset"),
        ("pub fn toggle_pool(", "deposit_asset"),
    ] {
        let body = body_after(&src, f);
        assert_in_fn(
            body,
            f,
            &[
                "if !env",
                &format!(".has(&PoolDataKeys::Pool({asset}"),
                "panic_with_error!(&env, ContractErrors::PoolDoesntExist);",
            ],
        );
    }
    let clone = body_after(&src, "pub fn clone_pool(");
    let guard = clone
        .find("PoolDoesntExist")
        .unwrap_or_else(|| panic!("{clone}"));
    // A read before the guard is under the guard's own `has` test.
    let checked = clone[..guard]
        .find(".has(&PoolDataKeys::Pool(existing_asset")
        .unwrap_or(guard);
    assert!(
        !clone[..checked].contains(".unwrap()"),
        "a missing pool traps before its guard:\n{clone}"
    );
    // The cloned pool's `active` byte is a `bool` (issue #66).
    assert!(clone.contains("active: false,"), "{clone}");
    assert!(!src.contains("todo!(\"unknown value\") {\n            panic_with_error!(&env, ContractErrors::PoolDoesntExist)"), "{src}");
    let withdraw = body_after(&src, "pub fn withdraw(");
    assert!(
        withdraw.contains("ContractErrors::DepositIsStillLocked"),
        "{withdraw}"
    );
    assert!(withdraw.contains("if !env"), "{withdraw}");
    assert!(!withdraw.contains("== 0"), "{withdraw}");
    let set = body_after(&src, "pub fn set_pool(");
    assert!(!set.contains(".unwrap()"), "a missing pool traps:\n{set}");
    assert!(
        set.contains(
            ".set::<_, soroban_sdk::Val>(\n            &PoolDataKeys::Pool(deposit_asset.clone()),"
        ),
        "{set}"
    );
}

/// soroswap's `sort_tokens` helper writes the pair one way where
/// `token_a < token_b` and the other way where not, from a block it leaves
/// early. The early exit was no exit: the second write ran on every path,
/// and every caller read the tokens unsorted (`sort_tokens` returned them
/// as given; the pair address was derived from the unsorted salt). The
/// salt is now the two in order, each a pick on the tokens' comparison
/// (issue #68); `sort_tokens` itself is still a hole, not the wrong order.
#[test]
fn a_sorted_pair_is_not_read_unsorted() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("soroswap should decompile");
    let sort = body_after(&src, "pub fn sort_tokens(");
    assert!(!sort.contains("token_a, token_b"), "{sort}");
    let pair = body_after(&src, "pub fn router_pair_for(");
    assert!(!pair.contains("token_a.to_xdr"), "{pair}");
    let pair: String = pair.split_whitespace().collect();
    assert!(
        pair.contains(
            "append(&iftoken_a>=token_b{token_b.clone()}else{token_a.clone()}.to_xdr(&env),);\
             bytes_acc.append(&iftoken_a>=token_b{token_a.clone()}else{token_b.clone()}.to_xdr(&env),);"
        ),
        "{pair}"
    );

    let factory = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    ))
    .expect("soroswap factory should decompile");
    let create = body_after(&factory, "pub fn create_pair(");
    assert!(!create.contains("token_0: token_a"), "{create}");
    // The pair's `initialize` runs once: its value is read, not called again.
    assert_eq!(create.matches("invoke_contract").count(), 1, "{create}");
}

/// Issue #73: a `Result` whose ok value is a tuple travels as a `Vec` of
/// the tuple's elements, as a plain tuple return does. soroswap's
/// `remove_liquidity` and `sort_tokens` rendered `Ok(vec![&env, a, b])`
/// under `Result<(i128, i128), _>` and `Result<(Address, Address), _>`,
/// which does not compile. A vec of the tuple's arity is that tuple.
#[test]
fn a_result_tuple_is_returned_as_a_tuple() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("soroswap should decompile");
    // Both can also return an `Error` on paths the value block's exits
    // carry, so their values are holes now (issue #80); the tuple form is
    // pinned by the pipeline's `a_result_of_a_tuple_returns_the_tuple`.
    for sig in ["pub fn remove_liquidity(", "pub fn sort_tokens("] {
        let body = body_after(&src, sig);
        assert!(!body.contains("Ok(vec!["), "{body}");
    }
}

/// soroswap's library math (`quote`, `get_amount_out`, `get_amount_in`) and
/// the router's copies of it return a validation error (`InsufficientAmount`
/// for `amount <= 0`, `InsufficientLiquidity` for an empty reserve, ...) as
/// well as the value. Their `Result` reaches the SDK encoder through an
/// output pointer whose discriminant the lift loses, so the value alone is
/// not what they return: a hole, never `Ok(<formula>)` (issue #80).
#[test]
fn a_result_whose_err_arm_is_lost_is_not_read_as_ok() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("soroswap should decompile");
    for sig in [
        "pub fn quote(",
        "pub fn get_amount_out(",
        "pub fn get_amount_in(",
        "pub fn router_quote(",
        "pub fn router_get_amount_out(",
        "pub fn router_get_amount_in(",
    ] {
        let body = body_after(&src, sig);
        assert!(!body.contains("Ok("), "{sig}: {body}");
        assert!(body.contains("todo!("), "{sig}: {body}");
    }
}

/// aqua-rewards reads the time through the SDK's `env.ledger().timestamp()`,
/// a helper that decodes the host's `u64` `Val` and returns early on its
/// object arm. Inlined, that early `return` was the caller's own, so six
/// `u128` reward getters returned the timestamp. The helper is one `u64`
/// value, and an unsigned compare of it against a negative constant is the
/// constant's `u64` value (issue #80).
#[test]
fn the_ledger_timestamp_helper_is_one_value() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    assert!(
        !src.contains("return env.ledger().timestamp()"),
        "a timestamp is returned"
    );
    let body = body_after(&src, "pub fn commit_upgrade(");
    assert!(
        body.contains("env.ledger().timestamp() <= 18446744073709292415"),
        "{body}"
    );
    // The deadline check the leaked return hid: an action applied before its
    // deadline fails with `ActionNotReadyYet`.
    let body: String = body_after(&src, "pub fn apply_transfer_ownership(")
        .split_whitespace()
        .collect();
    let guard = body
        .find("ifenv.ledger().timestamp()<")
        .unwrap_or_else(|| panic!("no deadline check\n{body}"));
    let arm = &body[guard..];
    let read = arm.find(".unwrap_or(0)").unwrap_or(0);
    assert!(
        arm[read..].starts_with(
            ".unwrap_or(0){panic_with_error!(&env,AccessControlError::ActionNotReadyYet);}"
        ),
        "{arm}"
    );
}

/// A contract `f(pool: Address)` with `body`, which can call `$pop` and `$top`
/// (a call on `pool` whose result is checked to be a vector), `$raw_pop` (the
/// same call unchecked), `$poke`, and `$put` to store under a key.
fn with_checked_calls(body: &str) -> String {
    let checked = |name: &str, symbol: u64| {
        format!(
            r#"(func ${name} (param $pool i64) (result i64) (local $list i64)
        local.get $pool
        i64.const {symbol}
        call $vec_new
        call $call
        local.tee $list
        i64.const 255
        i64.and
        i64.const 75
        i64.ne
        if
          unreachable
        end
        local.get $list)"#
        )
    };
    // The spec of `f(pool: Address)`, XDR.
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\01\00\00\00\00\00\00\00\04pool\00\00\00\13\00\00\00\00")
      (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
      (import "v" "_" (func $vec_new (result i64)))
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (import "x" "3" (func $sequence (result i64)))
      {}
      {}
      (func (export "f") (param $pool i64) (result i64) (local $a i64) (local $b i64)
        local.get $pool
        i64.const 255
        i64.and
        i64.const 77
        i64.ne
        if
          unreachable
        end
        {body}
        i64.const 2))"#,
        checked("pop", POP),
        checked("top", TOP),
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    decompile(&wasm).expect("decompile")
}

/// The small symbols `pop`, `top` and `poke`, as `Val`s.
const POP: u64 = 56_440_078;
const TOP: u64 = 60_634_382;
const POKE: u64 = 3_612_092_942;

/// `local.get $<local>` stored under the small symbol `key`.
fn stored(key: u64, local: &str) -> String {
    format!("i64.const {key} local.get ${local} i64.const 1 call $put drop\n")
}

fn call_unchecked(symbol: u64) -> String {
    format!("local.get $pool i64.const {symbol} call $vec_new call $call\n")
}

/// Two calls of `pop()` on another contract, the first one's result checked to
/// be a vector and stored under `k`, the second one's stored unchecked under
/// `j`: both are made, whether the second result stays on the stack or goes
/// through a local, and with another call between them (PR #270 review). The
/// first one's repeats are not calls.
#[test]
fn a_second_call_is_not_the_first_ones_value() {
    let first = format!(
        "local.get $pool call $pop local.set $a\n{}",
        stored(12302, "a")
    );
    let on_the_stack = format!(
        "{first} i64.const 12046 {} i64.const 1 call $put drop",
        call_unchecked(POP)
    );
    let in_a_local = format!(
        "{first} {} local.set $b {}",
        call_unchecked(POP),
        stored(12046, "b")
    );
    let after_a_poke = format!(
        "{first} {} drop {} local.set $b {}",
        call_unchecked(POKE),
        call_unchecked(POP),
        stored(12046, "b")
    );
    for body in [on_the_stack, in_a_local, after_a_poke] {
        let src = with_checked_calls(&body);
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
        let pokes = usize::from(body.contains(&POKE.to_string()));
        assert_eq!(
            flat.matches("&symbol_short!(\"poke\")").count(),
            pokes,
            "{src}"
        );
        // The second store holds the second call's value.
        let second = flat.rfind("&symbol_short!(\"pop\")").expect(&src);
        let k = flat.find("&symbol_short!(\"k\")").expect(&src);
        assert!(k < second, "{src}");
    }
}

/// `block block has(i) != 1; br_if 0; has(p) == 1; br_if 1; fail(1) end; set;
/// return end; panic`: with both keys present the contract traps. The branch
/// to the trap was rewritten into a `br` the walk passes over, and the output
/// went on to write storage (PR #273 review).
#[test]
fn a_branch_to_a_panic_is_not_passed_over() {
    // The spec of `f(pool: Address)`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\01\00\00\00\00\00\00\00\04pool\00\00\00\13\00\00\00\00")
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (func $panic unreachable)
      (func (export "f") (param $pool i64) (result i64)
        block
          block
            i64.const 11790
            i64.const 1
            call $has
            i64.const 1
            i64.ne
            br_if 0
            i64.const 13582
            i64.const 1
            call $has
            i64.const 1
            i64.eq
            br_if 1
            i64.const 4294967299
            call $fail
            drop
            unreachable
          end
          i64.const 12302
          i64.const 12302
          i64.const 1
          call $put
          drop
          i64.const 2
          return
        end
        call $panic
        unreachable))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    let trap = flat.find("panic!()").expect(&src);
    let write = flat.find(".set(&symbol_short!(\"k\")").expect(&src);
    assert!(trap < write, "{src}");
    assert!(flat.contains("has(&symbol_short!(\"p\"))"), "{src}");
}

/// `f() -> Vec<u64>`: the list `27, 11`, its elements stored through two
/// pointers (both stores have the instruction offset `0`) after an unrelated
/// store at offset `16`, then `then`, then the list is made.
fn two_pointer_list(then: &str) -> String {
    // The spec of `f() -> Vec<u64>`, XDR.
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\01\00\00\03\ea\00\00\00\06")
      (import "v" "g" (func $vec_new (param i64 i64) (result i64)))
      (import "i" "_" (func $encode (param i64) (result i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (memory 1)
      (global $sp (mut i32) (i32.const 65536))
      (func $vec (param i32 i32) (result i64)
        local.get 0
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        local.get 1
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        call $vec_new)
      (func (export "f") (result i64)
        (local $fp i32) (local $i i32) (local $out i64)
        global.get $sp
        i32.const 32
        i32.sub
        local.tee $fp
        global.set $sp
        local.get $fp
        i64.const 43
        call $encode
        i64.store offset=16
        local.get $fp
        i64.const 27
        call $encode
        i64.store
        local.get $fp
        i32.const 8
        i32.add
        i64.const 11
        call $encode
        i64.store
        {then}
        local.get $fp
        i32.const 2
        call $vec
        local.set $out
        local.get $fp
        i32.const 32
        i32.add
        global.set $sp
        local.get $out))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    decompile(&wasm).expect("decompile")
}

/// A list `27, 11` whose elements are stored through two pointers, so both
/// stores have the instruction offset `0`, after an unrelated store at offset
/// `16`. Told apart by that offset, the second element hid the first and the
/// list was `11, 43`; the elements are the stores to the list's two words
/// (issue #66).
#[test]
fn list_elements_stored_through_two_pointers_are_both_read() {
    cov_mark::check!(elements_by_the_word_stored);
    let src = two_pointer_list("");
    assert!(squashed(&src).contains("vec![&env, 27, 11]"), "{src}");
}

/// The same list with its first element written again before the list is
/// made. A loop the lift runs to its end leaves the last iteration's value,
/// `4 + 3`. A store one path made, or one iteration of a loop the lift does
/// not run, is not the element, and neither are the stores the offsets pick
/// then, `11, 43`: the function is no list of values it may not return
/// (PR #276 review: the list was `3, 11`, the loop's first iteration).
#[test]
fn a_list_element_one_iteration_stored_is_not_the_element() {
    let counted = "i32.const 0 local.set $i
        loop
          local.get $i i32.const 5 i32.ne
          if
            local.get $fp
            local.get $i i64.extend_i32_u i64.const 3 i64.add call $encode
            i64.store
            local.get $i i32.const 1 i32.add local.set $i
            br 1
          end
        end";
    let flat = squashed(&two_pointer_list(counted));
    assert!(
        flat.contains("&(4 + 3)") && flat.contains("&(11u64)"),
        "{flat}"
    );

    let tested_last = "i32.const 0 local.set $i
        loop
          local.get $fp
          local.get $i i64.extend_i32_u i64.const 3 i64.add call $encode
          i64.store
          local.get $i i32.const 1 i32.add local.tee $i
          i32.const 5 i32.ne
          br_if 0
        end";
    {
        cov_mark::check!(one_iteration_store_is_no_element);
        let src = two_pointer_list(tested_last);
        assert!(!squashed(&src).contains("vec!["), "{src}");
    }

    let on_one_path = "i64.const 12302 i64.const 1 call $has i64.const 1 i64.eq
        if
          local.get $fp i64.const 5 call $encode i64.store
        end";
    let unknown_count = "i32.const 0 local.set $i
        loop
          local.get $i global.get $sp i32.ne
          if
            local.get $fp
            local.get $i i64.extend_i32_u i64.const 3 i64.add call $encode
            i64.store
            local.get $i i32.const 1 i32.add local.set $i
            br 1
          end
        end";
    for then in [on_one_path, unknown_count] {
        cov_mark::check!(store_to_another_word_is_no_element);
        let src = two_pointer_list(then);
        assert!(!squashed(&src).contains("vec!["), "{src}");
    }
}

/// A list encoded by a counted loop, `3, 11`, its first element written again
/// only where a key exists: the frame holds that later value, which is the
/// element on one path only. Read off the frame, the list was the same two
/// values whether or not the key exists (PR #273 review).
#[test]
fn a_list_element_one_path_wrote_is_not_read_off_the_frame() {
    // The spec of `f() -> Vec<u64>`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\01\00\00\03\ea\00\00\00\06")
      (import "v" "g" (func $vec_new (param i64 i64) (result i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "i" "_" (func $encode (param i64) (result i64)))
      (memory 1)
      (global $sp (mut i32) (i32.const 65536))
      (func $vec (param i32 i32) (result i64)
        local.get 0
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        local.get 1
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        call $vec_new)
      (func (export "f") (result i64)
        (local $fp i32) (local $i i32) (local $out i64)
        global.get $sp
        i32.const 32
        i32.sub
        local.tee $fp
        global.set $sp
        i32.const 0
        local.set $i
        loop
          local.get $i
          i32.const 16
          i32.ne
          if
            local.get $fp
            local.get $i
            i32.add
            local.get $i
            i64.extend_i32_u
            i64.const 3
            i64.add
            call $encode
            i64.store
            local.get $i
            i32.const 8
            i32.add
            local.set $i
            br 1
          end
        end
        i64.const 12302
        i64.const 1
        call $has
        i64.const 1
        i64.eq
        if
          local.get $fp
          i64.const 5
          call $encode
          i64.store
        end
        local.get $fp
        i32.const 2
        call $vec
        local.set $out
        local.get $fp
        i32.const 32
        i32.add
        global.set $sp
        local.get $out))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    cov_mark::check!(one_path_slot_is_no_element);
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    // Not a list of values the function may not return.
    assert!(!flat.contains("vec!["), "{src}");
    assert!(flat.contains("has(&symbol_short!(\"k\"))"), "{src}");
}

/// A checked result put in two locals is one call, whichever of them are used
/// (PR #270 review).
#[test]
fn a_checked_result_in_two_locals_is_one_call() {
    let both = "local.get $pool call $pop local.tee $b local.set $a\n";
    let (a, b) = (stored(12302, "a"), stored(12046, "b"));
    for body in [
        format!("{both}{b}"),
        format!("{both}{a}"),
        format!("{both}{a}{b}"),
    ] {
        let src = with_checked_calls(&body);
        let calls = squashed(&src).matches("&symbol_short!(\"pop\")").count();
        assert_eq!(calls, 1, "{src}");
    }
}

/// Two stores of `pop()` under one key, one after the other, are two calls:
/// each call instruction is its own call, however equal the statements
/// (issue #66).
#[test]
fn two_equal_stores_of_a_call_are_two_calls() {
    let store = format!(
        "i64.const 12046 {} i64.const 1 call $put drop\n",
        call_unchecked(POP)
    );
    let src = with_checked_calls(&format!("{store}{store}"));
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    assert_eq!(flat.matches("&symbol_short!(\"j\")").count(), 2, "{src}");
}

/// An unchecked result put in two locals is one call, and both locals read it
/// (issue #66).
#[test]
fn an_unchecked_result_in_two_locals_is_one_call() {
    let both = format!("{} local.tee $b local.set $a\n", call_unchecked(POP));
    let (a, b) = (stored(12302, "a"), stored(12046, "b"));
    for body in [
        format!("{both}{b}"),
        format!("{both}{a}"),
        format!("{both}{a}{b}"),
        format!("{both}{b}{a}"),
    ] {
        let src = with_checked_calls(&body);
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 1, "{src}");
        assert!(!flat.contains("todo!("), "{src}");
    }
}

/// Two discriminants of a `br_table` share one arm, which makes a call: each
/// arm of the `match` makes it (PR #274 review).
#[test]
fn an_arm_shared_by_two_cases_makes_its_call_in_each() {
    let index = "call $sequence i64.const 32 i64.shr_u i32.wrap_i64";
    let on_the_stack = format!(
        "i64.const 12046 {} i64.const 1 call $put drop",
        call_unchecked(POP)
    );
    let through_a_local = format!(
        "{} local.set $a\n{}{}",
        call_unchecked(POP),
        stored(12046, "a"),
        stored(12302, "a")
    );
    for shared in [on_the_stack, through_a_local] {
        let body = format!(
            "block $d block $x block $y {index} br_table $y $x $x $d end
             {} drop br $d end
             {shared} end",
            call_unchecked(POKE)
        );
        let src = with_checked_calls(&body);
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
        assert_eq!(flat.matches("&symbol_short!(\"j\")").count(), 2, "{src}");
        // Only the arm of the case that leaves the `match` is a hole.
        assert_eq!(flat.matches("todo!(").count(), 1, "{src}");
    }
    // The value each arm leaves in a local, read after the `match`: the
    // copied arm leaves its own call's.
    let teed = |symbol| format!("{} local.tee $a drop", call_unchecked(symbol));
    for in_the_arm in ["".to_string(), stored(12046, "a")] {
        let body = format!(
            "block $d block $x block $y {index} br_table $y $x $x $d end
             {} br $d end
             {} {in_the_arm} end {}",
            teed(POKE),
            teed(POP),
            stored(12302, "a")
        );
        let src = with_checked_calls(&body);
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
        // The variable's value before the `match`, and the arm of the case
        // that leaves it: no arm assigns a hole.
        assert_eq!(flat.matches("todo!(").count(), 2, "{src}");
        assert!(!flat.contains("= todo!(\"unknown value\"); }"), "{src}");
    }
}

/// A call whose result is only compared in the next `if` is still made,
/// whether the comparison is kept or is a hole (PR #274 review).
#[test]
fn a_call_only_compared_is_still_made() {
    for second in ["local.get $pool call $pop".to_string(), call_unchecked(POP)] {
        let body = format!(
            "local.get $pool call $pop local.set $a
             {second} local.get $a i64.eq if {} end",
            stored(12302, "pool")
        );
        let src = with_checked_calls(&body);
        let calls = squashed(&src).matches("&symbol_short!(\"pop\")").count();
        assert_eq!(calls, 2, "{src}");
    }
}

/// A local set from a call, and set again from a second call in one arm of an
/// `if`: what is stored after the `if` is not the first call's value on every
/// path (issue #66).
#[test]
fn a_local_set_again_in_an_arm_is_not_read_as_the_first_call() {
    let body = format!(
        "{call} local.set $a
         call $sequence i64.const 32 i64.shr_u i64.const 4 i64.ne
         if
           {call} local.set $a
         end {}",
        stored(12302, "a"),
        call = call_unchecked(POP),
    );
    let src = {
        cov_mark::check!(local_rebound_in_an_arm_is_unknown_after_it);
        with_checked_calls(&body)
    };
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    // Which call's value is stored depends on the path: a hole, and neither
    // call's value.
    assert!(
        flat.contains("(&symbol_short!(\"k\"), todo!(\"unknown value\"))"),
        "{src}"
    );
    // Set again in both arms, or in an arm that returns: no hole needed in
    // the second case, where only the other path reaches the store.
    let returning = format!(
        "{call} local.set $a
         call $sequence i64.const 32 i64.shr_u i64.const 4 i64.ne
         if
           {call} local.set $a
           i64.const 2 return
         end {}",
        stored(12302, "a"),
        call = call_unchecked(POP),
    );
    let src = with_checked_calls(&returning);
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    assert!(flat.contains("(&symbol_short!(\"k\"), &pop)"), "{src}");
}

/// The local set again in the only arm that goes on (the other returns):
/// what follows reads the second call's value (PR #275 review).
#[test]
fn a_local_set_again_in_the_only_live_arm_keeps_its_value() {
    let test = "call $sequence i64.const 32 i64.shr_u i64.const 4 i64.ne";
    let call = call_unchecked(POP);
    let body = format!(
        "{call} local.set $a
         {test} if i64.const 2 return else {call} local.set $a end {}",
        stored(12302, "a"),
    );
    let src = {
        cov_mark::check!(local_rebound_in_the_live_arm_keeps_its_binding);
        with_checked_calls(&body)
    };
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    assert!(!flat.contains("todo!("), "{src}");
    // The same `if` in a `block`, the store after the block: the arm's `let`
    // has ended there, and the store is a hole, never the first call's
    // value. Either arm may be the one that returns.
    for arms in [
        format!("if {call} local.set $a else i64.const 2 return end"),
        format!("if i64.const 2 return else {call} local.set $a end"),
    ] {
        let body = format!(
            "{call} local.set $a
             block {test} {arms} end {}",
            stored(12302, "a"),
        );
        let src = {
            cov_mark::check!(local_rebound_in_the_live_arm_is_unknown_after_it);
            with_checked_calls(&body)
        };
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
        assert!(
            flat.contains("(&symbol_short!(\"k\"), todo!(\"unknown value\"))"),
            "{src}"
        );
    }
    // Set from a second call in the arm after the local stopped reading its
    // binding there (an `if` of the arm left it unknown, or it was set to a
    // constant): still a hole after the `if`.
    let poke = call_unchecked(POKE);
    for arm in [
        format!(
            "block {test} if {call} local.set $a else i64.const 2 return end end
             {poke} local.set $a"
        ),
        format!("{test} if {call} local.set $a end {poke} local.set $a"),
        format!("i64.const 5 local.set $a {poke} local.set $a"),
        format!("i64.const 5 local.set $a {test} if {poke} local.set $a end"),
    ] {
        let body = format!(
            "{call} local.set $a {test} if {arm} end {}",
            stored(12302, "a"),
        );
        let src = with_checked_calls(&body);
        let flat = squashed(&src);
        assert_eq!(flat.matches("&symbol_short!(\"poke\")").count(), 1, "{src}");
        assert!(
            flat.contains("(&symbol_short!(\"k\"), todo!(\"unknown value\"))"),
            "{src}"
        );
    }
    // Set again two `if`s deep, then set from the parameter after them: the
    // last store is the parameter's, and no variable is declared for the
    // hole.
    let nested = format!(
        "{call} local.set $a {}
         {test} if {test} if {call} local.set $a {} end end
         local.get $pool local.set $a {}",
        stored(12302, "a"),
        stored(12046, "a"),
        stored(12558, "a"),
    );
    let src = {
        cov_mark::check!(local_lost_in_a_nested_if_stays_unknown);
        with_checked_calls(&nested)
    };
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    assert!(flat.contains("(&symbol_short!(\"l\"), &pool)"), "{src}");
    assert!(!flat.contains("todo!("), "{src}");
    // The same without the last write: a hole after both `if`s.
    let read = format!(
        "{call} local.set $a
         {test} if {test} if {call} local.set $a end end {}",
        stored(12558, "a"),
    );
    let src = with_checked_calls(&read);
    let flat = squashed(&src);
    assert_eq!(flat.matches("&symbol_short!(\"pop\")").count(), 2, "{src}");
    assert!(
        flat.contains("(&symbol_short!(\"l\"), todo!(\"unknown value\"))"),
        "{src}"
    );
    assert_eq!(flat.matches("todo!(").count(), 1, "{src}");
}

/// A checked result in two locals, one of them then set from a second call:
/// two calls (PR #270 review).
#[test]
fn a_local_set_again_from_a_second_call_is_two_calls() {
    let body = format!(
        "local.get $pool call $pop local.tee $b local.set $a\n{}{} local.set $a\n{}",
        stored(12302, "b"),
        call_unchecked(POP),
        stored(12558, "a")
    );
    let src = with_checked_calls(&body);
    let calls = squashed(&src).matches("&symbol_short!(\"pop\")").count();
    assert_eq!(calls, 2, "{src}");
}

/// A checked call in each arm, its value leaving the arm in a local: each arm
/// makes one call (PR #270 review).
#[test]
fn a_checked_call_in_an_arm_is_made_once() {
    let body = format!(
        "call $sequence i64.const 32 i64.shr_u i64.const 4 i64.ne
         if
           local.get $pool call $pop local.set $a
         else
           local.get $pool call $top local.set $a
         end {}",
        stored(12302, "a")
    );
    let src = with_checked_calls(&body);
    let flat = squashed(&src);
    for symbol in ["pop", "top"] {
        let made = format!("&symbol_short!(\"{symbol}\")");
        assert_eq!(flat.matches(&made).count(), 1, "{src}");
    }
}

/// A function whose only host read is the SDK's timestamp helper keeps its
/// lifted body: with no host call seen, the arithmetic-only shortcut
/// replaced the body by its return value, and the time check before it was
/// gone (PR #154 review).
#[test]
fn a_time_check_before_arithmetic_is_kept() {
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "x" "4" (func $ts (result i64)))
      (import "i" "0" (func $obj_to_u64 (param i64) (result i64)))
      (func $timestamp (result i64) (local i64 i32)
        call $ts
        local.tee 0
        i32.wrap_i64
        i32.const 255
        i32.and
        local.tee 1
        i32.const 6
        i32.ne
        if
          local.get 1
          i32.const 64
          i32.eq
          if
            local.get 0
            call $obj_to_u64
            return
          end
          unreachable
        end
        local.get 0
        i64.const 8
        i64.shr_u)
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        call $timestamp
        i64.const 1000
        i64.lt_u
        if
          unreachable
        end
        local.get $a
        local.get $b
        i64.add))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(src.contains("timestamp()"), "{src}");
}

/// The timestamp is a decoded `u64`: a constant it is compared with is that
/// number, not a `Val` threshold (`(n << 32) | 0xFFFF_FFFF`, read as `n`).
/// `timestamp() > 4294967295` read as `timestamp() > 0` (PR #154 review).
#[test]
fn a_constant_compared_with_the_timestamp_is_not_a_val_threshold() {
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "x" "4" (func $ts (result i64)))
      (import "i" "0" (func $obj_to_u64 (param i64) (result i64)))
      (func $timestamp (result i64) (local i64 i32)
        call $ts
        local.tee 0
        i32.wrap_i64
        i32.const 255
        i32.and
        local.tee 1
        i32.const 6
        i32.ne
        if
          local.get 1
          i32.const 64
          i32.eq
          if
            local.get 0
            call $obj_to_u64
            return
          end
          unreachable
        end
        local.get 0
        i64.const 8
        i64.shr_u)
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        call $timestamp
        i64.const 4294967295
        i64.gt_u
        if
          unreachable
        end
        local.get $a
        local.get $b
        i64.add))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(src.contains("4294967295"), "{src}");
    assert!(!src.contains("timestamp() > 0"), "{src}");
}

/// aqua-amm builds its access-control keys through a constructor that maps a
/// `Role` index to a name by a `br_table` (`0` → `"Admin"`, `5` →
/// `"EmPauseAdmins"`, …). `Role` is not in the contract spec, so matching the
/// index against a spec union's variants picked the one union long enough:
/// `init_admin` stored the admin under `WASMDataKey::TokenHash`, and the
/// upgrade deadline read the same key. The key is what the constructor's own
/// bytecode builds for the constant (issue #80).
#[test]
fn a_constant_role_key_is_the_one_its_constructor_builds() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = body_after(&src, "pub fn init_admin(");
    assert!(
        body.contains(".set(&vec![&env, symbol_short!(\"Admin\")], &account)"),
        "{body}"
    );
    // A role key is not `TokenHash` (the pool deploy's read of the LP
    // token's hash, keyed by the `TokenHash` symbol itself, is).
    assert!(!body.contains("TokenHash"), "a role key reads TokenHash");
    let body = body_after(&src, "pub fn apply_upgrade(");
    assert!(!body.contains("TokenHash"), "a role key reads TokenHash");
    assert!(
        body.contains("Symbol::new(&env, \"UpgradeDeadline\")"),
        "{body}"
    );
}

/// A getter whose value is computed from a storage read (a default when the
/// key is missing, a field of a stored struct, the read divided by 1000)
/// must not return the bare read: `get(&key)` is an `Option`, and the lifter
/// lost the computation. The read stays and the value is a hole (issue #80).
#[test]
fn a_bare_option_read_is_not_a_plain_return_value() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    // This one's computation is recovered: the fee, or zero.
    let fee: String = body_after(&src, "pub fn get_swap_fee(")
        .split_whitespace()
        .collect();
    assert!(
        fee.ends_with(".get::<_,i128>(&DataKey::SwapFee).unwrap_or(0)}"),
        "{fee}"
    );
    for f in [
        "pub fn get_spot_price(",
        "pub fn decimals(",
        "pub fn name(",
        "pub fn symbol(",
    ] {
        let body = body_after(&src, f);
        let tail = body
            .lines()
            .rev()
            .map(str::trim)
            .find(|l| !l.is_empty() && *l != "}")
            .unwrap_or_default();
        assert!(tail.starts_with("todo!("), "{f} returns the read: {body}");
    }
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm"
    ))
    .expect("reflector should decompile");
    let body = body_after(&src, "pub fn history_retention_period(");
    // The contract returns `Some(p / 1000)` for a nonzero stored `p` and
    // `None` otherwise, not the read (checked by the equivalence gate).
    assert!(body.contains(".unwrap_or(0) != 0 {"), "{body}");
    assert!(body.contains(".unwrap_or(0) / 1000)"), "{body}");
}

/// An `if` arm of a `()` function that ends in the function's `return`
/// ends the function: what follows the `if` runs only when the arm is not
/// taken. comet's `gulp` is `if records.contains_key(t) { …; write; return }
/// panic_with_error!(ErrNotBound)`; with the `return` lost it rendered as a
/// function that always panics. The failure now sits in the `else`
/// (issue #80).
#[test]
fn a_void_arm_that_returns_keeps_the_rest_out_of_its_path() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    for (f, err) in [
        ("pub fn gulp(", "Error::ErrNotBound"),
        ("pub fn join_pool(", "Error::ErrFreezeOnlyWithdrawals"),
    ] {
        let body = body_after(&src, f);
        assert!(
            body.contains(&format!(
                "}} else {{\n            panic_with_error!(&env, {err});"
            )),
            "{f}: {body}"
        );
    }
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm"
    ))
    .expect("blend-emitter should decompile");
    let body = body_after(&src, "pub fn cancel_swap_backstop(");
    assert!(
        body.contains(
            "} else {\n            panic_with_error!(&env, EmitterError::SwapNotQueued);"
        ),
        "{body}"
    );
}

/// The same exit, one `if` deeper: `if a { if b { w(1); return; } w(2); }
/// w(3)`. Moving `w(2)` into the inner `else` is not enough, since `w(3)`
/// follows the outer `if`: the inner `return` itself must survive the
/// optimizer, which strips the `return;` that ends a body because an inlined
/// helper's `return` lands there (PR #157 review).
#[test]
fn a_nested_void_exit_keeps_its_return() {
    let wat = r#"(module
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64)
        (if (i64.ne (local.get $a) (i64.const 0)) (then
          (if (i64.ne (local.get $b) (i64.const 0)) (then
            (call $w (i64.const 1)) (return)))
          (call $w (i64.const 2))))
        (call $w (i64.const 3))))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let inner = src
        .split("if arg1 != 0 {")
        .nth(1)
        .and_then(|r| r.split("} else {").next())
        .unwrap_or_else(|| panic!("no inner if:\n{src}"));
    assert!(inner.trim_end().ends_with("return;"), "{src}");
}

/// A collection mutated in place and stored in the same statement stores
/// the collection, not the call's `()` (issue #80). The host's `map_put`
/// returns the new map, the SDK's `Map::set` stores it back into the map,
/// and the lift rendered the host's result as the call: comet's `gulp`
/// stored `&vp.set(t, ..)`, which compiles (`()` is a `Val`) and writes void
/// where the contract writes its records. aqua-rewards checked the gauge
/// count on `gauges.set(..).len()` after running the same set.
#[test]
fn a_collection_mutated_in_place_is_stored_itself() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    let body = body_after(&src, "pub fn gulp(");
    // The record read, its `balance` replaced by the token's, stored back.
    assert!(body.contains("all_record_data.set(\n"), "{body}");
    assert!(body.contains("                balance,\n"), "{body}");
    assert!(
        body.contains(".set(&DataKey::AllRecordData, &all_record_data);"),
        "{body}"
    );
    assert!(!body.contains("&all_record_data.set("), "{body}");
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    assert!(src.contains("if reward_gauges_map.len() > 4 {"));
    assert!(!src.contains("&reward_gauges_map.set("));
    assert!(!src.contains("&reward_gauges_map.remove("));
}

/// An arm that leaves for an outer block before its `return` does not end
/// the function: `block { if a { br_if 1 (b); w(1); return } } w(2)` runs
/// `w(2)` when `b` holds. The lift drops that branch, so a `return;` there
/// would skip `w(2)` on that path; the arm keeps none (PR #157 review).
#[test]
fn an_arm_that_branches_out_keeps_no_return() {
    let wat = r#"(module
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64)
        (block
          (if (i64.ne (local.get $a) (i64.const 0)) (then
            (br_if 1 (i64.ne (local.get $b) (i64.const 0)))
            (call $w (i64.const 1))
            (return))))
        (call $w (i64.const 2))))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(!src.contains("return;"), "{src}");
}

/// An arm that ends in `return` and branches out to a trap on the way:
/// `block { if a { br_if 1 (b); w(1); return } } unreachable`. Its `return`
/// is made explicit, so the trap the lift drops with the `br_if` must stay,
/// or the path where `b` holds would return instead of trapping. Its
/// condition is not proven, so the guard is a hole (PR #157 review).
#[test]
fn a_branch_to_a_trap_before_a_return_is_kept() {
    let wat = r#"(module
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64)
        (block
          (if (i64.ne (local.get $a) (i64.const 0)) (then
            (br_if 1 (i64.ne (local.get $b) (i64.const 0)))
            (call $w (i64.const 1))
            (return))))
        (unreachable)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let arm = src
        .split("if arg0 != 0 {")
        .nth(1)
        .unwrap_or_else(|| panic!("no arm:\n{src}"));
    let guard = arm.find("if todo!(");
    let ret = arm.find("return;");
    assert!(guard.is_some() && guard < ret, "{src}");
}

/// aqua-rewards builds its unit `DataKey`s through one helper that picks
/// the variant's name by a flag: `if flag & 1 { "TotalShares" } else {
/// "TokenShare" }`, the name written by an inlined symbol builder in either
/// arm. Every call passes the flag as a constant, but the walk ran both
/// arms and kept the last name, so every such key read `TokenShare`:
/// `estimate_working_balance` read its total shares as a `u128` stored
/// under the share token's address key, and `gauges_claim` tested
/// `RewardGaugesMap` where it checks its kill switch (issue #73).
#[test]
fn a_constant_flag_names_its_key_variant() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let shares = r#".get::<_, u128>(&vec![&env, Symbol::new(&env, "TotalShares")])"#;
    let estimate = body_after(&src, "pub fn estimate_working_balance(");
    assert!(estimate.contains(shares), "{estimate}");
    // The share token is an address, and its reads still name it.
    assert!(!src.contains(r#".get::<_, u128>(&vec![&env, Symbol::new(&env, "TokenShare")])"#));
    assert!(!src.contains(r#".get::<_, Address>(&vec![&env, Symbol::new(&env, "TotalShares")])"#));
    let claim = body_after(&src, "pub fn gauges_claim(");
    let killed = claim.find(r#"Symbol::new(&env, "IsKilledGaugesClaim")"#);
    let error = claim.find("GaugeError::ClaimKilled");
    assert!(killed.is_some() && killed < error, "{claim}");
}

/// `if has(&k) { panic!("already initialized") }`: the message panic calls
/// `core::panicking::panic_fmt`, which builds the message and never returns.
/// The `br_if` skipping it was dropped, so the check vanished, and once
/// lifted the optimizer read the bare `if has(k) { panic!() }` as the
/// opposite check, `get(k).unwrap()` (issue #80).
#[test]
fn a_message_panic_when_the_key_is_present_is_kept() {
    cov_mark::check!(skipped_message_panic_guard_recovered);
    cov_mark::check!(bare_has_panic_guard_kept);
    let wasm = include_bytes!("../../../tests/fixtures/test_has_guard.wasm");
    let src = decompile(wasm).expect("decompile test_has_guard");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn init(env: Env, admin: Address) { \
             if env.storage().instance().has(&symbol_short!(\"admin\")) { panic!(); } \
             env.storage() .instance() .set(&symbol_short!(\"admin\"), &admin); }"
        ),
        "init refuses a second initialisation:\n{src}"
    );
    assert!(
        !src.contains(".unwrap()"),
        "no check reads the key it refuses:\n{src}"
    );
}

/// `if !has(&k) { panic!("no count") }`: a `br_if` over the message panic.
/// The lift dropped it and wrote the key unconditionally (issue #80).
#[test]
fn a_message_panic_when_the_key_is_missing_is_kept() {
    let wasm = include_bytes!("../../../tests/fixtures/test_has_guard.wasm");
    let src = decompile(wasm).expect("decompile test_has_guard");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn require_count(env: Env) { \
             if !env.storage().instance().has(&symbol_short!(\"count\")) { panic!(); } \
             env.storage().instance().set(&symbol_short!(\"count\"), &1u32); }"
        ),
        "require_count refuses a missing count:\n{src}"
    );
}

/// The spec of `f()`, XDR, and the helpers a `panic!("..")` lowers to: the
/// message is built and handed to `core::panicking::panic_fmt`, which never
/// returns. `symbol_short!("admin")` is the key.
const MESSAGE_PANIC_PRELUDE: &str = r#"
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\00")
  (import "l" "0" (func $has (param i64 i64) (result i64)))
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (memory 17)
  (data (i32.const 1048576) "already initialized")
  (func $unwind (param i32) unreachable)
  (func $panic_fmt (param i32 i32 i32)
    local.get 0
    call $unwind
    unreachable)"#;

/// `if !has(&k) { panic!("..") }` as small contracts with a `#[contracttype]`
/// key lower it: a `br_if` two blocks out to the message panic, past the
/// trap of the key's failed conversion. The flat lift dropped the branch and
/// wrote the key unconditionally (issue #80).
#[test]
fn a_branch_two_blocks_out_to_a_message_panic_is_kept() {
    cov_mark::check!(layer_b_brif_to_message_panic);
    let wat = format!(
        r#"(module {MESSAGE_PANIC_PRELUDE}
      (func (export "f") (result i64)
        block
          block
            block
              i64.const 166013416206
              i64.const 2
              call $has
              i64.const 1
              i64.ne
              br_if 1
              br 2
            end
            unreachable
          end
          i32.const 1048576
          i32.const 17
          i32.const 1048600
          call $panic_fmt
          unreachable
        end
        i64.const 166013416206
        i64.const 4294967300
        i64.const 2
        call $put
        drop
        i64.const 2))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("if !env.storage().instance().has(&symbol_short!(\"admin\")) { panic!(); }"),
        "the missing key is refused:\n{src}"
    );
}

/// `if has(&k) { panic!("..") }` with the success path in a block that ends
/// in the function's `return`, and the message panic after that block. The
/// block-guard lift took only a bare trap (or a trap-only call) for the
/// failing path, so the check vanished (issue #80).
#[test]
fn a_returning_block_before_a_message_panic_is_a_guard() {
    cov_mark::check!(message_panic_is_a_guard_error_path);
    let wat = format!(
        r#"(module {MESSAGE_PANIC_PRELUDE}
      (func (export "f") (result i64)
        block
          block
            i64.const 166013416206
            i64.const 2
            call $has
            i64.const 1
            i64.eq
            br_if 0
            i64.const 166013416206
            i64.const 4294967300
            i64.const 2
            call $put
            drop
            i64.const 2
            return
          end
          i32.const 1048576
          i32.const 39
          i32.const 1048600
          call $panic_fmt
        end
        unreachable))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("panic!()"),
        "the present key is refused:\n{src}"
    );
    assert!(
        !flat.contains(".unwrap()"),
        "not read as the opposite check:\n{src}"
    );
}

/// The same refusal with more work after it: the guarded block ends in the
/// function's `return` and the message panic follows the block.
#[test]
fn a_message_panic_after_a_returning_block_is_kept() {
    let wasm = include_bytes!("../../../tests/fixtures/test_has_guard.wasm");
    let src = decompile(wasm).expect("decompile test_has_guard");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn setup(env: Env, admin: Address, limit: u32) { \
             if env.storage().instance().has(&symbol_short!(\"admin\")) { panic!(); }"
        ),
        "setup refuses a second set-up:\n{src}"
    );
}

/// The `tests/fixtures-src` contracts rebuilt with soroban-sdk 30 (`stellar
/// contract build` from stellar-cli 30, `scripts/build-fixtures-sdk.sh 30.0.0`)
/// decompile to the same source as their SDK 26 builds. SDK 30 puts a
/// spec-marker read on every `panic_with_error!` path, which hid the guard from
/// the lift until the reads were stripped; this pins that down.
#[test]
fn sdk30_builds_decompile_like_their_sdk26_builds() {
    let pairs: &[(&str, &[u8], &[u8])] = &[
        (
            "guard_multi",
            include_bytes!("../../../tests/fixtures/test_guard_multi.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30/test_guard_multi.wasm"),
        ),
        (
            "guard_panic",
            include_bytes!("../../../tests/fixtures/test_guard_panic.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30/test_guard_panic.wasm"),
        ),
        (
            "has_guard",
            include_bytes!("../../../tests/fixtures/test_has_guard.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30/test_has_guard.wasm"),
        ),
        (
            "select_folds",
            include_bytes!("../../../tests/fixtures/test_select_folds.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30/test_select_folds.wasm"),
        ),
    ];
    for (name, sdk26, sdk30) in pairs {
        let old = decompile(sdk26).expect("sdk26 decompile");
        let new = decompile(sdk30).expect("sdk30 decompile");
        assert_eq!(old, new, "{name}: SDK 30 build decompiles differently");
    }
    for name in ["guard_multi", "guard_panic", "select_folds"] {
        let wasm = std::fs::read(format!(
            "{}/../../tests/fixtures/sdk30/test_{name}.wasm",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap();
        let source = decompile(&wasm).unwrap();
        assert!(
            source.contains("panic_with_error!"),
            "{name}: guard lost\n{source}"
        );
    }
}

/// The same contracts built with soroban-sdk 30.1.0 by stellar-cli 30.1.0
/// (`scripts/build-fixtures-sdk.sh 30.1.0`), which runs `wasm-opt` on a build
/// by default (issue #240). The optimized code checks several parameters'
/// type tags in one `i32.or`, decodes an `i128` argument in place (the small
/// form leaves a value block by a `br`), guards with an `if` whose passing
/// arm has two exits, and encodes an `i128` across two exits of one block.
/// Each build decompiles to the same source as its 30.0.0 build: before, the
/// guards sat under `if todo!()`, `deposit` lost its check and stored a hole,
/// and `smaller` returned `a + b`.
#[test]
fn sdk30_1_builds_decompile_like_their_sdk30_builds() {
    let pairs: &[(&str, &[u8], &[u8])] = &[
        (
            "guard_multi",
            include_bytes!("../../../tests/fixtures/sdk30/test_guard_multi.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30_1/test_guard_multi.wasm"),
        ),
        (
            "guard_panic",
            include_bytes!("../../../tests/fixtures/sdk30/test_guard_panic.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30_1/test_guard_panic.wasm"),
        ),
        (
            "has_guard",
            include_bytes!("../../../tests/fixtures/sdk30/test_has_guard.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30_1/test_has_guard.wasm"),
        ),
        (
            "select_folds",
            include_bytes!("../../../tests/fixtures/sdk30/test_select_folds.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30_1/test_select_folds.wasm"),
        ),
        (
            "sub_u64",
            include_bytes!("../../../tests/fixtures/sdk30/test_sub_u64.wasm"),
            include_bytes!("../../../tests/fixtures/sdk30_1/test_sub_u64.wasm"),
        ),
    ];
    cov_mark::check!(i32_or_of_two_tests_kept);
    cov_mark::check!(small_i128_param_half);
    cov_mark::check!(value_block_exits_name_one_value);
    for (name, sdk30, sdk30_1) in pairs {
        let old = decompile(sdk30).expect("sdk 30.0.0 build decompiles");
        let new = decompile(sdk30_1).expect("sdk 30.1.0 build decompiles");
        assert_eq!(old, new, "{name}: the 30.1.0 build decompiles differently");
        assert!(!new.contains("todo!("), "{name}: a hole\n{new}");
    }
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_select_folds.wasm"
    ))
    .unwrap();
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn deposit(env: Env, amount: i128) { \
             if amount <= 0 { panic_with_error!(&env, Error::NotPositive); } \
             env.storage() .instance() .set(&symbol_short!(\"amount\"), &amount); }"
        ),
        "deposit checks the amount, then stores it:\n{src}"
    );
    assert!(
        flat.contains("pub fn smaller(a: i128, b: i128) -> i128 { if b < a { b } else { a } }"),
        "smaller picks one of its arguments:\n{src}"
    );
}

/// The body of `name` in decompiled `src`, on one line.
fn fn_body_squashed(src: &str, name: &str) -> String {
    let flat = squashed(src);
    let at = flat
        .find(&format!("pub fn {name}("))
        .unwrap_or_else(|| panic!("no `{name}` in:\n{src}"));
    let rest = &flat[at..];
    let open = rest.find('{').expect("a body");
    match rest[open..].find(" pub fn ") {
        Some(e) => rest[open..open + e].trim().to_string(),
        // The last function: what follows it closes the `impl`.
        None => rest[open..]
            .trim()
            .strip_suffix('}')
            .expect("the impl's end")
            .trim()
            .to_string(),
    }
}

/// Small arithmetic functions in optimized soroban-sdk 30.1.0 builds
/// (issue #240, PR #280 review). A two-parameter function with no host call
/// used to come out as `a + b` unread; with that guess gone, what the walk
/// cannot answer for is a hole, never one of the parameters:
///
/// - no value at the function's exit (the empty body used to be taken for
///   `a`, the first parameter);
/// - a `return` inside an `if` arm, whose value is not the one the walk
///   ends with (`add_checked` came out `b`);
/// - a check of the contract's own the walk passed over (`b < 5`);
/// - a carry test that picks a value (`saturating_add`, which read
///   `if a + b < a { -1 } else { a + b }`: a `u64` of `-1`, and a `+` that
///   traps where the original went on).
///
/// What is read is right: a guard before a stored `u128`, and an `i128`
/// checked and handed back.
#[test]
fn sdk30_1_arithmetic_is_read_or_left_a_hole() {
    cov_mark::check!(unread_two_param_arithmetic_is_a_hole);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_arith_shapes.wasm"
    ))
    .unwrap();
    for name in [
        "add_u64",
        "add_i64",
        "add_i128",
        "div_u64",
        "add_checked",
        "add_widened",
        "sat_add",
        "sat_sub",
    ] {
        assert_eq!(
            fn_body_squashed(&src, name),
            "{ todo!(\"unknown value\") }",
            "{name} is a hole:\n{src}"
        );
    }
    assert_eq!(
        fn_body_squashed(&src, "store_larger"),
        "{ if a <= b { panic_with_error!(&env, Error::NotLarger); } \
         env.storage().instance().set(&symbol_short!(\"k\"), &a); }",
        "{src}"
    );
    assert_eq!(
        fn_body_squashed(&src, "positive"),
        "{ a.require_auth(); if x > 0 { return x; } \
         panic_with_error!(&env, Error::NotPositive) }",
        "{src}"
    );
    // The guard is read, and the function does not end in a trap.
    let sum = fn_body_squashed(&src, "sum_authed");
    assert!(
        sum.contains("if c > d { panic_with_error!(&env, Error::TooBig); }")
            && sum.ends_with("let var_6 = d + c; var_6 }"),
        "{src}"
    );
}

/// Three of those functions under the release profile of a `stellar contract
/// init` project, where the optimizer lays them out another way (PR #280
/// review):
///
/// - `add_u64`: the sum's small and object forms are the two arms of one
///   value `if`. They are one value, the sum, and it is read.
/// - `store_larger`: the guard's passing arm leaves the value block with the
///   small form, the object built after it. The guard is read, and the store
///   is not shown without it.
/// - `sum_authed`: the body behind the joined type checks ends in a
///   `return`, its failures in shared blocks after the `if`. The `return`
///   is written, with a hole for the sum (the arm's branches out are not
///   traced, issue #68), so the checks fold away and the body stands where
///   the `if` was. With no statement for the `return`, the test was kept
///   unknown instead, the whole body under it (PR #280 review).
#[test]
fn sdk30_1_small_contract_layouts_keep_their_guards() {
    cov_mark::check!(two_exit_encode_arm_small_form_carried_out);
    cov_mark::check!(arm_return_with_untraced_exits_is_a_hole);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_encode_shapes.wasm"
    ))
    .unwrap();
    assert_eq!(fn_body_squashed(&src, "add_u64"), "{ a + b }", "{src}");
    assert_eq!(
        fn_body_squashed(&src, "store_larger"),
        "{ if a <= b { panic_with_error!(&env, Error::NotLarger); } \
         env.storage().instance().set(&symbol_short!(\"k\"), &a); }",
        "{src}"
    );
    assert_eq!(
        fn_body_squashed(&src, "sum_authed"),
        "{ a.require_auth(); b.require_auth(); \
         if c > d { panic_with_error!(&env, Error::TooBig); } \
         todo!(\"unknown value\") }",
        "{src}"
    );
}

/// One function alone in its contract, an `i128` checked and then stored,
/// in two optimized soroban-sdk 30.1.0 builds (PR #280 review, round 2).
/// The check is a `br_if` to a block at the end of the function, which the
/// walk reads past unless a rule turns it into a guard:
///
/// - `guard_store`: the block calls the host's `fail_with_error` itself, no
///   wrapper left around the import. It is the guard's contract error, and
///   the guard is read.
/// - `panic_store`: a plain `panic!()`, a bare trap. The check is lost, so
///   the amount the encode after it would name is not answered for: the
///   store shows a hole, where it read as a clean `set(&who, &amount)` with
///   no check in front of it.
#[test]
fn sdk30_1_lone_checked_store_keeps_its_check_or_a_hole() {
    cov_mark::check!(fail_with_error_tail_calls_the_import);
    cov_mark::check!(branch_to_a_trap_passed_over);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_guard_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_positive");
    assert!(
        body.starts_with(
            "{ who.require_auth(); if amount <= 0 { \
             panic_with_error!(&env, Error::NotPositive); } env.storage()"
        ),
        "the check is read:\n{src}"
    );
    assert!(
        !body.ends_with("panic_with_error!(&env, Error::NotPositive); }"),
        "and is not the end of every call:\n{src}"
    );

    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_panic_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_positive");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(body.contains("todo!(\"unknown value\")"), "{src}");
}

/// An `i128` held between two bounds (PR #280 review, round 3). Once
/// `amount > 0` is known the optimizer tests the upper bound on the two
/// halves as `hi == 0 ? lo > 1000 : hi != 0`. Each half written as the whole
/// value read `if amount == 0 { amount > 1000 } else { amount != 0 }`, true
/// for every positive amount. It is the unsigned compare of the whole value,
/// and is written as one.
#[test]
fn sdk30_1_upper_bound_after_a_lower_one_is_the_unsigned_compare() {
    cov_mark::check!(select_unsigned_wide_bound_folded);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_bounded_store.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_bounded"),
        "{ who.require_auth(); \
         if amount <= 0 { panic_with_error!(&env, Error::NotPositive); } \
         if amount as u128 > 1000 { panic_with_error!(&env, Error::TooBig); } \
         env.storage().persistent().set(&who, &amount); }",
        "{src}"
    );
}

/// A stored flag that refuses the call with a plain `panic!()`, tested by a
/// `br_table` on its tag whose `true` target is a bare trap (PR #280 review,
/// round 3). The walk goes on as if that case could not happen, so the
/// check is lost; the amount stored after it is then not shown as read.
#[test]
fn sdk30_1_store_behind_a_lost_flag_check_is_a_hole() {
    cov_mark::check!(table_branch_passed_over);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_frozen_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_unfrozen");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(body.contains("todo!(\"unknown value\")"), "{src}");
}

/// A list of the wrong length refuses the call with a plain `panic!()`
/// (PR #280 review, round 4). The length comes from a helper the walk does
/// not read, so the check is an unread value against 5, which is also the
/// number of a type tag. Told by the number, the branch was taken for the
/// type check of a value decoded in place and not counted as lost, and the
/// amount stored after it read `&amount`.
#[test]
fn sdk30_1_store_behind_a_lost_length_check_is_a_hole() {
    cov_mark::check!(branch_to_a_trap_passed_over);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_len_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_for_five");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(body.contains("todo!(\"unknown value\")"), "{src}");
}

/// A payload with the wrong version byte refuses the call with a plain
/// `panic!()` (PR #280 review, round 5). The byte is the host's `u32`
/// shifted down and masked with 255, the mask of a type check, and 5 is the
/// number of a type tag. What a type check masks is a parameter's own
/// value, not a shifted one, so this is a lost check and the amount stored
/// after it is not shown as read.
#[test]
fn sdk30_1_store_behind_a_lost_byte_check_is_a_hole() {
    cov_mark::check!(branch_to_a_trap_passed_over);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_byte_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_versioned");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(body.contains("todo!(\"unknown value\")"), "{src}");
}

/// A parameter declared `Val` that is not a `u32` refuses the call with a
/// plain `panic!()` (PR #280 review, round 6). The check is a test of the
/// parameter's tag, the shape of a typed parameter's type check, but
/// nothing in the output makes it: any value is a `Val`. It is the
/// contract's own check, lost, and the amount stored after it is not shown
/// as read.
#[test]
fn sdk30_1_store_behind_a_lost_check_of_a_val_parameter_is_a_hole() {
    cov_mark::check!(branch_to_a_trap_passed_over);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_val_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_tagged");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(body.contains("todo!(\"unknown value\")"), "{src}");
}

/// Two parameters declared `Val`, refused with a plain `panic!()` unless
/// the first is a `u32` and the second an `Address` (PR #280 review, round
/// 7). Optimized outside the CLI, the tag tests head a block whose end is a
/// trap, and the handler of that shape reads a parameter's tag test as one
/// that always passes: it spliced the store with no `if`, and the check was
/// not counted as lost. Nothing in the output makes it, so the amount
/// stored after it is not shown as read.
#[test]
fn sdk30_1_store_behind_a_lost_check_of_two_val_parameters_is_a_hole() {
    cov_mark::check!(always_passing_block_guard_checked_for_a_lost_check);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_two_val_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_checked");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(
        body.contains("&symbol_short!(\"k\"), todo!(\"unknown value\")"),
        "the key keeps its place:\n{src}"
    );
}

/// A plain `panic!()` when a `MuxedAddress` parameter carries an id, then
/// a store, optimized outside the CLI (PR #280 review, round 7). The check
/// is a `br_table` the walk reads as one line, so it is lost and the decode
/// of the amount refused. The two exits of the amount's encode then name no
/// one value (its object form, and a small form built on the unknown), and
/// both stayed on the stack: the store read the key one place along. One
/// unknown is left for the block, and the key keeps its place.
#[test]
fn sdk30_1_store_after_a_refused_join_keeps_its_key() {
    cov_mark::check!(value_block_exits_with_an_unknown_leave_one_unknown);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_muxed_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_plain");
    assert!(
        !body.contains("&amount"),
        "the stored amount is not shown as read:\n{src}"
    );
    assert!(
        body.contains("&symbol_short!(\"k\"), todo!(\"unknown value\")"),
        "the key keeps its place:\n{src}"
    );
}

/// A plain `panic!()` unless a `bool` parameter is set, then a `u64`
/// stored, optimized outside the CLI (PR #280 review, round 8; issue #66).
/// The check is a branch to a bare trap the walk passes over. It tests the
/// parameter alone, so it is written where it stands, and with no check
/// lost the stored `u64` is read: the two arms of its encode are one
/// value. (With the check lost the store showed a hole; a unit test holds
/// that.) The same store with no check in front of it is read too.
#[test]
fn sdk30_1_flag_check_before_a_u64_store_is_read() {
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_flag_store.wasm"
    ))
    .unwrap();
    let checked = fn_body_squashed(&src, "store_enabled");
    assert!(
        checked.contains(
            "if !enabled { panic!(); } env.storage().persistent().set(&symbol_short!(\"k\"), &amount);"
        ),
        "the check and the store are read:\n{src}"
    );
    let plain = fn_body_squashed(&src, "store_any");
    assert!(
        plain.contains(".set(&symbol_short!(\"k\"), &amount)") && !plain.contains("panic!"),
        "the store with no check is read:\n{src}"
    );
}

/// A branch to a bare trap that the walk passes over, on a test of the
/// parameters alone, is written as its guard where it stands (issue #66).
/// Both contracts came out as the store alone, on every call: a `bool`
/// that must be set, and a list that must hold five items.
#[test]
fn sdk30_1_param_check_to_a_bare_trap_is_written_as_its_guard() {
    cov_mark::check!(branch_to_a_bare_trap_written_as_its_guard);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_checked_flag.wasm"
    ))
    .unwrap();
    assert!(
        fn_body_squashed(&src, "store_named").contains(
            "if !enabled { panic!(); } env.storage().persistent().set(&symbol_short!(\"k\"), &name);"
        ),
        "the flag check is read:\n{src}"
    );
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_checked_len.wasm"
    ))
    .unwrap();
    assert!(
        fn_body_squashed(&src, "store_for_five").contains(
            "if items.len() != 5 { panic!(); } env.storage().persistent().set(&symbol_short!(\"k\"), &name);"
        ),
        "the length check is read:\n{src}"
    );
}

/// The same check in the `else` arm of an `if` (PR #281 review). The
/// `then` arm leaves by a branch and the rest is walked as one line, so a
/// guard written there stood after the `if` with no condition: `n == 3`
/// with the flag not set succeeds in the contract and panicked in the
/// output. Only some calls reach the check, so it is not written; it is
/// counted as lost, and the `u64` store after it shows a hole.
#[test]
fn sdk30_1_param_check_only_some_calls_reach_is_not_written() {
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_arm_check.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_checked");
    assert!(
        body.contains("if n == 3 {") && !body.contains("if !enabled"),
        "the check is not written on every call's path:\n{src}"
    );
    assert!(
        !body.contains("&symbol_short!(\"k\"), &amount") && body.contains("todo!("),
        "the store behind the lost check is not shown as read:\n{src}"
    );
}

/// A check under an `if` on a `u32` parameter, at `opt-level = 3` (issue
/// #66). The `if` is a branch out of two blocks around the check; the walk
/// passed over it and read the check as made on every call, so `n` of 1
/// with three items succeeded in the contract and panicked in the output.
/// The region is rewritten to nested `if`s before it is read: by order
/// (`n > 3`, the parameter compared as it arrived) and by equality (`n ==
/// 2`, its payload masked). Both constants are ones the equivalence gate
/// calls with.
#[test]
fn sdk30_1_check_under_an_if_on_a_u32_parameter_stays_under_it() {
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_u32_above.wasm"
    ))
    .unwrap();
    assert!(
        fn_body_squashed(&src, "store_above").contains(
            "if n < 4 { } else { if items.len() != 5 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name);"
        ),
        "the check is under the order test:\n{src}"
    );
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_u32_at.wasm"
    ))
    .unwrap();
    assert!(
        fn_body_squashed(&src, "store_at").contains(
            "if n != 2 { } else { if items.len() != 5 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name);"
        ),
        "the check is under the equality test:\n{src}"
    );
}

/// The same `if` with a contract error under it in place of the plain
/// panic (PR #282 review). The call that fails with the error runs on into
/// the trap the argument checks branch to, and with the region rewritten
/// the check of the `Symbol` argument came out as `if todo!() { panic!();
/// }` in front of everything: a hole every call hit. The function is not
/// taken, and comes out as before: the store, with the check and its error
/// lost (issue #66, still open).
#[test]
fn sdk30_1_contract_error_under_an_if_on_a_u32_parameter_adds_no_hole() {
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_u32_error.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_or_fail"),
        "{ env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the store alone, as before:\n{src}"
    );
}

/// `if n > 1 { if items.len() != 5 { panic!() } }` at the default
/// `opt-level = "z"`: a WASM `if` with the check alone in its arm, a branch
/// to the trap. The walk passed over the branch, the arm came out empty and
/// the `if` was dropped, so the output was the store alone and accepted
/// calls the contract refuses. The check is written in the arm, under the
/// `if`: its test is one read exactly. The same on an `i32` compared for
/// equality, whose payload is masked and compared with `1 << 32`.
#[test]
fn sdk30_1_check_in_the_arm_of_an_if_on_a_parameter_is_written_there() {
    cov_mark::check!(branch_to_a_bare_trap_written_as_its_guard);
    cov_mark::check!(masked_i32_param_compare_decoded);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_arm_u32.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_past_one"),
        "{ if n >= 2 { if items.len() != 5 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is in the arm:\n{src}"
    );
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_arm_i32.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_at_one"),
        "{ if i == 1 { if items.len() != 5 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is in the arm, the test in the `i32` domain:\n{src}"
    );
}

/// The `i32` equality at `opt-level = 3` with no link-time optimization:
/// a branch out of two blocks around the check, as for a `u32`
/// (`test_u32_at`). The region is rewritten to nested `if`s before it is
/// read, an `i32` parameter being taken for its masked equality.
#[test]
fn sdk30_1_check_under_an_if_on_an_i32_parameter_stays_under_it() {
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_i32_at.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_at_one"),
        "{ if i != 1 { } else { if items.len() != 5 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is under the equality test:\n{src}"
    );
}

/// A check under `if other.len() > 1` on a list parameter, at the default
/// level: a WASM `if` on the length as the host returned it (`len >=u
/// 2 << 32`), with the check alone in its arm. The compare was not among
/// the tests read exactly, so the check stayed lost and the output was the
/// store alone.
#[test]
fn sdk30_1_check_in_the_arm_of_an_if_on_a_length_is_written_there() {
    cov_mark::check!(val_order_compare_decoded);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_arm_len.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&src, "store_past_one"),
        "{ if other.len() >= 2 { if items.len() != 3 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is in the arm, under the length test:\n{src}"
    );
}

/// The same at `opt-level = 3` with no link-time optimization, by order
/// and for equality: a branch out of two blocks around the check, on the
/// length. The check was printed on every call. The region is rewritten to
/// nested `if`s before it is read, as for a `u32` parameter
/// (`test_u32_above`, `test_u32_at`).
#[test]
fn sdk30_1_check_under_an_if_on_a_length_stays_under_it() {
    let above = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_len_above.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&above, "store_past_one"),
        "{ if other.len() < 2 { } else { if items.len() != 3 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is under the order test:\n{above}"
    );
    let at = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_len_at.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&at, "store_at_three"),
        "{ if other.len() != 3 { } else { if items.len() != 3 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is under the equality test:\n{at}"
    );
}

/// A build not passed through `wasm-opt` keeps a value read under `if n >
/// 1` in the local `n` arrived in. The test of `n` comes before that write,
/// so it is of the parameter as it arrived; it printed as `n >=
/// 8589934592`, which does not compile.
#[test]
fn sdk30_1_test_of_a_u32_parameter_is_read_before_its_local_is_reused() {
    cov_mark::check!(u32_param_local_written_after_its_compares);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_skip_read.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&rust, "copy_past_one"),
        "{ if n >= 2 { env.storage().temporary().set( &symbol_short!(\"t\"), &env.storage() .persistent() .get::<_, Val>(&symbol_short!(\"x\")) .unwrap(), ); } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the test reads `n`:\n{rust}"
    );
}

/// `if items.len() > 1 { if !enabled { panic!() } }` at `opt-level = 3`: one
/// test of both, `flag | (len < 2)`, which the decompiler does not read.
/// The length, already read by its compare, was written into the lost
/// test's place: `if items.len() == 0 { panic!(); }`, a check that never
/// fires where the contract's does. The test is a hole.
#[test]
fn sdk30_1_length_a_compare_read_is_not_written_into_a_lost_test() {
    cov_mark::check!(statement_of_a_compared_len_dropped);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_joined_len.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&rust, "store_past_one");
    assert!(
        !body.contains("items.len()"),
        "the lost test is not the length:\n{rust}"
    );
    assert_eq!(
        body,
        "{ if todo!(\"unknown value\") { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// `if a.len() != b.len() { panic!() }` at `opt-level = 3`: the two raw
/// lengths are tested as `(a ^ b) < 2^32`. The `xor` was not read, and the
/// second length was written into its place: `if b.len() >= 1 { panic!();
/// }`. It reads as the contract's test.
#[test]
fn sdk30_1_two_lengths_compared_through_xor_read_as_unequal() {
    cov_mark::check!(two_lengths_compared_through_xor);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_two_lens.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&rust, "store_matched"),
        "{ if a.len() != b.len() { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// `if a.len() != b.len() { panic!() }` at the default `opt-level = "z"`:
/// the test is a branch from the middle of the function's block to its
/// trap. Such a branch is written as its check for a test of the
/// parameters that reads exactly; two lists' lengths against each other
/// was not one, and the function came out as the store alone.
#[test]
fn sdk30_1_two_lengths_check_before_a_trap_is_kept() {
    cov_mark::check!(branch_to_a_bare_trap_written_as_its_guard);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_two_lens_small.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&rust, "store_matched"),
        "{ if a.len() != b.len() { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// Two functions that share one panic, at `opt-level = 3`: each check is a
/// branch around the call of it (two branches, for `if n > 3 { if
/// items.len() != 5 { panic!() } }`). The walk read the branch as nothing
/// and the call as `panic!()` on every call, which was then dropped in
/// front of the store: both functions came out as the store alone.
#[test]
fn sdk30_1_check_that_branches_around_a_shared_panic_is_kept() {
    cov_mark::check_count!(branch_around_a_bare_trap_written_as_its_guard, 2);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_shared_panic.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&rust, "store_matched"),
        "{ if a.len() != b.len() { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"j\"), &name); }",
        "{rust}"
    );
}

/// The same check with its branches to the end of the block they stand in
/// (`br_if 0`), after a store: `block { store; n <= 3 br_if 0; items.len()
/// == 5 br_if 0; call panic }`. The block was read as `if n > 3 { .. }`
/// around the rest, where the second branch was passed over and the panic
/// was all that was left: `if n >= 4 { panic!(); }`, a check that refuses
/// calls the contract accepts (PR #291 review).
#[test]
fn a_check_whose_branches_end_their_own_block_is_kept() {
    cov_mark::check!(run_from_a_block_s_first_branch_written_as_its_guard);
    // The spec of `store_past_three(n: u32, items: Vec<u32>, name: Symbol)`.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\10\73\74\6f\72\65\5f\70\61\73\74\5f\74\68\72\65\65\00\00\00\03\00\00\00\00\00\00\00\01\6e\00\00\00\00\00\00\04\00\00\00\00\00\00\00\05\69\74\65\6d\73\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\04\6e\61\6d\65\00\00\00\11\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (memory 17)
  (export "memory" (memory 0))
  (func $store (param i64 i64)
    local.get 0
    local.get 1
    i64.const 1
    call $put
    drop)
  (func $panic (param i32)
    unreachable)
  (func (export "store_past_three") (param $n i64) (param $items i64) (param $name i64) (result i64)
    (local $t i32)
    block $bad
      local.get $n
      i64.const 255
      i64.and
      i64.const 4
      i64.ne
      local.get $items
      i64.const 255
      i64.and
      i64.const 75
      i64.ne
      i32.or
      br_if $bad
      local.get $name
      i32.wrap_i64
      i32.const 255
      i32.and
      local.tee $t
      i32.const 14
      i32.ne
      local.get $t
      i32.const 74
      i32.ne
      i32.and
      br_if $bad
      block $ok
        i64.const 12046
        local.get $name
        call $store
        local.get $n
        i64.const 17179869184
        i64.lt_u
        br_if $ok
        local.get $items
        call $len
        i64.const -4294967296
        i64.and
        i64.const 21474836480
        i64.eq
        br_if $ok
        i32.const 1048620
        call $panic
        unreachable
      end
      i64.const 12302
      local.get $name
      call $store
      i64.const 2
      return
    end
    unreachable))"#;
    let wasm = wat::parse_str(wat).expect("assemble wat");
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ env.storage().persistent().set(&symbol_short!(\"j\"), &name); \
         if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// The same kind of check in an `if` arm: `if n > 3 { store; n <= 6 br_if
/// 0; items.len() == 5 br_if 0; call panic }`. The branches are to the
/// arm's own end, and the structured walk's arm for a `br_if 0` passed
/// the tests over: the arm came out as its store and a `panic!()` on
/// every call that takes it, a check that refuses calls the contract
/// accepts. Written as its check, the trap after it is not read again as
/// a second `panic!()` (PR #291 review).
#[test]
fn a_check_whose_branch_ends_an_if_arm_is_kept() {
    cov_mark::check!(trap_of_a_written_skip_run_not_repeated);
    // The spec of `store_past_three(n: u32, items: Vec<u32>, name: Symbol)`.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\10\73\74\6f\72\65\5f\70\61\73\74\5f\74\68\72\65\65\00\00\00\03\00\00\00\00\00\00\00\01\6e\00\00\00\00\00\00\04\00\00\00\00\00\00\00\05\69\74\65\6d\73\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\04\6e\61\6d\65\00\00\00\11\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (memory 17)
  (export "memory" (memory 0))
  (func $store (param i64 i64)
    local.get 0
    local.get 1
    i64.const 1
    call $put
    drop)
  (func $panic (param i32)
    unreachable)
  (func (export "store_past_three") (param $n i64) (param $items i64) (param $name i64) (result i64)
    (local $t i32)
    block $bad
      local.get $n
      i64.const 255
      i64.and
      i64.const 4
      i64.ne
      local.get $items
      i64.const 255
      i64.and
      i64.const 75
      i64.ne
      i32.or
      br_if $bad
      local.get $name
      i32.wrap_i64
      i32.const 255
      i32.and
      local.tee $t
      i32.const 14
      i32.ne
      local.get $t
      i32.const 74
      i32.ne
      i32.and
      br_if $bad
      local.get $n
      i64.const 17179869184
      i64.ge_u
      if
        i64.const 12046
        local.get $name
        call $store
        local.get $n
        i64.const 30064771072
        i64.lt_u
        br_if 0
        local.get $items
        call $len
        i64.const -4294967296
        i64.and
        i64.const 21474836480
        i64.eq
        br_if 0
        i32.const 1048620
        call $panic
        unreachable
      end
      i64.const 12302
      local.get $name
      call $store
      i64.const 2
      return
    end
    unreachable))"#;
    let wasm = wat::parse_str(wat).expect("assemble wat");
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 4 { env.storage().persistent().set(&symbol_short!(\"j\"), &name); \
         if n >= 7 && items.len() != 5 { panic!(); } } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A module of `store_past_three(n: u32, items: Vec<u32>, name: Symbol)`:
/// the parameters' type checks, then `code`, in a block whose end traps.
/// `$store` is the outlined `persistent().set`, `$panic` a plain panic and
/// `$len` the host's `vec_len`.
fn store_past_three_module(locals: &str, code: &str) -> Vec<u8> {
    let wat = format!(
        r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\10\73\74\6f\72\65\5f\70\61\73\74\5f\74\68\72\65\65\00\00\00\03\00\00\00\00\00\00\00\01\6e\00\00\00\00\00\00\04\00\00\00\00\00\00\00\05\69\74\65\6d\73\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\04\6e\61\6d\65\00\00\00\11\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (memory 17)
  (export "memory" (memory 0))
  (func $store (param i64 i64)
    local.get 0
    local.get 1
    i64.const 1
    call $put
    drop)
  (func $panic (param i32)
    unreachable)
  (func (export "store_past_three") (param $n i64) (param $items i64) (param $name i64) (result i64)
    (local $t i32) {locals}
    block $bad
      local.get $n
      i64.const 255
      i64.and
      i64.const 4
      i64.ne
      local.get $items
      i64.const 255
      i64.and
      i64.const 75
      i64.ne
      i32.or
      br_if $bad
      local.get $name
      i32.wrap_i64
      i32.const 255
      i32.and
      local.tee $t
      i32.const 14
      i32.ne
      local.get $t
      i32.const 74
      i32.ne
      i32.and
      br_if $bad
      {code}
      i64.const 2
      return
    end
    unreachable))"#
    );
    wat::parse_str(wat).expect("assemble wat")
}

/// `n <= 3`, and `items.len() == 5`, as the tests of a `br_if`.
const N_AT_MOST_3: &str = "local.get $n i64.const 17179869184 i64.lt_u";
const FIVE_ITEMS: &str =
    "local.get $items call $len i64.const -4294967296 i64.and i64.const 21474836480 i64.eq";

/// A local written between two branches of the run has its new value only
/// on the calls that got past the first: `x = 1; block { n <= 3 br_if 0; x
/// = 7; items.len() == 5 br_if 0; call panic } store x`. With the run
/// written as its check on this line, the store read `7` on every call;
/// the value is one or the other, a hole (PR #291 review).
#[test]
fn a_local_written_inside_a_run_of_branches_is_unknown_after_it() {
    cov_mark::check!(local_written_inside_a_skip_run_is_unknown);
    let wasm = store_past_three_module(
        "(local $x i64)",
        &format!(
            "i64.const 4294967300 local.set $x
             block $ok
               {N_AT_MOST_3} br_if $ok
               i64.const 30064771076 local.set $x
               {FIVE_ITEMS} br_if $ok
               i32.const 1048620 call $panic
               unreachable
             end
             i64.const 12302 local.get $x call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 4 && items.len() != 5 { panic!(); } env.storage() .persistent() \
         .set::<_, soroban_sdk::Val>(&symbol_short!(\"k\"), todo!(\"unknown value\")); }",
        "{rust}"
    );
}

/// A check in front of the run, in the run's block, to the trap after the
/// block: `block { n > 9 br_if 0; n <= 3 br_if 1; items.len() == 5 br_if 1;
/// call panic } unreachable`. The block's body ended in the run's
/// `panic!()`; with the run written as its check it does not, the body is
/// spliced with no `if`, and the first check went with that: a call with
/// `n = 10` was accepted, and nothing said a check was lost (PR #291
/// review).
#[test]
fn a_check_in_front_of_a_run_of_branches_is_kept() {
    cov_mark::check!(check_before_a_written_run_kept);
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               block $in
                 local.get $n i64.const 42949672960 i64.ge_u br_if $in
                 {N_AT_MOST_3} br_if $ok
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
               unreachable
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 10 { panic!(); } if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// The same with two checks in front, which the walk reads by another
/// path (a chain of guards): there each was passed over as a compare with
/// a multiple of 2^32, which a `u32` or a length against a constant is
/// too. Both are written where they stand.
#[test]
fn checks_in_front_of_a_run_of_branches_in_a_guard_chain_are_kept() {
    cov_mark::check!(checks_before_a_written_run_in_a_guard_chain);
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               block $in
                 local.get $n i64.const 42949672960 i64.ge_u br_if $in
                 local.get $items call $len i64.const -4294967296 i64.and
                 i64.const 30064771072 i64.eq br_if $in
                 {N_AT_MOST_3} br_if $ok
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
               unreachable
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 10 { panic!(); } if items.len() == 7 { panic!(); } \
         if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A parameter's type check in the same chain is not a check of the
/// contract's: the typed parameter makes it. A `Symbol` has two tags, so
/// its check is two compares joined by `and`, alone or joined to the other
/// parameters' by `or`. Counted as lost, it was written as a check with an
/// unknown test, and the output refused every call (PR #291 review).
#[test]
fn a_type_check_in_front_of_a_run_of_branches_is_not_a_hole() {
    cov_mark::check!(joined_type_check_not_counted);
    const SEVEN_ITEMS: &str =
        "local.get $items call $len i64.const -4294967296 i64.and i64.const 30064771072 i64.eq";
    const SYMBOL: &str =
        "local.get $t i32.const 14 i32.ne local.get $t i32.const 74 i32.ne i32.and";
    const U32_AND_VEC: &str = "local.get $n i64.const 255 i64.and i64.const 4 i64.ne
         local.get $items i64.const 255 i64.and i64.const 75 i64.ne i32.or";
    for type_check in [SYMBOL.to_string(), format!("{U32_AND_VEC} {SYMBOL} i32.or")] {
        let wasm = store_past_three_module(
            "",
            &format!(
                "block $ok
                   block $in
                     {type_check} br_if $in
                     {SEVEN_ITEMS} br_if $in
                     {N_AT_MOST_3} br_if $ok
                     {FIVE_ITEMS} br_if $ok
                     i32.const 1048620 call $panic
                     unreachable
                   end
                   unreachable
                 end
                 i64.const 12302 local.get $name call $store"
            ),
        );
        let rust = decompile(&wasm).expect("decompile");
        assert_eq!(
            fn_body_squashed(&rust, "store_past_three"),
            "{ if items.len() == 7 { panic!(); } \
             if n >= 4 && items.len() != 5 { panic!(); } \
             env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
            "{rust}"
        );
    }
}

/// The same for a parameter of a type the contract declares, and for a
/// `bool`: `store_typed(n: u32, items: Vec<u32>, name: Symbol, x: Cfg, b:
/// bool, p: Pair, k: Kind, c: Choice)`, with `Cfg` a struct with named
/// fields (a map), `Pair` a tuple struct and `Choice` a union (vectors),
/// `Kind` an integer enum (a `u32`). All the type checks stand in one
/// branch in front of the run. A struct's check is `tag != 76`, which is
/// not false for every tag a declared type may have, only for the one
/// this type has; a `bool`'s is `tag != 0 && tag != 1` (PR #291 review).
/// A check for the wrong kind, `tag != 75` on the struct, is the
/// contract's own, and a hole.
#[test]
fn a_type_check_of_a_struct_or_a_bool_in_front_of_a_run_is_not_a_hole() {
    const BASE: &str = "local.get $n i64.const 255 i64.and i64.const 4 i64.ne
         local.get $items i64.const 255 i64.and i64.const 75 i64.ne i32.or
         local.get $name i32.wrap_i64 i32.const 255 i32.and local.tee $t i32.const 14 i32.ne
         local.get $t i32.const 74 i32.ne i32.and i32.or";
    const STRUCT: &str = "local.get $x i64.const 255 i64.and i64.const 76 i64.ne i32.or";
    const NOT_A_VEC: &str = "local.get $x i64.const 255 i64.and i64.const 75 i64.ne i32.or";
    const BOOL: &str = "local.get $b i64.const 255 i64.and i64.const 0 i64.ne
         local.get $b i64.const 255 i64.and i64.const 1 i64.ne i32.and i32.or";
    const OTHERS: &str = "local.get $p i64.const 255 i64.and i64.const 75 i64.ne i32.or
         local.get $k i64.const 255 i64.and i64.const 4 i64.ne i32.or
         local.get $c i64.const 255 i64.and i64.const 75 i64.ne i32.or";
    let body = |type_check: &str| {
        let wat = format!(
            r#"(module
  (@custom "contractspecv0" "\00\00\00\01\00\00\00\00\00\00\00\00\00\00\00\03\43\66\67\00\00\00\00\01\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\04\00\00\00\01\00\00\00\00\00\00\00\00\00\00\00\04\50\61\69\72\00\00\00\02\00\00\00\00\00\00\00\01\30\00\00\00\00\00\00\04\00\00\00\00\00\00\00\01\31\00\00\00\00\00\00\04\00\00\00\03\00\00\00\00\00\00\00\00\00\00\00\04\4b\69\6e\64\00\00\00\02\00\00\00\00\00\00\00\01\41\00\00\00\00\00\00\01\00\00\00\00\00\00\00\01\42\00\00\00\00\00\00\02\00\00\00\02\00\00\00\00\00\00\00\00\00\00\00\06\43\68\6f\69\63\65\00\00\00\00\00\02\00\00\00\00\00\00\00\00\00\00\00\01\41\00\00\00\00\00\00\00\00\00\00\00\00\00\00\01\42\00\00\00\00\00\00\00\00\00\00\00\00\00\00\0b\73\74\6f\72\65\5f\74\79\70\65\64\00\00\00\00\08\00\00\00\00\00\00\00\01\6e\00\00\00\00\00\00\04\00\00\00\00\00\00\00\05\69\74\65\6d\73\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\04\6e\61\6d\65\00\00\00\11\00\00\00\00\00\00\00\01\78\00\00\00\00\00\07\d0\00\00\00\03\43\66\67\00\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\01\00\00\00\00\00\00\00\01\70\00\00\00\00\00\07\d0\00\00\00\04\50\61\69\72\00\00\00\00\00\00\00\01\6b\00\00\00\00\00\07\d0\00\00\00\04\4b\69\6e\64\00\00\00\00\00\00\00\01\63\00\00\00\00\00\07\d0\00\00\00\06\43\68\6f\69\63\65\00\00\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (memory 17)
  (export "memory" (memory 0))
  (func $store (param i64 i64)
    local.get 0
    local.get 1
    i64.const 1
    call $put
    drop)
  (func $panic (param i32)
    unreachable)
  (func (export "store_typed")
    (param $n i64) (param $items i64) (param $name i64) (param $x i64) (param $b i64)
    (param $p i64) (param $k i64) (param $c i64)
    (result i64)
    (local $t i32)
    block $bad
      {type_check}
      br_if $bad
      block $ok
        {N_AT_MOST_3} br_if $ok
        {FIVE_ITEMS} br_if $ok
        i32.const 1048620 call $panic
        unreachable
      end
      i64.const 12302 local.get $name call $store
      i64.const 2
      return
    end
    unreachable))"#
        );
        let wasm = wat::parse_str(wat).expect("assemble wat");
        let rust = decompile(&wasm).expect("decompile");
        fn_body_squashed(&rust, "store_typed")
    };
    let checked = "{ if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }";
    for type_check in [
        format!("{BASE} {STRUCT}"),
        format!("{BASE} {BOOL}"),
        format!("{BASE} {STRUCT} {BOOL}"),
        format!("{BASE} {STRUCT} {BOOL} {OTHERS}"),
    ] {
        assert_eq!(body(&type_check), checked, "{type_check}");
    }
    assert_eq!(
        body(&format!("{BASE} {NOT_A_VEC}")),
        format!(
            "{{ if todo!(\"unknown value\") {{ panic!(); }} {}",
            &checked[2..]
        ),
    );
}

/// Half of a `Symbol`'s type check is not its type check: `t != 14` holds
/// for an object `Symbol`, which the typed parameter accepts. Joined to
/// another parameter's check by `or` it is still a test of the contract's
/// own, and where the run is written it is a check with its test unknown.
#[test]
fn a_tag_test_the_typed_parameter_does_not_make_is_a_hole() {
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               block $in
                 local.get $n i64.const 255 i64.and i64.const 4 i64.ne
                 local.get $t i32.const 14 i32.ne i32.or br_if $in
                 {N_AT_MOST_3} br_if $ok
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
               unreachable
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if todo!(\"unknown value\") { panic!(); } \
         if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A check in front of the run whose test is not one that reads exactly
/// (a `Symbol` against a number): it is a check with its test unknown, a
/// hole, where the run is written. Dropped, the function read as whole
/// with a check missing.
#[test]
fn an_unread_check_in_front_of_a_run_of_branches_is_a_hole() {
    cov_mark::check!(check_before_a_written_run_is_a_hole);
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               block $in
                 local.get $name i64.const 12302 i64.eq br_if $in
                 {N_AT_MOST_3} br_if $ok
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
               unreachable
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if todo!(\"unknown value\") { panic!(); } \
         if n >= 4 && items.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A branch out of an `if` arm, around the arm's trap, to the end of the
/// block the `if` is the last thing in: `block { if n > 3 { items.len() ==
/// 5 br_if 1; call panic } } store k`. Nothing stands between the arm's
/// end and the label, so the check in the arm is the whole of it.
#[test]
fn a_branch_out_of_an_if_arm_to_the_end_of_its_block_is_a_check() {
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               local.get $n i64.const 17179869184 i64.ge_u
               if
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 4 { if items.len() != 5 { panic!(); } } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A branch around a trap that also goes around code: `block { if n > 3 {
/// items.len() == 5 br_if 1; call panic } store j } store k`. A call that
/// takes the branch does not run the first store; written as the check in
/// the arm, the output would run it. So the run is not written as a
/// check, and the output is what it was: the branch passed over, and the
/// arm a `panic!()` for every call that takes it. That refuses calls the
/// contract accepts, and is listed as still wrong in the changelog.
#[test]
fn a_branch_around_a_trap_and_more_code_is_not_written_as_a_check() {
    let wasm = store_past_three_module(
        "",
        &format!(
            "block $ok
               local.get $n i64.const 17179869184 i64.ge_u
               if
                 {FIVE_ITEMS} br_if $ok
                 i32.const 1048620 call $panic
                 unreachable
               end
               i64.const 12046 local.get $name call $store
             end
             i64.const 12302 local.get $name call $store"
        ),
    );
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_past_three"),
        "{ if n >= 4 { panic!(); } env.storage().persistent().set(&symbol_short!(\"j\"), &name); \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// A list's length against a whole `U32Val` constant, `vec_len(a) == (5 <<
/// 32) | 4`, is a test of parameters that reads exactly, and it was
/// printed with the `Val` as the number: `if a.len() != 21474836484`,
/// which does not fit `u32`. The constant is the `5` it encodes (PR #291
/// review).
#[test]
fn a_length_against_a_whole_u32_val_is_its_number() {
    cov_mark::check!(whole_len_val_compare_decoded);
    // The spec of `store_matched(a: Vec<u32>, b: Vec<u32>, name: Symbol)`.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\0d\73\74\6f\72\65\5f\6d\61\74\63\68\65\64\00\00\00\00\00\00\03\00\00\00\00\00\00\00\01\61\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\01\62\00\00\00\00\00\03\ea\00\00\00\04\00\00\00\00\00\00\00\04\6e\61\6d\65\00\00\00\11\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (memory 17)
  (export "memory" (memory 0))
  (func $store (param i64 i64)
    local.get 0
    local.get 1
    i64.const 1
    call $put
    drop)
  (func $panic (param i32)
    unreachable)
  (func (export "store_matched") (param $a i64) (param $b i64) (param $name i64) (result i64)
    (local $t i32)
    block $ok
      block $bad
        local.get $a
        i64.const 255
        i64.and
        i64.const 75
        i64.ne
        local.get $b
        i64.const 255
        i64.and
        i64.const 75
        i64.ne
        i32.or
        br_if $bad
        local.get $name
        i32.wrap_i64
        i32.const 255
        i32.and
        local.tee $t
        i32.const 14
        i32.ne
        local.get $t
        i32.const 74
        i32.ne
        i32.and
        br_if $bad
        local.get $a
        call $len
        i64.const 21474836484
        i64.eq
        br_if $ok
        i32.const 1048604
        call $panic
      end
      unreachable
    end
    i64.const 12302
    local.get $name
    call $store
    i64.const 2))"#;
    let wasm = wat::parse_str(wat).expect("assemble wat");
    let rust = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&rust, "store_matched"),
        "{ if a.len() != 5 { panic!(); } \
         env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "{rust}"
    );
}

/// `for i in 0..path.len() - 1 { path.get(i); path.get(i + 1); .. }`: the
/// bounds checks compare the counter with the length, read through a shift
/// that is not followed. The loop's body is read once, with the counter at
/// its start, and the length's statement was guessed into each test: `if
/// path.len() <= 0` and `if path.len() <= 1`, the first pass's tests on
/// every pass. They are holes.
#[test]
fn sdk30_1_length_is_not_guessed_into_a_loop_counter_s_test() {
    cov_mark::check!(len_statements_before_a_stale_local_s_test_dropped);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_len_walk.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&rust, "store_distinct");
    assert!(
        !body.contains("path.len() <= 0") && !body.contains("path.len() <= 1"),
        "a bounds check is not the first pass's:\n{rust}"
    );
    assert!(
        body.starts_with(
            "{ if path.len() >= 2 { if path.len() == 0 { panic!(); } \
             if todo!(\"unknown value\") { loop { if todo!(\"unknown value\") { panic!(); }"
        ),
        "{rust}"
    );
}

/// `get(..).unwrap_or(4)`, in a build not passed through `wasm-opt`: the
/// default is set, then a block the read is in is skipped when the key is
/// missing. The stored value was the default on both paths, `&4u32`. It is
/// neither alone: a hole.
#[test]
fn sdk30_1_default_replaced_under_a_skipped_block_is_not_the_value() {
    cov_mark::check!(guarded_constant_replaced_by_the_body);
    let rust = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_skip_default.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&rust, "copy_below_two");
    assert!(
        !body.contains("4u32"),
        "the default is not the value:\n{rust}"
    );
    assert!(
        body.contains(
            ".set::<_, soroban_sdk::Val>(&symbol_short!(\"t\"), todo!(\"unknown value\"));"
        ),
        "the stored value is a hole:\n{rust}"
    );
    assert!(body.starts_with("{ if n <= 1 {"), "{rust}");
}

/// A check under an `if`, in a build not passed through `wasm-opt`: the
/// `if` is a block whose first branch skips the check, `block  test  br_if
/// 0  check  br_if <trap>  end`. Both branches were passed over and the
/// output was the store alone. The block is read as the `if` it is, on a
/// `u32` parameter and on a list's length.
#[test]
fn sdk30_1_check_behind_a_skip_is_written_under_its_if() {
    cov_mark::check!(checks_behind_a_skip_nested);
    let on_u32 = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_skip_u32.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&on_u32, "store_past_one"),
        "{ if n >= 2 { if items.len() != 3 { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is under the test of `n`:\n{on_u32}"
    );
    let on_len = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_skip_flag.wasm"
    ))
    .unwrap();
    assert_eq!(
        fn_body_squashed(&on_len, "store_past_one"),
        "{ if items.len() >= 2 { if !enabled { panic!(); } } env.storage().persistent().set(&symbol_short!(\"k\"), &name); }",
        "the check is under the test of the length:\n{on_len}"
    );
}

/// One of two `u32` numbers chosen by `i == 1` on an `i32` parameter,
/// stored through a helper the decompiler inlines: a `select` on the
/// parameter's masked payload, read in a context lifted with no parameters
/// of its own. The payload was not read there and the stored value came
/// out as a hole (PR #283 review). The numbers keep their type: bare, they
/// are stored as an `i32`.
#[test]
fn sdk30_1_value_chosen_by_an_i32_equality_is_read_in_an_inlined_helper() {
    cov_mark::check!(masked_i32_param_compare_decoded);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_i32_pick.wasm"
    ))
    .unwrap();
    assert!(
        squashed(&src).contains(".set(&symbol_short!(\"i\"), &if i == 1 { 2u32 } else { 3u32 });"),
        "the test is in the `i32` domain and the numbers are `u32`:\n{src}"
    );
    assert!(!src.contains("todo!"), "no hole:\n{src}");
}

/// `test_i32_pick` on a `u32`, by order (`n > 1`): the compare of the
/// parameter as it arrived, read in the inlined store helper, where the
/// context has no parameters of its own. A hole on `main`; and once the
/// compare was marked as one of a raw `u32` parameter, the forms `main`
/// did read there became holes too (PR #284 review).
#[test]
fn sdk30_1_value_chosen_by_a_u32_order_test_is_read_in_an_inlined_helper() {
    cov_mark::check!(val_order_compare_decoded);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_u32_pick.wasm"
    ))
    .unwrap();
    assert!(
        squashed(&src).contains(".set(&symbol_short!(\"i\"), &if n < 2 { 3u32 } else { 2u32 });"),
        "the test is in the `u32` domain and the numbers are `u32`:\n{src}"
    );
    assert!(!src.contains("todo!"), "no hole:\n{src}");
}

/// A parameter declared `Val`, refused with a plain `panic!()` unless it is
/// a `u32`, before a stored `u128` (found by a sweep after PR #280 review,
/// round 8). The check is an `if` on the parameter's tag with a trap in it.
/// Written as a tag test it read as the SDK's decode check and the
/// optimizer dropped it, leaving the store alone. The declared type makes
/// no such check, so the test is a hole and the `if` stays.
#[test]
fn sdk30_1_tag_test_of_a_val_parameter_stays_as_a_hole() {
    cov_mark::check!(contracts_own_tag_test_is_a_hole);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_tag_store.wasm"
    ))
    .unwrap();
    let body = fn_body_squashed(&src, "store_for_u32");
    assert!(
        body.contains("if todo!(\"unknown value\") { panic!(); }"),
        "the check is marked as not read:\n{src}"
    );
    assert!(
        body.contains(".set(&symbol_short!(\"k\"), &amount)"),
        "the store is read:\n{src}"
    );
}

/// The type check of an `i128` parameter decoded in place is still not a
/// lost check: it compares the low byte of the parameter's own value, and
/// the typed parameter makes it. The store behind it stays read.
#[test]
fn sdk30_1_tag_test_of_an_in_place_decode_is_not_a_lost_check() {
    cov_mark::check!(tag_test_of_an_in_place_decode_not_counted);
    let src = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30_1/test_bounded_store.wasm"
    ))
    .unwrap();
    assert!(
        fn_body_squashed(&src, "store_bounded").ends_with("set(&who, &amount); }"),
        "{src}"
    );
}

/// SDK 30 names a contract's own error enum in the spec where SDK 26 wrote the
/// built-in `Error`, so the SDK 30 build of `sub_u64` recovers the variant.
#[test]
fn sdk30_sub_u64_names_its_own_error_enum() {
    let source = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30/test_sub_u64.wasm"
    ))
    .unwrap();
    assert!(
        source.contains("pub fn safe_sub(a: u64, b: u64) -> Result<u64, Error>"),
        "{source}"
    );
    assert!(
        source.contains("a.checked_sub(b).ok_or(Error::Underflow)"),
        "{source}"
    );
}

/// rs-soroban-sdk v30.0.0's `tests/events`, built with `stellar contract
/// build`. Its events are named by `topics = ["map_values"]`, which is not the
/// struct name in lower case, and two of them publish a single value instead of
/// a map. Each publish is read back as the event it is, with its `#[topic]`
/// field (issue #162).
#[test]
fn sdk30_events_are_matched_by_their_topics() {
    cov_mark::check!(single_value_event_recovered);
    let source = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30/test_events.wasm"
    ))
    .unwrap();
    let squashed: String = source.split_whitespace().collect::<Vec<_>>().join(" ");
    for publish in [
        "MapValues { from, a, b }.publish(&env);",
        "VecValues { from, a, b }.publish(&env);",
        "SingleValue { from, amount }.publish(&env);",
        "SingleValueVoid { from }.publish(&env);",
    ] {
        assert!(squashed.contains(publish), "{publish}\n{source}");
    }
    assert!(
        squashed.contains(r#"#[contractevent(topics = ["vec_values"], data_format = "vec")]"#),
        "{source}"
    );
    assert!(!source.contains("env.events().publish("), "{source}");
    // The contract imports the sparse map constructor and has two map events,
    // so neither is declared `sparse = false`, and `Transfer`, whose
    // `to_muxed_id` can be `None`, says its packing was not recovered.
    assert!(!source.contains(", sparse = false)]"), "{source}");
    let transfer = source.find("pub struct Transfer").unwrap();
    assert!(
        source[..transfer].contains("/// soroban-ret: not recovered whether this event"),
        "{source}"
    );
    let map_values = source.find("pub struct MapValues").unwrap();
    assert!(
        !source[..map_values].contains("not recovered whether"),
        "{source}"
    );
}

/// rs-soroban-sdk v30.0.0's `tests/udt`: `recursive` returns `a.b.first()`.
/// SDK 30 sets the `None` first and overwrites it with the re-encoded front
/// element under a length check, a layout the SDK 26 recognizer does not
/// match, so the return was a hole (issue #162).
#[test]
fn sdk30_vec_first_returned_as_option_is_recovered() {
    cov_mark::check!(option_front_set_recovered);
    let source = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30/test_udt.wasm"
    ))
    .unwrap();
    let squashed: String = source.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        squashed
            .contains("pub fn recursive(a: UdtRecursive) -> Option<UdtRecursive> { a.b.first() }"),
        "{source}"
    );
    assert!(!source.contains("todo!"), "{source}");
}

/// arb-bot's `init` refuses a second call: `if has(ADMIN) { trap }` with the
/// test in an inlined helper (`has(ADMIN) == 1`) and the branch two labels
/// out of a type-check `if`. The host's `Bool` is `1` exactly when the key
/// is present, so the guard keeps that test rather than a hole, and it stays
/// a refusal, not `get(ADMIN).unwrap()` (issue #80). `yeet` reads its call
/// tuples' fields as fields, and the loop length the lift wrote a `Val`
/// field into is a hole (issue #73).
#[test]
fn arb_bot_init_refuses_a_second_call() {
    cov_mark::check!(trap_branch_has_test_kept);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/arb-bot-contract-CCBVCCNP.wasm");
    let src = decompile(wasm).expect("decompile arb-bot");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn init(env: Env, admin: Address) { \
             if env.storage().instance().has(&symbol_short!(\"ADMIN\")) { panic!(); } \
             env.storage() .instance() .set(&symbol_short!(\"ADMIN\"), &admin); }"
        ),
        "init refuses a second call:\n{src}"
    );
    // The length the lift wrote a `Val` field into is read by nothing
    // afterwards: the assignment is gone (issue #68), not a hole.
    assert!(
        flat.contains(".0 .2;") && !flat.contains("len = todo!"),
        "yeet reads tuple fields, and assigns no conflated length:\n{src}"
    );
}

/// reflector's `set_history_retention_period(period: u64)` decodes `period`
/// and traps when the decode fails. The parameter is declared `u64`, so the
/// recompiled contract's own wrapper does that decode before the body: the
/// trap is not part of the body, and no `if todo!() { panic!() }` is left
/// (issue #66).
#[test]
fn a_declared_parameter_decode_leaves_no_guard() {
    cov_mark::check!(param_decode_status_ok);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm");
    let src = decompile(wasm).expect("decompile reflector");
    let flat = squashed(&src);
    assert!(
        flat.contains("pub fn set_history_retention_period(env: Env, period: u64) { env.storage()"),
        "no guard before the admin read:\n{src}"
    );
}

/// band's admin-gated functions trap unless the admin is stored: `has(Admin)
/// == 1` tested with `eqz` before a branch to a trap. That test is
/// `!has(Admin)` exactly, so the guard keeps it rather than a hole
/// (issue #66).
#[test]
fn band_admin_guard_refuses_a_missing_admin() {
    cov_mark::check!(trap_branch_missing_key_kept);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("decompile band");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "pub fn transfer_admin(env: Env, new_admin: Address) { \
             if !env.storage().instance().has(&DataKey::Admin) { panic!(); } \
             env.storage() .instance() .get::<_, Address>(&DataKey::Admin) .unwrap() \
             .require_auth();"
        ),
        "transfer_admin refuses a missing admin:\n{src}"
    );
}

/// A guarded block in a loop overwrites a parameter-backed local with zero;
/// a second block skips a host call where that local is zero. After the
/// first block the local is unknown, not stale: the second guard is kept,
/// with a hole for its condition, rather than spliced as always-pass (PR #166
/// review).
#[test]
fn a_guard_on_a_join_holed_local_is_kept() {
    cov_mark::check!(guard_on_holed_local_kept);
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
  (import "x" "4" (func $ts (result i64)))
  (func (export "f") (param $a i64) (param $b i64) (result i64) (local $x i64)
    local.get $a
    local.set $x
    loop
      block
        call $ts
        i64.const 5
        i64.lt_u
        br_if 0
        i64.const 0
        local.set $x
      end
      block
        local.get $x
        i64.eqz
        br_if 0
        call $ts
        drop
      end
    end
    local.get $a
    local.get $b
    i64.add))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("if todo!(\"unknown value\") { env.ledger().timestamp(); }"),
        "the second guard is kept as a hole:\n{src}"
    );
}

/// band's `relay` reads each rate inside a loop body guarded by a
/// `block` + `br_if`. The body wrote the local the rate is read from, and
/// after the guard the lift kept the local's value from before the body:
/// the value on the path where the guard left the block. That is one of two
/// values, so neither is known (issue #80, found under #149, where
/// lightecho's decoded element read as its iterator's status the same way).
#[test]
fn a_loop_block_guard_leaves_body_writes_unknown() {
    cov_mark::check!(loop_block_guarded_write_unknown);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("decompile band");
    let flat = squashed(&src);
    assert!(
        !flat.contains("rate: symbol_rates.get_unchecked("),
        "the rate is not the stale pre-body read:\n{src}"
    );
    assert!(
        flat.contains("rate: todo!(\"unknown value\")"),
        "the rate is a hole:\n{src}"
    );
}

/// soroswap's `create_pair` keeps the pair's salt, its wasm hash and the
/// deployed address in one wasm local that an earlier `if` merges. Every
/// write after the merge was skipped, so the deploy took the merged key as
/// its salt and its hash, and each use of the address ran the deploy again
/// (issue #80). The salt is the `sha256` written there, the hash the local
/// held before (now a hole, typed as the `BytesN<32>` `deploy` takes: issue
/// #66), and the deploy runs once.
#[test]
fn a_merged_local_takes_the_call_written_into_it() {
    cov_mark::check!(merged_local_takes_fresh_call);
    cov_mark::check!(merged_local_alias_made_unknown);
    let factory = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    ))
    .expect("soroswap factory should decompile");
    let create = squashed(body_after(&factory, "pub fn create_pair("));
    assert_eq!(create.matches(".deploy(").count(), 1, "{create}");
    assert!(
        create.contains("vp = env.crypto().sha256(")
            && create.contains(".with_address(env.current_contract_address(), vp) .deploy({ let wasm_hash: soroban_sdk::BytesN<32> = todo!(\"unknown value\"); wasm_hash })"),
        "{create}"
    );
}

/// soroswap factory keeps `DataKey::FeeTo` (variant 0) in an all-zero row
/// the linker elided from the data section. Its getter and setter wrappers
/// pass the row's address only to the key constructor, so the row is
/// proven to stay zero and the key is read by running the constructor
/// (issue #80). `fee_to` returns the stored address, not a hole.
#[test]
fn soroswap_fee_to_key_read_from_its_zero_row() {
    cov_mark::check!(descriptor_key_proven_gap_row);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let src = decompile(wasm).expect("decompile soroswap factory");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "Ok(env .storage() .instance() .get::<_, Address>(&DataKey::FeeTo) .unwrap())"
        ),
        "fee_to reads its key:\n{src}"
    );
    assert!(
        flat.contains("env.storage().instance().set(&DataKey::FeeTo, &to);"),
        "set_fee_to writes its key:\n{src}"
    );
}

/// A struct decoder writes each field where rustc laid it out: `u32`s
/// packed in one word, an `i128` 16-aligned, fields reordered. The lift put
/// field `i` at `8 * (i + 1)`, so reads named the wrong field (issue #80):
/// reflector's `set_price` checked the mask's length as the prices',
/// fxdao-oracle's `init` stored the base asset as the asset list. Each field
/// now sits where the decoder's own stores put it; a field whose store is
/// not found is a hole, not what an earlier decode left there. `init` also
/// bound a read as `let core_data`, shadowing the parameter it then stores.
#[test]
fn a_decoded_struct_field_is_read_where_the_decoder_stored_it() {
    cov_mark::check!(decode_wrapper_field_offset_unproven);
    let reflector = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm"
    ))
    .expect("reflector should decompile");
    let set_price = squashed(body_after(&reflector, "pub fn set_price("));
    assert!(
        set_price.contains("let mask = updates.mask;"),
        "{set_price}"
    );
    assert!(set_price.contains("if prices.len() < 1 {"), "{set_price}");

    let oracle = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("fxdao-oracle should decompile");
    let init = squashed(body_after(&oracle, "pub fn init("));
    assert!(init.contains("assets: assets_data.assets,"), "{init}");
    assert!(!init.contains("assets_data.base"), "{init}");
    assert!(!init.contains("Asset::Other(core_data"), "{init}");
    // A read bound as `let core_data` shadowed the parameter it stores.
    assert!(!init.contains("let core_data"), "{init}");
    assert!(
        init.contains(".set(&CoreDataKeys::CoreData, &core_data);"),
        "{init}"
    );

    let vault = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm"
    ))
    .expect("fxdao-vault should decompile");
    let evict = squashed(body_after(&vault, "pub fn evict("));
    assert!(
        evict.contains("let denomination = vault_key.denomination;"),
        "{evict}"
    );
}

/// rs-soroban-sdk v30.0.0's own test contracts built with `stellar contract
/// build` (issue #162). SDK 30 tests `checked_add`'s overflow as `sum >= b`
/// and branches over the error arm, so `safe_add` read as `Ok(a + b)`, which
/// traps where the contract returns `Err(Overflow)`. The CLI strips panic
/// messages, so `panic!("unexpected")` is a call to a handler that is only
/// `unreachable`, and `fuzz`'s guard was dropped.
#[test]
fn sdk30_upstream_builds_keep_their_guards() {
    cov_mark::check!(bare_panic_handler_guard);
    let add = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30/test_add_u64.wasm"
    ))
    .expect("add_u64 should decompile");
    let add = squashed(&add);
    assert!(
        add.contains("a.checked_add(b).ok_or(Error::Overflow)"),
        "{add}"
    );
    assert!(
        add.contains("a.checked_add(b).ok_or(MyError::Overflow)"),
        "{add}"
    );
    assert!(!add.contains("Ok(a + b)"), "{add}");

    let fuzz = decompile(include_bytes!(
        "../../../tests/fixtures/sdk30/test_fuzz.wasm"
    ))
    .expect("fuzz should decompile");
    assert!(
        squashed(&fuzz).contains("pub fn run(a: U256, b: U256) { if a < b { panic!(); } }"),
        "{fuzz}"
    );
}

/// An inlined helper's join is walked one path after the other, so a flag
/// the helper sets to `0` on one path and `1` on the other read as whichever
/// path was walked last (issue #80). fxdao-oracle's `Option<CoreData>`
/// getter made `init`'s "already initialized" check always fire, and read
/// the value unconditionally; phoenix compared the timestamp with the
/// `Option<u64>` decoder's conversion error. The flag is unknown after the
/// call, the getter's own join is lifted exactly, and a struct decoded from
/// a lost `Vec` element does not read its fields off the `Vec`.
#[test]
fn a_flag_an_inlined_helper_sets_on_two_paths_is_unknown() {
    cov_mark::check!(inlined_callee_path_constant_unknown);
    cov_mark::check!(decode_wrapper_input_is_another_param);
    let oracle = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("fxdao-oracle should decompile");
    let init = squashed(body_after(&oracle, "pub fn init("));
    assert!(
        init.contains(
            "if todo!(\"unknown value\") { panic_with_error!(&env, ContractErrors::AlreadyStarted); }"
        ),
        "{init}"
    );
    assert!(!init.contains(".unwrap();"), "{init}");

    let phoenix = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm"
    ))
    .expect("phoenix should decompile");
    assert!(!phoenix.contains("34359740419"));
    assert!(!phoenix.contains("operations.offer_asset"));
    assert!(!phoenix.contains("operations.ask_asset"));
}

/// fxdao-oracle's `set_core_data` decodes `CoreData { adm, dp: u32, tick:
/// u32 }` and copies the packed `dp`/`tick` word with one `i64.load` and
/// `i64.store`. The copy carried only `dp`, so `tick` was a hole, and the
/// literal with a hole was replaced by the parameter on a guess. The copy
/// carries both, and the literal, now `core_data`'s own fields, is
/// `core_data` (issue #80).
#[test]
fn a_word_copy_carries_both_packed_fields() {
    cov_mark::check!(word_copy_carries_inner_slot);
    cov_mark::check!(stage_4q_struct_replaced_with_param);
    let oracle = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("fxdao-oracle should decompile");
    let set = squashed(body_after(&oracle, "pub fn set_core_data("));
    assert!(
        set.contains(".set(&CoreDataKeys::CoreData, &core_data);"),
        "{set}"
    );
}

#[test]
fn a_block_ending_in_the_function_return_ends_the_success_path() {
    // Issue #80: phoenix's `accept_admin` is `if has(p_admin) { block {
    // decode; checks; writes; return Ok(new_admin) } unreachable }
    // fail(NoAdminChangeInPlace)`. The block's `return` emitted nothing at
    // the top level, so the success path ran on into the error and the
    // function returned `Err(NoAdminChangeInPlace)` after accepting.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let start = source.find("pub fn accept_admin").expect("accept_admin");
    let body = &source[start..];
    let body = &body[..body[1..].find("    pub fn ").map_or(body.len(), |e| e + 1)];
    let ok = body.find("return Ok(p_admin.new_admin);");
    let err = body.find("Err(ContractError::NoAdminChangeInPlace)");
    assert!(
        matches!((ok, err), (Some(o), Some(e)) if o < e),
        "the accepted change must return Ok before the no-change error:\n{body}"
    );
}

/// soroban-domains' `CoreData` getter stores its `Option` tag as
/// `if has(k) { ..; 1 } else { 0 }`. A value `if` whose arms leave `1` and
/// `0` is its condition's truth, so `init`'s trap on a stored `CoreData`
/// tests `has(CoreData)`, bound once, rather than a hole (issue #66).
#[test]
fn soroban_domains_init_refuses_a_second_init() {
    cov_mark::check!(bool_if_result_joined);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm");
    let src = decompile(wasm).expect("decompile soroban-domains");
    let flat = squashed(&src);
    assert!(
        flat.contains(
            "let exists = env.storage().instance().has(&CoreDataKeys::CoreData); if exists {"
        ),
        "the getter's test is bound once:\n{src}"
    );
    assert!(
        flat.contains("if exists { panic_with_error!(&env, ContractErrors::AlreadyStarted); }"),
        "init traps on a stored CoreData:\n{src}"
    );
}

/// A helper that ends `if c { return v } r` returns `if c { v } else { r }`.
/// Inlined, its nested `return` was the caller's: `f` returned `a` where it
/// returns `a + b` (issue #66).
#[test]
fn a_helpers_guarded_tail_return_is_its_value() {
    cov_mark::check!(inline_guarded_tail_return_joined);
    // The spec of `f(a: u64, b: u64) -> u64`, XDR. `1798` is `7u64` as a Val.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
  (import "x" "4" (func $ts (result i64)))
  (func $h (param i64) (result i64)
    call $ts
    drop
    local.get 0
    i64.const 5
    i64.lt_u
    if
      local.get 0
      return
    end
    i64.const 1798)
  (func (export "f") (param $a i64) (param $b i64) (result i64)
    local.get $a
    call $h
    local.get $b
    i64.add))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("(if a < 5 { a } else { 7 }) + b"),
        "the helper's value is its guarded return or its tail:\n{src}"
    );
    assert!(!flat.contains("return a;"), "no caller return:\n{src}");
}

/// reflector's `obtain_record_timestamp` returns early on a test the lift
/// cannot read. The early exit stays a `return` of a hole: with the
/// timestamp getter's `Option` tag now known, joining it would have made
/// the timestamp `prices`'s own return value (issue #66).
#[test]
fn reflector_prices_does_not_return_the_timestamp() {
    cov_mark::check!(inline_guarded_tail_return_unknown);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm");
    let src = decompile(wasm).expect("decompile reflector");
    let flat = squashed(&src);
    assert!(
        !flat.contains("return if exists"),
        "prices returns no timestamp:\n{src}"
    );
    assert!(
        flat.contains(
            "if todo!(\"unknown value\") { return todo!(\"unknown value\"); } let vec = Vec::<Val>::new(&env);"
        ),
        "prices keeps its early exit as a hole:\n{src}"
    );
}

#[test]
fn a_void_helper_early_return_puts_its_error_in_the_else() {
    // Issue #80: aqua's `init_pools_plane` calls a helper that is
    // `if !has(Plane) { set(Plane, plane); return } fail(PlaneAlreadyInitialized)`.
    // Inlined, the helper's `return` was stripped and the error ran after
    // the write: the function always panicked.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn init_pools_plane",
        &[
            "if !env.storage().instance().has(&DataKey::Plane) {",
            "env.storage().instance().set(&DataKey::Plane, &plane);\n        } else {\n            panic_with_error!(&env, LiquidityPoolError::PlaneAlreadyInitialized);",
        ],
    );
}

/// Issue #68: aqua's `update_plane` builds the arguments of its call to
/// the pools plane with `[0; N]` fills that rustc compiles to a loop with
/// the rest of the helper in the loop's exit arm. The loop was unrolled
/// only in a function lifted on its own; inlined into its callers the
/// helper lost everything after its first fill, the call among them, and
/// `backfill_plane_data` ended without telling the plane anything. The
/// fee and the reserves it sends are still holes.
#[test]
fn aqua_rewards_tells_the_plane_after_a_fill_loop_in_a_helper() {
    cov_mark::check!(fill_loop_unrolled_in_an_inlined_helper);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    for f in [
        "pub fn backfill_plane_data",
        "pub fn initialize(",
        "pub fn initialize_all",
    ] {
        assert_in_fn(
            &source,
            f,
            &[
                ".get::<_, Address>(&DataKey::Plane)",
                "&symbol_short!(\"update\"),",
                "env.current_contract_address().into_val(&env),",
                "symbol_short!(\"standard\").into_val(&env),",
            ],
        );
    }
}

/// Issue #68: a fill loop whose body ends in a trap after its `if` was not
/// unrolled, and everything in the loop's exit arm was dropped without a
/// marker. Blend's pool factory lost the deployment of the pool, the
/// record of its address and the event; the deployment is made once, and
/// its address read where it is stored and published.
#[test]
fn blend_pool_factory_deploys_its_pool_once_and_records_it() {
    cov_mark::check!(deployment_bound_where_it_is_made);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-pool-factory-CDSYOAVX.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_eq!(source.matches(".deploy_v2(").count(), 1, "{source}");
    assert_in_fn(
        &source,
        "pub fn deploy(",
        &[
            ".deploy_v2(",
            "IntoVal::<_, Val>::into_val(&(admin), &env),",
            "IntoVal::<_, Val>::into_val(&(name), &env),",
            "env.storage().persistent().set::<_, soroban_sdk::Val>(",
            // PR #293 review: the address is moved by each reader that
            // takes it by value, so every one but the last takes a copy;
            // and the function returns it there, where it ran on into the
            // `InvalidPoolInitArgs` failure after the `if`.
            "&PoolFactoryDataKey::Contracts(deployed.clone()),",
            "env.storage().persistent().extend_ttl(",
            "env.events().publish(",
            "return deployed;",
        ],
    );
}

/// PR #293 review: the code after a fill leaves by the function's `return`
/// or by a branch out. Written in a block before the loop's trap, its arm
/// read as never reaching what follows, and what it had put in its locals
/// was lost there: aqua's `init_standard_pool` returned its payment token
/// as the new pool's address. The pool's record is keyed by the digest of
/// its parameters, and the digest is returned, as the bytes it holds.
#[test]
fn aqua_router_returns_the_pool_it_deployed() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn init_standard_pool(",
        &[
            "let deployed = env",
            "address: deployed.clone(),",
            "(hash_13.to_bytes(), deployed)",
        ],
    );
    assert!(!source.contains(", init_pool_payment_token)\n"), "{source}");
}

/// PR #293 review: aqua's `set_rewards_state` copies its event's topics
/// from `frame - (-64)`, which is how wasm-opt writes `frame + 64`. The
/// copy was not read, and the topics were a hole once the loop the event
/// stood in was gone.
#[test]
fn aqua_rewards_set_rewards_state_names_its_event() {
    cov_mark::check!(copy_loop_address_by_a_subtraction);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn set_rewards_state(",
        &[
            "IntoVal::<_, Val>::into_val(&(Symbol::new(&env, \"set_rewards_state\")), &env),",
            "IntoVal::<_, Val>::into_val(&(user), &env),",
            "vec![&env, state],",
        ],
    );
}

/// Issue #68: the same dropped code in other contracts. Reflector burns
/// the sponsor's fee and writes the asset's new expiration; the Soroswap
/// router and Phoenix call `swap` on the pair or pool.
#[test]
fn code_after_a_fill_with_a_trap_is_kept() {
    let reflector = include_bytes!("../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm");
    let source = decompile(reflector).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn extend_asset_ttl",
        &[
            "&symbol_short!(\"burn\"),",
            "vec![&env, sponsor.into_val(&env), amount.into_val(&env)],",
            ".get::<_, Vec<soroban_sdk::Val>>(&String::from_str(&env, \"expiration\"))",
            ".set(&String::from_str(&env, \"expiration\"),",
        ],
    );
    let phoenix = include_bytes!("../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm");
    let source = decompile(phoenix).expect("decompilation failed");
    assert!(
        source
            .contains("&query_for_pool_by_token_pair,\n                &symbol_short!(\"swap\"),"),
        "{source}"
    );
    let router = include_bytes!("../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm");
    let source = decompile(router).expect("decompilation failed");
    assert_eq!(
        source.matches("&symbol_short!(\"swap\"),").count(),
        2,
        "{source}"
    );
}

/// Issue #68: aqua's pool deployed its share token twice in the output,
/// once as a statement and once where the address is stored. It is made
/// once.
#[test]
fn aqua_rewards_deploys_its_share_token_once() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    for f in ["initialize", "initialize_all"] {
        let body = fn_body_squashed(&source, f);
        assert_eq!(body.matches(".deploy_v2(").count(), 1, "{f}: {body}");
        assert!(
            body.contains("Symbol::new(&env, \"TokenShare\")], &deployed);"),
            "{f}: {body}"
        );
    }
}

/// PR #292 review: aqua's pool reads both of its tokens, then asks each for
/// its balance and stores the reserves. The two tokens are a list, built
/// by a fill now unrolled; the list's one reader stands behind those calls
/// and stores, and carried to it the read of `TokenB` ran after them. It
/// is made where the contract makes it.
#[test]
fn aqua_rewards_reads_its_second_token_before_it_stores_reserves() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    for f in [
        "pub fn deposit",
        "pub fn estimate_deposit",
        "pub fn estimate_swap(",
        "pub fn estimate_swap_strict_receive",
        "pub fn get_reserves",
        "pub fn swap(",
        "pub fn swap_strict_receive",
        "pub fn withdraw",
    ] {
        assert_in_fn(
            &source,
            f,
            &[
                ".get::<_, Address>(&DataKey::TokenA)",
                ".get::<_, Address>(&DataKey::TokenB)",
                "&symbol_short!(\"balance\"),",
                ".set(&DataKey::ReservesSyncLedger, &env.ledger().sequence());",
            ],
        );
    }
}

/// Issue #66: fxdao-oracle's admin entry points read `CoreData` through a
/// helper that traps with `Option::unwrap`'s panic when it is missing. The
/// trap lifted as `if todo!() { panic!() }` before the read; it is the
/// read's own `.unwrap()`.
#[test]
fn fxdao_oracle_admin_reads_unwrap_their_core_data() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm");
    let src = decompile(wasm).expect("fxdao-oracle should decompile");
    for f in [
        "pub fn upgrade",
        "pub fn set_core_data",
        "pub fn set_assets_data",
        "pub fn set_quota",
        "pub fn set_records",
    ] {
        assert_in_fn(
            &src,
            f,
            &[
                ".get::<_, CoreData>(&vp)\n            .unwrap()\n            .adm\n            .require_auth();",
            ],
        );
        let at = src.find(f).expect("fn");
        let end = src[at + 1..]
            .find("\n    pub fn ")
            .map_or(src.len(), |e| at + 1 + e);
        assert!(
            !src[at..end].contains("if todo!(\"unknown value\") {\n            panic!();"),
            "{f} keeps a lost guard:\n{}",
            &src[at..end]
        );
    }
}

/// Issue #66: comet reads its `Freeze` flag through a helper that is
/// `get::<_, bool>(&DataKey::Freeze).unwrap_or(false)`; the five entry
/// points that refuse to run while frozen tested a lost value
/// (`get::<_, bool>(..);` then `if todo!() { .. } else { panic }`).
#[test]
fn comet_entry_points_test_the_freeze_flag() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm");
    let src = decompile(wasm).expect("comet should decompile");
    let flag = "if !env\n            .storage()\n            .instance()\n            .get::<_, bool>(&DataKey::Freeze)\n            .unwrap_or(false)\n        {";
    for f in [
        "pub fn join_pool",
        "pub fn swap_exact_amount_in",
        "pub fn swap_exact_amount_out",
        "pub fn dep_tokn_amt_in_get_lp_tokns_out",
        "pub fn dep_lp_tokn_amt_out_get_tokn_in",
    ] {
        assert_in_fn(
            &src,
            f,
            &[
                flag,
                "panic_with_error!(&env, Error::ErrFreezeOnlyWithdrawals)",
            ],
        );
    }
    assert!(
        !src.contains(".get::<_, bool>(&DataKey::Freeze);"),
        "a discarded Freeze read:\n{src}"
    );
}

/// Issue #66: aqua-rewards reads its reserves through a helper that fails
/// with `ValueNotInitialized` when one is missing. The read was lost and the
/// trap lifted as `if todo!() { panic_with_error!(..) }`; it is the read.
#[test]
fn aqua_rewards_reads_its_reserves_or_fails_uninitialized() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let src = squashed(&decompile(wasm).expect("aqua-rewards should decompile"));
    let read = |key: &str| {
        format!(
            "env.storage() .instance() .get::<_, u128>(&DataKey::{key}) \
             .unwrap_or_else(|| panic_with_error!(&env, StorageError::ValueNotInitialized));"
        )
    };
    // The vector it returns is lost: the last read is not its value.
    assert_in_fn(
        &src,
        "pub fn get_reserves(env: Env) -> Vec<u128>",
        &[
            &read("ReserveA"),
            &read("ReserveB"),
            "todo!(\"decompiled return value\")",
        ],
    );
    // A reserve read before a decode is not that decode's status.
    assert!(
        !src.contains("if reserve_b == 1"),
        "a reserve read as a status"
    );
}

#[test]
fn blend_reads_the_backstops_pool_data_as_a_placeholder_struct() {
    // Issue #66: blend's pools call the backstop's `pool_data` and decode its
    // `PoolBackstopData`, a type of the backstop's spec, not theirs. The call
    // was untyped and each field's decode check a lost `if todo!() { panic!() }`.
    // The struct is declared under a placeholder name (SDK 30 keeps it out
    // of the spec: it is not reachable from the contract boundary), and the
    // call is the typed call that decodes it.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert!(source.contains(
        "#[contracttype]\n#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]\npub struct PoolDataResult {\n    pub blnd: i128,\n    pub q4w_pct: i128,\n    pub shares: i128,\n    pub token_spot_price: i128,\n    pub tokens: i128,\n    pub usdc: i128,\n}"
    ));
    assert_in_fn(
        &source,
        "pub fn update_status",
        &[
            "env.invoke_contract::<PoolDataResult>(\n            &backstop,\n            &symbol_short!(\"pool_data\"),\n            vec![&env, todo!(\"unknown value\")],\n        );\n        let mut var_3 = todo!(\"unknown value\");",
        ],
    );
    // A local holding the high half of `q4w_pct` is not `q4w_pct`.
    assert!(!source.contains("= pool_data.q4w_pct;"));
    assert!(!source.contains("invoke_contract::<soroban_sdk::Val>(\n            &backstop,\n            &symbol_short!(\"pool_data\")"));
}

/// aqua-amm's `apply_upgrade` stores the result of reading `FutureWASM`,
/// after `update_current_contract_wasm` with it. The store of the read's
/// value turned the last statement into its `let` whatever that statement
/// was: the upgrade itself vanished (issue #80).
#[test]
fn aqua_amm_apply_upgrade_keeps_the_upgrade() {
    cov_mark::check!(host_result_let_keeps_other_effect);
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm");
    let src = decompile(wasm).expect("decompile aqua-amm");
    assert_in_fn(
        &src,
        "pub fn apply_upgrade",
        &["env.deployer().update_current_contract_wasm("],
    );
}

/// A value `if` leaving `1` / `0` is joined as its condition, a `bool`.
/// Used as a number, it is read back as `1` or `0` (PR #182 review).
#[test]
fn a_joined_bool_used_as_a_number_is_one_or_zero() {
    cov_mark::check!(bool_join_binding_read_as_int);
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
  (import "x" "4" (func $ts (result i64)))
  (func (export "f") (param $a i64) (param $b i64) (result i64)
    call $ts
    local.get $a
    i64.lt_u
    if (result i64)
      call $ts
      drop
      i64.const 1
    else
      i64.const 0
    end
    local.get $b
    i64.mul))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("(if var_") && flat.contains("{ 1 } else { 0 }) * b"),
        "the flag is read as a number:\n{src}"
    );
}

/// A function returning an integer that returns the flag itself returns
/// `1` or `0`, not the `bool` (PR #179 review).
#[test]
fn a_joined_bool_returned_as_a_number_is_one_or_zero() {
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
  (import "x" "4" (func $ts (result i64)))
  (func (export "f") (param $a i64) (param $b i64) (result i64)
    call $ts
    local.get $a
    i64.lt_u
    if (result i64)
      call $ts
      drop
      i64.const 1
    else
      i64.const 0
    end))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("if var_") && flat.contains("{ 1 } else { 0 }"),
        "the returned flag is a number:\n{src}"
    );
}

/// The same flag returned by an inlined helper reaches the caller as the
/// helper call's result, and is still read back as `1` or `0` (PR #179
/// review).
#[test]
fn a_helpers_joined_bool_used_as_a_number_is_one_or_zero() {
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
  (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
  (import "x" "4" (func $ts (result i64)))
  (func $flag (param $a i64) (result i64)
    call $ts
    local.get $a
    i64.lt_u
    if (result i64)
      call $ts
      drop
      i64.const 1
    else
      i64.const 0
    end)
  (func (export "f") (param $a i64) (param $b i64) (result i64)
    local.get $a
    call $flag
    local.get $b
    i64.mul))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let flat = squashed(&src);
    assert!(
        flat.contains("(if var_") && flat.contains("{ 1 } else { 0 }) * b"),
        "the helper's flag is read as a number:\n{src}"
    );
}

/// Issue #80: blend's positions loader is `block { if has(key) { unpack the
/// stored maps into out; br 1 } default(out) }`. The walk passed the `br`,
/// so the default's three `map_new()`s replaced what it loaded, and
/// `bad_debt` wrote the backstop's positions back as empty maps (and tested
/// `len() > 0` of a fresh map). A slot the arm and the default write
/// differently is unknown after the block.
#[test]
fn a_loaded_record_is_not_its_default() {
    cov_mark::check!(slot_exit_arm_differs);
    let pool = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("decompile blend pool");
    let body = body_after(&pool, "pub fn bad_debt(");
    assert!(
        !body.contains("Positions {"),
        "a fabricated record:\n{body}"
    );
    assert!(
        !body.contains("map.len() > 0"),
        "a fresh map's length:\n{body}"
    );
}

/// Issue #34: fxdao-oracle has a loop that reads a frame slot and later
/// rewrites it, both at the same address on every pass. From the second pass
/// on the read sees the loop's own write, so the body is lifted again with
/// that slot unknown. No value read that way reaches the output today.
#[test]
fn a_loop_reading_a_slot_it_rewrites_is_lifted_again() {
    cov_mark::check!(loop_carried_slot_relifted);
    decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("decompile fxdao-oracle");
}

/// Issue #80: a local a `br` out of a block carries with another value than
/// the fall-through's constant is unknown after the block. lightecho's
/// `add_prices` decodes each price's timestamp into a local that the decode
/// failure path leaves at another value; the walk took the fall-through's
/// constant (the encoded `134217736`) as the stored `PriceData.timestamp`.
#[test]
fn a_local_left_by_a_branch_is_not_the_fall_through_constant() {
    cov_mark::check!(block_exit_local_differs);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm"
    ))
    .expect("decompile lightecho");
    let body = body_after(&src, "pub fn add_prices(");
    assert!(
        !body.contains("timestamp: var_8_2") && !body.contains("timestamp: 134217736"),
        "one path's constant stored:\n{body}"
    );
    // The record's write is kept, its lost values holes.
    assert!(
        squashed(body)
            .replace(' ', "")
            .contains(".temporary().set::<"),
        "the record's write is gone:\n{body}"
    );
}

/// Issue #80: a function whose body ends in a value `block` left early by a
/// `br` carrying another value returned the fall-through value alone.
/// soroswap's `sort_tokens` leaves with the `Error` its helper reports and
/// was always `Ok((..))`; `router_get_amounts_in` and `router_pair_for`
/// leave their `Result` tag at `0` or `1` and the SDK's one-`Val` `Result`
/// encoder read it as `Ok`. aqua-amm's `set_emergency_mode` publishes
/// `enable_emergency_mode` or `disable_emergency_mode` by `value`, and was
/// always `enable_emergency_mode`.
#[test]
fn a_value_block_left_with_another_value_is_not_its_fall_through() {
    cov_mark::check!(value_block_exit_differs);
    let router = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("decompile soroswap");
    for f in ["sort_tokens", "router_get_amounts_in", "router_pair_for"] {
        let body = body_after(&router, &format!("pub fn {f}("));
        assert!(!body.contains("Ok("), "{f} always Ok:\n{body}");
    }
    let amm = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("decompile aqua-amm");
    let body = body_after(&amm, "pub fn set_emergency_mode(");
    assert!(
        !body.contains("\"enable_emergency_mode\""),
        "one topic for both values:\n{body}"
    );
}

/// The SDK's one-`Val` `Result` encoder is the `Ok` value only under a
/// proven `Ok` tag (issue #80).
#[test]
fn a_result_val_encoder_is_ok_only_under_a_proven_tag() {
    cov_mark::check!(result_val_encode_unknown);
    let router = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("decompile soroswap");
    let body = body_after(&router, "pub fn router_get_amounts_in(");
    assert!(
        body.contains("todo!(\"decompiled return value\")"),
        "{body}"
    );
}

/// Issue #80: an SDK `u64` decode is `block { block { tag == 64 → br_if;
/// block { tag == 6 → br_if; err = ConversionError; br 2 } v >> 8; br 1 }
/// obj_to_u64(v) }`. The guard handler lifts the arm after a tag check as
/// the path that runs, and the error arm's constant ran into the
/// small-value arm: fxdao-oracle's `set_records` stored
/// `ConversionError >> 8` (`134217736`) as a price timestamp. An arm that
/// never reaches its block's end leaves its constants behind.
#[test]
fn a_decode_error_arm_constant_does_not_reach_the_next_arm() {
    cov_mark::check!(dead_arm_constant_restored);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("decompile fxdao-oracle");
    let body = body_after(&src, "pub fn set_records(");
    assert!(
        !body.contains("134217736"),
        "a decode error stored:\n{body}"
    );
}

/// Issue #80: an enum-construction dispatch takes its variant from a
/// constant first argument. fxdao-oracle's `AssetsKeys` constructor reads
/// a row its caller builds in the frame (`AssetRecord`, `AssetLastStamp`),
/// and the dispatch named the enum's first variant for it: `set_records`
/// wrote both per-asset records under `AssetsKeys::AssetsData`. A variant
/// no constant names is a hole.
#[test]
fn an_enum_dispatch_without_a_constant_variant_is_a_hole() {
    cov_mark::check!(enum_dispatch_variant_unknown);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("decompile fxdao-oracle");
    let body = body_after(&src, "pub fn set_records(");
    assert!(
        !body.contains(".set::<_, soroban_sdk::Val>(&AssetsKeys::AssetsData"),
        "a record written under the enum's first variant:\n{body}"
    );
    // Both per-asset writes stay, each keyed by a hole and extended for
    // its own lifetime.
    let squashed: String = body.split_whitespace().collect();
    assert_eq!(
        squashed
            .matches(".temporary().set::<soroban_sdk::Val,soroban_sdk::Val>(todo!(")
            .count(),
        2,
        "both per-asset records are written:\n{body}"
    );
    for ttl in ["4320,4320", "17280,17280"] {
        assert!(
            squashed.contains(&format!(
                ".temporary().extend_ttl::<soroban_sdk::Val>(todo!(\"unknownvalue\"),{ttl}"
            )),
            "the record extended by {ttl} keeps its write:\n{body}"
        );
    }
}

/// Issue #80: fxdao-oracle `set_records` walks `assets` and `data` together.
/// Its per-asset block holds the SDK's `[Val; N]` fill loop, so the loop
/// lifter's exact rewrite of the block refused, and the block's exit test
/// and its `continue` were spliced away: the loop rendered as one pass.
/// The fill loop is closed (no branch leaves it), so the rewrite keeps it.
/// The loop's decode and bounds checks lead to traps, so they are panics,
/// not normal loop exits.
#[test]
fn a_loop_block_holding_a_closed_loop_keeps_its_iteration() {
    cov_mark::check!(loop_block_kept_loop_is_closed);
    cov_mark::check!(loop_exit_to_trap_label);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("decompile fxdao-oracle");
    let body = body_after(&src, "pub fn set_records(");
    let squashed: String = body.split_whitespace().collect();
    let in_loop = squashed
        .split_once("loop{")
        .map(|(_, rest)| rest)
        .unwrap_or_else(|| panic!("the per-asset loop is gone:\n{body}"));
    let writes = in_loop
        .split_once("continue;")
        .map(|(writes, _)| writes)
        .unwrap_or_else(|| panic!("the loop never repeats:\n{body}"));
    assert_eq!(
        writes.matches(".temporary().set::<").count(),
        2,
        "both per-asset records are written in the loop:\n{body}"
    );
    assert!(
        !writes.contains("break;"),
        "a trap inside the loop read as a normal exit:\n{body}"
    );
}

/// Issue #80: a loop exit to a trap whose condition folded to a literal
/// read a value at loop entry (band `relay`: its decode error flag read
/// `false == 0`). As an unconditional `panic!()` it took the whole loop
/// body with it, writes included; it is a hole.
#[test]
fn a_literal_loop_trap_exit_condition_is_a_hole() {
    cov_mark::check!(loop_trap_exit_literal_condition_holed);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm"
    ))
    .expect("decompile band");
    let body = body_after(&src, "pub fn relay(");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains(".temporary().set(&DataKey::RefData("),
        "relay's rate writes are lost:\n{body}"
    );
}

/// Issue #80: blend-backstop `distribute` leaves its reward-zone loop from
/// a nested loop, a branch the lifter takes as a `break` of the inner loop
/// only. Its other exits trap; as `panic!()`s they would leave the loop
/// with no exit, and the `LastDist` write and event after it would be
/// lost. Such a loop keeps its exits as `break`s.
#[test]
fn a_loop_left_from_a_nested_loop_keeps_the_code_after_it() {
    cov_mark::check!(loop_left_by_inner_loop_keeps_breaks);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("decompile blend-backstop");
    let body = body_after(&src, "pub fn distribute(");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains("&symbol_short!(\"LastDist\"),todo!(")
            && squashed.contains("env.events().publish"),
        "the code after the loop is lost:\n{body}"
    );
}

/// Issue #80: fxdao-oracle `set_records` keeps its asset index in a frame
/// slot, stored from a local its loop body advances. The body is lifted
/// once, so the local held its entry value `0` there, and the bounds check
/// read `if data.len() <= 0 { panic!() }`. Such a store is a hole. A local
/// the pass wrote before the store holds that pass's value: phoenix
/// `swap` stores `deadline` the same way on every hop, and keeps it.
#[test]
fn a_loop_counter_stored_at_its_entry_value_is_a_hole() {
    cov_mark::check!(loop_entry_store_holed);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm"
    ))
    .expect("decompile fxdao-oracle");
    let body = body_after(&src, "pub fn set_records(");
    assert!(
        !body.contains("data.len() <= 0"),
        "the bounds check reads the first pass's index:\n{body}"
    );
    // The check itself stays, on a hole: after the iterator's exhaustion
    // test, before the record decode. Before them, the asset decode's block
    // (it holds a `br_table`) is lifted as its exact tree: its overflow and
    // decode traps, on holes (issue #140).
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains(
            "loop{iftodo!(\"unknownvalue\"){iftodo!(\"unknownvalue\"){panic!();}}\
             iftodo!(\"unknownvalue\"){}else{iftodo!(\"unknownvalue\"){panic!();}else{"
        ),
        "the bounds check is gone or reads a value:\n{body}"
    );
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm"
    ))
    .expect("decompile phoenix");
    let body = body_after(&src, "pub fn swap(");
    assert!(
        body.contains("deadline.into_val(&env)"),
        "a value the pass stored itself is lost:\n{body}"
    );
}

/// Issue #149: lightecho decodes each stored `Asset` with the SDK's `Vec`
/// iterator `next()`, inlined, whose overflow trap lifted as a bare
/// `panic!()` that cut `remove_assets`'s loop. The call is lowered: the
/// first element read is `vec.get(0)`, a read at any other index a hole,
/// and the trap, unreachable, is gone. The per-element filter is back, and
/// nothing reads a third element, picks a variant for an element the walk
/// cannot tell, or stores the loop's first-pass timestamp.
#[test]
fn an_iterator_next_inside_a_loop_keeps_the_loop() {
    cov_mark::check!(iter_next_at_known_index_lowered);
    cov_mark::check!(iter_next_unknown_state_holed);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm"
    ))
    .expect("decompile lightecho");
    let remove = body_after(&src, "pub fn remove_assets(");
    assert!(
        remove.contains(".push_back(") && remove.contains("first_index_of("),
        "the filter is lost:\n{remove}"
    );
    for f in ["remove_assets", "add_prices", "add_prices_light"] {
        let body = body_after(&src, &format!("pub fn {f}("));
        for wrong in [
            "get_unchecked(2)",
            "Asset::Stellar(",
            "\"last_timestamp\"), &0)",
        ] {
            assert!(!body.contains(wrong), "{f} renders `{wrong}`:\n{body}");
        }
    }
}

/// PR #200 review: a loop's `Val`-tag test that traps reads as the SDK's
/// conversion check, which the optimizer drops; the tested value may stay a
/// raw `Val` the rendered code never checks. The trap stays, on a hole:
/// lightecho `remove_sources` checks each source's tag before its lookup.
#[test]
fn a_loop_val_tag_trap_is_kept_on_a_hole() {
    cov_mark::check!(loop_trap_exit_val_tag_condition_holed);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm"
    ))
    .expect("decompile lightecho");
    let body = body_after(&src, "pub fn remove_sources(");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains(
            // The lookup's discarded `first_index_of(todo!())` is dropped
            // (issue #140); its result's test follows.
            "iftodo!(\"unknownvalue\"){panic!();}iftodo!(\"unknownvalue\"){panic!();}iftodo!(\"unknownvalue\"){vec.push_back("
        ),
        "the tag check before the lookup is gone:\n{body}"
    );
}

/// rustc ends a `panic_with_error!` tail in a branch to the function's one
/// shared `unreachable` (`i64.const err; call fail; br 1`), or lets it fall
/// off into it. Neither ended in a trap, so the branches to it stayed
/// branches, which the walk drops: blend's `bad_debt` ran its checks, its
/// work, then `AuctionInProgress` and `BadRequest` on every path (issue
/// #66). An unconditional branch to such a tail is the tail.
#[test]
fn a_branch_to_an_error_tail_is_the_error() {
    cov_mark::check!(failing_tail_branch_made_trap);
    cov_mark::check!(layer_b_br_to_fail_with_error);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-yieldblox-pool-CCCCIQSD.wasm"
    ))
    .expect("decompile blend pool");
    let body = body_after(&src, "pub fn bad_debt(");
    let tail = body.trim_end_matches(|c: char| c == '}' || c.is_whitespace());
    assert!(
        !tail.ends_with("PoolError::BadRequest);")
            && !tail.ends_with("PoolError::AuctionInProgress);")
            && !tail.ends_with("todo!(\"unknown value\");"),
        "an error tail runs after the work:\n{body}"
    );
    assert!(
        body.contains("set::<_, soroban_sdk::Val>(\n            &PoolDataKey::Positions("),
        "{body}"
    );
}

/// soroban-domains' `burn_offer` takes its `OffersDataKeys` argument apart
/// and builds the same key again for every storage access: the key is the
/// argument, not `OffersDataKeys::SaleOffer(key)` (the variant the walk saw
/// last, around the whole key, issue #66).
#[test]
fn a_decoded_enum_key_argument_is_the_key() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    assert!(!src.contains("OffersDataKeys::SaleOffer(key"), "{src}");
    assert_in_fn(
        &src,
        "pub fn burn_offer",
        &[
            "match key {",
            "OffersDataKeys::BuyOffer(_) =>",
            "env.storage().persistent().remove(&key);",
        ],
    );
}

/// A flag set `1` and perhaps overwritten by a lost value is tested against
/// zero, as the bytecode tests it: `if var_N` on an integer is an E0308
/// (soroban-domains' record and offer checks, issue #66).
#[test]
fn an_integer_flag_written_a_hole_is_tested_against_zero() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    let mut flags = 0;
    for line in src.lines() {
        if let Some(name) = line
            .trim()
            .strip_prefix("let mut ")
            .and_then(|r| r.strip_suffix(" = 1;"))
            .filter(|n| n.starts_with("var_"))
        {
            assert!(
                !src.contains(&format!("if {name} {{")),
                "bare integer flag {name}"
            );
            // The check is still there, as a test against zero.
            assert!(
                src.contains(&format!("if {name} != 0 {{\n")),
                "flag {name} lost its test"
            );
            flags += 1;
        }
    }
    // Or `let var_N = if .. { todo!() } else { 1 };`, tested the same way.
    for (at, _) in src.match_indices("} else {\n") {
        let rest = src[at + "} else {\n".len()..].trim_start();
        if !rest.starts_with("1\n") {
            continue;
        }
        let test = rest.lines().nth(2).unwrap_or_default().trim();
        assert!(
            test.starts_with("if var_") && test.ends_with(" != 0 {"),
            "{test}"
        );
        flags += 1;
    }
    assert!(flags >= 3, "{src}");
    assert_in_fn(&src, "pub fn set_record", &[" != 0 {"]);
}

/// A match on a lost value is a hole condition, not a compare of the hole
/// with the arm's guessed constant: aqua's role checks rendered
/// `if todo!() == DataKey::TokenA` (issue #66).
#[test]
fn a_match_on_a_lost_value_is_a_hole_condition() {
    for wasm in [
        &include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm")[..],
        &include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm")[..],
    ] {
        let src = decompile(wasm).expect("aqua should decompile");
        assert!(
            !src.contains("todo!(\"unknown value\") == DataKey::"),
            "{src}"
        );
        assert!(
            !src.contains("todo!(\"unknown value\") == LiquidityPoolType::"),
            "{src}"
        );
    }
}

/// A local whose binding was lost is not bound to the statement before
/// its first use when that statement returns `()`: comet's
/// `swap_exact_amount_in` read its i256 product as `extend_ttl(..)`'s
/// result, then sliced it (issue #66).
#[test]
fn a_lost_binding_is_not_a_unit_operation() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    let body = body_after(&src, "pub fn swap_exact_amount_in(");
    assert!(
        !body.contains("= env.storage().instance().extend_ttl("),
        "{body}"
    );
    assert!(!body.contains("var_35.slice("), "{body}");
}

/// A getter whose one `return` ends its outermost block returns the value
/// there: comet's `get_balance` decodes the token's record (both words of
/// its `i128` balance) and returns `balance`, not the map lookup before it
/// (issue #66).
#[test]
fn a_decoded_records_wide_field_is_the_getters_value() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    for f in ["get_balance", "get_normalized_weight"] {
        let body = body_after(&src, &format!("pub fn {f}("));
        assert!(
            body.contains("all_record_data.get_unchecked(token.clone())."),
            "{body}"
        );
        assert!(
            !body.contains("all_record_data.get(token.clone()).unwrap()\n"),
            "{body}"
        );
    }
    // `fixed_mul_floor` floors a negative product, so its result is not
    // `x * y / d` (truncated): it is unknown.
    let body = body_after(&src, "pub fn swap_exact_amount_in(");
    assert!(!body.contains(" / "), "{body}");
}

/// A decoded struct the lift did not read (taken off a collection by
/// position, or out of an empty one built in place of a lost one) has no
/// known fields: blend's backstop compared an amount with
/// `Vec::new(&env).first().amount` (issue #66).
#[test]
fn a_struct_taken_by_position_has_no_known_fields() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("backstop should decompile");
    // Nor of any width: an element of a collection built empty is no value.
    assert!(!src.contains("Vec::new(&env).first()."), "{src}");
    assert!(!src.contains("pop_back().last().amount"), "{src}");
}

/// A void helper's `if c { ..; return } panic!()` is `if !c { panic!() }
/// ..` in the caller: fxdao's vault traps when the ledger sequence plus the
/// TTL overflows, it does not skip the extension (issue #66).
#[test]
fn a_void_helpers_guarded_return_is_its_trap() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm"
    ))
    .expect("vault should decompile");
    let body = body_after(&src, "pub fn evict(");
    assert!(
        body.contains("if env.ledger().sequence() > 4294483455 {\n            panic!();"),
        "{body}"
    );
    assert!(
        !body.contains("if env.ledger().sequence() <= 4294483455 {"),
        "{body}"
    );
}

/// comet's `init` mints its initial supply through the token helpers, which
/// are lifted as written (issue #66): the total and the balance are read
/// with `has`, extended and written back. A template once rebuilt them as
/// `get(..).unwrap() + amount`, dropping the missing-balance default, the
/// overflow trap, the TTL extensions and the `TotalShares` update; it also
/// took the function's first `i128` parameter, `swap_fee`, as the amount.
/// The new values are holes: the lift loses the read's join with `0`.
#[test]
fn a_minted_supply_is_lifted_as_written() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    let body = body_after(&src, "pub fn init(");
    for line in [
        ".has(&DataKey::TotalShares)",
        ".set::<_, soroban_sdk::Val>(&DataKey::TotalShares, todo!(\"unknown value\"));",
        ".has(&DataKeyToken::Balance(controller.clone()))",
        "&DataKeyToken::Balance(controller.clone()),\n                    todo!(\"unknown value\"),",
    ] {
        assert!(body.contains(line), "{line}: {body}");
    }
    assert!(!body.contains("+ swap_fee"), "{body}");
}

/// Issue #140: reflector's `add_assets` loop. The asset encode's trap
/// (skipped by a branch the walk drops) no longer cuts off the loop's work,
/// the `br_table` on `first_index_of` is tested in a chain, and falling off
/// the loop panics with `AssetAlreadyExists`, which the `break` to the
/// storage writes skips.
#[test]
fn a_loop_that_falls_off_into_a_trap_panics_in_place() {
    cov_mark::check!(loop_fall_through_trap_moved_in);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm"
    ))
    .expect("decompile reflector");
    let body = body_after(&src, "pub fn add_assets(");
    assert_eq!(body.matches(".push_back(").count(), 2, "{body}");
    assert!(body.contains("Error::AssetLimitExceeded"), "{body}");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains("break;}panic_with_error!(&env,Error::AssetAlreadyExists);}"),
        "the loop's fall-off trap is not where the body falls off:\n{body}"
    );
    // An asset not found is added: the `first_index_of` decode's `None` arm
    // is live, not folded into an `.unwrap()` (issue #66).
    assert!(
        squashed.contains(".is_none(){") && body.matches(".push_back(").count() == 2,
        "{body}"
    );
}

/// Issue #140: lightecho's `remove_assets` loop. Its exit path writes the
/// kept assets and returns; it used to run at the top of every pass.
#[test]
fn a_loop_exit_path_returns_behind_its_test() {
    cov_mark::check!(loop_body_return_kept);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm"
    ))
    .expect("decompile lightecho");
    let body = body_after(&src, "pub fn remove_assets(");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains(
            "loop{iftodo!(\"unknownvalue\"){env.storage().instance().set(&String::from_str(&env,\"assets\"),&vec);return;}"
        ),
        "the exit path is not behind its test:\n{body}"
    );
}

/// Issue #68: aqua-rewards's build encodes a `u128` through
/// `try_into_val(..).unwrap()`, a shape the lifter now knows. The working
/// balance it seeds is the share token's `i128` balance, stored as the
/// `u128` the encoder makes of the same bits.
#[test]
fn an_i128_encoded_as_u128_is_stored_as_u128() {
    cov_mark::check!(sdk_int_encode_reinterpreted);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("decompile aqua-rewards");
    let body = body_after(&src, "pub fn deposit(");
    let squashed: String = body.split_whitespace().collect();
    assert!(
        squashed.contains("IntoVal::<_,Val>::into_val(&(user),&env),],&(balanceasu128),);"),
        "the working balance is not the u128 of the balance:\n{body}"
    );
}

/// Issue #68: aqua-amm passes its `u128` pool payment to the token as the
/// `i128` the encoder makes of it; as a method receiver the cast needs
/// its parentheses.
#[test]
fn a_u128_argument_encoded_as_i128_is_cast_in_parentheses() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("decompile aqua-amm");
    assert!(
        src.contains("(max_in as i128).into_val(&env)"),
        "the swap's max_in is not passed as an i128"
    );
}

/// Issue #66: blend's pool config check is `if rate <= MAX { ..; if ok
/// { br } panic } panic`. The walk read the branch as a no-op, and the
/// trap after the `if` — the check of the rate itself — was lost: a pool
/// accepted any backstop rate. It is the `else` of the rate check now.
#[test]
fn a_guard_whose_passing_path_branches_out_keeps_its_failing_path() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("decompile blend-fixed-pool");
    for (func, rate) in [
        ("pub fn __constructor(", "bstop_rate"),
        ("pub fn update_pool(", "backstop_take_rate"),
    ] {
        let squashed: String = body_after(&src, func).split_whitespace().collect();
        assert!(
            // As the `else` of the check, or (once the branch to its error
            // tail is the tail itself) as a guard before the rest.
            (squashed.contains(&format!("if{rate}<=9999999{{if"))
                && squashed
                    .contains("}else{panic_with_error!(&env,PoolError::InvalidPoolConfigArgs);}"))
                || squashed.contains(&format!(
                    "if{rate}>9999999{{panic_with_error!(&env,PoolError::InvalidPoolConfigArgs);}}"
                )),
            "{func} lost the rate check's failing path:\n{}",
            body_after(&src, func)
        );
    }
}

/// Issue #66: aqua-rewards's `set_privileged_addrs` checks each role with
/// `if role != 5 { ..; if ok { br } panic } panic`. Read with the branch as
/// a no-op, every path panicked after the first check. It now writes each
/// role and publishes their tuple (`Address`es beside a `Vec<Address>`).
#[test]
fn a_role_check_passes_on_to_the_writes_after_it() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("decompile aqua-rewards");
    let body = body_after(&src, "pub fn set_privileged_addrs(");
    let squashed: String = body.split_whitespace().collect();
    for write in [
        "&rewards_admin);",
        "&operations_admin,);",
        "&pause_admin);",
        "&emergency_pause_admins,);",
        "&system_fee_admin,);",
    ] {
        assert!(
            squashed.contains(write),
            "missing the write of {write}:\n{body}"
        );
    }
    assert!(
        squashed.contains("(rewards_admin,operations_admin,pause_admin,emergency_pause_admins,system_fee_admin,),);"),
        "the event data is not the tuple of the roles:\n{body}"
    );
}

/// Issue #66: blend's `claim` reads each reserve's config with a getter
/// that traps when the key is missing (`if has { ..; br_if 1 } unreachable`).
/// Read with the branch as a no-op, the trap ran on every path and cut the
/// reserve loop off after the read. The trap is now the getter's `else`.
#[test]
fn a_getter_unwrap_traps_only_when_the_key_is_missing() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("decompile blend-fixed-pool");
    let body = body_after(&src, "pub fn claim(");
    let squashed: String = body.split_whitespace().collect();
    let read = "if !env.storage().persistent().has(&PoolDataKey::ResConfig(res_list.get_unchecked(todo!(\"unknown value\")),)) { panic!(); }";
    let read: String = read.split_whitespace().collect();
    assert!(
        squashed.contains(&read),
        "the missing-key trap is not the getter's guard:\n{body}"
    );
    assert!(
        !squashed
            .contains("ResConfig(res_list.get_unchecked(todo!(\"unknownvalue\")),));panic!();"),
        "an unconditional trap still follows the read:\n{body}"
    );
}

/// A map built from scratch and returned is the SDK's accumulator of
/// `Val`s: aqua's `get_info` returned `Map::new(&env).set(..).set(..)`, a
/// chain the SDK's `()`-returning `Map::set` cannot form (issue #66).
#[test]
fn a_fresh_map_chain_is_an_accumulator() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    assert_in_fn(
        &src,
        "pub fn get_info(env: Env) -> Map<Symbol, soroban_sdk::Val>",
        &[
            "let mut map_acc: Map<_, Val> = Map::new(&env);",
            "IntoVal::<_, Val>::into_val(&fee_fraction, &env)",
        ],
    );
    assert!(
        !src.contains(".set(symbol_short!(\"fee\"), fee_fraction)"),
        "{src}"
    );
}

/// A deploy with constructor arguments renders as the SDK's
/// `deploy_v2`: aqua-amm's pool deploys rendered
/// `env.ledger().create_contract_with_constructor(..)`, which the `Ledger`
/// does not have (issue #66).
#[test]
fn a_constructor_deploy_is_deploy_v2() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    assert!(!src.contains("create_contract_with_constructor"), "{src}");
    // The fourth sat in a fill loop's exit arm, which the lift dropped
    // (issue #239).
    assert_eq!(src.matches(".deploy_v2(").count(), 4, "{src}");
    // The deployment is bound where it is made (issue #68), and its salt
    // is the digest the contract computes, read there.
    assert!(
        squashed(&src)
            .contains(".with_address( env.current_contract_address(), env.crypto().sha256(&{"),
        "{src}"
    );
}

/// A collection no use types is pinned to `Val`s: aqua's
/// `reward_gauges_map`, read with an empty default and only `.values()`-ed,
/// and the blend pools' unused `let map = Map::new(&env)` left both params
/// to an inference nothing feeds (E0283, issue #66).
#[test]
fn a_collection_nothing_types_is_a_val_collection() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    // The eight reads only `.values()`-ed; one whose `contains_key` fixes
    // the key type stays to inference.
    let read = ".get::<_, Map<Val, Val>>(&vec![&env, Symbol::new(&env, \"RewardGaugesMap\")])";
    assert_eq!(src.matches(read).count(), 8, "{src}");
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("blend pool should decompile");
    // One of its position maps is asked for lost keys only, and nothing reads
    // what it holds.
    assert!(src.contains(" = Map::<Val, Val>::new(&env);"), "{src}");
}

/// A union parameter's vec decoding is no value of the source: soroban-domains
/// `key.get_unchecked(2)` of a `key: RecordKeys` parameter, reflector
/// `config.base_asset.get_unchecked(0)` of an `Asset` field. Each is a hole
/// (E0599, issue #66).
#[test]
fn a_union_param_decode_fragment_is_a_hole() {
    for (wasm, fragment) in [
        (
            &include_bytes!("../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm")[..],
            ".get_unchecked(2)",
        ),
        (
            &include_bytes!("../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm")[..],
            "config.base_asset.get_unchecked(0)",
        ),
    ] {
        let src = decompile(wasm).expect("should decompile");
        assert!(!src.contains(fragment), "{src}");
    }
}

/// A map read whose elements' fields are read is a map of the one struct
/// with those fields: comet's `AllRecordData` reads, `contains_key`-ed and
/// read `.get(t).scalar`, left their value type to an inference nothing
/// feeds (E0282, issue #66).
#[test]
fn a_map_read_takes_its_elements_struct() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    assert!(
        src.matches(".get::<_, Map<_, Record>>(&DataKey::AllRecordData)")
            .count()
            >= 10,
        "{src}"
    );
    assert!(!src.contains(".get(&DataKey::AllRecordData)"), "{src}");
}

/// A tautological tag guard folded before optimisation stays folded when an
/// emptied body is rebuilt from its pre-optimisation copy (issue #66). band
/// `is_relayer(address: Address) -> bool` checks `address`'s tag; the
/// rebuilt body kept the guard (`address.get_tag() == Tag::AddressObject`,
/// E0599/E0433). Its value stays a hole: the function traps first when it
/// has no admin, which the lift lost (see `an_if_arm_returns_the_call_it_made`).
#[test]
fn a_folded_tag_guard_survives_the_host_call_rebuild() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm"
    ))
    .expect("band should decompile");
    let body = body_after(&src, "pub fn is_relayer(");
    assert!(!body.contains("get_tag"), "{body}");
    assert!(
        body.contains("env.storage().instance().has(&DataKey::Relayer(address));"),
        "{body}"
    );
    assert!(body.contains("todo!("), "{body}");
}

/// Issue #68: band's `is_relayer` is the reads the lift recovered and a
/// hole for its value. Its arm ends in the function's `return`, written as
/// `return todo!()`; the reads before it are orphans to the optimizer, and
/// a body left with only that `return` is rebuilt with them, as an emptied
/// one is. It was never a read guessed from the function's name: the stage
/// that made `persistent().get(&DataKey::Relayer(address)).unwrap()` of
/// such a body is gone.
#[test]
fn a_body_of_only_an_unknown_return_keeps_its_reads() {
    cov_mark::check!(body_of_only_an_unknown_return_is_rebuilt);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm"
    ))
    .expect("band should decompile");
    assert_eq!(
        fn_body_squashed(&src, "is_relayer"),
        "{ env.storage().instance().has(&DataKey::Admin); \
         env.storage().instance().has(&DataKey::Relayer(address)); \
         todo!(\"unknown value\") }",
        "{src}"
    );
}

/// Issue #68: an arm that ends in the function's own `return` says so. The
/// walk has no statement for a `return` at the function's level, and
/// declines to write one with the arm's value when a branch leaves the arm
/// untraced; the paths that reach the arm's end then ran on into what
/// follows the `if`. ybx-claim's `claim` transferred, published, and read as
/// failing with `AlreadyClaimedError`; comet's swaps, deposits and
/// withdrawals as failing with `ErrFreezeOnlyWithdrawals` or `ErrNotBound`.
/// The value returned is a hole.
#[test]
fn an_arm_ending_in_the_functions_return_does_not_run_on() {
    cov_mark::check!(arm_return_with_untraced_exits_is_a_hole);
    let ybx = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/ybx-claim-contract-CBBM3WOK.wasm"
    ))
    .expect("ybx-claim should decompile");
    assert!(
        fn_body_squashed(&ybx, "claim").ends_with(
            "return todo!(\"unknown value\"); } \
             panic_with_error!(&env, ContractError::AlreadyClaimedError) }"
        ),
        "{ybx}"
    );
    let comet = squashed(
        &decompile(include_bytes!(
            "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
        ))
        .expect("comet should decompile"),
    );
    for (failure, times) in [("ErrFreezeOnlyWithdrawals", 4), ("ErrNotBound", 2)] {
        let ending = format!(
            "return todo!(\"unknown value\"); }} panic_with_error!(&env, Error::{failure}) }}"
        );
        assert_eq!(comet.matches(&ending).count(), times, "{failure}");
    }
}

/// PR #294 review: the `return` is written only where every branch out of
/// the arm goes to a label that traps. `if a { br_if 0 (b); w(1); return
/// 10 } w(2); 7` runs `w(2)` and returns `7` when `b` holds: the lift
/// drops that branch, and a `return` at the arm's end would end that path
/// there, with `w(2)` reading as run only when `a` does not hold. The arm
/// keeps none, as a `()` function's does
/// (`an_arm_that_branches_out_keeps_no_return`).
#[test]
fn a_value_arm_that_branches_to_live_code_keeps_no_return() {
    cov_mark::check!(arm_return_left_out_where_a_branch_runs_on);
    // The spec of `f(a: u64, b: u64) -> u64`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (if (i64.ne (local.get $a) (i64.const 6)) (then
          (br_if 0 (i64.ne (local.get $b) (i64.const 6)))
          (call $w (i64.const 1))
          (return (i64.const 2566))))
        (call $w (i64.const 2))
        (i64.const 1798)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(!src.contains("return todo!"), "{src}");
    assert!(
        fn_body_squashed(&src, "f").ends_with("env.unknown().w(()); 7 }"),
        "{src}"
    );
}

/// The same arm with its branch to a trap: `block { if a { br_if 1 (b);
/// w(1); return 10 } } unreachable`. Every path that reaches the arm's end
/// returns, and the `return` is written, its value a hole.
#[test]
fn a_value_arm_that_branches_to_a_trap_returns_a_hole() {
    cov_mark::check!(arm_return_with_untraced_exits_is_a_hole);
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (block
          (if (i64.ne (local.get $a) (i64.const 6)) (then
            (br_if 1 (i64.ne (local.get $b) (i64.const 6)))
            (call $w (i64.const 1))
            (return (i64.const 2566)))))
        (unreachable)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(src.contains("return todo!(\"unknown value\");"), "{src}");
}

/// PR #294 review: a function whose success is `()` has no value to lose,
/// and codegen writes its `Ok(())` at the function's end. A hole written
/// at the arm's end would stop a call that succeeds.
#[test]
fn a_unit_result_arm_gets_no_hole_for_its_return() {
    // The spec of `f(a: u64, b: u64) -> Result<(), Error>`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\03\e9\00\00\03\ed\00\00\00\00\00\00\00\03")
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (block
          (if (i64.ne (local.get $a) (i64.const 6)) (then
            (br_if 1 (i64.ne (local.get $b) (i64.const 6)))
            (call $w (i64.const 1))
            (return (i64.const 2)))))
        (unreachable)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(src.contains("-> Result<(), "), "{src}");
    assert_eq!(
        fn_body_squashed(&src, "f"),
        "{ if a != 6 { env.unknown().w(true); } Ok(()) }",
        "{src}"
    );
}

/// PR #294 review: the parameters' joined type checks fold away only when
/// the arm's `return` is a statement. Where it is left out because a
/// branch of the arm reaches the code after the `if`, the test stays
/// unknown and that code stays in the output: `if tags_ok { br_if 0 (a >
/// 5); w(1); return 10 } w(2); 7` keeps `w(2)`.
#[test]
fn code_after_a_joined_type_check_stays_when_the_arm_branches_to_it() {
    cov_mark::check!(joined_tag_checks_with_a_lost_exit_stay_unknown);
    // The spec of `f(a: u32, b: u32) -> u32`, XDR.
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\04\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\04\00\00\00\01\00\00\00\04")
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (if (i32.eqz (i32.or
              (i64.ne (i64.and (local.get $a) (i64.const 255)) (i64.const 4))
              (i64.ne (i64.and (local.get $b) (i64.const 255)) (i64.const 4))))
          (then
            (br_if 0 (i64.gt_u (i64.shr_u (local.get $a) (i64.const 32)) (i64.const 5)))
            (call $w (i64.const 1))
            (return (i64.const 42949672964))))
        (call $w (i64.const 2))
        (i64.const 30064771076)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&src, "f"),
        "{ if todo!(\"unknown value\") { env.unknown().w(true); } env.unknown().w(()); 7 }",
        "{src}"
    );
}

/// Issue #68: an arm may end `..; block { ..; return } unreachable`, the
/// function's `return` the last instruction of a block and every other way
/// out of that block the trap after it. reflector's `extend_asset_ttl`
/// stored the asset's new expiration there and read as failing with
/// `AssetMissing`; aqua-rewards' `claim` as failing with `ClaimKilled`.
/// The `return` is written, its value a hole.
#[test]
fn a_return_at_the_end_of_a_block_in_an_arm_is_written() {
    cov_mark::check!(return_in_a_block_of_an_arm_is_a_hole);
    let reflector = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CAFJZQWS.wasm"
    ))
    .expect("reflector should decompile");
    assert!(
        fn_body_squashed(&reflector, "extend_asset_ttl").ends_with(
            ".set(&String::from_str(&env, \"expiration\"), &var_1048590); \
             return todo!(\"unknown value\"); } \
             panic_with_error!(&env, Error::AssetMissing); } \
             panic_with_error!(&env, Error::InvalidAmount) }"
        ),
        "{reflector}"
    );
    let aqua = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    assert!(
        fn_body_squashed(&aqua, "claim").ends_with(
            "return todo!(\"unknown value\"); } \
             panic_with_error!(&env, GaugeError::ClaimKilled) }"
        ),
        "{aqua}"
    );
}

/// The limits of that `return`, on small modules. `if a { block { br_if 0
/// (b); w(1); return 10 } unreachable } w(2); 7`: the block's branch goes
/// to the trap, and the `return` is written. With the branch to the `if`'s
/// end instead (`br_if 1`), it lands on `w(2)`, which the lift reads as
/// run after the arm's end: no `return`. And none for a `()` success.
#[test]
fn a_return_at_the_end_of_a_block_is_written_only_where_the_exits_trap() {
    // `f(a: u64, b: u64)`, returning `u64` or `Result<(), Error>`, XDR.
    let module = |returns: &str, label: u32, value: u64| {
        format!(
            r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01{returns}")
      (import "env" "w" (func $w (param i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (if (i64.ne (local.get $a) (i64.const 6)) (then
          (block
            (br_if {label} (i64.ne (local.get $b) (i64.const 6)))
            (call $w (i64.const 1))
            (return (i64.const {value})))
          (unreachable)))
        (call $w (i64.const 2))
        (i64.const {value})))"#
        )
    };
    let lift = |wat: String| {
        let wasm = wat::parse_str(&wat).expect("wat assembles");
        decompile(&wasm).expect("decompile")
    };
    let u64_ret = r"\00\00\00\06";
    let unit_result = r"\00\00\03\e9\00\00\03\ed\00\00\00\00\00\00\00\03";
    let src = lift(module(u64_ret, 0, 2566));
    assert!(src.contains("return todo!(\"unknown value\");"), "{src}");
    let src = lift(module(u64_ret, 1, 2566));
    assert!(!src.contains("return todo!"), "{src}");
    let src = lift(module(unit_result, 0, 2));
    assert!(
        src.contains("-> Result<(), ") && !src.contains("return todo!"),
        "{src}"
    );
}

/// Issue #68: Blend backstop reads a user's balance with a default, an
/// empty withdrawal queue. The stored queue's path branches past the
/// default, and the walk, reading both in a row, took the new `Vec` for the
/// queue: `dequeue_withdrawal` popped its entries off a vector it had just
/// made. A collection made empty on one path, which a branch out of the
/// block carried with another value, is unknown at the block's end.
#[test]
fn blend_backstop_does_not_pop_a_queue_it_just_made() {
    cov_mark::check!(block_exit_empty_collection_is_one_paths);
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("blend-backstop should decompile");
    let dequeue = fn_body_squashed(&src, "dequeue_withdrawal");
    assert!(
        !dequeue.contains("Vec::<Val>::new(&env)") && !dequeue.contains("vec.pop_back()"),
        "{src}"
    );
    let queue = fn_body_squashed(&src, "queue_withdrawal");
    assert!(
        !queue.contains("Vec::<Val>::new(&env)")
            && queue.ends_with(
                "return todo!(\"unknown value\"); } \
                 panic_with_error!(&env, BackstopError::BalanceError) }"
            ),
        "{src}"
    );
}

/// A local bound once to a typed read of an `Address` and moved into two
/// storage keys is cloned like a parameter (issue #66): blend-emitter's
/// `backstop` keys both the `has` and the `get` of
/// `EmitterDataKey::LastDistro(backstop)` (E0382).
#[test]
fn a_reused_handle_local_is_cloned_into_its_keys() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm"
    ))
    .expect("blend-emitter should decompile");
    assert!(
        !src.contains("EmitterDataKey::LastDistro(backstop)"),
        "{src}"
    );
    assert!(
        src.contains(".get::<_, u64>(&EmitterDataKey::LastDistro(backstop.clone()))"),
        "{src}"
    );
}

/// aqua's admin functions compare the caller to the stored admin and refuse
/// anyone else; the comparison was lost, and with it, for a while, the guard
/// (issue #66). `config_global_rewards` accepts either of two roles.
#[test]
fn aqua_admin_functions_check_the_stored_role() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    for sig in ["pub fn commit_upgrade(", "pub fn set_reward_token("] {
        let body = squashed(body_after(&src, sig));
        assert!(
            body.contains(
                "if !(stored_admin.is_some() && admin == stored_admin.unwrap()) \
                 { panic_with_error!(&env, AccessControlError::Unauthorized); }"
            ),
            "{body}"
        );
    }
    let body = squashed(body_after(&src, "pub fn config_global_rewards("));
    let admin = body.find("if !(admin.is_some() && user == admin.unwrap()) {");
    let operator = body.find("if !(operator.is_some() && user == operator.unwrap()) {");
    let refused = body.find("AccessControlError::Unauthorized");
    assert!(
        admin.is_some() && admin < operator && operator < refused,
        "{body}"
    );
}

/// aqua-rewards asks one helper about every role, and the helper keeps the
/// emergency pause admins in a list (issue #66). The admin's functions check
/// the admin, not that list; `kill_claim` lets in either pause role or the
/// admin; and an unkill does not let in the emergency pause admins.
#[test]
fn aqua_rewards_functions_check_their_own_roles() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let admin = "if !(stored_admin.is_some() && admin == stored_admin.unwrap()) \
                 { panic_with_error!(&env, AccessControlError::Unauthorized); }";
    let pause = "if !(pause_admin.is_some() && admin == pause_admin.unwrap()) {";
    let list = "em_pause_admins.first_index_of(admin.clone()).is_none()";
    let body = |sig: &str| squashed(body_after(&src, sig));
    let plane = body("pub fn set_pools_plane(");
    assert!(
        plane.contains(admin) && !plane.contains("EmPause"),
        "{plane}"
    );
    let unkill = body("pub fn unkill_claim(");
    assert!(unkill.contains(pause) && unkill.contains(admin), "{unkill}");
    assert!(!unkill.contains("EmPause"), "{unkill}");
    let kill = body("pub fn kill_claim(");
    let at = |needle: &str| {
        kill.find(needle)
            .unwrap_or_else(|| panic!("{needle}\n{kill}"))
    };
    assert!(at(pause) < at(list) && at(list) < at(admin), "{kill}");
}

/// `gauge_remove` publishes the gauge it removed: read before the removal
/// (issue #66). Upgrade deadlines are the time now plus the delay, and the
/// `u128` counters read `0` where nothing is stored.
#[test]
fn aqua_values_are_read_as_the_contract_reads_them() {
    let rewards = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let body = squashed(body_after(&rewards, "pub fn gauge_remove("));
    let copy = body.find("let reward_gauges_map_before = reward_gauges_map.clone();");
    let removed = body.find("reward_gauges_map.remove(");
    assert!(copy.is_some() && copy < removed, "{body}");
    assert!(
        body.contains("reward_gauges_map_before.get_unchecked("),
        "{body}"
    );
    let amm = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = squashed(body_after(&amm, "pub fn commit_upgrade("));
    assert!(
        body.contains("&(env.ledger().timestamp() + 259200)"),
        "{body}"
    );
    for (src, sig, key) in [
        (&amm, "pub fn get_tokens_sets_count(", "TokensSetCounter"),
        (
            &rewards,
            "pub fn get_total_excluded_shares(",
            "ExcludedShares",
        ),
    ] {
        let body = squashed(body_after(src, sig));
        assert!(!body.contains("todo!("), "{body}");
        assert!(
            body.contains(&format!(
                ".get::<_, u128>(&vec![&env, Symbol::new(&env, \"{key}\")]) .unwrap_or(0)"
            )),
            "{body}"
        );
    }
}

/// The pool lookup returns from inside its own `if`: that return ends the
/// lookup, not the function it is inlined into (issue #66). `get_pool` gives
/// the pool's address; `claim` goes on to call it.
#[test]
fn aqua_functions_go_on_after_looking_up_a_pool() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let missing = "if !tokens_set_pools.contains_key(pool_index.clone()) \
                   { panic_with_error!(&env, PoolError::PoolNotFound); }";
    let body = squashed(body_after(&src, "pub fn get_pool("));
    assert!(!body.contains("todo!("), "{body}");
    assert!(body.contains(missing), "{body}");
    assert!(
        body.contains("tokens_set_pools.get_unchecked(pool_index.clone()).address }"),
        "{body}"
    );
    let body = squashed(body_after(&src, "pub fn claim("));
    assert!(!body.contains("return "), "{body}");
    let call = body.find("env.invoke_contract::<u128>( &address, &symbol_short!(\"claim\")");
    assert!(body.find(missing) < call && call.is_some(), "{body}");
    assert!(call < body.find("env.events().publish("), "{body}");
    assert!(body.ends_with("claim }"), "{body}");
}

/// A read the lift guarded by its key's presence, with nothing on the
/// missing path, keeps no `.unwrap()` when the guard is folded away (issue
/// #66): the missing path goes on. reflector's `fee_config` returns
/// `FeeConfig::None` where `"retention"` is missing, aqua's
/// `get_emergency_mode` returns `false` (now read whole); each rendered
/// `.unwrap()`, a trap the bytecode does not have.
#[test]
fn a_presence_guarded_read_keeps_no_unwrap_it_did_not_have() {
    let reads = |wasm: &[u8], sig: &str, value: &str| {
        let src = decompile(wasm).expect("should decompile");
        let body = body_after(&src, sig);
        assert!(!body.contains(".unwrap()"), "{body}");
        assert!(body.contains(value), "{body}");
    };
    let reflector = include_bytes!("../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm");
    reads(reflector, "pub fn fee_config(", "todo!(");
    let aqua = include_bytes!("../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm");
    reads(aqua, "pub fn get_emergency_mode(", ".unwrap_or(false)");
}

/// A returned value whose own shape fixes a type the declared return type
/// can never be is a hole (issue #66): reflector's `expires(..) ->
/// Option<u64>` returned `get(&"expiration").unwrap_or(Vec::new(&env))`, a
/// `Vec` (E0308).
#[test]
fn a_returned_value_of_an_impossible_type_is_a_hole() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm"
    ))
    .expect("reflector should decompile");
    let body = body_after(&src, "pub fn expires(");
    assert!(!body.contains("\"expiration\""), "{body}");
    assert!(
        body.trim_end().ends_with("todo!(\"unknown value\")\n    }"),
        "{body}"
    );
}

/// A digest a function returns for its declared `BytesN<32>` is converted
/// with `.to_bytes()`, as a struct field already was (issue #66):
/// soroban-domains `parse_domain` ended in a bare `keccak256(..)`, a
/// `Hash<32>` (E0308).
#[test]
fn a_returned_digest_is_converted_to_its_declared_bytes() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    let body = body_after(&src, "pub fn parse_domain(");
    assert!(body.trim_end().ends_with(".to_bytes()\n    }"), "{body}");
}

/// A hole searched for in a read typed `Vec<T>` is typed `T` (issue #66):
/// reflector's `first_index_of(todo!())` on its `Vec<Asset>` of assets
/// left the SDK's `impl Borrow<Asset>` parameter to fall back to `()`
/// (E0277). Those searches now have their argument (issue #68: the
/// contract decodes `asset` in a helper of its own), so the typed hole is
/// checked on the expression itself, in the code generator's tests; here,
/// that no search is for an untyped hole.
#[test]
fn a_hole_searched_for_in_a_typed_vec_is_typed() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm"
    ))
    .expect("reflector should decompile");
    assert!(src.contains(".first_index_of(asset.clone())"), "{src}");
    assert!(
        !src.contains(".first_index_of(todo!(\"unknown value\"))"),
        "{src}"
    );
}

/// A comparison of two integers of proven, different types is a hole, and
/// the guard it was keeps its body (issue #66): aqua-rewards'
/// `swap_strict_receive` compared its `ReserveA` read, a `u128`, with the
/// `u32` indices `in_idx`/`out_idx` (E0308/E0277).
#[test]
fn a_comparison_of_two_integer_widths_is_a_hole() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let body = body_after(&src, "pub fn swap_strict_receive(");
    assert!(!body.contains("reserve_a == out_idx"), "{body}");
    assert!(!body.contains("reserve_a < in_idx"), "{body}");
    assert!(
        body.contains("if todo!(\"unknown value\") {\n            panic!();"),
        "{body}"
    );
}

/// A returned search index or ledger read (a Rust `u32`) or untyped
/// contract call (`Val`) under another declared type is a hole, and so is a comparison with that `Val`
/// (issue #66): aqua-amm's `swap(..) -> u128` ended in
/// `tokens.first_index_of(token_out).unwrap()` (E0308), and its `get_value`
/// readers returned `invoke::<Val>(..)` under `invoke::<Val>(..) != 2`
/// (E0308, E0369).
#[test]
fn a_returned_index_or_untyped_call_result_is_a_hole() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = body_after(&src, "pub fn swap(");
    assert!(
        body.trim_end().ends_with("todo!(\"unknown value\")\n    }"),
        "{body}"
    );
    let body = body_after(&src, "pub fn pool_gauge_get_min_duration(");
    assert!(!body.contains(") != 2"), "{body}");
    assert!(!body.contains("return env.invoke_contract"), "{body}");
    // comet's `allowance(..) -> i128` ended in `env.ledger().sequence()`, a
    // `u32` (E0308).
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    let body = body_after(&src, "pub fn allowance(");
    assert!(
        body.trim_end().ends_with("todo!(\"unknown value\")\n    }"),
        "{body}"
    );
}

/// A slot the WASM reuses for successive values is a new binding at each
/// straight-line redefinition, and the value read is tested, not the key
/// (issue #66): soroswap's `create_pair` kept a key, the stored pair hash, a
/// digest and the deployed pair in one `vp` (E0308 ×4, E0277).
#[test]
fn a_reused_slot_is_a_new_binding_per_value() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    ))
    .expect("soroswap should decompile");
    let body = body_after(&src, "pub fn create_pair(");
    // The value read is overwritten unread (the lifter lost that it is
    // the deploy's hash): nothing fixes its type but the read, as a `Val`.
    assert!(
        body.contains("env.storage().persistent().get::<_, Val>(&vp).unwrap()"),
        "{body}"
    );
    // The deployed pair has a name of its own (issue #68), so the digest's
    // is assigned nothing more.
    assert!(body.contains("let vp = env.crypto().sha256("), "{body}");
    assert!(body.contains("let deployed = env"), "{body}");
    assert!(!body.contains("let vp = if vp."), "{body}");
    // The SDK's tag check on the value read is a hole, not `Tag::Error`,
    // which is not public SDK surface.
    assert!(!body.contains("get_tag"), "{body}");
}

/// Three contracts one error from compiling (issue #66): blend-emitter reads
/// a field of a `get` its `has` guards (the read is `Some`, so unwrapped),
/// phoenix-amm calls the pool its factory returned (the call returns an
/// `Address`), fxdao-vault matches its `prev_key` argument and followed
/// only `Some` (the other variant is a hole arm).
#[test]
fn three_one_error_contracts_get_their_last_fix() {
    let emitter = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-emitter-CCOQM6S7.wasm"
    ))
    .expect("blend-emitter should decompile");
    let body = body_after(&emitter, "pub fn get_queued_swap(");
    assert!(
        body.contains(".get::<_, Swap>(&symbol_short!(\"Swap\"))\n                .unwrap();"),
        "{body}"
    );
    let phoenix = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/phoenix-amm-CCLZRD4E.wasm"
    ))
    .expect("phoenix-amm should decompile");
    assert!(
        phoenix.contains("let query_for_pool_by_token_pair = env.invoke_contract::<Address>("),
        "{phoenix}"
    );
    let vault = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm"
    ))
    .expect("fxdao-vault should decompile");
    let body = body_after(&vault, "pub fn evict(");
    assert!(body.contains("OptionalVaultKey::Some(_) =>"), "{body}");
    assert!(body.contains("_ => {"), "{body}");
}

/// Issue #239: the Soroswap router's guards branch to the function's shared
/// `Result` error exit, which encodes the code a local holds. The lift
/// dropped those branches, so `add_liquidity` went straight on uninitialized
/// or past its deadline. They are `return Err(..)` now, with the code the
/// local holds at the branch; past a branch the lift drops, the exit's
/// condition is a hole. The `DataKey::Factory` key (not in the spec) stays
/// the one-symbol vector it is, and the fill loop's exit arm keeps its
/// `create_pair` call.
#[test]
fn soroswap_router_guards_return_their_errors() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CAG5LRYQ.wasm"
    ))
    .expect("router should decompile");
    let add = body_after(&src, "pub fn add_liquidity(");
    let flat: String = add.split_whitespace().collect();
    for guard in [
        "if!env.storage().instance().has(&vec![&env,symbol_short!(\"Factory\")]){returnErr(CombinedRouterError::RouterNotInitialized);}",
        "ifamount_a_desired<0||amount_b_desired<0||amount_a_min<0||amount_b_min<0{returnErr(CombinedRouterError::RouterNegativeNotAllowed);}",
        "ifdeadline<=env.ledger().timestamp(){returnErr(CombinedRouterError::RouterDeadlineExpired);}",
        "&Symbol::new(&env,\"create_pair\"),",
    ] {
        assert!(flat.contains(guard), "missing {guard}\n{add}");
    }
    assert!(!src.contains("has(&symbol_short!(\"Factory\"))"), "{src}");
    let remove = body_after(&src, "pub fn remove_liquidity(");
    assert!(
        remove.contains("return Err(CombinedRouterError::RouterDeadlineExpired);"),
        "{remove}"
    );
    let swap = body_after(&src, "pub fn swap_exact_tokens_for_tokens(");
    assert!(
        swap.contains("return Err(CombinedRouterError::RouterNotInitialized);"),
        "{swap}"
    );
    // The swaps' 64-byte frame holds their decoded amounts (issue #66).
    let swap: String = swap.split_whitespace().collect();
    for guard in [
        "ifamount_in<0{returnErr(CombinedRouterError::RouterNegativeNotAllowed);}",
        "ifamount_out_min<0{returnErr(CombinedRouterError::RouterNegativeNotAllowed);}",
        "ifdeadline<=env.ledger().timestamp(){returnErr(CombinedRouterError::RouterDeadlineExpired);}",
    ] {
        assert!(swap.contains(guard), "{guard}: {swap}");
    }
}

/// A local reused for a field of the struct it held keeps the struct for
/// the values already read from it (issue #66): blend's
/// `set_emissions_config` reuses the local of the metadata element for its
/// `share`, and the pool emission key `res_index * 2 + res_type` read
/// `share.res_index`, a field of a `u64` (E0610).
#[test]
fn a_local_rebound_to_a_field_keeps_the_struct_for_earlier_reads() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("blend pool should decompile");
    let body = body_after(&src, "pub fn set_emissions_config(");
    let squashed: String = body.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(
        squashed.contains(
            "map.set((res_emission_metadata_elem.res_index<<1)+res_emission_metadata_elem.res_type,share,"
        ),
        "{body}"
    );
    assert!(!squashed.contains("share.res_index"), "{body}");
}

/// A Void test of an `Option<T>` parameter is `is_none()`, and past its
/// diverging guard a use reads the payload (issue #66): blend-backstop's
/// `add_reward` rendered `to_remove == 2` and keyed
/// `PoolBalance(to_remove)` with the `Option<Address>` (E0308).
#[test]
fn an_option_param_void_test_is_is_none_and_guards_its_payload() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("blend backstop should decompile");
    let body = body_after(&src, "pub fn add_reward(");
    assert!(body.contains("if to_remove.is_none() {"), "{body}");
    assert!(!body.contains("to_remove == 2"), "{body}");
    assert!(
        body.contains("PoolBalance(to_remove.clone().unwrap())"),
        "{body}"
    );
}

/// Reflector's `set_price` trims its price cache: `cache.push_front(..);
/// while cache.len() > cache_size { cache.pop_back(); }` before storing it
/// (issue #66). The cache is a `let mut` the loop updates; lifted without
/// it, every use re-read the entry value and the trim was lost.
#[test]
fn a_collection_a_loop_updates_in_place_is_a_let_mut() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm"
    ))
    .expect("reflector should decompile");
    let body = body_after(&src, "pub fn set_price(");
    let cache = body
        .find("let mut var_0 = ")
        .unwrap_or_else(|| panic!("{body}"));
    let rest = &body[cache..];
    assert!(rest.contains("var_0.push_front("), "{body}");
    assert!(rest.contains("var_0.pop_back();"), "{body}");
    assert!(
        rest.contains(".set(&String::from_str(&env, \"cache\"), &var_0);"),
        "{body}"
    );
}

/// Reflector stores milliseconds and returns seconds: a `u64` or `u32` read,
/// defaulted or unwrapped, divided by a constant (issue #66). The division
/// was unknown to the lift, and `resolution` returned the stored value. A
/// quotient whose low word the contract takes is cast.
#[test]
fn a_typed_read_divided_by_a_constant_is_the_quotient() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/reflector-CALI2BYU.wasm"
    ))
    .expect("reflector should decompile");
    let of = |f: &str| {
        let body = body_after(&src, f);
        body[..body.find("\n    }").unwrap_or(body.len())].to_string()
    };
    for f in ["pub fn last_timestamp(", "pub fn resolution("] {
        let body = of(f);
        assert!(body.trim_end().ends_with("/ 1000"), "{body}");
        assert!(!body.contains("todo!("), "{body}");
    }
    assert!(of("pub fn last_timestamp(").contains(".unwrap_or(0)"));
    let body = of("pub fn set_price(");
    assert!(
        body.contains(".unwrap_or(0) / 5000) as u32) << 1) + 2 > 16 {"),
        "{body}"
    );
}

/// soroban-domains registers a domain under `RecordKeys::Record(hash)` and a
/// subdomain under `SubRecord(hash)`, and reads the record an argument's key
/// names under that key (issue #66). Every key read as `SubRecord`, the
/// variant the walk reached last.
#[test]
fn a_two_variant_key_names_the_variant_its_selector_picks() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    let of = |f: &str| {
        let body = body_after(&src, f);
        body[..body.find("\n    }\n").unwrap_or(body.len())].to_string()
    };
    let body = of("pub fn set_record(");
    assert!(body.contains("RecordKeys::Record("), "{body}");
    assert!(!body.contains("RecordKeys::SubRecord("), "{body}");
    let body = of("pub fn set_sub(");
    assert!(body.contains("RecordKeys::SubRecord("), "{body}");
    // The variant is the argument's: no constant one.
    let body = of("pub fn record(");
    let first = body.find(".persistent()").map(|i| &body[i..i + 120]);
    assert!(first.is_some_and(|r| !r.contains("RecordKeys::")), "{body}");
    // `set_offer` reads the offer a flag picks, `1` or `0` by the path: no
    // constant variant, no other read's binding for its fields, and no
    // `transfer` on `CoreData`'s `min_duration`.
    let body = of("pub fn set_offer(");
    let read = body.find("InvalidOfferAmount").map(|i| &body[i..]);
    assert!(
        read.is_some_and(|r| !r.contains(".get::<_, Val>(&OffersDataKeys::")),
        "{body}"
    );
    assert!(!body.contains("record.amount"), "{body}");
    assert!(!body.contains("&min_duration"), "{body}");
}

/// soroban-domains checks a name by walking it: at most 15 bytes, each a
/// letter, accepted when the walk runs out (issue #66). The loop's exit was
/// lost, so every accepted name ran into the failure after the loop, and the
/// failure for a longer name was gone. `burn_offer` looks for the offer once
/// and reads it only if it is there.
#[test]
fn a_check_that_loops_and_a_read_after_one_lookup_keep_their_paths() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    let of = |f: &str| {
        let body = body_after(&src, f);
        body[..body.find("\n    }\n").unwrap_or(body.len())].to_string()
    };
    let fail = "panic_with_error!(&env, ContractErrors::InvalidDomain);";
    for f in ["pub fn set_record(", "pub fn set_sub("] {
        let body = of(f);
        let check = &body[body.find(".len() <= 15 {").expect("length test")..];
        let walk = &check[..check.find("        } else {").expect("else")];
        // The failure is inside the loop, not after it.
        assert!(
            walk.trim_end()
                .ends_with(&format!("{fail}\n            }}")),
            "{body}"
        );
        let long = &check[walk.len()..];
        assert!(
            long.starts_with(&format!(
                "        }} else {{\n            {fail}\n        }}\n"
            )),
            "{body}"
        );
    }
    let body = of("pub fn burn_offer(");
    assert!(
        body.contains("let exists = env.storage().persistent().has(&key);"),
        "{body}"
    );
    assert_eq!(
        body.matches("if !exists {").count(),
        body.matches(".get::<_, Val>(&key)").count(),
        "{body}"
    );
}

/// ybx keeps what it owes a user under `Dist(user)` and that they claimed it
/// under `Claim(user)` (issue #66). Its key constructor tests the variant
/// itself, and both keys read `Claim`.
#[test]
fn a_two_variant_constructor_that_tests_its_selector_names_the_key() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/ybx-claim-contract-CBBM3WOK.wasm"
    ))
    .expect("ybx-claim should decompile");
    let claim: String = body_after(&src, "pub fn claim(")
        .split_whitespace()
        .collect();
    let at = |s: &str| claim.find(s).unwrap_or_else(|| panic!("{s}: {claim}"));
    let claimed = at("if!env.storage().temporary().has(&DistributorKey::Claim(user.clone()))");
    let owed = at(".temporary().get::<_,Val>(&DistributorKey::Dist(user.clone()))");
    assert!(claimed < owed, "{claim}");
}

/// soroban-domains looks for a record before it reads it: `set_record` and
/// the two offer writers take one path of `block { if c { A; br 1 } B }`,
/// not both (issue #66). A new domain was read as if it were registered,
/// and a `SaleOffer` was written after every `BuyOffer`.
#[test]
fn an_early_exit_of_a_block_skips_the_rest() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroban-domains-CATRNPHY.wasm"
    ))
    .expect("soroban-domains should decompile");
    let body: String = body_after(&src, "pub fn set_record(")
        .split_whitespace()
        .collect();
    let look = body
        .find("if!env.storage().persistent().has(&RecordKeys::Record(")
        .unwrap_or_else(|| panic!("{body}"));
    let read = body
        .find(".get::<_,Record>(&RecordKeys::Record(")
        .unwrap_or_else(|| panic!("{body}"));
    assert!(look < read && body[look..read].contains("}else{"), "{body}");
}

/// ybx's `claim` pays the `i128` under `Dist(user)`, marks `Claim(user)` and
/// announces it (issue #66). Its `NoDistributionError` had lost its
/// condition and cut the function there: no claim was ever paid.
#[test]
fn a_claim_goes_on_past_its_checks_to_pay() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/ybx-claim-contract-CBBM3WOK.wasm"
    ))
    .expect("ybx-claim should decompile");
    let claim: String = body_after(&src, "pub fn claim(")
        .split_whitespace()
        .collect();
    let mut from = 0;
    for step in [
        ".get::<_,i128>(&DistributorKey::Dist(user.clone())).unwrap();",
        "panic_with_error!(&env,ContractError::NoDistributionError);}",
        ".temporary().set(&DistributorKey::Claim(user.clone()),&true);",
        "&symbol_short!(\"transfer\")",
        "Symbol::new(&env,\"dist_claim\")",
    ] {
        let at = claim[from..].find(step);
        from += at.unwrap_or_else(|| panic!("{step}: {claim}")) + step.len();
    }
}

/// comet moves pool shares through its own balance. Two bindings of the
/// contract's address were merged at the first use only, and the name left
/// behind was given to the expression before it: `Balance(contains_key(..))`
/// (issue #66).
#[test]
fn a_merged_address_is_one_at_every_use() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    assert!(!src.contains("DataKeyToken::Balance(var_"), "{src}");
    assert!(
        src.matches("DataKeyToken::Balance(self_addr)").count() > 10,
        "{src}"
    );
}

/// aqua's `get_rewards_state` is `get(&k).unwrap_or(true)`: a missing key
/// returned the type's zero, `false` (issue #66). blend's `is_pool` defaults
/// to `false`. Both come from running the bytecode's missing-key path.
#[test]
fn a_missing_key_gives_the_contracts_own_default() {
    for (wasm, name, want) in [
        (
            &include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm")[..],
            "pub fn get_rewards_state(",
            "value}else{true}}",
        ),
        (
            &include_bytes!("../../../benchmark-data/mainnet/blend-pool-factory-CDSYOAVX.wasm")[..],
            "pub fn is_pool(",
            "value}else{false}}",
        ),
    ] {
        let src = decompile(wasm).expect("should decompile");
        let body: String = body_after(&src, name).split_whitespace().collect();
        assert!(body.contains(want), "{name}: {body}");
    }
}

/// aqua keeps one deadline, one pending address and one address per role, and
/// picks each by the role's name (issue #66). Not knowing the role, the lift
/// took the constructor's last key and had an ownership transfer read and
/// clear `EmergencyMode`. The name's number is bound, and each key is chosen by
/// it; a transfer is not ready only for a role that has an address.
#[test]
fn a_role_picks_its_own_keys() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = |name: &str| -> String { body_after(&src, name).split_whitespace().collect() };
    let deadline = "ifrole_name_index==0{vec![&env,Symbol::new(&env,\"TransferOwnershipDeadline\")]}\
                    else{vec![&env,Symbol::new(&env,\"EmAdminTransferOwnershipDeadline\")]}";
    for name in [
        "pub fn commit_transfer_ownership(",
        "pub fn apply_transfer_ownership(",
        "pub fn revert_transfer_ownership(",
    ] {
        let body = body(name);
        assert!(!body.contains("EmergencyMode"), "{body}");
        assert!(!body.contains("todo!("), "{body}");
        assert!(
            body.contains(
                "letrole_name_index=ifrole_name==symbol_short!(\"Admin\"){0}\
                 elseifrole_name==Symbol::new(&env,\"EmergencyAdmin\"){1}"
            ),
            "{body}"
        );
        assert!(
            body.contains(
                "ifrole_name_index>=2{panic_with_error!(&env,AccessControlError::BadRoleUsage);}"
            ),
            "{body}"
        );
        assert!(body.contains(deadline), "{body}");
    }
    let apply = body("pub fn apply_transfer_ownership(");
    let at = |needle: &str| {
        apply
            .find(needle)
            .unwrap_or_else(|| panic!("{needle}\n{apply}"))
    };
    let has = at(
        "ifenv.storage().instance().has(&ifrole_name_index==0{vec![&env,symbol_short!(\"Admin\")]}",
    );
    let early = at("ifenv.ledger().timestamp()<env.storage().instance().get::<_,u64>(");
    let refused = at("{panic_with_error!(&env,AccessControlError::ActionNotReadyYet);}}");
    assert!(has < early && early < refused, "{apply}");
    let commit = body("pub fn commit_upgrade(");
    assert!(
        commit.contains(
            ".get::<_,u64>(&vec![&env,Symbol::new(&env,\"UpgradeDeadline\")]).unwrap_or(0)!=0\
             {panic_with_error!(&env,AccessControlError::AnotherActionActive);}"
        ),
        "{commit}"
    );
}

/// A branch out of two blocks at once guards what comes after it (issue #66).
/// Passed over, arb-bot traded at a loss: it traps unless the balance grew by
/// `min_profit`.
#[test]
fn arb_bot_traps_without_its_profit() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/arb-bot-contract-CCBVCCNP.wasm"
    ))
    .expect("arb-bot should decompile");
    let flat = squashed(&src);
    let guard = flat
        .find("- balance < min_profit { panic!(); }")
        .unwrap_or_else(|| panic!("{src}"));
    assert!(
        flat[guard..].contains("&symbol_short!(\"transfer\")"),
        "{src}"
    );
}

/// aqua's `get_protocol_fees` returns both stored fees, each `0` where none is
/// stored: the loop that encodes the list is its two passes.
#[test]
fn a_short_list_of_numbers_is_returned_whole() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let body = squashed(body_after(&src, "pub fn get_protocol_fees("));
    assert!(!body.contains("todo!("), "{body}");
    for fee in ["ProtocolFeeA", "ProtocolFeeB"] {
        assert!(
            body.contains(&format!(".get::<_, u128>(&DataKey::{fee}) .unwrap_or(0)")),
            "{body}"
        );
    }
}

/// blend-backstop reads `RzEmis(pool)` as a struct with a default (issue
/// #66). The missing key was lost, so `gulp_emissions` trapped on a pool with
/// no emissions yet, where the contract goes on with zeros.
#[test]
fn a_struct_read_keeps_its_default() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("blend-backstop should decompile");
    let body = |name: &str| -> String { body_after(&src, name).split_whitespace().collect() };
    let gulp = body("pub fn gulp_emissions(");
    assert!(
        gulp.contains(
            ".get::<_,RzEmissions>(&BackstopDataKey::RzEmis(pool.clone()))\
             .unwrap_or(RzEmissions{accrued:0,last_time:0,});"
        ),
        "{gulp}"
    );
    // The reward zone's getter returns early, once it has read the list:
    // inlined, that was `distribute`'s own return.
    let distribute = body("pub fn distribute(");
    assert!(!distribute.contains("returnenv.storage()"), "{distribute}");
    // The cap on backfilled emissions, computed on two 64-bit halves.
    assert!(
        distribute.contains("100000000000000-backfill_emis"),
        "{distribute}"
    );
}

/// aqua's `config_pool_rewards` returned the reward tokens map it only
/// checks, and `fill_liquidity` stopped there too (issue #66). Each goes on,
/// with the map typed by the elements it reads.
#[test]
fn a_function_goes_on_past_a_map_it_reads() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = |name: &str| -> String { body_after(&src, name).split_whitespace().collect() };
    let config = body("pub fn config_pool_rewards(");
    assert!(!config.contains("returnenv.storage()"), "{config}");
    assert!(
        config.contains(".get::<_,Map<_,LiquidityPoolRewardInfo>>("),
        "{config}"
    );
    let fill = body("pub fn fill_liquidity(");
    assert!(
        fill.contains("LiquidityPoolRewardInfo{processed:true,total_liquidity:todo!("),
        "{fill}"
    );
}

/// comet's shares (issue #66). Spending more than the balance fails, with the
/// contract's own error; the check once read the other way round, so a holder
/// with enough trapped. The balance written is the one read, less the amount,
/// and the getters return what they read.
#[test]
fn comets_shares_are_checked_and_moved() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm"
    ))
    .expect("comet should decompile");
    let body = |name: &str| -> String { body_after(&src, name).split_whitespace().collect() };
    let burn = body("pub fn burn(");
    assert!(
        burn.contains("ifamount>balance{panic_with_error!(&env,Error::ErrInsufficientBalance);}"),
        "{burn}"
    );
    assert!(
        burn.contains(".set(&DataKeyToken::Balance(from.clone()),&(balance-amount)"),
        "{burn}"
    );
    let balance = body("pub fn balance(");
    assert!(
        balance.ends_with(".get::<_,i128>(&DataKeyToken::Balance(id.clone())).unwrap_or(0)}"),
        "{balance}"
    );
}

/// blend-backstop stores a pool's emission data as an `Option` (issue #66):
/// the read is compared to `Void`, which rendered as `get(..) != 2`.
#[test]
fn a_stored_option_is_tested_with_is_some() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm"
    ))
    .expect("blend-backstop should decompile");
    let body: String = body_after(&src, "pub fn queue_withdrawal(")
        .split_whitespace()
        .collect();
    assert!(
        body.contains(
            "ifenv.storage().persistent().get::<_,Option<BackstopEmissionData>>(&b_emis_data)\
             .unwrap().is_some(){"
        ),
        "{body}"
    );
    assert!(!body.contains("!=2"), "{body}");
}

/// The blend pools' `update_pool` walks the reserves (issue #66). With the
/// counter lost it read reserve `0` on every pass, before the exit test, so
/// it trapped on a pool without reserves.
#[test]
fn a_reserve_loop_tests_before_it_reads() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm"
    ))
    .expect("the blend pool should decompile");
    let body: String = body_after(&src, "pub fn update_pool(")
        .split_whitespace()
        .collect();
    assert!(!body.contains("res_list.get_unchecked(0)"), "{body}");
    assert!(body.contains("while!todo!(\"unknownvalue\"){let"), "{body}");
}

/// aqua-amm (issue #66). A swap takes the user's tokens, which the sorted
/// check had replaced along with the rest of the loop; a new pool is deployed
/// from the stored hash, whose getter's return was taken for the function's;
/// a pool is asked for its reserves once; and an event keeps its topics,
/// where a stale parameter stood.
#[test]
fn aqua_amm_does_what_its_entry_points_do() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-amm-CBQDHNBF.wasm"
    ))
    .expect("aqua-amm should decompile");
    let body = |name: &str| -> String { body_after(&src, name).split_whitespace().collect() };
    let swap = body("pub fn swap_chained(");
    assert!(
        swap.contains("&token_in,&symbol_short!(\"transfer\"),vec![&env,user.into_val(&env)"),
        "{swap}"
    );
    assert!(!swap.contains("swaps_chain.get_unchecked((i-1))"), "{swap}");
    assert!(!swap.contains("&len,"), "{swap}");
    let init = body("pub fn init_concentrated_pool(");
    assert!(
        init.contains(".deploy_v2(concentrated_pool_hash,"),
        "{init}"
    );
    for error in ["UnsupportedTokensNum", "BadFee"] {
        assert!(init.contains(error), "{error}: {init}");
    }
    let reserves = body("pub fn get_reserves(");
    assert_eq!(
        reserves
            .matches("Symbol::new(&env,\"get_reserves\")")
            .count(),
        1,
        "{reserves}"
    );
    let withdraw = body("pub fn withdraw(");
    assert!(
        withdraw.contains("into_val(&(symbol_short!(\"withdraw\")),&env)"),
        "{withdraw}"
    );
}

/// The Soroswap factory announces a new pair with the pair count it has just
/// stored (issue #66). Merged with the read made before the store, the event
/// gave the old count. The arguments around it are holes, so the equivalence
/// gate never gets here.
#[test]
fn a_new_pair_is_announced_with_the_new_count() {
    let src = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm"
    ))
    .expect("the factory should decompile");
    let body: String = body_after(&src, "pub fn create_pair(")
        .split_whitespace()
        .collect();
    let stored = body
        .find(".set(&DataKey::TotalPairs,&(total_pairs+1))")
        .unwrap_or_else(|| panic!("{body}"));
    let after = &body[stored..];
    let read = ".get::<_,u32>(&DataKey::TotalPairs).unwrap_or(0)";
    assert!(after.contains(read), "{after}");
    assert!(!after.contains("new_pairs_length:total_pairs,"), "{after}");
}

/// A constant given to `obj_from_u64` or `obj_from_i64` is the number itself,
/// not a `Val`: read as one, `4` was the `u32` zero a `Val` of 4 holds, `256`
/// was `false`, and `3` an error value. The function stores the number and
/// returns it (issue #66).
#[test]
fn a_constant_plain_integer_argument_is_the_number() {
    // `f() -> u64` or `f() -> i64`: the spec, XDR, ends in the type's code.
    let source = |import: &str, ty: &str, n: i64| {
        let wat = format!(
            r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\01\00\00\00\{ty}")
      (import "i" "{import}" (func $encode (param i64) (result i64)))
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (memory 1)
      (func (export "f") (result i64)
        i64.const 12302
        i64.const {n}
        call $encode
        i64.const 1
        call $put
        drop
        i64.const {n}
        call $encode))"#
        );
        let wasm = wat::parse_str(&wat).expect("wat assembles");
        squashed(&decompile(&wasm).expect("decompile"))
    };
    // Every small tag a `Val` has, and numbers past one byte.
    for n in [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 77, 256, 1000, 1 << 56] {
        cov_mark::check!(plain_integer_argument_is_no_val);
        let flat = source("_", "06", n);
        assert!(flat.contains("-> u64"), "{flat}");
        // With or without the type a stored literal is given.
        let stored = [format!("&{n})"), format!("&{n}u64)")];
        assert!(stored.iter().any(|s| flat.contains(s)), "{n}: {flat}");
        assert!(flat.contains(&format!("; {n} }}")), "{n}: {flat}");
    }
    for n in [0, 4, 6, 256, -1, -252] {
        let flat = source("1", "07", n);
        assert!(flat.contains("-> i64"), "{flat}");
        assert!(flat.contains(&format!("&{n})")), "{n}: {flat}");
        assert!(flat.contains(&format!("; {n} }}")), "{n}: {flat}");
    }
}

/// `f(pool: Address)` that stores the constant `Val` `c`, passes it to a call
/// of `pop` on `pool`, and publishes it as the data of an event `pop`.
fn with_a_constant_val(c: u64) -> String {
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\01\00\00\00\00\00\00\00\04pool\00\00\00\13\00\00\00\00")
      (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
      (import "v" "g" (func $vec_new (param i64 i64) (result i64)))
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (import "x" "1" (func $event (param i64 i64) (result i64)))
      (memory 1)
      (global $sp (mut i32) (i32.const 65536))
      (func (export "f") (param $pool i64) (result i64) (local $fp i32)
        global.get $sp
        i32.const 32
        i32.sub
        local.tee $fp
        global.set $sp
        i64.const 12302
        i64.const {c}
        i64.const 1
        call $put
        drop
        local.get $fp
        i64.const {c}
        i64.store
        local.get $pool
        i64.const 56440078
        local.get $fp
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        i64.const 4294967300
        call $vec_new
        call $call
        drop
        local.get $fp
        i64.const 56440078
        i64.store offset=8
        local.get $fp
        i32.const 8
        i32.add
        i64.extend_i32_u
        i64.const 32
        i64.shl
        i64.const 4
        i64.or
        i64.const 4294967300
        call $vec_new
        i64.const {c}
        call $event
        drop
        local.get $fp
        i32.const 32
        i32.add
        global.set $sp
        i64.const 2))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    squashed(&decompile(&wasm).expect("decompile"))
}

/// A constant integer `Val` keeps its number and its type where nothing else
/// types it: stored, given to a contract call, and as an event's data. Bare,
/// `5u64` was converted as the `i32` a `5` is; a small `i128` was not read at
/// all and printed as the `Val`'s own bits (`1291` for `5`); and a negative
/// small `i64` was read without its sign (issue #66).
#[test]
fn a_constant_integer_val_keeps_its_type() {
    let small = |n: i64, tag: u64| ((n as u64) << 8) | tag;
    let wide = |n: i32, tag: u64| ((n as u32 as u64) << 32) | tag;
    for (c, literal) in [
        (wide(5, 4), "5u32"),
        (small(5, 6), "5u64"),
        (small(5, 10), "5u128"),
        (small(5, 11), "5i128"),
        (small(-5, 11), "-5i128"),
    ] {
        let flat = with_a_constant_val(c);
        assert!(flat.contains(&format!(", &{literal});")), "{flat}");
        assert!(
            flat.contains(&format!("vec![&env, ({literal}).into_val(&env)]")),
            "{flat}"
        );
        assert!(flat.contains(&format!(",), {literal});")), "{flat}");
    }
    // An `i32` is what a bare literal is. A method is called on the negative
    // number, not on its digits.
    for (c, literal, receiver) in [(wide(5, 5), "5", "5"), (wide(-5, 5), "-5", "(-5)")] {
        let flat = with_a_constant_val(c);
        assert!(flat.contains(&format!(", &{literal});")), "{flat}");
        assert!(
            flat.contains(&format!("vec![&env, {receiver}.into_val(&env)]")),
            "{flat}"
        );
        assert!(flat.contains(&format!(",), {literal});")), "{flat}");
    }
    // An `i64` literal is also every plain number of a type the lift does
    // not know, and is bare there: the type is given by a cast.
    for (c, literal) in [(small(5, 7), "5 as i64"), (small(-5, 7), "-5 as i64")] {
        let flat = with_a_constant_val(c);
        assert!(flat.contains(&format!(", &({literal}));")), "{flat}");
        assert!(
            flat.contains(&format!("vec![&env, ({literal}).into_val(&env)]")),
            "{flat}"
        );
        assert!(flat.contains(&format!(",), {literal});")), "{flat}");
    }
    cov_mark::check!(small_128_bit_constant_decoded);
    with_a_constant_val(small(5, 11));
}

/// The bounds of `prng_u64_in_inclusive_range` and the pieces of the `u128`
/// and `i128` constructors are plain 64-bit numbers, not `Val`s. Read as a
/// `Val`, a bound of `10` was the zero a small `u128` of those bits holds, so
/// `gen_range(10..=100)` was `gen_range(0..=100)`, and a bound of `1` was
/// `true` (PR #278 review).
#[test]
fn constant_plain_bounds_and_pieces_are_the_numbers() {
    // Low bytes that are `Val` tags: bool, void, error, the 32-bit and small
    // 64-bit and 128-bit integers.
    for (lo, hi) in [(10, 100), (1, 1035), (0, 256), (3, 11), (4, 6), (2, 7)] {
        let wat = format!(
            r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\01\00\00\00\06")
      (import "i" "_" (func $encode (param i64) (result i64)))
      (import "p" "1" (func $range (param i64 i64) (result i64)))
      (memory 1)
      (func (export "f") (result i64)
        i64.const {lo}
        i64.const {hi}
        call $range
        call $encode))"#
        );
        let wasm = wat::parse_str(&wat).expect("wat assembles");
        cov_mark::check!(plain_integer_argument_is_no_val);
        let flat = squashed(&decompile(&wasm).expect("decompile"));
        assert!(
            flat.contains(&format!("env.prng().gen_range({lo}..={hi})")),
            "{flat}"
        );
    }
    // `f() -> u128` and `f() -> i128` from the constants `(hi, lo)`.
    for (import, ty, hi, lo, whole) in [
        ("3", "0a", 0i64, 10i64, 10i128),
        ("3", "0a", 0, 1035, 1035),
        ("3", "0a", 1, 0, 1 << 64),
        ("3", "0a", 3, 4, (3 << 64) + 4),
        ("6", "0b", 0, 11, 11),
        ("6", "0b", -1, -5, -5),
        ("6", "0b", 1, 256, (1 << 64) + 256),
    ] {
        let wat = format!(
            r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\00\00\00\00\01\00\00\00\{ty}")
      (import "i" "{import}" (func $pieces (param i64 i64) (result i64)))
      (memory 1)
      (func (export "f") (result i64)
        i64.const {hi}
        i64.const {lo}
        call $pieces))"#
        );
        let wasm = wat::parse_str(&wat).expect("wat assembles");
        let flat = squashed(&decompile(&wasm).expect("decompile"));
        assert!(flat.contains(&format!("{{ {whole} }}")), "{flat}");
    }
}

/// Issue #68: a storage key whose `DataKey` variant carries an integer.
///
/// Both contracts build the key record in the caller's frame, copy it with
/// the enum's `Clone` (a switch on the record's tag), and hand the copy to
/// the key's encoder, which turns the integer into a `Val`. The walk ran
/// every arm of the switch on one frame, so the copy had no tag left and the
/// key was a hole.
#[test]
fn test_storage_key_with_an_integer_part_is_named() {
    // soroswap's factory: `PairAddressesNIndexed(u32)`, the index a
    // parameter in one function and a stored count in the other.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/soroswap-CA4HEQTL.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn all_pairs(",
        &[
            ".has(&DataKey::PairAddressesNIndexed(n",
            ".get::<_, Val>(&DataKey::PairAddressesNIndexed(n",
        ],
    );
    // The pair is stored under the count read before it is incremented, and
    // it is that entry whose lifetime is extended. The switch's last arm
    // left `TotalPairs` there, which the output took for the extended key.
    let flat = squashed(&source);
    assert!(
        flat.contains(".set(&DataKey::PairAddressesNIndexed(total_pairs), &deployed);"),
        "{flat}"
    );
    assert!(
        flat.contains(
            "env.storage().persistent().extend_ttl( &DataKey::PairAddressesNIndexed(total_pairs),"
        ) || flat.contains(
            "env.storage().persistent().extend_ttl(&DataKey::PairAddressesNIndexed(total_pairs),"
        ),
        "{flat}"
    );

    // blend's pool: `EmisData(u32)`, the index a parameter.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    assert_in_fn(
        &source,
        "pub fn get_reserve_emissions(",
        &[".has(&PoolDataKey::EmisData(reserve_token_index"],
    );
    // The entry's raw read and its decoded field shared a slot nothing
    // reads: one variable for both did not type.
    assert!(
        !squashed(&source).contains("else { emis_data = "),
        "{source}"
    );
}

/// Issue #68: a constant left in a slot before a loop is not the status a
/// decode inside the loop writes there. aqua-rewards' loops over a map's
/// entries left the loop when the entry's value failed to decode; read as the
/// constant, the test was always true and the rest of the body unreachable.
#[test]
fn test_loop_exit_on_a_decode_status_stays_conditional() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let source = decompile(wasm).expect("decompilation failed");
    let lines: Vec<&str> = source.lines().map(str::trim).collect();
    for pair in lines.windows(2) {
        assert!(
            pair[0] != "break;" || pair[1].starts_with('}'),
            "code after an unconditional break: {}",
            pair[1]
        );
    }
}

/// PR #295 review, on small modules of `f(a: u64, b: u64) -> u64`. Each is
/// an `if` arm that ends `block { ..; return } unreachable`.
fn lift_f_with_a_returning_block(body: &str) -> String {
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "l" "1" (func $get (param i64 i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64) {body}))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    decompile(&wasm).expect("decompile")
}

/// The block returns the result of the arm's last call, and the `if` ends
/// the function: the call read as the function's result, and still does.
/// A hole for the `return` would discard it.
#[test]
fn a_returning_block_keeps_the_call_it_returns() {
    cov_mark::check!(arm_return_takes_back_its_last_call);
    let src = lift_f_with_a_returning_block(
        r#"(if (i64.ne (local.get $a) (i64.const 6))
          (then (call $w (i64.const 2)) (return (i64.const 1798)))
          (else (block
              (br_if 0 (i64.ne (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
              (return (call $get (local.get $b) (i64.const 1))))
            (unreachable)))
        (unreachable)"#,
    );
    assert!(
        fn_body_squashed(&src, "f")
            .ends_with("} else { env.storage().persistent().get(&b).unwrap() } }"),
        "{src}"
    );
    assert!(!src.contains("todo!"), "{src}");
}

/// The lift read the block's test and wrote its `return` under it. What
/// reaches the arm's end is the trap after the block: a `panic!()`, not a
/// second `return`. The same with a call before the block and a storage
/// test.
#[test]
fn a_returning_block_whose_return_is_written_ends_in_its_trap() {
    cov_mark::check!(arm_end_after_a_written_return_is_the_trap);
    let src = lift_f_with_a_returning_block(
        r#"(if (i64.ne (local.get $a) (i64.const 6)) (then
          (block
            (br_if 0 (i64.ne (local.get $b) (i64.const 6)))
            (return (i64.const 2566)))
          (unreachable)))
        (call $w (i64.const 2))
        (i64.const 1798)"#,
    );
    assert!(
        fn_body_squashed(&src, "f").starts_with(
            "{ if a != 6 { if b == 6 { return 10; } panic!(); } env.unknown().w(()); 7 }"
        ),
        "{src}"
    );
    let src = lift_f_with_a_returning_block(
        r#"(if (i64.ne (local.get $a) (i64.const 6)) (then
          (call $w (i64.const 1))
          (block
            (br_if 0 (i64.ne (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
            (return (i64.const 2566)))
          (unreachable)))
        (call $w (i64.const 2))
        (i64.const 1798)"#,
    );
    assert!(
        fn_body_squashed(&src, "f").starts_with(
            "{ if a != 6 { env.unknown().w(true); \
             if env.storage().persistent().has(&b) { return 10; } panic!(); } \
             env.unknown().w(()); 7 }"
        ),
        "{src}"
    );
}

/// With a second `return` in the arm, a `return` statement at the arm's
/// end cannot be told to be the block's: the arm is left as it was, with
/// neither a trap nor a hole added. And where the block's `return` has no
/// statement, it is the hole.
#[test]
fn a_returning_block_beside_another_return_gets_no_trap() {
    let src = lift_f_with_a_returning_block(
        r#"(if (i64.ne (local.get $a) (i64.const 6)) (then
          (if (i64.ne (local.get $b) (i64.const 2566))
            (then (call $w (i64.const 3)) (return (i64.const 1798))))
          (block
            (br_if 0 (i64.ne (local.get $b) (i64.const 6)))
            (return (i64.const 2566)))
          (unreachable)))
        (call $w (i64.const 2))
        (i64.const 1798)"#,
    );
    assert!(!src.contains("panic!()") && !src.contains("todo!"), "{src}");
    let src = lift_f_with_a_returning_block(
        r#"(if (i64.ne (local.get $a) (i64.const 6)) (then
          (if (i64.ne (local.get $b) (i64.const 2566))
            (then (call $w (i64.const 3)) (return (i64.const 1798))))
          (block
            (br_if 0 (i64.ne (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
            (call $w (i64.const 1))
            (return (i64.const 2566)))
          (unreachable)))
        (call $w (i64.const 2))
        (i64.const 1798)"#,
    );
    assert!(
        fn_body_squashed(&src, "f")
            .contains("env.unknown().w(true); return todo!(\"unknown value\"); }"),
        "{src}"
    );
}

/// Issue #68: aqua-rewards' `apply_upgrade` upgrades every gauge in a loop
/// that leaves for the code at the function's end, where the
/// `apply_upgrade` event is published and the two hashes are returned. The
/// loop's exit was not followed, and the function read as upgrading the
/// gauges and failing with `ValueNotInitialized`, the event and the result
/// lost. That code is written after the loop, with its `return`.
#[test]
fn aqua_rewards_apply_upgrade_publishes_and_returns_after_its_loop() {
    cov_mark::check!(loop_that_leaves_for_the_tail_is_ended);
    let aqua = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    assert_in_fn(
        &aqua,
        "apply_upgrade",
        &[
            "&symbol_short!(\"upgrade\"),",
            "env.events().publish(",
            "(Symbol::new(&env, \"apply_upgrade\"),),",
            "return (",
            ".get(&vec![&env, Symbol::new(&env, \"FutureWASM\")])",
            ".get(&vec![&env, Symbol::new(&env, \"TokenFutureWASM\")])",
            "panic_with_error!(&env, StorageError::ValueNotInitialized);",
        ],
    );
}

/// The shape on small modules of `f(a: u64, b: u64) -> u64`: `block A { if
/// a != 6 { loop { br_if A (has(b)); w(1); br 0 } unreachable } fail(3) }
/// TAIL`.
fn lift_f_with_a_loop_that_leaves_for_the_tail(in_loop: &str, tail: &str) -> String {
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (local $c i64)
        (local.set $c (i64.const 1798))
        (block
          (if (i64.ne (local.get $a) (i64.const 6)) (then
            (loop
              (br_if 2 (i64.eq (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
              (call $w (i64.const 1))
              {in_loop}
              (br 0))
            (unreachable)))
          (drop (call $fail (i64.const 12884901891)))
          (unreachable))
        {tail}))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    decompile(&wasm).expect("decompile")
}

/// The loop's exit runs the function's last code and returns: `w(2)` and
/// the `return` follow the loop. No branch to the block is left, so that
/// code at the function's end is dead and is dropped: the path that skips
/// the `if` ends in its failure.
#[test]
fn a_loop_that_leaves_for_the_functions_end_runs_it_and_returns() {
    cov_mark::check!(loop_that_leaves_for_the_tail_is_ended);
    cov_mark::check!(tail_no_branch_reaches_is_dropped);
    let src =
        lift_f_with_a_loop_that_leaves_for_the_tail("", "(call $w (i64.const 2)) (local.get $c)");
    assert_eq!(
        fn_body_squashed(&src, "f"),
        "{ if a != 6 { while !env.storage().persistent().has(&b) { env.unknown().w(true); } \
         env.unknown().w(()); return 7; } \
         panic_with_error!(&env, soroban_sdk::Error::from_contract_error(3)) }",
        "{src}"
    );
}

/// Not where the last code reads a local the loop writes (the walk may
/// read the loop's body once, and the local as it stood before it), and
/// not where the last code is a trap: the branch is then a failure.
#[test]
fn a_loop_that_leaves_for_the_functions_end_is_left_where_it_is_not_exact() {
    let src = lift_f_with_a_loop_that_leaves_for_the_tail(
        "(local.set $c (i64.const 2566))",
        "(call $w (i64.const 2)) (local.get $c)",
    );
    assert!(!fn_body_squashed(&src, "f").contains("return"), "{src}");
    let src = lift_f_with_a_loop_that_leaves_for_the_tail("", "(unreachable)");
    assert!(!fn_body_squashed(&src, "f").contains("return"), "{src}");
}

/// PR #296 review: the loop sits in a `block` that another branch skips,
/// `block A { block { br_if 0 (a == 6); loop { br_if A (has(b)); w(1); br
/// 0 } unreachable } w(3); fail(3) } w(2); c`. The walk gives a bare
/// `return` at the end of that inner block no statement, so the copy of
/// the function's last code says itself that it returns. For `a != 6` the
/// function returns 7; it read as running on into the failure.
#[test]
fn a_loop_that_leaves_for_the_functions_end_returns_from_an_inner_block() {
    cov_mark::check!(function_end_copy_returns);
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (block
          (block
            (br_if 0 (i64.eq (local.get $a) (i64.const 6)))
            (loop
              (br_if 2 (i64.eq (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
              (call $w (i64.const 1))
              (br 0))
            (unreachable))
          (drop (call $put (i64.const 4) (i64.const 4) (i64.const 1)))
          (drop (call $fail (i64.const 12884901891)))
          (unreachable))
        (drop (call $put (i64.const 4294967300) (i64.const 4) (i64.const 1)))
        (i64.const 1798)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");

    let src = decompile(&wasm).expect("decompile");
    assert_eq!(
        fn_body_squashed(&src, "f"),
        "{ if a != 6 { while !env.storage().persistent().has(&b) { env.unknown().w(true); } \
         env.storage().persistent().set(&1, &0u32); return 7; } \
         env.storage().persistent().set(&0, &0u32); \
         panic_with_error!(&env, soroban_sdk::Error::from_contract_error(3)) }",
        "{src}"
    );
}

/// PR #296 review: a branch out of the loop to another label than the
/// block the function's last code follows. The walk may read it as the
/// loop's end, and the copy after the loop would then run on that path
/// too: the loop is left as it was.
#[test]
fn a_loop_with_another_way_out_is_not_given_the_functions_end() {
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (import "l" "0" (func $has (param i64 i64) (result i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (block
          (block
            (if (i64.ne (local.get $a) (i64.const 6)) (then
              (loop
                (br_if 3 (i64.eq (call $has (local.get $b) (i64.const 1)) (i64.const 1)))
                (br_if 2 (i64.eq (call $has (local.get $a) (i64.const 1)) (i64.const 1)))
                (call $w (i64.const 1))
                (br 0))
              (unreachable))))
          (call $w (i64.const 3))
          (return (i64.const 2566))
          (unreachable))
        (call $w (i64.const 2))
        (i64.const 1798)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    assert!(!fn_body_squashed(&src, "f").contains("return 7"), "{src}");
}

/// aqua-rewards' `set_rewards_config` checks a new configuration twice: `if
/// tps != 0 { if expired_at != stored { if now > expired_at { fail(PastTime)
/// }; br 2 } fail(SameRewardsConfig) }`. The arm with the time check leaves
/// past the sequence its `if` is in, and that branch was not followed: a
/// new expiry ran on into `SameRewardsConfig`. The failure after the `if`
/// is the guard, and the time check follows it (issue #68).
#[test]
fn aqua_rewards_checks_a_new_reward_expiry_for_the_same_and_for_the_past() {
    cov_mark::check!(guard_before_an_arm_leaving_for_the_end);
    let aqua = decompile(include_bytes!(
        "../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm"
    ))
    .expect("aqua-rewards should decompile");
    let flat = fn_body_squashed(&aqua, "set_rewards_config");
    assert!(
        flat.contains(
            ".expired_at { panic_with_error!(&env, RewardsError::SameRewardsConfig); } \
             if env.ledger().timestamp() > expired_at { \
             panic_with_error!(&env, RewardsError::PastTimeNotAllowed); } }"
        ),
        "{flat}"
    );
    assert!(flat.contains("if expired_at == env"), "{flat}");
}

/// `f(a: u64, b: u64) -> u64` on a small module, with `body` as its code.
fn lift_f_of_two_u64(body: &str) -> String {
    let wat = format!(
        r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "env" "w" (func $w (param i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        {body}))"#
    );
    let wasm = wat::parse_str(&wat).expect("wat assembles");
    decompile(&wasm).expect("decompile")
}

/// PR #298 review: an arm that leaves past the block its `if` is in skips
/// the code after that block. It is not the shape rewritten (the outer
/// construct is a block, not an `if`), and is left as it was: the write of
/// key 5 would otherwise be shown on a path that skips it.
#[test]
fn an_arm_that_leaves_past_a_block_is_left_as_it_was() {
    cov_mark::check_count!(guard_before_an_arm_leaving_for_the_end, 0);
    let src = lift_f_of_two_u64(
        r#"(block
          (block
            (br_if 0 (i64.eq (local.get $a) (i64.const 6)))
            (if (i64.ne (local.get $b) (i64.const 7)) (then
              (if (i64.gt_u (local.get $a) (local.get $b)) (then
                (drop (call $fail (i64.const 4294967299))) (unreachable)))
              (br 2)))
            (drop (call $fail (i64.const 8589934595))) (unreachable))
          (call $w (i64.const 5)))
        (call $w (i64.const 9))
        (i64.const 2)"#,
    );
    let body = fn_body_squashed(&src, "f");
    assert!(body.contains("if b != 7 {"), "{src}");
    assert!(!body.contains("if b == 7 {"), "{src}");
}

/// PR #298 review: the arm's branch carries a value to a block with a
/// result. Without the branch the value is lost and the operands under it
/// shift: the write of key 5 was shown as a write of 5 under key 9. Not
/// rewritten; the keys stay where they are.
#[test]
fn an_arm_that_carries_a_value_out_is_left_as_it_was() {
    cov_mark::check_count!(guard_before_an_arm_leaving_for_the_end, 0);
    let wat = r#"(module
      (@custom "contractspecv0" "\00\00\00\00\00\00\00\00\00\00\00\01\66\00\00\00\00\00\00\02\00\00\00\00\00\00\00\01\61\00\00\00\00\00\00\06\00\00\00\00\00\00\00\01\62\00\00\00\00\00\00\06\00\00\00\01\00\00\00\06")
      (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
      (import "x" "5" (func $fail (param i64) (result i64)))
      (func (export "f") (param $a i64) (param $b i64) (result i64)
        (drop (call $put (i64.const 38654705668)
          (call $put (i64.const 21474836484)
            (block (result i64)
              (if (i64.ne (local.get $a) (i64.const 6)) (then
                (if (i64.ne (local.get $b) (i64.const 7)) (then
                  (if (i64.gt_u (local.get $a) (local.get $b)) (then
                    (drop (call $fail (i64.const 4294967299))) (unreachable)))
                  (i64.const 12884901892) (br 2)))
                (drop (call $fail (i64.const 8589934595))) (unreachable)))
              (i64.const 30064771076))
            (i64.const 1))
          (i64.const 1)))
        (i64.const 2566)))"#;
    let wasm = wat::parse_str(wat).expect("wat assembles");
    let src = decompile(&wasm).expect("decompile");
    let body = fn_body_squashed(&src, "f");
    // Key 9 takes the result of the write to key 5, whose value is a hole.
    assert!(body.contains("&9, &env"), "{src}");
    assert!(body.contains("(&5, todo!("), "{src}");
}

/// Issue #68: aqua-rewards writes a reward page from a helper five calls
/// deep, in a loop of its caller. The helper stores the key's variant in
/// its frame, copies the key with a routine that switches on the variant,
/// and builds the storage key from the copy. At that depth the copy was a
/// call the lift did not follow, which left the frame unknown, and the
/// page was written and read under a hole.
///
/// Every page is now stored and read under its named key, and looked up
/// in the cache under it; the variable that holds the key and then the
/// page is read as the key while it holds it.
#[test]
fn aqua_rewards_writes_a_reward_page_under_its_key() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    cov_mark::check!(constant_switch_on_the_tag_its_caller_stored);
    cov_mark::check!(word_copy_logs_the_low_slot_at_its_width);
    cov_mark::check!(key_read_where_its_variable_held_it);
    cov_mark::check!(unread_element_read_still_traps);
    cov_mark::check!(key_of_a_map_made_with_its_entries_is_a_val);
    let src = decompile(wasm).expect("decompile");
    let tight: String = src.split_whitespace().collect();
    // No page is written or read under a hole.
    for lost in [
        r#".persistent().set::<soroban_sdk::Val,_>(todo!("unknownvalue")"#,
        r#".persistent().get::<soroban_sdk::Val,Val>(todo!("unknownvalue")"#,
        r#".persistent().has(todo!("unknownvalue")"#,
    ] {
        assert!(!tight.contains(lost), "`{lost}` in:\n{src}");
    }
    let body: String = fn_body_squashed(&src, "adjust_total_accumulated_reward")
        .split_whitespace()
        .collect();
    let key = r#"vec![&env,Symbol::new(&env,"RewardInvDataV2"),todo!("unknownvalue"),todo!("unknownvalue"),]"#;
    for call in [
        format!(".contains_key({key})"),
        format!(".persistent().has(&{key})"),
        format!(".persistent().set(&{key},"),
    ] {
        assert!(body.contains(&call), "no `{call}` in:\n{body}");
    }
    // The cached page is read, where it is there, though nothing reads it.
    assert!(
        body.contains(".get_unchecked(IntoVal::<_,Val>::into_val(&vec![&env,"),
        "{body}"
    );
    // The variable is not asked for as its own key.
    assert!(!tight.contains(".contains_key(var_"), "{src}");
}

/// Issue #68: aqua-rewards reads a page of its reward history under
/// `RewardInvDataV2(pow, page)`: it tests the key with `has`, reads it with
/// `get`, extends it, and writes the page back, all through one helper that
/// keeps the key in a local an earlier `if` had merged. The two integers
/// come out of loops the lift loses, so they are holes; the variant is
/// proven whatever they are. Before, the whole key was a hole, or the
/// merged variable (the page found in the cache) was passed as its own key.
#[test]
fn aqua_rewards_reads_a_reward_page_under_the_key_it_tests() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    cov_mark::check!(key_list_keying_a_collection_is_a_val);
    cov_mark::check!(key_list_keying_a_collection_of_other_keys_is_a_hole);
    cov_mark::check!(read_into_a_name_nothing_reads_is_a_statement);
    let src = decompile(wasm).expect("decompile");
    let tight = |name: &str| -> String {
        fn_body_squashed(&src, name)
            .split_whitespace()
            .collect::<String>()
    };
    let body = tight("get_total_configured_reward");
    let key = r#"&vec![&env,Symbol::new(&env,"RewardInvDataV2"),todo!("unknownvalue"),todo!("unknownvalue"),]"#;
    for call in [
        format!(".persistent().has({key})"),
        format!(".persistent().get::<_,Val>({key}).unwrap()"),
        format!(".persistent().extend_ttl({key},"),
        format!(".persistent().set({key},"),
    ] {
        assert!(body.contains(&call), "no `{call}` in:\n{body}");
    }
    // The page is kept in a cache under the same key, one `Val` there.
    assert!(
        body.contains(
            r#".set(IntoVal::<_,Val>::into_val(&vec![&env,IntoVal::<_,Val>::into_val(&(Symbol::new(&env,"RewardInvDataV2")),&env),"#
        ),
        "{body}"
    );
    // No read is keyed by the variable the local was merged into.
    assert!(!src.contains(".get::<_, Val>(&var_"), "{src}");
    // `get_rewards_info` builds its `Map<Symbol, i128>` result next to the
    // cache, and the lift takes one map for the other: the key list keys
    // no map of symbols.
    let info = tight("get_rewards_info");
    assert!(info.contains(r#"map.set(symbol_short!("tps"),"#), "{info}");
    assert!(
        !info.contains(".set(IntoVal::<_,Val>::into_val(&vec!["),
        "{info}"
    );
}

/// Issue #68: the Blend pool keys a reserve's emission data by an index the
/// lift loses. The key is `EmisData` around the hole, not a hole.
#[test]
fn blend_pool_names_the_emission_key_around_its_index() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    cov_mark::check!(frame_descriptor_key_integer_part_unknown);
    let src = decompile(wasm).expect("decompile");
    let tight: String = src.split_whitespace().collect();
    let key = r#"&PoolDataKey::EmisData(todo!("unknownvalue"))"#;
    assert!(
        tight.contains(&format!(".persistent().has({key})")),
        "{src}"
    );
    assert!(
        tight.contains(&format!(".persistent().extend_ttl({key},")),
        "{src}"
    );
}

/// Issue #68: a binding read by the `let` that takes its name again was
/// dropped as unread, and the read left a hole. aqua-rewards'
/// `get_total_configured_reward` reads the reward config's expiry and
/// then clamps it: `let mut t = config.expired_at; if now < t { t = .. }`.
#[test]
fn aqua_rewards_reads_the_expiry_it_clamps() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let src = soroban_ret::decompile(wasm).expect("decompile");
    let body = fn_body_squashed(&src, "get_total_configured_reward");
    assert!(
        body.contains(
            "let mut expired_at = pool_reward_config.expired_at; \
             if env.ledger().timestamp() < expired_at {"
        ),
        "{body}"
    );
}

/// fxdao-oracle's `price` counts a customer's request: the stored quota's
/// `current`, read once more where it is stored, plus one (a hole before).
#[test]
fn fxdao_oracle_counts_the_request_it_serves() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/fxdao-oracle-CB5OTV4G.wasm");
    let src = soroban_ret::decompile(wasm).expect("decompile");
    let body = fn_body_squashed(&src, "price");
    assert!(
        body.contains(
            "&CustomerQuota { current: env .storage() .temporary() \
             .get::<_, CustomerQuota>(&CustomersKeys::Quota(caller.clone())) \
             .unwrap() .current + 1,"
        ),
        "{body}"
    );
}

/// Issue #68: a storage key whose payload is a struct. Blend's pool keys
/// an auction by `PoolDataKey::Auction(AuctionKey { auct_type, user })`:
/// the caller stores the variant and the two fields in a key record, and
/// the encoder builds the struct with `map_new_from_linear_memory` over
/// the field names in static data. The key evaluator did not follow that
/// call, so every auction was tested, read and removed under a hole.
///
/// The struct is the one declared struct with exactly those field names,
/// each field the part the record holds.
#[test]
fn a_key_with_a_struct_payload_is_written_as_its_struct() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm");
    cov_mark::check!(dk_struct_built_from_linear_memory);
    cov_mark::check!(frame_descriptor_key_struct_part);
    let src = decompile(wasm).expect("decompile");
    let body: String = fn_body_squashed(&src, "del_auction")
        .split_whitespace()
        .collect();
    let key = "&PoolDataKey::Auction(AuctionKey{auct_type:auction_typeasu32,user:user.clone(),})";
    for call in [
        format!(".temporary().has({key})"),
        format!(".temporary().remove({key})"),
    ] {
        assert!(body.contains(&call), "no `{call}` in:\n{body}");
    }
    assert!(
        !body.contains(r#".temporary().has::<soroban_sdk::Val>(todo!("unknownvalue"))"#),
        "{body}"
    );
    // A constant the caller stores is the field's value: a user's own
    // liquidation is auction type 0.
    let body: String = fn_body_squashed(&src, "submit")
        .split_whitespace()
        .collect();
    assert!(
        body.contains(
            ".temporary().has(&PoolDataKey::Auction(AuctionKey{auct_type:0,user:from.clone(),}))"
        ),
        "{body}"
    );
}

/// Issue #68: blend-backstop keys a user's balance and emissions by
/// `PoolUserKey { pool, user }`. In `deposit` both are the parameters. In
/// `claim` the pool is the element of the list a loop walks; the walk
/// last saw that slot hold the high half of a token amount, which is no
/// `Val`, so the field is a hole and not that amount.
///
/// With every persistent write keyed, the list `drop` reads is typed by
/// its write, and the pair pushed onto it is written as the tuple it is.
#[test]
fn blend_backstop_keys_balances_by_pool_and_user() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/blend-backstop-CAQQR5SW.wasm");
    cov_mark::check!(key_part_that_is_half_an_integer_is_unknown);
    cov_mark::check!(tuple_pushed_to_a_typed_list);
    let src = decompile(wasm).expect("decompile");
    let tight: String = src.split_whitespace().collect();
    for lost in [
        r#".persistent().set::<soroban_sdk::Val,_>(todo!("unknownvalue")"#,
        r#".persistent().get::<soroban_sdk::Val,Val>(todo!("unknownvalue")"#,
        r#".persistent().has::<soroban_sdk::Val>(todo!("unknownvalue")"#,
    ] {
        assert!(!tight.contains(lost), "`{lost}` in:\n{src}");
    }
    let body: String = fn_body_squashed(&src, "deposit")
        .split_whitespace()
        .collect();
    let pair = "(PoolUserKey{pool:pool_address.clone(),user:from.clone(),})";
    for call in [
        format!(".persistent().has(&BackstopDataKey::UserBalance{pair})"),
        format!(".persistent().has(&BackstopDataKey::UEmisData{pair})"),
        format!("&BackstopDataKey::UEmisData{pair},todo!(\"unknownvalue\"),"),
    ] {
        assert!(body.contains(&call), "no `{call}` in:\n{body}");
    }
    let body: String = fn_body_squashed(&src, "claim").split_whitespace().collect();
    assert!(
        body.contains(
            r#"&BackstopDataKey::UEmisData(PoolUserKey{pool:todo!("unknownvalue"),user:from.clone(),})"#
        ),
        "{body}"
    );
    assert!(
        !body.contains("pool:dep_tokn_amt_in_get_lp_tokns_out"),
        "{body}"
    );
    let body: String = fn_body_squashed(&src, "drop").split_whitespace().collect();
    assert!(
        body.contains(
            r#".get::<_,Vec<(Address,i128)>>(&symbol_short!("DropList")).unwrap().push_back((env.current_contract_address(),"#
        ),
        "{body}"
    );
}

/// Issue #68: two more contracts key by a struct. fxdao's vault read its
/// index under the bare symbol `VaultIndex`, a key the contract never
/// uses; comet's token read its allowance under a hole.
#[test]
fn struct_keys_in_fxdao_vault_and_comet() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/fxdao-vault-CCUN4RXU.wasm");
    let src = decompile(wasm).expect("decompile");
    let tight: String = src.split_whitespace().collect();
    assert!(
        tight.contains(
            "&VaultsDataKeys::VaultIndex(VaultIndexKey{denomination,user:vault_key.account,})"
        ),
        "{src}"
    );
    assert!(
        !tight.contains(r#"(&Symbol::new(&env,"VaultIndex"))"#),
        "{src}"
    );

    let wasm = include_bytes!("../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm");
    let src = decompile(wasm).expect("decompile");
    let body: String = fn_body_squashed(&src, "allowance")
        .split_whitespace()
        .collect();
    assert!(
        body.contains(
            ".temporary().get::<_,Val>(&DataKeyToken::Allowance(AllowanceDataKey{from:from.clone(),spender:spender.clone(),}))"
        ),
        "{body}"
    );
}

/// Issue #68: comet's token reads an allowance as `if !has(k) { 0 } else {
/// get(k) }`. The lift drops that `if` (nothing of its arms is kept, and
/// the arm's branch out reads as a no-op), so the read after it ran for a
/// missing key too: `get(k).unwrap()` trapped for an owner who never
/// approved anyone, where the contract answers 0. With the key a hole the
/// hole hid it; with the key recovered, the missing key is the hole.
#[test]
fn a_read_after_a_dropped_test_of_its_key_has_a_hole_for_a_missing_key() {
    let wasm = include_bytes!("../../../benchmark-data/mainnet/comet-blnd-usdc-amm-CAS3FL6T.wasm");
    let src = decompile(wasm).expect("decompile");
    let key =
        "&DataKeyToken::Allowance(AllowanceDataKey{from:from.clone(),spender:spender.clone(),})";
    for name in ["allowance", "burn_from", "transfer_from"] {
        let body: String = fn_body_squashed(&src, name).split_whitespace().collect();
        assert!(
            body.contains(&format!(
                r#"if!env.storage().temporary().has({key}){{returntodo!("unknownvalue");}}"#
            )),
            "{name}: {body}"
        );
        // Right before the read it stands for.
        let read = format!(
            r#"returntodo!("unknownvalue");}}env.storage().temporary().get::<_,Val>({key}).unwrap();"#
        );
        let bound = format!(
            r#"returntodo!("unknownvalue");}}letallowance=env.storage().temporary().get::<_,Val>({key}).unwrap();"#
        );
        assert!(
            body.contains(&read) || body.contains(&bound),
            "{name}: {body}"
        );
    }

    // aqua-rewards reads a user's reward data the same way, and its boost
    // token as an `Option` it then tests: no hole is added there.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/aqua-rewards-CCY2PXGM.wasm");
    let src = decompile(wasm).expect("decompile");
    let tight: String = src.split_whitespace().collect();
    let user_data = r#"has(&vec![&env,IntoVal::<_,Val>::into_val(&(Symbol::new(&env,"UserRewardData")),&env),IntoVal::<_,Val>::into_val(&(user),&env),]){returntodo!("unknownvalue");}env.storage().persistent().get::<_,Val>(&vec![&env,IntoVal::<_,Val>::into_val(&(Symbol::new(&env,"UserRewardData")),&env),IntoVal::<_,Val>::into_val(&(user),&env),]).unwrap()"#;
    assert_eq!(tight.matches(user_data).count(), 9, "{src}");
    assert!(
        !tight.contains(r#"Symbol::new(&env,"RewardBoostToken")]){returntodo!"#),
        "{src}"
    );
    assert!(
        tight.contains(r#"letreward_boost_token=env.storage().instance().get::<_,Address>(&vec![&env,Symbol::new(&env,"RewardBoostToken")]);ifreward_boost_token.is_some(){"#),
        "{src}"
    );

    // A read behind a test that traps keeps its `unwrap` and gets no hole:
    // band's admin check is `if !has(Admin) { trap }`.
    let wasm = include_bytes!("../../../benchmark-data/mainnet/band-protocol-CCQXWMZV.wasm");
    let src = decompile(wasm).expect("decompile");
    let body: String = fn_body_squashed(&src, "upgrade")
        .split_whitespace()
        .collect();
    assert!(
        body.starts_with(
            "{env.storage().instance().get::<_,Address>(&DataKey::Admin).unwrap().require_auth();"
        ),
        "{body}"
    );
}

/// Issue #68, PR #301 review: a struct key with a constant `i128` field.
/// The SDK stores the small `Val` `7 << 8 | 11` in the key's record, and
/// the key came out as `AmtKey { amt: 1803, .. }`, which names another
/// storage entry.
#[test]
fn a_constant_i128_field_of_a_struct_key_is_its_value() {
    let wasm = include_bytes!("../../../tests/fixtures/sdk30_1/test_struct_key.wasm");
    let src = decompile(wasm).expect("decompile");
    let body: String = fn_body_squashed(&src, "has_seven")
        .split_whitespace()
        .collect();
    assert_eq!(
        body, "{env.storage().temporary().has(&K::Amt(AmtKey{amt:7,user}))}",
        "{src}"
    );
    assert!(!src.contains("1803"), "{src}");
    // The key built for each element of a list names its variant; the
    // struct is a hole there, and never the first pass's element.
    let body: String = fn_body_squashed(&src, "sweep").split_whitespace().collect();
    assert!(
        body.contains(r#".remove(&K::Allow(todo!("unknownvalue")));"#),
        "{src}"
    );
    assert!(!body.contains("AllowKey{from:all.get"), "{src}");
}

/// Issue #68: each Blend pool reads a reserve as `extend_ttl(&key, ..);
/// get(&key)`, and the `extend_ttl` is two helpers that only hand the key's
/// address on. Six calls deep, in the loop over a request's reserves, the
/// first of them was not followed: its `extend_ttl` was missing from the
/// output, and the key's record counted as overwritten, so the read after
/// it had no key at all.
#[test]
fn a_blend_pool_reserve_read_six_calls_deep_keeps_its_key() {
    for wasm in [
        &include_bytes!("../../../benchmark-data/mainnet/blend-fixed-pool-CAJJZSGM.wasm")[..],
        &include_bytes!("../../../benchmark-data/mainnet/blend-yieldblox-pool-CCCCIQSD.wasm")[..],
    ] {
        let src = decompile(wasm).expect("decompile");
        let tight: String = src.split_whitespace().collect();
        // No read or test is left without a key.
        for call in ["get", "has"] {
            assert!(
                !tight.contains(&format!(".persistent().{call}::<soroban_sdk::Val")),
                "{call}: {src}"
            );
        }
        let body: String = fn_body_squashed(&src, "submit")
            .split_whitespace()
            .collect();
        for variant in ["ResConfig", "ResData"] {
            let key = format!(r#"&PoolDataKey::{variant}(todo!("unknownvalue"))"#);
            let extend = format!(".persistent().extend_ttl({key},777600,794880,);");
            let read = format!(".persistent().get::<_,Val>({key})");
            let at = body
                .find(&extend)
                .unwrap_or_else(|| panic!("{variant}: {src}"));
            assert!(body[at..].contains(&read), "{variant}: {src}");
        }
    }
}

/// Issue #68: a helper that only hands its arguments on is followed past
/// the depth limit only where it returns nothing. In this build the
/// `i128` argument's encode sits six calls deep behind helpers that return
/// a value; following those wrote the store's value as the result of the
/// call before it (`set(&f, &sequence)` for `set(&f, &a)`). The value is a
/// hole.
#[test]
fn a_value_six_calls_deep_is_a_hole_not_the_call_before_it() {
    let wasm = include_bytes!("../../../tests/fixtures/sdk30_1/test_deep_store.wasm");
    let src = decompile(wasm).expect("decompile");
    for f in ["h1", "h2", "h3"] {
        let body: String = fn_body_squashed(&src, f).split_whitespace().collect();
        assert!(
            body.ends_with(
                r#".persistent().set::<_,soroban_sdk::Val>(&f,todo!("unknownvalue"));}"#
            ),
            "{f}: {src}"
        );
        assert!(!body.contains("let"), "{f}: {src}");
    }
}
