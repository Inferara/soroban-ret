//! Correctness-guard pass — a final safety net that replaces *provably-broken*
//! IR with honest, compiling output rather than emitting plausible-but-wrong
//! Rust. It encodes the project's prime rule: **a wrong recovery is worse than a
//! `todo!()`**.
//!
//! The mainnet corpus exposed that "restoration %" is correctness-blind — a
//! contract can score 100% yet not compile, because deep loop/control-flow
//! losses leave the lifter emitting constructs that *look* like code but are
//! actually broken (a `break` with no enclosing loop, a field access on an
//! `Error` sentinel, …). This pass turns those into output that at least
//! compiles and does not mislead.
//!
//! It runs **last** — after the optimizer fixpoint and `recover_for_loops` — so
//! it sees the final IR shape. Every detector is deliberately conservative: it
//! fires only on shapes a correctly-lifted body can never contain, so it is a
//! strict no-op on the clean fixtures (guarded by the snapshot + compile-back
//! gates).

use std::collections::{HashMap, HashSet};

use stellar_xdr::ScSpecTypeDef;

use super::high_level_ir::FnParam;
use super::soroban_ir::{MatchArm, MatchPattern, SorobanExpr, SorobanStmt, StorageType};
use crate::spec::registry::TypeRegistry;

/// Guard a single function body. Order is irrelevant — the detectors target
/// disjoint shapes — but expression husking runs first so a later statement
/// walker never re-inspects a subtree we already neutralised.
pub fn guard_broken_constructs(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let stmts = map_exprs_in_stmts(stmts, &hole_enum_decode_marks);
    let stmts = husk_integer_conditions(stmts);
    let stmts = husk_error_sentinel_access(stmts);
    let stmts = drop_breaks_outside_loops(stmts, false);
    declare_undeclared_assignments(stmts)
}

/// A decoded enum argument's discriminant or payload marker (see
/// `LiftContext::try_absorb_enum_param_decode`) that reached the output other
/// than through the union's encoder: a hole — the lifter does not model the
/// argument's parts apart from the argument (issue #73).
fn hole_enum_decode_marks(e: SorobanExpr) -> SorobanExpr {
    use crate::pattern::lifter::{ENUM_DISC_MARK, ENUM_PAYLOAD_MARK};
    match e {
        SorobanExpr::MethodCall { ref method, .. }
            if method == ENUM_DISC_MARK || method == ENUM_PAYLOAD_MARK =>
        {
            SorobanExpr::UnknownVal
        }
        other => map_subexprs(other, &hole_enum_decode_marks),
    }
}

// ---------------------------------------------------------------------------
// Detector 0: an `if` on an integer constant (rustc E0308, issue #73).
// ---------------------------------------------------------------------------
//
// A Rust `if` needs a `bool`. A condition built only from integer literals
// (`!0`, `4294967296 - 1`) is no condition the contract wrote: it is where the
// lifter lost the value the branch tested and kept a placeholder — aqua-amm's
// role checks read `if !0 { panic_with_error!(BadRoleUsage) }`, which, read
// as a constant, would make every call fail. A constant `bool` condition is
// folded long before this pass, so what is left here is a lost value: the
// honest render is a hole, `if todo!() { .. }`, never a guessed constant.
// A `!`-rooted condition (`todo!() < 4294967296`, see
// `SorobanExpr::is_never_rooted`) collapses to that hole too: it panics
// before it is tested, so the collapse is exact.

fn husk_integer_conditions(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                // A `!`-rooted condition (`todo!() < 4294967296`) panics
                // before it is tested: it IS `todo!()`, and only that form
                // type-checks (`()` cannot be compared with an integer).
                condition: if is_integer_constant(&condition) || condition.is_never_rooted() {
                    SorobanExpr::UnknownVal
                } else {
                    hole_constant_compares(condition)
                },
                then_body: husk_integer_conditions(then_body),
                else_body: husk_integer_conditions(else_body),
            },
            // A match on a `!`-rooted scrutinee panics before any arm is
            // tested, so which arm runs is the hole's: `match todo!() { p =>
            // a, _ => b }` IS `if todo!() { a } else { b }`. Kept a match, it
            // renders `if todo!() == p` (`()` cannot be compared with `p`),
            // and `p` is a guess where the lift named the arm's constant
            // (aqua's role checks matched a lost role against
            // `DataKey::TokenA`, issue #66).
            SorobanStmt::Match {
                scrutinee,
                mut arms,
            } if scrutinee.is_never_rooted()
                    && arms.len() == 2
                    && !matches!(arms[0].pattern, MatchPattern::Wildcard)
                    // A binding the arm reads would be left undeclared.
                    && !matches!(&arms[0].pattern,
                        MatchPattern::EnumVariant { bindings, .. } if !bindings.is_empty())
                    && matches!(arms[1].pattern, MatchPattern::Wildcard) =>
            {
                cov_mark::hit!(never_rooted_match_is_a_hole_condition);
                let else_body = arms.pop().map(|a| a.body).unwrap_or_default();
                let then_body = arms.pop().map(|a| a.body).unwrap_or_default();
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: husk_integer_conditions(then_body),
                    else_body: husk_integer_conditions(else_body),
                }
            }
            // The same with one arm and no other: `if todo!() == p { a }`
            // is `if todo!() { a }` (aqua's router tested a lost pool count
            // against `LiquidityPoolType::StableSwap`, issue #68).
            SorobanStmt::Match {
                scrutinee,
                mut arms,
            } if scrutinee.is_never_rooted()
                && arms.len() == 1
                && match &arms[0].pattern {
                    MatchPattern::Wildcard => false,
                    MatchPattern::EnumVariant { bindings, .. } => bindings.is_empty(),
                    _ => true,
                } =>
            {
                cov_mark::hit!(never_rooted_one_arm_match_is_a_hole_condition);
                let then_body = arms.pop().map(|a| a.body).unwrap_or_default();
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: husk_integer_conditions(then_body),
                    else_body: Vec::new(),
                }
            }
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: husk_integer_conditions(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: husk_integer_conditions(body),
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
                body: husk_integer_conditions(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(husk_integer_conditions(body)),
            other => other,
        })
        .collect()
}

/// A comparison of two integer constants in a condition (`if 0 != 5`) is a
/// hole (issue #80). Like an integer condition, it is no test the contract
/// wrote: a constant `bool` is folded before this pass, so a compare that is
/// still here stands where the lift lost an operand. In the corpus each one
/// reads a decode status at a frame slot's value from before the helper that
/// writes it ran (aqua's `if 0 != 5 { .. }` role and key decodes). Read as a
/// constant it decides the branch for every call, with no `todo!()` showing.
fn hole_constant_compares(e: SorobanExpr) -> SorobanExpr {
    use SorobanExpr as E;
    match e {
        E::Eq(ref a, ref b)
        | E::Ne(ref a, ref b)
        | E::Lt(ref a, ref b)
        | E::Le(ref a, ref b)
        | E::Gt(ref a, ref b)
        | E::Ge(ref a, ref b)
            if is_integer_constant(a) && is_integer_constant(b) =>
        {
            cov_mark::hit!(constant_compare_condition_holed);
            E::UnknownVal
        }
        other => map_subexprs(other, &hole_constant_compares),
    }
}

/// An integer literal, or `!`/arithmetic over integer literals only.
fn is_integer_constant(e: &SorobanExpr) -> bool {
    use SorobanExpr as E;
    match e {
        E::U32Literal(_)
        | E::I32Literal(_)
        | E::U64Literal(_)
        | E::I64Literal(_)
        | E::U128Literal(_)
        | E::I128Literal(_) => true,
        E::Not(a) => is_integer_constant(a),
        E::Add(a, b) | E::Sub(a, b) | E::Mul(a, b) | E::Div(a, b) | E::Rem(a, b) | E::Shl(a, b) => {
            is_integer_constant(a) && is_integer_constant(b)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Detector 1: `break` / `continue` with no enclosing loop (rustc E0268).
// ---------------------------------------------------------------------------
//
// Structurization occasionally emits a `Break`/`Continue` outside any loop when
// it fails to reconstruct the loop it belonged to. Such a statement cannot
// compile, so there is no correct runtime behaviour to preserve — dropping it
// strictly helps. Loop nesting is tracked through `Loop`/`For` only (matching
// codegen, where only those introduce a `loop {}` / `for {}` scope); `If`,
// `Match` and `Block` propagate the enclosing loop context unchanged.

fn drop_breaks_outside_loops(stmts: Vec<SorobanStmt>, in_loop: bool) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .filter_map(|stmt| match stmt {
            SorobanStmt::Break | SorobanStmt::Continue if !in_loop => None,
            SorobanStmt::Loop { body } => Some(SorobanStmt::Loop {
                body: drop_breaks_outside_loops(body, true),
            }),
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
                body: drop_breaks_outside_loops(body, true),
            }),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => Some(SorobanStmt::If {
                condition,
                then_body: drop_breaks_outside_loops(then_body, in_loop),
                else_body: drop_breaks_outside_loops(else_body, in_loop),
            }),
            SorobanStmt::Match { scrutinee, arms } => Some(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: drop_breaks_outside_loops(a.body, in_loop),
                    })
                    .collect(),
            }),
            SorobanStmt::Block(body) => {
                Some(SorobanStmt::Block(drop_breaks_outside_loops(body, in_loop)))
            }
            other => Some(other),
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Detector 2: field / method access on an `Error` or `panic!` sentinel.
// ---------------------------------------------------------------------------
//
// `soroban_sdk::Error::from_contract_error(8).request_id` (band-protocol
// `relay`) is the lifter mis-attributing a struct field access to an error
// value: `Error` has no user fields, so it is provably garbage (rustc E0609 /
// E0599). The whole access reduces to an honest `todo!("unknown value")`
// (`UnknownVal`) — the value behind it was lost, and the access was never
// valid.

fn husk_error_sentinel_access(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    map_exprs_in_stmts(stmts, &husk_error_access_expr)
}

/// Post-order rewrite of one expression: recurse into children first (so a
/// nested error access is neutralised before its parent is inspected), then
/// collapse a field/method access *on* an error sentinel to `UnknownVal`.
fn husk_error_access_expr(expr: SorobanExpr) -> SorobanExpr {
    match expr {
        SorobanExpr::FieldAccess { object, field } => {
            let object = husk_error_access_expr(*object);
            if is_error_sentinel(&object) {
                SorobanExpr::UnknownVal
            } else {
                SorobanExpr::FieldAccess {
                    object: Box::new(object),
                    field,
                }
            }
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => {
            let object = husk_error_access_expr(*object);
            if is_error_sentinel(&object) {
                SorobanExpr::UnknownVal
            } else {
                SorobanExpr::MethodCall {
                    object: Box::new(object),
                    method,
                    args: args.into_iter().map(husk_error_access_expr).collect(),
                }
            }
        }
        other => map_subexprs(other, &husk_error_access_expr),
    }
}

/// An expression that denotes a Soroban `Error` value (or a `panic!` husk) —
/// nothing in user code reads a field or calls a method on one.
fn is_error_sentinel(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::ContractError { .. }
            | SorobanExpr::ErrorFromCode(_)
            | SorobanExpr::PanicWithError(_)
            | SorobanExpr::Panic
    )
}

// ---------------------------------------------------------------------------
// Detector 3: assignment to a never-declared variable (rustc E0425).
// ---------------------------------------------------------------------------
//
// Lost loop/branch dataflow leaves the lifter emitting `var_11 = expr;` with no
// preceding `let` (the declaration lived in a region that failed to lift), so
// the variable is undeclared at its use site. Turn the *first* assignment to
// such a variable into its declaration (`let mut var_11 = expr;`) — the value
// the original initialised it with is what we have, and every later assignment
// to the same name then resolves against this binding.
//
// Conservative on two axes so it is a no-op on correctly-lifted bodies: it only
// touches names that are *never* introduced by any `let` in the whole function
// (so loop-carried `let x; … x = …` accumulators are untouched), and only the
// first textual occurrence (later ones stay `Assign`). Cross-scope cases (first
// assignment nested inside a branch, used outside) are left as-is — best effort,
// never wrong.

fn declare_undeclared_assignments(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut declared = HashSet::new();
    collect_let_names(&stmts, &mut declared);
    let mut seen = HashSet::new();
    declare_first_assign(stmts, &declared, &mut seen)
}

/// Collect every name a binding construct introduces — `let`, the `for` loop
/// variable, and match-arm pattern bindings. A name in this set is in scope by
/// some other means, so an `Assign` to it must stay an `Assign` (promoting it
/// would shadow the real binding and change behaviour).
fn collect_let_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, .. } => {
                out.insert(name.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_let_names(then_body, out);
                collect_let_names(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    if let super::soroban_ir::MatchPattern::EnumVariant { bindings, .. } =
                        &a.pattern
                    {
                        out.extend(bindings.iter().cloned());
                    }
                    collect_let_names(&a.body, out);
                }
            }
            SorobanStmt::For { var, body, .. } => {
                out.insert(var.clone());
                collect_let_names(body, out);
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => collect_let_names(body, out),
            _ => {}
        }
    }
}

/// Walk in document order converting the first `Assign` to an undeclared name
/// into `Let { mutable: true }`. `seen` is threaded mutably through *sequential*
/// statements in one list (so only the first occurrence is promoted), but each
/// nested scope — `if`/`else` branches, match arms, loop/block bodies — recurses
/// on a **clone**: those are independent execution paths, and a `let` introduced
/// inside one does not declare the name in a sibling branch or the enclosing
/// scope. Sharing `seen` across them would wrongly suppress promotion of the
/// same undeclared assignment in the `else` branch / next arm (it would stay an
/// `Assign`, i.e. an E0425 error in that path).
fn declare_first_assign(
    stmts: Vec<SorobanStmt>,
    declared: &HashSet<String>,
    seen: &mut HashSet<String>,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Assign { target, value }
                if !declared.contains(&target) && !seen.contains(&target) =>
            {
                seen.insert(target.clone());
                SorobanStmt::Let {
                    name: target,
                    mutable: true,
                    value,
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: declare_first_assign(then_body, declared, &mut seen.clone()),
                else_body: declare_first_assign(else_body, declared, &mut seen.clone()),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: declare_first_assign(a.body, declared, &mut seen.clone()),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: declare_first_assign(body, declared, &mut seen.clone()),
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
                body: declare_first_assign(body, declared, &mut seen.clone()),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(declare_first_assign(body, declared, &mut seen.clone()))
            }
            other => other,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Pass: annotate un-inferable storage gets with an explicit value type.
// ---------------------------------------------------------------------------
//
// `env.storage().<area>().get(&key)` is generic over its value type
// `V: TryFromVal<Env, Val>`. When the result flows into a typed context (a
// typed `let`, a typed return, a typed argument) rustc infers `V`. But the
// corpus leaves many gets whose result is *discarded* (`get(&k).unwrap();`) or
// bound to an *unused* local — there `V` is unconstrained and the code does not
// compile (E0282/E0284, with the `TryFromVal` chain surfacing as E0277).
//
// We supply the type by wrapping the get in `CastAs { .., T }`, which codegen
// lowers to a `get::<_, T>(&key)` turbofish (see `generate_expr`'s
// `CastAs { StorageGet, T }` arm). This is a pure type annotation — it changes
// no runtime value, only makes the (failed) inference explicit. Two cases:
//
//   1. **`Address`** when the get's value is `require_auth()`-ed
//      (`RequireAuth(StorageGet)` — the admin-gate idiom
//      `get(&admin).unwrap().require_auth()`). `require_auth` is an `Address`
//      method, so the value is *provably* an `Address` — `Val` would be wrong
//      (no such method). This is consumer-driven type recovery, not a guess.
//   2. **`Val`** for a get whose result is otherwise unused: the untyped host
//      value is exactly what the lifter could not narrow. Applied to a
//      *discarded* `Expr(StorageGet)` (one not in tail/return position — its
//      value is thrown away) or a `Let { value: StorageGet }` whose binding is
//      *never referenced*. A value-returning tail get, a typed `let`, or any
//      used binding is left to inference (the 38 compile-back fixtures rely on
//      it), so the pass is a no-op on correctly-lifted bodies.

/// Annotate un-inferable storage gets with a concrete value type.
/// `body_supplies_tail` is whether the function's body itself supplies the
/// inferable return value: true only when the function returns a value AND
/// codegen does **not** synthesize the tail (`Ok(())` / `todo!()`). When false,
/// no `Expr(StorageGet)` is ever the return — including a trailing get in a
/// `Result<(), E>` function whose `Ok(())` is codegen-synthesized — so all are
/// discarded and get the `Val` turbofish (see
/// [`crate::codegen::module::codegen_synthesizes_tail`]).
pub fn annotate_uninferable_gets(
    stmts: Vec<SorobanStmt>,
    body_supplies_tail: bool,
) -> Vec<SorobanStmt> {
    // Address-from-require_auth first, so the Val pass below skips a get already
    // wrapped as an auth target (it is no longer a bare `StorageGet`).
    let stmts = annotate_auth_target_gets(stmts);
    let stmts = map_exprs_in_stmts(stmts, &annotate_presence_only_gets);
    let used = collect_value_used_names(&stmts, body_supplies_tail);
    // An assigned get is left alone when its variable's value is used, or
    // when the variable is declared from, or assigned, anything but a hole
    // or a get: its type is fixed elsewhere, or may clash with `Val`.
    let mut assign_kept = used.clone();
    collect_non_get_typed_names(&stmts, &mut assign_kept);
    let stmts = annotate_shadowed_dead_gets(stmts);
    let stmts = annotate_hole_filled_collection_gets(stmts);
    let stmts = annotate_passed_along_gets(stmts);
    let stmts = annotate_published_list_gets(stmts);
    let stmts = map_exprs_in_stmts(stmts, &annotate_gets_in_place);
    annotate_gets(stmts, body_supplies_tail, &used, &assign_kept)
}

/// An untyped read written where it is used, in a place that fixes its type
/// (E0283, issue #66: aqua's `apply_upgrade`): a contract's code is installed
/// or deployed by a hash, a `BytesN<32>`; a value stored again or published
/// as an event's data is any `Val`; only a `Vec` is pushed to (blend-backstop's
/// `DropList`), its elements typed by what is pushed.
fn annotate_gets_in_place(e: SorobanExpr) -> SorobanExpr {
    let typed = |e: SorobanExpr, ty: &str| {
        if is_bare_unwrapped_get(&e) {
            cov_mark::hit!(get_annotated_by_its_place);
            annotate_with(e, ty)
        } else {
            e
        }
    };
    match map_subexprs(e, &annotate_gets_in_place) {
        SorobanExpr::MethodCall {
            object,
            method,
            mut args,
        } if matches!(
            (method.as_str(), args.len()),
            ("update_current_contract_wasm", 1) | ("deploy_v2", 2)
        ) =>
        {
            args[0] = if args[0].is_never_rooted() {
                // A lost hash gives `deploy_v2` nothing to infer from (E0277).
                annotate_with(SorobanExpr::UnknownVal, "BytesN<32>")
            } else {
                typed(args[0].clone(), "BytesN<32>")
            };
            // The constructor's arguments are written as the `Val`s the
            // host reads: a read among them has no other type (E0283, PR
            // #293 review).
            if method == "deploy_v2"
                && let Some(SorobanExpr::VecConstruct(items)) = args.get_mut(1)
            {
                for item in items.iter_mut() {
                    *item = typed(std::mem::replace(item, SorobanExpr::UnknownVal), "Val");
                }
            }
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            }
        }
        // The deployer, and its salt.
        SorobanExpr::MethodCall {
            object,
            method,
            mut args,
        } if method == "with_address" && args.len() == 2 && args[1].is_never_rooted() => {
            args[1] = annotate_with(SorobanExpr::UnknownVal, "BytesN<32>");
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            }
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if matches!(method.as_str(), "push_back" | "push_front") && args.len() == 1 => {
            let ty = if args[0].is_never_rooted() {
                "Vec<Val>"
            } else {
                "Vec<_>"
            };
            SorobanExpr::MethodCall {
                object: Box::new(typed(*object, ty)),
                method,
                args,
            }
        }
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } => SorobanExpr::StorageSet {
            storage_type,
            key,
            value: Box::new(typed(*value, "Val")),
        },
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => SorobanExpr::PublishEvent {
            event_name,
            topics,
            data: Box::new(match *data {
                SorobanExpr::VecConstruct(items) if items.iter().all(is_bare_unwrapped_get) => {
                    SorobanExpr::VecConstruct(items.into_iter().map(|i| typed(i, "Val")).collect())
                }
                data => typed(data, "Val"),
            }),
        },
        // The items of a list written out as `Val`s
        // ([`val_lists_grown_by_pushes`]) likewise.
        SorobanExpr::CastAs { value, target_type }
            if target_type == "Vec<Val>" && matches!(*value, SorobanExpr::VecConstruct(_)) =>
        {
            let SorobanExpr::VecConstruct(items) = *value else {
                unreachable!("guarded by matches! on VecConstruct")
            };
            SorobanExpr::CastAs {
                value: Box::new(SorobanExpr::VecConstruct(
                    items.into_iter().map(|i| typed(i, "Val")).collect(),
                )),
                target_type,
            }
        }
        // An argument of a contract call is the `Val` the call passes: a
        // read made in place there has no other type (E0282, issue #68:
        // aqua's `apply_upgrade` passes the stored future wasm hash to its
        // share token's `upgrade`).
        SorobanExpr::InvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => SorobanExpr::InvokeContract {
            address,
            function,
            args: args.into_iter().map(|a| typed(a, "Val")).collect(),
            return_type,
            site,
        },
        SorobanExpr::TryInvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => SorobanExpr::TryInvokeContract {
            address,
            function,
            args: args.into_iter().map(|a| typed(a, "Val")).collect(),
            return_type,
            site,
        },
        other => other,
    }
}

/// A list written out, grown by pushes and then published as an event's
/// topics is a list of `Val`s: the host takes topics of any types, and the
/// contract pushes what it has (issue #68: aqua's `deposit` starts its
/// topics with the event's name and pushes the pool's two token addresses).
/// Written as `vec![&env, name]` the list would hold symbols only, and the
/// pushes would not compile (E0308). Its items, and each value pushed, are
/// written as the `Val` they are.
///
/// Only where every read of the list, from its `let` to the end of its
/// block or to the next `let` of its name, is such a push or an event's
/// whole topics, and nothing assigns it: any other reader may need the
/// items' own type.
pub fn val_lists_grown_by_pushes(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn is_push(method: &str, args: &[SorobanExpr]) -> bool {
        matches!(method, "push_back" | "push_front") && args.len() == 1
    }
    /// `e` without the reads of `name` this pass allows.
    fn neutral(e: SorobanExpr, name: &str) -> SorobanExpr {
        let is_it = |o: &SorobanExpr| var_name_of(o).as_deref() == Some(name);
        match map_subexprs(e, &|c| neutral(c, name)) {
            SorobanExpr::MethodCall {
                object,
                method,
                mut args,
            } if is_it(&object) && is_push(&method, &args) => args.swap_remove(0),
            SorobanExpr::PublishEvent {
                event_name: None,
                topics,
                data,
            } if matches!(topics.as_slice(), [t] if is_it(t)) => *data,
            other => other,
        }
    }
    fn assigns(stmts: &[SorobanStmt], name: &str) -> bool {
        stmts.iter().any(|s| match s {
            SorobanStmt::Assign { target, .. } => target == name,
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => assigns(then_body, name) || assigns(else_body, name),
            SorobanStmt::Match { arms, .. } => arms.iter().any(|a| assigns(&a.body, name)),
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => assigns(body, name),
            _ => false,
        })
    }
    fn pushes(stmts: &[SorobanStmt], name: &str) -> bool {
        let mut found = false;
        for_each_expr_in_stmts(stmts, &mut |e| {
            fn look(e: &SorobanExpr, name: &str, found: &mut bool) {
                if let SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } = e
                    && var_name_of(object).as_deref() == Some(name)
                    && is_push(method, args)
                {
                    *found = true;
                }
                for_each_subexpr(e, &mut |c| look(c, name, found));
            }
            look(e, name, &mut found)
        });
        found
    }
    fn as_vals(e: SorobanExpr, name: &str) -> SorobanExpr {
        match map_subexprs(e, &|c| as_vals(c, name)) {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if var_name_of(&object).as_deref() == Some(name) && is_push(&method, &args) => {
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args: args
                        .into_iter()
                        .map(|a| {
                            if a.is_never_rooted() {
                                return a;
                            }
                            let val = |value: SorobanExpr| SorobanExpr::CastAs {
                                value: Box::new(value),
                                target_type: "Val".into(),
                            };
                            // On a read, the cast is the read's own type.
                            // One with a default takes its type from the
                            // default, and `0` is no `Val` (E0308, PR #293
                            // review): the read keeps that type, an empty
                            // collection's being of `Val`s, and its result
                            // is converted.
                            match &a {
                                SorobanExpr::StorageGet {
                                    on_missing: Some(miss),
                                    ..
                                } if !miss.is_never_rooted()
                                    && !matches!(**miss, SorobanExpr::PanicWithError(_)) =>
                                {
                                    cov_mark::hit!(pushed_read_with_a_default_is_converted);
                                    let own = match &**miss {
                                        SorobanExpr::CollectionNew(c) if c == "Vec" => "Vec<Val>",
                                        SorobanExpr::CollectionNew(c) if c == "Map" => {
                                            "Map<Val, Val>"
                                        }
                                        _ => "_",
                                    };
                                    val(SorobanExpr::CastAs {
                                        value: Box::new(a),
                                        target_type: own.into(),
                                    })
                                }
                                _ => val(a),
                            }
                        })
                        .collect(),
                }
            }
            other => other,
        }
    }
    map_bodies(stmts, &|mut list| {
        let mut i = 0;
        while i < list.len() {
            let name = match &list[i] {
                SorobanStmt::Let {
                    name,
                    value: SorobanExpr::VecConstruct(items),
                    ..
                } if !items.is_empty() => name.clone(),
                _ => {
                    i += 1;
                    continue;
                }
            };
            let end = list[i + 1..]
                .iter()
                .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if *n == name))
                .map_or(list.len(), |k| i + 1 + k);
            let scope = &list[i + 1..end];
            let rest = map_exprs_in_stmts(scope.to_vec(), &|e| neutral(e, &name));
            if pushes(scope, &name)
                && !assigns(scope, &name)
                && !collect_referenced_names(&rest).contains(&name)
            {
                cov_mark::hit!(pushed_topics_list_is_a_list_of_vals);
                let tail = list.split_off(end);
                let scope = list.split_off(i + 1);
                if let Some(SorobanStmt::Let { value, .. }) = list.last_mut() {
                    let items = std::mem::replace(value, SorobanExpr::UnknownVal);
                    *value = SorobanExpr::CastAs {
                        value: Box::new(items),
                        target_type: "Vec<Val>".into(),
                    };
                }
                list.extend(map_exprs_in_stmts(scope, &|e| as_vals(e, &name)));
                list.extend(tail);
            }
            i += 1;
        }
        list
    })
}

/// Two values that have no type as the output writes them, written as
/// holes (issue #68, in code after an array fill that was dropped before):
///
/// - an event's topics that are one value bound to a contract call typed as
///   a scalar (`publish(reward_token, ..)`, the call's `Address`): the host
///   takes the topics as a vector, which an address or a number is not
///   (E0277), and traps on anything else. The vector the contract built is
///   lost.
/// - a collection stored into itself (`map.set(k, map.clone())`): its
///   element type would hold itself (E0275). The host allows a collection
///   of `Val`s to hold a copy of itself, but nothing here says that is
///   what the contract does: where the lift read it so, two collections
///   shared one name (aqua's `gauges_get_reward_info` returns a map of
///   maps). Which of the two the call writes is unknown: the call is the
///   hole.
pub fn hole_values_of_an_impossible_type(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn scalar_calls(stmts: &[SorobanStmt], bound: &mut HashMap<String, (usize, bool)>) {
        for st in stmts {
            match st {
                SorobanStmt::Let { name, value, .. } => {
                    let e = bound.entry(name.clone()).or_insert((0, false));
                    e.0 += 1;
                    e.1 = matches!(value,
                        SorobanExpr::InvokeContract { return_type: Some(t), .. }
                            if matches!(t.as_str(), "Address" | "bool" | "u32" | "i32" | "u64"
                                | "i64" | "u128" | "i128" | "()"));
                }
                SorobanStmt::Assign { target, .. } => {
                    bound.entry(target.clone()).or_insert((0, false)).0 += 2;
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    scalar_calls(then_body, bound);
                    scalar_calls(else_body, bound);
                }
                SorobanStmt::Match { arms, .. } => {
                    arms.iter().for_each(|a| scalar_calls(&a.body, bound));
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => scalar_calls(body, bound),
                _ => {}
            }
        }
    }
    let mut bound = HashMap::new();
    scalar_calls(&stmts, &mut bound);
    let scalars: HashSet<String> = bound
        .into_iter()
        .filter_map(|(name, (n, scalar))| (n == 1 && scalar).then_some(name))
        .collect();
    fn rewrite(e: SorobanExpr, scalars: &HashSet<String>) -> SorobanExpr {
        match map_subexprs(e, &|c| rewrite(c, scalars)) {
            SorobanExpr::PublishEvent {
                event_name: None,
                topics,
                data,
            } if matches!(topics.as_slice(), [t]
                if var_name_of(t).is_some_and(|n| scalars.contains(&n))) =>
            {
                cov_mark::hit!(scalar_call_result_is_no_topics);
                SorobanExpr::PublishEvent {
                    event_name: None,
                    topics: vec![SorobanExpr::UnknownVal],
                    data,
                }
            }
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if matches!(method.as_str(), "set" | "push_back" | "push_front")
                && var_name_of(&object).is_some_and(|n| {
                    args.iter().any(|a| {
                        let a = match a {
                            SorobanExpr::MethodCall {
                                object: o,
                                method: m,
                                args: none,
                            } if m == "clone" && none.is_empty() => o.as_ref(),
                            a => a,
                        };
                        var_name_of(a).as_deref() == Some(n.as_str())
                    })
                }) =>
            {
                cov_mark::hit!(collection_stored_into_itself_is_a_hole);
                // The receiver is read first: with it lost, nothing of the
                // call runs, and its arguments would only keep fixing the
                // collection's type to itself.
                SorobanExpr::UnknownVal
            }
            other => other,
        }
    }
    map_exprs_in_stmts(stmts, &|e| rewrite(e, &scalars))
}

/// A list of nothing but holes that a function returns is one hole: it
/// panics at its first item, before the list is built. Written as a list
/// with nothing to type its items it is a `Vec<Val>`, which is not what the
/// function declares (E0308, issue #68: aqua's `claim_protocol_fees`
/// returns the two lost fee amounts). The same for such a list as an item
/// of a returned tuple.
pub fn hole_returned_lists_of_holes(stmts: Vec<SorobanStmt>, returns: bool) -> Vec<SorobanStmt> {
    fn all_holes(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::VecConstruct(items)
            if !items.is_empty() && items.iter().all(SorobanExpr::is_never_rooted))
    }
    fn value(e: SorobanExpr) -> SorobanExpr {
        match e {
            e if all_holes(&e) => {
                cov_mark::hit!(returned_list_of_holes_is_a_hole);
                SorobanExpr::UnknownVal
            }
            SorobanExpr::TupleConstruct(items) if items.iter().any(all_holes) => {
                cov_mark::hit!(returned_list_of_holes_is_a_hole);
                SorobanExpr::TupleConstruct(
                    items
                        .into_iter()
                        .map(|i| {
                            if all_holes(&i) {
                                SorobanExpr::UnknownVal
                            } else {
                                i
                            }
                        })
                        .collect(),
                )
            }
            e => e,
        }
    }
    /// `tail`: the last statement of `stmts` is the function's value.
    fn walk(stmts: Vec<SorobanStmt>, tail: bool) -> Vec<SorobanStmt> {
        let last = stmts.len().saturating_sub(1);
        stmts
            .into_iter()
            .enumerate()
            .map(|(i, st)| {
                let tail = tail && i == last;
                match st {
                    SorobanStmt::Return(Some(e)) => SorobanStmt::Return(Some(value(e))),
                    SorobanStmt::Expr(e) if tail => SorobanStmt::Expr(value(e)),
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    } => SorobanStmt::If {
                        condition,
                        then_body: walk(then_body, tail),
                        else_body: walk(else_body, tail),
                    },
                    SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                        scrutinee,
                        arms: arms
                            .into_iter()
                            .map(|a| MatchArm {
                                pattern: a.pattern,
                                body: walk(a.body, tail),
                            })
                            .collect(),
                    },
                    SorobanStmt::Block(body) => SorobanStmt::Block(walk(body, tail)),
                    SorobanStmt::Loop { body } => SorobanStmt::Loop {
                        body: walk(body, false),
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
                        body: walk(body, false),
                    },
                    other => other,
                }
            })
            .collect()
    }
    if !returns {
        return stmts;
    }
    walk(stmts, true)
}

/// A list of untyped reads bound to a name that is an event's data and
/// nothing else is a list of `Val`s, as it is written in the event itself
/// ([`annotate_gets_in_place`]). The list stays bound where a write stands
/// between it and the event; with nothing to fix its items' type the output
/// did not compile (E0283, PR #292 review).
///
/// An item may be such a read under a name of its own, bound once and read
/// by the list alone (issue #68: at `opt-level = "z"` the first of two
/// reads is bound before the second is made): that read is a `Val` too.
fn annotate_published_list_gets(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn reads_of(e: &SorobanExpr, out: &mut HashMap<String, usize>) {
        if let Some(n) = var_name_of(e) {
            *out.entry(n).or_default() += 1;
        }
        for_each_subexpr(e, &mut |c| reads_of(c, out));
    }
    let mut reads: HashMap<String, usize> = HashMap::new();
    let mut published: HashMap<String, usize> = HashMap::new();
    // How often each name is bound, and whether a `let` binds it to an
    // untyped read.
    let mut bound: HashMap<String, (usize, bool)> = HashMap::new();
    // Names something assigns, or a loop counts in: not one list.
    let mut assigned: HashSet<String> = HashSet::new();
    for_each_stmt(&stmts, &mut |st| {
        match st {
            SorobanStmt::Let { name, value, .. } => {
                let b = bound.entry(name.clone()).or_default();
                b.0 += 1;
                b.1 = is_bare_unwrapped_get(value);
            }
            SorobanStmt::Assign { target, .. } => {
                bound.entry(target.clone()).or_default().0 += 2;
                assigned.insert(target.clone());
            }
            SorobanStmt::For { var, .. } => {
                bound.entry(var.clone()).or_default().0 += 2;
                assigned.insert(var.clone());
            }
            _ => {}
        }
        let e = match st {
            SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => e,
            SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => value,
            SorobanStmt::If { condition, .. } => condition,
            SorobanStmt::Match { scrutinee, .. } => scrutinee,
            SorobanStmt::For { start, end, .. } => {
                reads_of(start, &mut reads);
                end
            }
            _ => return,
        };
        reads_of(e, &mut reads);
        if let SorobanStmt::Expr(SorobanExpr::PublishEvent { data, .. }) = st {
            let mut data = data.as_ref();
            while let SorobanExpr::ValConvert { value, .. } = data {
                data = value;
            }
            if let Some(n) = var_name_of(data) {
                *published.entry(n).or_default() += 1;
            }
        }
    });
    // A list may be bound in each of two arms and published in each (PR
    // #293 review): every `let` of the name that is such a list is typed.
    published.retain(|n, count| reads.get(n) == Some(count) && !assigned.contains(n));
    if published.is_empty() {
        return stmts;
    }
    // A read under its own name: bound once, to an untyped read, and read
    // once.
    let named_reads: HashSet<String> = bound
        .iter()
        .filter(|(n, b)| **b == (1, true) && reads.get(*n) == Some(&1))
        .map(|(n, _)| n.clone())
        .collect();
    /// Types the lists `only` allows (the published ones, or the named
    /// reads a published list holds, added to `items_named`).
    fn walk(
        stmts: &mut [SorobanStmt],
        published: &HashMap<String, usize>,
        named_reads: &HashSet<String>,
        items_named: &mut Option<&mut HashSet<String>>,
    ) {
        for st in stmts {
            match st {
                SorobanStmt::Let { name, value, .. } => match items_named {
                    // First pass: the lists.
                    Some(items_named) if published.contains_key(name) => {
                        let is_item = |i: &SorobanExpr| {
                            is_bare_unwrapped_get(i)
                                || matches!(i, SorobanExpr::Local(_) | SorobanExpr::NamedLocal(_))
                                    && var_name_of(i).is_some_and(|n| named_reads.contains(&n))
                        };
                        if let SorobanExpr::VecConstruct(items) = value
                            && items.iter().all(is_item)
                        {
                            cov_mark::hit!(published_list_reads_annotated);
                            for item in items.iter_mut() {
                                if is_bare_unwrapped_get(item) {
                                    *item = annotate_with(item.clone(), "Val");
                                } else if let Some(n) = var_name_of(item) {
                                    items_named.insert(n);
                                }
                            }
                        }
                    }
                    // Second pass: the reads those lists hold by name.
                    None if published.is_empty()
                        && named_reads.contains(name)
                        && is_bare_unwrapped_get(value) =>
                    {
                        cov_mark::hit!(published_list_named_read_annotated);
                        *value = annotate_with(value.clone(), "Val");
                    }
                    _ => {}
                },
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk(then_body, published, named_reads, items_named);
                    walk(else_body, published, named_reads, items_named);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        walk(&mut a.body, published, named_reads, items_named);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => walk(body, published, named_reads, items_named),
                _ => {}
            }
        }
    }
    let mut items_named = HashSet::new();
    walk(
        &mut stmts,
        &published,
        &named_reads,
        &mut Some(&mut items_named),
    );
    if !items_named.is_empty() {
        walk(&mut stmts, &HashMap::new(), &items_named, &mut None);
    }
    stmts
}

/// A stored value only passed along: an argument of a contract call, event
/// data, a value stored again, or copied to a name nothing reads. None of
/// these fixes its type (E0282), and all of them take a `Val`, which it is
/// (issue #66: ybx's `claim` pays the amount it read, comet's pool exits
/// copy a map they then rebuild). Passed along as the number the contract
/// decodes it to, it is that number: ybx's amount is an `i128`. Only for a
/// name every binding of which is a hole or an untyped unwrapped read, one
/// read at least.
///
/// A map given a struct (`m.set(k, Record { .. })`), itself or through a
/// copy of it, is a map of that struct, for a name bound to such a read and
/// nothing else.
fn annotate_passed_along_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn collect<'a>(
        stmts: &'a [SorobanStmt],
        out: &mut HashMap<&'a str, Vec<&'a SorobanExpr>>,
        loop_vars: &mut HashSet<&'a str>,
    ) {
        for st in stmts {
            match st {
                SorobanStmt::Let { name, value, .. } => out.entry(name).or_default().push(value),
                SorobanStmt::Assign { target, value } => out.entry(target).or_default().push(value),
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, out, loop_vars);
                    collect(else_body, out, loop_vars);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.body, out, loop_vars);
                    }
                }
                SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                    collect(body, out, loop_vars)
                }
                SorobanStmt::For { var, body, .. } => {
                    loop_vars.insert(var);
                    collect(body, out, loop_vars);
                }
                _ => {}
            }
        }
    }
    fn deep(e: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
        f(e);
        for_each_subexpr(e, &mut |c| deep(c, f));
    }
    // `e` with every position that takes any value of `name` made a hole.
    fn neutral(e: SorobanExpr, name: &str) -> SorobanExpr {
        let drop = |x: SorobanExpr| {
            let inner = match &x {
                SorobanExpr::ValConvert { value, .. } => value.as_ref(),
                x => x,
            };
            if var_name_of(inner).as_deref() == Some(name) {
                SorobanExpr::UnknownVal
            } else {
                x
            }
        };
        match map_subexprs(e, &|c| neutral(c, name)) {
            SorobanExpr::InvokeContract {
                address,
                function,
                args,
                return_type,
                site,
            } => SorobanExpr::InvokeContract {
                address,
                function,
                args: args.into_iter().map(drop).collect(),
                return_type,
                site,
            },
            SorobanExpr::PublishEvent {
                event_name,
                topics,
                data,
            } => SorobanExpr::PublishEvent {
                event_name,
                topics,
                data: Box::new(drop(*data)),
            },
            SorobanExpr::StorageSet {
                storage_type,
                key,
                value,
            } => SorobanExpr::StorageSet {
                storage_type,
                key,
                value: Box::new(drop(*value)),
            },
            other => other,
        }
    }
    let before = stmts.clone();
    let (mut bound, mut loop_vars) = (HashMap::new(), HashSet::new());
    collect(&before, &mut bound, &mut loop_vars);
    let referenced = collect_referenced_names(&before);
    // Copies nothing reads: `let y = x;`.
    let idle: HashSet<String> = bound
        .iter()
        .filter(|(n, v)| v.len() == 1 && !referenced.contains(**n))
        .map(|(n, _)| n.to_string())
        .collect();
    fn without_idle(stmts: &[SorobanStmt], idle: &HashSet<String>) -> Vec<SorobanStmt> {
        stmts
            .iter()
            .filter(|s| {
                !matches!(s, SorobanStmt::Let { name, value, .. }
                    if idle.contains(name) && var_name_of(value).is_some())
            })
            .cloned()
            .map(|s| match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: without_idle(&then_body, idle),
                    else_body: without_idle(&else_body, idle),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: without_idle(&body, idle),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(without_idle(&body, idle)),
                other => other,
            })
            .collect()
    }
    let active = without_idle(&before, &idle);
    let mut types: HashMap<String, String> = HashMap::new();
    for (name, values) in &bound {
        if loop_vars.contains(name)
            || !values.iter().any(|v| is_bare_unwrapped_get(v))
            || !values
                .iter()
                .all(|v| is_bare_unwrapped_get(v) || v.is_never_rooted())
        {
            continue;
        }
        let rest = map_exprs_in_stmts(active.clone(), &|e| neutral(e, name));
        if referenced.contains(*name) && !collect_referenced_names(&rest).contains(*name) {
            let mut decoded: HashSet<String> = HashSet::new();
            for_each_expr_in_stmts(&before, &mut |e| {
                deep(e, &mut |e| {
                    if let SorobanExpr::ValConvert { value, target_type } = e
                        && var_name_of(value).as_deref() == Some(*name)
                    {
                        decoded.insert(target_type.clone());
                    }
                })
            });
            let number = |t: &str| matches!(t, "u32" | "i32" | "u64" | "i64" | "u128" | "i128");
            let ty = match (decoded.iter().next(), decoded.len()) {
                (None, _) => "Val",
                (Some(t), 1) if number(t) => t,
                _ => continue,
            };
            types.insert(name.to_string(), ty.into());
            continue;
        }
        let mut of: HashSet<String> = HashSet::new();
        for_each_expr_in_stmts(&before, &mut |e| {
            deep(e, &mut |e| {
                if let SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } = e
                    && method == "set"
                    && var_name_of(object).is_some_and(|o| {
                        o == *name
                            || matches!(bound.get(o.as_str()).map(Vec::as_slice), Some([v])
                            if var_name_of(v).as_deref() == Some(*name))
                    })
                    && let [_, SorobanExpr::StructConstruct { type_name, .. }] = args.as_slice()
                {
                    of.insert(type_name.clone());
                }
            })
        });
        if let ([_], Some(ty), 1) = (values.as_slice(), of.iter().next(), of.len()) {
            types.insert(name.to_string(), format!("Map<_, {ty}>"));
        }
    }
    if types.is_empty() {
        return stmts;
    }
    fn annotate(stmts: Vec<SorobanStmt>, types: &HashMap<String, String>) -> Vec<SorobanStmt> {
        stmts
            .into_iter()
            .map(|st| match st {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } if types.contains_key(&name) && is_bare_unwrapped_get(&value) => {
                    cov_mark::hit!(passed_along_get_annotated);
                    let value = annotate_with(value, &types[&name]);
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    }
                }
                SorobanStmt::Assign { target, value }
                    if types.contains_key(&target) && is_bare_unwrapped_get(&value) =>
                {
                    let value = annotate_with(value, &types[&target]);
                    SorobanStmt::Assign { target, value }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: annotate(then_body, types),
                    else_body: annotate(else_body, types),
                },
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: annotate(a.body, types),
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: annotate(body, types),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(annotate(body, types)),
                other => other,
            })
            .collect()
    }
    annotate(stmts, &types)
}

/// A symbol an event's topics name through a variable is written in place:
/// a topic list mixing a `Symbol` and an `Address` is rendered as `Val`s,
/// which codegen can only tell from the literal (E0308; issue #66: ybx's
/// `dist_claim` event). A symbol literal is the same value wherever it is
/// built.
pub fn topic_symbols_in_place(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let before = stmts.clone();
    let mut bound = HashMap::new();
    name_bindings(&before, &mut bound);
    let symbols: HashMap<String, SorobanExpr> = bound
        .iter()
        .filter_map(|(name, values)| match values.as_deref() {
            Some([v @ SorobanExpr::SymbolLiteral(_)]) => Some((name.to_string(), (*v).clone())),
            _ => None,
        })
        .collect();
    if symbols.is_empty() {
        return stmts;
    }
    let symbol = |e: SorobanExpr| match var_name_of(&e).and_then(|n| symbols.get(&n)) {
        Some(s) if !matches!(e, SorobanExpr::Param(_)) => {
            cov_mark::hit!(topic_symbol_written_in_place);
            s.clone()
        }
        _ => e,
    };
    map_exprs_in_stmts(stmts, &|e| match e {
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => SorobanExpr::PublishEvent {
            event_name,
            topics: topics
                .into_iter()
                .map(|t| match t {
                    SorobanExpr::VecConstruct(items) => {
                        SorobanExpr::VecConstruct(items.into_iter().map(&symbol).collect())
                    }
                    t => symbol(t),
                })
                .collect(),
            data,
        },
        e => e,
    })
}

/// A defaulting collection read (`get(&k).unwrap_or(Vec::new(&env))`) bound
/// once, never reassigned, and used only in ways that fix no element type
/// (pushing holes, `len()`/`is_empty()`, storing it back with `set`) has
/// nothing to fix its element type: rustc falls back to `()`, the
/// never-type-fallback error (issue #66: reflector's `expiration` list,
/// pushed one lost timestamp per added asset). Read it as a collection of
/// `Val`: the same host value, stored back as the same ScVal.
fn annotate_hole_filled_collection_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn walk(stmts: &[SorobanStmt], lets: &mut HashMap<String, (usize, bool, bool)>) {
        for st in stmts {
            match st {
                SorobanStmt::Let { name, value, .. } => {
                    let e = lets.entry(name.clone()).or_insert((0, false, false));
                    e.0 += 1;
                    e.1 = matches!(value, SorobanExpr::StorageGet {
                        on_missing: Some(m), ..
                    } if matches!(m.as_ref(), SorobanExpr::CollectionNew(_)));
                    e.2 = matches!(value, SorobanExpr::StorageGet {
                        on_missing: Some(m), ..
                    } if matches!(m.as_ref(), SorobanExpr::CollectionNew(c) if c == "Vec"));
                }
                SorobanStmt::Assign { target, .. } => {
                    lets.entry(target.clone()).or_insert((0, false, false)).0 += 2;
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk(then_body, lets);
                    walk(else_body, lets);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        walk(&a.body, lets);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => walk(body, lets),
                _ => {}
            }
        }
    }
    fn neutral(e: SorobanExpr, name: &str, is_a_list: bool) -> SorobanExpr {
        let is_it = |o: &SorobanExpr| var_name_of(o).as_deref() == Some(name);
        match map_subexprs(e, &|c| neutral(c, name, is_a_list)) {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if is_it(&object)
                && (matches!(method.as_str(), "len" | "is_empty") && args.is_empty()
                    || matches!(method.as_str(), "push_back" | "push_front" | "set")
                        && args.iter().all(SorobanExpr::is_never_rooted)) =>
            {
                SorobanExpr::UnknownVal
            }
            // A hole written at a place of a list (`list.set(i, todo!())`):
            // the place is a `u32` whatever the list holds (issue #68:
            // reflector's `extend_asset_ttl` writes the lost new expiration
            // at the asset's index).
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if is_it(&object)
                && is_a_list
                && method == "set"
                && matches!(args.as_slice(), [_, value] if value.is_never_rooted()) =>
            {
                cov_mark::hit!(hole_set_at_a_place_of_a_list_fixes_no_type);
                // The place is still read: it may name the list itself.
                args.into_iter().next().unwrap_or(SorobanExpr::UnknownVal)
            }
            SorobanExpr::StorageSet {
                storage_type,
                key,
                value,
            } if is_it(&value) => SorobanExpr::StorageSet {
                storage_type,
                key,
                value: Box::new(SorobanExpr::UnknownVal),
            },
            other => other,
        }
    }
    let mut lets = HashMap::new();
    walk(&stmts, &mut lets);
    let names: HashSet<String> = lets
        .into_iter()
        .filter(|(_, (n, get, _))| *n == 1 && *get)
        .map(|(name, (_, _, is_a_list))| (name, is_a_list))
        .filter(|(name, is_a_list)| {
            let rest = map_exprs_in_stmts(stmts.clone(), &|e| neutral(e, name, *is_a_list));
            !collect_referenced_names(&rest).contains(name)
        })
        .map(|(name, _)| name)
        .collect();
    if names.is_empty() {
        return stmts;
    }
    fn annotate(stmts: Vec<SorobanStmt>, names: &HashSet<String>) -> Vec<SorobanStmt> {
        stmts
            .into_iter()
            .map(|st| match st {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } if names.contains(&name) => {
                    cov_mark::hit!(hole_filled_collection_get_annotated);
                    let ty = uninferable_get_type(&value);
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value: annotate_with(value, ty),
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: annotate(then_body, names),
                    else_body: annotate(else_body, names),
                },
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: annotate(a.body, names),
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: annotate(body, names),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(annotate(body, names)),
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
                    body: annotate(body, names),
                },
                other => other,
            })
            .collect()
    }
    annotate(stmts, &names)
}

/// A get stored into a variable that the next store to it overwrites, with
/// nothing reading the variable in between but a `Val` tag test, is read as
/// a `Val`: its value is never used as anything else, so its type is fixed
/// by nothing (issue #66: soroswap factory's
/// `create_pair`, whose `vp = get(&vp).unwrap()` is overwritten by `vp =
/// sha256(..)` — the lifter lost that the hash flows to `deploy`).
///
/// The overwrite must be the next store to the variable in the same
/// statement list and not a literal, and no statement between them (nor the
/// overwriting value) may mention the variable outside a tag test, or leave the sequence early by `break` or
/// `continue` (a `return` or trap reads nothing of it).
fn annotate_shadowed_dead_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn stores_to<'a>(s: &'a SorobanStmt, name: &str) -> Option<&'a SorobanExpr> {
        match s {
            SorobanStmt::Assign { target, value } if target == name => Some(value),
            SorobanStmt::Let { name: n, value, .. } if n == name => Some(value),
            _ => None,
        }
    }
    fn jumps(stmts: &[SorobanStmt]) -> bool {
        stmts.iter().any(|s| match s {
            SorobanStmt::Break | SorobanStmt::Continue => true,
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => jumps(then_body) || jumps(else_body),
            SorobanStmt::Match { arms, .. } => arms.iter().any(|a| jumps(&a.body)),
            SorobanStmt::Block(body) => jumps(body),
            // A loop's own `break`/`continue` stay inside it.
            _ => false,
        })
    }
    let dead: Vec<bool> = (0..stmts.len())
        .map(|i| {
            let SorobanStmt::Assign { target, value } = &stmts[i] else {
                return false;
            };
            if !matches!(value, SorobanExpr::StorageGet { .. }) {
                return false;
            }
            let Some(j) = stmts[i + 1..]
                .iter()
                .position(|s| stores_to(s, target).is_some())
                .map(|k| i + 1 + k)
            else {
                return false;
            };
            // A tag test reads the value as a `Val`, which is what it is
            // annotated as: it does not fix another type.
            fn tag_free(e: SorobanExpr, target: &str) -> SorobanExpr {
                match e {
                    SorobanExpr::ValTag(v)
                        if matches!(&*v, SorobanExpr::NamedLocal(n) if n == target) =>
                    {
                        SorobanExpr::UnknownVal
                    }
                    other => map_subexprs(other, &|x| tag_free(x, target)),
                }
            }
            let between = map_exprs_in_stmts(stmts[i + 1..j].to_vec(), &|e| tag_free(e, target));
            let between = between.as_slice();
            let mut mentioned = collect_referenced_names(between);
            if let Some(v) = stores_to(&stmts[j], target) {
                // A literal overwrite may keep the variable one scalar
                // variable, whose type a `Val` read would clash with.
                if literal_scalar_class(v).is_some() {
                    return false;
                }
                visit_expr_names(v, &mut mentioned);
            }
            !mentioned.contains(target) && !jumps(between)
        })
        .collect();
    stmts
        .into_iter()
        .zip(dead)
        .map(|(stmt, dead)| match stmt {
            SorobanStmt::Assign { target, value } if dead => {
                cov_mark::hit!(dead_stored_get_annotated);
                let ty = uninferable_get_type(&value);
                SorobanStmt::Assign {
                    target,
                    value: annotate_with(value, ty),
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: annotate_shadowed_dead_gets(then_body),
                else_body: annotate_shadowed_dead_gets(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: annotate_shadowed_dead_gets(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: annotate_shadowed_dead_gets(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(annotate_shadowed_dead_gets(body)),
            other => other,
        })
        .collect()
}

/// `get(&k).is_none()` / `.is_some()` tests presence only: the value is never
/// read, so nothing fixes its type (E0282/E0284). Read it as a `Val`, like a
/// discarded get (issue #66: lightecho's `admin` check).
fn annotate_presence_only_gets(e: SorobanExpr) -> SorobanExpr {
    match map_subexprs(e, &annotate_presence_only_gets) {
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if matches!(method.as_str(), "is_none" | "is_some")
            && args.is_empty()
            && matches!(
                object.as_ref(),
                SorobanExpr::StorageGet {
                    unwrap: false,
                    on_missing: None,
                    ..
                }
            ) =>
        {
            cov_mark::hit!(presence_only_get_is_val);
            SorobanExpr::MethodCall {
                object: Box::new(annotate_with(*object, "Val")),
                method,
                args,
            }
        }
        other => other,
    }
}

/// Names a `let` declares from something other than a hole (`todo!()`) or a
/// storage get, or that some assignment gives something other than a storage
/// get (see [`annotate_uninferable_gets`]).
fn collect_non_get_typed_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. }
                if !value.is_never_rooted() && !matches!(value, SorobanExpr::StorageGet { .. }) =>
            {
                out.insert(name.clone());
            }
            SorobanStmt::Assign { target, value }
                if !matches!(value, SorobanExpr::StorageGet { .. }) =>
            {
                out.insert(target.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_non_get_typed_names(then_body, out);
                collect_non_get_typed_names(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    collect_non_get_typed_names(&a.body, out);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::For { body, .. }
            | SorobanStmt::Block(body) => collect_non_get_typed_names(body, out),
            _ => {}
        }
    }
}

/// The names whose VALUE is used somewhere: every reference except a bare
/// variable statement outside tail position (`value;`), which throws the
/// value away and so constrains nothing about its type (issue #73: the
/// lifted `if has(k) { let value = get(&k).unwrap(); extend_ttl(&k, ..);
/// value; } else { 0; }` left `get`'s value type un-inferable, E0284). A
/// statement in tail position can be the function's return, so it counts.
fn collect_value_used_names(stmts: &[SorobanStmt], tail_is_return: bool) -> HashSet<String> {
    let mut names = HashSet::new();
    visit_value_uses(stmts, tail_is_return, &mut names);
    names
}

fn visit_value_uses(stmts: &[SorobanStmt], tail_is_return: bool, out: &mut HashSet<String>) {
    let last = stmts.len().saturating_sub(1);
    for (i, stmt) in stmts.iter().enumerate() {
        let this_is_tail = tail_is_return && i == last;
        match stmt {
            SorobanStmt::Expr(e) if !this_is_tail && var_name_of(e).is_some() => {}
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                visit_expr_names(condition, out);
                visit_value_uses(then_body, this_is_tail, out);
                visit_value_uses(else_body, this_is_tail, out);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                visit_expr_names(scrutinee, out);
                for a in arms {
                    visit_value_uses(&a.body, this_is_tail, out);
                }
            }
            SorobanStmt::Block(body) => visit_value_uses(body, this_is_tail, out),
            SorobanStmt::Loop { body } => visit_value_uses(body, false, out),
            SorobanStmt::For {
                start, end, body, ..
            } => {
                visit_expr_names(start, out);
                visit_expr_names(end, out);
                visit_value_uses(body, false, out);
            }
            other => visit_stmt_names(std::slice::from_ref(other), out),
        }
    }
}

// ---------------------------------------------------------------------------
// Pass: a storage read whose fields are read is that struct.
// ---------------------------------------------------------------------------

/// A stored value tested against `Void` (the raw `Val` word `2`) whose
/// fields are read elsewhere is an `Option` of the one struct with those
/// fields: the SDK stores `None` as `Void` and `Some(s)` as `s` (issue #66:
/// blend-backstop's emission data, `if get(k) != 2 { .. get(k).last_time }`).
/// The test is `is_some()` / `is_none()` and each field is read off its
/// `unwrap()`. The field reads are the evidence that the word is a `Val` and
/// not a decoded number.
pub fn type_stored_options(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    fn void_test(e: &SorobanExpr) -> Option<&SorobanExpr> {
        let (SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b)) = e else {
            return None;
        };
        (is_bare_unwrapped_get(a)
            && matches!(b.as_ref(), SorobanExpr::I64Literal(2) | SorobanExpr::Void))
        .then_some(a.as_ref())
    }
    fn deep(e: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
        f(e);
        for_each_subexpr(e, &mut |c| deep(c, f));
    }
    let mut tested: Vec<(SorobanExpr, HashSet<String>)> = Vec::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            if let Some(get) = void_test(e)
                && !tested.iter().any(|(g, _)| g == get)
            {
                tested.push((get.clone(), HashSet::new()));
            }
        })
    });
    if tested.is_empty() {
        return stmts;
    }
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            if let SorobanExpr::FieldAccess { object, field } = e
                && let Some((_, fields)) = tested.iter_mut().find(|(g, _)| g == object.as_ref())
            {
                fields.insert(field.clone());
            }
        })
    });
    let typed: Vec<(SorobanExpr, String)> = tested
        .into_iter()
        .filter_map(|(get, fields)| {
            let mut hits = registry.structs.iter().filter(|(_, s)| {
                fields.iter().all(|w| {
                    s.fields
                        .iter()
                        .any(|f| f.name.to_utf8_string().ok().as_deref() == Some(w.as_str()))
                })
            });
            let (name, _) = hits.next().filter(|_| !fields.is_empty())?;
            hits.next()
                .is_none()
                .then(|| (get, format!("Option<{name}>")))
        })
        .collect();
    if typed.is_empty() {
        return stmts;
    }
    fn go(e: SorobanExpr, typed: &[(SorobanExpr, String)]) -> SorobanExpr {
        let read = |get: &SorobanExpr, method: &str| -> Option<SorobanExpr> {
            let (_, ty) = typed.iter().find(|(g, _)| g == get)?;
            Some(SorobanExpr::MethodCall {
                object: Box::new(annotate_with(get.clone(), ty)),
                method: method.into(),
                args: vec![],
            })
        };
        if let Some(get) = void_test(&e)
            && let Some(test) = read(
                get,
                if matches!(e, SorobanExpr::Eq(..)) {
                    "is_none"
                } else {
                    "is_some"
                },
            )
        {
            cov_mark::hit!(stored_option_typed);
            return test;
        }
        if let SorobanExpr::FieldAccess { object, field } = &e
            && let Some(value) = read(object, "unwrap")
        {
            return SorobanExpr::FieldAccess {
                object: Box::new(value),
                field: field.clone(),
            };
        }
        map_subexprs(e, &|c| go(c, typed))
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &typed))
}

/// Annotate a storage get whose value has FIELDS read with the one struct of
/// the contract that has all of them (issue #73): `get(&k).unwrap().eps`,
/// or `let r = get(&k).unwrap(); .. r.new_config ..`. Nothing else fixed the
/// get's value type, so rustc could not infer it (E0282), and a field read
/// is only valid on a struct that has the field. Consumer-driven, like
/// [`annotate_uninferable_gets`]'s `require_auth` ⟹ `Address`.
///
/// Only when exactly one struct of the contract's spec has every field read
/// (no struct, or two, leave the get alone), on a bare unwrapped get
/// (`on_missing` none, not already annotated), and for a binding only when
/// it is bound exactly once in the body and never reassigned. Never when the
/// get's key holds a hole, or when the contract proves a different type for
/// that key (`stored`): the read may be keyed wrongly, and typing it would
/// make a wrong read compile (stage 3b — blend's `ResConfig(todo!())` read
/// whose fields are `AuctionData`'s).
pub fn annotate_gets_by_field_reads(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
    stored: &crate::ir::stored_types::StoredTypes,
) -> Vec<SorobanStmt> {
    let lets = crate::ir::stored_types::single_lets(&stmts);
    let fields = std::cell::RefCell::new(HashMap::<String, HashSet<String>>::new());
    let _ = map_exprs_in_stmts(stmts.clone(), &|e| collect_field_reads(e, &fields));
    let fields = fields.into_inner();
    let mut binds: HashMap<String, usize> = HashMap::new();
    count_bindings(&stmts, &mut binds);
    let struct_with = |wanted: &HashSet<String>| -> Option<String> {
        if wanted.is_empty() {
            return None;
        }
        let mut hits = registry.structs.iter().filter(|(_, s)| {
            wanted.iter().all(|w| {
                s.fields
                    .iter()
                    .any(|f| f.name.to_utf8_string().ok().as_deref() == Some(w.as_str()))
            })
        });
        let (name, _) = hits.next()?;
        hits.next().is_none().then(|| name.clone())
    };
    let key_admits = |get: &SorobanExpr, ty: &str| -> bool {
        let SorobanExpr::StorageGet {
            storage_type, key, ..
        } = get
        else {
            return false;
        };
        if key_holds_hole(key, &lets, 0) {
            return false;
        }
        crate::ir::stored_types::key_shape(key, &lets)
            .is_none_or(|shape| !stored.contradicts(*storage_type, &shape, ty))
    };
    let struct_for = |get: &SorobanExpr, wanted: &HashSet<String>| -> Option<String> {
        struct_with(wanted).filter(|ty| key_admits(get, ty))
    };
    let stmts = annotate_bound_field_gets(stmts, &fields, &binds, &struct_for);
    let stmts = map_exprs_in_stmts(stmts, &|e| annotate_direct_field_get(e, &struct_for));
    // A binding read as a map whose ELEMENTS' fields are read (issue #66):
    // comet's `let all_record_data = get(&DataKey::AllRecordData).unwrap();
    // all_record_data.contains_key(t); .. all_record_data.get_unchecked(t).scalar`.
    let mut uses = MapUses::default();
    collect_map_uses(&stmts, &mut uses);
    let map_for = |name: &str, get: &SorobanExpr| -> Option<String> {
        if !uses.proven_map.contains(name) || uses.other.contains(name) || fields.contains_key(name)
        {
            return None;
        }
        // Asked only for lost keys, the map's key type is open: any will do,
        // since the lost key panics first.
        let key = if uses.asked_only_for_holes(name) {
            "Val"
        } else {
            "_"
        };
        let ty = format!(
            "Map<{key}, {}>",
            struct_with(uses.element_fields.get(name)?)?
        );
        key_admits(get, &ty).then_some(ty)
    };
    let stmts = annotate_bound_map_gets(stmts, &binds, &map_for);
    // A getter proven to read a map gives no more than that (`Map<Val, Val>`):
    // its uses say the rest (aqua's `RewardTokensList`).
    let refined = |name: &str, get: &SorobanExpr| {
        map_for(name, get).or_else(|| {
            uses.typed_key
                .contains(name)
                .then(|| "Map<_, Val>".to_string())
        })
    };
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|st| match st {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: SorobanExpr::CastAs { value, target_type },
                } if target_type == "Map<Val, Val>"
                    && matches!(value.as_ref(), SorobanExpr::StorageGet { .. })
                    && binds.get(&name) == Some(&1) =>
                {
                    let target_type = refined(&name, &value).unwrap_or(target_type);
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value: SorobanExpr::CastAs { value, target_type },
                    }
                }
                st => st,
            })
            .collect()
    })
}

/// How each name is used as a map (see [`annotate_gets_by_field_reads`]).
#[derive(Default)]
pub(crate) struct MapUses {
    /// Fields read off the name's elements: `m.get_unchecked(k).f`,
    /// `m.get(k).unwrap().f`.
    element_fields: HashMap<String, HashSet<String>>,
    /// Names with a `contains_key` call: an SDK `Map` (a `Vec` has none).
    proven_map: HashSet<String>,
    /// Names asked for a key that is no hole: it has a type.
    pub(crate) typed_key: HashSet<String>,
    /// Names used any other way than as the receiver of a map method or the
    /// value of a storage write: such a use may fix the type differently.
    other: HashSet<String>,
}

impl MapUses {
    /// The map `name` is asked for keys, and every one of them is a hole.
    pub(crate) fn asked_only_for_holes(&self, name: &str) -> bool {
        self.proven_map.contains(name)
            && !self.typed_key.contains(name)
            && !self.other.contains(name)
    }
}

const MAP_METHODS: &[&str] = &[
    "contains_key",
    "get",
    "get_unchecked",
    "set",
    "remove",
    "keys",
    "values",
    "len",
    "is_empty",
];

pub(crate) fn collect_map_uses(stmts: &[SorobanStmt], uses: &mut MapUses) {
    for_each_expr_in_stmts(stmts, &mut |e| visit_map_uses(e, uses));
}

/// The map an element read is taken from: `m.get_unchecked(k)`,
/// `m.get(k).unwrap()`, or the IR's `m.get(k)` under a field read (which
/// codegen renders `get_unchecked`).
fn element_read_of(e: &SorobanExpr) -> Option<(String, &SorobanExpr)> {
    match e {
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if matches!(method.as_str(), "get_unchecked" | "get") && args.len() == 1 => {
            Some((var_name_of(object)?, &args[0]))
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "unwrap" && args.is_empty() => match object.as_ref() {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "get" && args.len() == 1 => Some((var_name_of(object)?, &args[0])),
            _ => None,
        },
        _ => None,
    }
}

/// Record `e`'s uses of names as maps. A name reached in any other position
/// than the receiver of a [`MAP_METHODS`] call, an element read's object or a
/// storage write's value is an `other` use.
fn visit_map_uses(e: &SorobanExpr, uses: &mut MapUses) {
    if let SorobanExpr::FieldAccess { object, field } = e
        && let Some((name, key)) = element_read_of(object)
    {
        if !key.is_never_rooted() {
            uses.typed_key.insert(name.clone());
        }
        uses.element_fields
            .entry(name)
            .or_default()
            .insert(field.clone());
        visit_map_uses(key, uses);
        return;
    }
    if let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = e
        && MAP_METHODS.contains(&method.as_str())
        && let Some(name) = var_name_of(object)
    {
        if matches!(
            method.as_str(),
            "contains_key" | "get" | "get_unchecked" | "set" | "remove"
        ) && args.first().is_some_and(|k| !k.is_never_rooted())
        {
            uses.typed_key.insert(name.clone());
        }
        if method == "contains_key" {
            uses.proven_map.insert(name);
        }
        for a in args {
            visit_map_uses(a, uses);
        }
        return;
    }
    if let SorobanExpr::StorageSet { key, value, .. } = e
        && var_name_of(value).is_some()
    {
        visit_map_uses(key, uses);
        return;
    }
    if let Some(n) = var_name_of(e) {
        uses.other.insert(n);
        return;
    }
    for_each_subexpr(e, &mut |x| visit_map_uses(x, uses));
}

pub(crate) fn annotate_bound_map_gets(
    stmts: Vec<SorobanStmt>,
    binds: &HashMap<String, usize>,
    map_for: &dyn Fn(&str, &SorobanExpr) -> Option<String>,
) -> Vec<SorobanStmt> {
    let rec = |body: Vec<SorobanStmt>| annotate_bound_map_gets(body, binds, map_for);
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } if (is_bare_unwrapped_get(&value) || is_map_or_empty_get(&value))
                && binds.get(&name) == Some(&1)
                && let Some(ty) = map_for(&name, &value) =>
            {
                cov_mark::hit!(map_get_typed_by_element_fields);
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: annotate_with(value, &ty),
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
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
                body: rec(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
            other => other,
        })
        .collect()
}

/// Whether a storage key is, or contains, a `!`-rooted hole (`todo!()`,
/// `panic!()`), following the single-binding `let`s
/// it is reached through (`let k = Key(todo!()); get(&k)`): any local in the
/// key, or in what it is bound to, is resolved and checked too.
fn key_holds_hole(e: &SorobanExpr, lets: &HashMap<String, SorobanExpr>, depth: u8) -> bool {
    if depth > 8 || e.is_never_rooted() {
        return true;
    }
    if let Some(bound) = var_name_of(e).and_then(|n| lets.get(&n))
        && key_holds_hole(bound, lets, depth + 1)
    {
        return true;
    }
    let mut found = false;
    for_each_subexpr(e, &mut |x| found |= key_holds_hole(x, lets, depth + 1));
    found
}

/// A bare unwrapped, un-annotated storage get (see
/// [`annotate_gets_by_field_reads`]).
/// `get(&k).unwrap_or(Map::new(&env))`: a map, its element types open.
pub(crate) fn is_map_or_empty_get(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::StorageGet { unwrap: false, on_missing: Some(d), .. }
        if matches!(d.as_ref(), SorobanExpr::CollectionNew(c) if c == "Map"))
}

/// Give a stored value compared with a number the type its own tag check
/// proves: `if get(&k).unwrap() > 2` has none the compiler can find (E0284),
/// and right before it the contract traps unless the value is a `U32Val`
/// (issue #66: `get(&k).unwrap_or(0) > 2` with an arm on each side). The
/// check goes later, as the `get::<_, u32>` makes it.
///
/// Only the reads an `if` compares, of the same key, until it is stored
/// again.
pub fn type_compared_gets_by_their_tag(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    type Known = Vec<(SorobanExpr, &'static str)>;
    fn tag_test(c: &SorobanExpr) -> Option<(SorobanExpr, &'static str)> {
        let SorobanExpr::Ne(a, b) = c else {
            return None;
        };
        let (SorobanExpr::ValTag(read), SorobanExpr::ValTagName(tag)) = (&**a, &**b) else {
            return None;
        };
        let ty = match tag.as_str() {
            "U32Val" => "u32",
            "I32Val" => "i32",
            _ => return None,
        };
        is_bare_unwrapped_get(read).then(|| ((**read).clone(), ty))
    }
    // The read with its type; a binding's `unwrap()` has it already.
    fn with_type(read: SorobanExpr, ty: &str) -> SorobanExpr {
        if is_bare_unwrapped_get(&read) {
            annotate_with(read, ty)
        } else {
            read
        }
    }
    // `let v = get::<_, u32>(&k)`, an `Option` read by `v.unwrap()`.
    fn typed_option(s: &SorobanStmt) -> Option<(SorobanExpr, &'static str)> {
        let SorobanStmt::Let {
            name,
            value: SorobanExpr::CastAs { value, target_type },
            ..
        } = s
        else {
            return None;
        };
        let id = name.strip_prefix("var_")?.parse().ok()?;
        let ty = match target_type.as_str() {
            "u32" => "u32",
            "i32" => "i32",
            _ => return None,
        };
        matches!(
            **value,
            SorobanExpr::StorageGet {
                unwrap: false,
                on_missing: None,
                ..
            }
        )
        .then(|| {
            (
                SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::Local(id)),
                    method: "unwrap".to_string(),
                    args: Vec::new(),
                },
                ty,
            )
        })
    }
    fn typed(e: SorobanExpr, known: &Known) -> SorobanExpr {
        use SorobanExpr as E;
        let side = |e: Box<E>, other: &E| {
            let number = matches!(
                other,
                E::U32Literal(_) | E::I32Literal(_) | E::I64Literal(_)
            );
            match known.iter().find(|(read, _)| number && *read == *e) {
                Some((_, ty)) => {
                    cov_mark::hit!(compared_get_typed_by_its_tag);
                    Box::new(with_type(*e, ty))
                }
                None => e,
            }
        };
        macro_rules! both {
            ($op:path, $a:expr, $b:expr) => {{
                let (a, b) = ($a, $b);
                let a = side(a, &b);
                $op(a, b)
            }};
        }
        let equal = matches!(e, E::Eq(..));
        match e {
            E::Gt(a, b) => both!(E::Gt, a, b),
            E::Ge(a, b) => both!(E::Ge, a, b),
            E::Lt(a, b) => both!(E::Lt, a, b),
            E::Le(a, b) => both!(E::Le, a, b),
            // Equality is tested on the whole word, `n << 32` with the tag
            // masked off: the constant goes back to `n` (PR #311 review: `==
            // 8589934592` for `== 2`). Any other word is no `n`.
            E::Eq(a, b) | E::Ne(a, b)
                if (is_bare_unwrapped_get(&a) || known.iter().any(|(read, _)| *read == *a))
                    && matches!(*b, E::I64Literal(v) if v as u64 > u64::from(u32::MAX)) =>
            {
                let E::I64Literal(v) = *b else {
                    unreachable!("matched above")
                };
                let Some((_, ty)) = known.iter().find(|(read, _)| *read == *a) else {
                    return E::UnknownVal;
                };
                if v as u64 & 0xFFFF_FFFF != 0 {
                    return E::UnknownVal;
                }
                cov_mark::hit!(compared_get_word_decoded);
                let n = (v as u64 >> 32) as u32;
                let n = if *ty == "i32" {
                    E::I32Literal(n as i32)
                } else {
                    E::U32Literal(n)
                };
                let a = Box::new(with_type(*a, ty));
                if equal {
                    E::Eq(a, Box::new(n))
                } else {
                    E::Ne(a, Box::new(n))
                }
            }
            E::Eq(a, b) => both!(E::Eq, a, b),
            E::Ne(a, b) => both!(E::Ne, a, b),
            // `if get(&k).unwrap()` is the value tested against `0`.
            e if known.iter().any(|(read, _)| *read == e) => {
                let ty = known
                    .iter()
                    .find(|(read, _)| *read == e)
                    .map_or("u32", |(_, ty)| *ty);
                cov_mark::hit!(get_tested_as_a_number);
                E::Ne(Box::new(with_type(e, ty)), Box::new(E::I32Literal(0)))
            }
            E::Not(a) => E::Not(Box::new(typed(*a, known))),
            e => e,
        }
    }
    fn walk(stmts: Vec<SorobanStmt>, known: &Known) -> Vec<SorobanStmt> {
        let mut known = known.clone();
        stmts
            .into_iter()
            .map(|s| match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    known.extend(tag_test(&condition));
                    let condition = typed(condition, &known);
                    let then_body = walk(then_body, &known);
                    let else_body = walk(else_body, &known);
                    // An arm may store the key.
                    if !then_body.is_empty() || !else_body.is_empty() {
                        known.retain(|(read, _)| !is_bare_unwrapped_get(read));
                    }
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    }
                }
                s => {
                    // A store or a call may change what is stored.
                    if !matches!(
                        s,
                        SorobanStmt::Expr(SorobanExpr::StorageGet { .. }) | SorobanStmt::Let { .. }
                    ) {
                        // What a binding holds does not change.
                        known.retain(|(read, _)| !is_bare_unwrapped_get(read));
                    }
                    known.extend(typed_option(&s));
                    s
                }
            })
            .collect()
    }
    walk(stmts, &Vec::new())
}

fn is_bare_unwrapped_get(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::StorageGet {
            unwrap: true,
            on_missing: None,
            ..
        }
    )
}

fn collect_field_reads(
    e: SorobanExpr,
    acc: &std::cell::RefCell<HashMap<String, HashSet<String>>>,
) -> SorobanExpr {
    if let SorobanExpr::FieldAccess { object, field } = &e
        && let Some(n) = var_name_of(object)
    {
        acc.borrow_mut().entry(n).or_default().insert(field.clone());
    }
    map_subexprs(e, &|x| collect_field_reads(x, acc))
}

/// How many times each name is bound (`let`, a match pattern, a `for`
/// variable) or assigned in `stmts`.
pub(crate) fn count_bindings(stmts: &[SorobanStmt], out: &mut HashMap<String, usize>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, .. } => *out.entry(name.clone()).or_default() += 1,
            SorobanStmt::Assign { target, .. } => *out.entry(target.clone()).or_default() += 1,
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                count_bindings(then_body, out);
                count_bindings(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    // A payload binding (`E::V(v0) => ..`) is another
                    // variable of the same name: its field reads say
                    // nothing about a `let v0` read (PR #128 review).
                    if let super::soroban_ir::MatchPattern::EnumVariant { bindings, .. } =
                        &a.pattern
                    {
                        for b in bindings {
                            *out.entry(b.clone()).or_default() += 1;
                        }
                    }
                    count_bindings(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => count_bindings(body, out),
            SorobanStmt::For { var, body, .. } => {
                *out.entry(var.clone()).or_default() += 1;
                count_bindings(body, out);
            }
            _ => {}
        }
    }
}

fn annotate_bound_field_gets(
    stmts: Vec<SorobanStmt>,
    fields: &HashMap<String, HashSet<String>>,
    binds: &HashMap<String, usize>,
    struct_with: &dyn Fn(&SorobanExpr, &HashSet<String>) -> Option<String>,
) -> Vec<SorobanStmt> {
    let rec = |body: Vec<SorobanStmt>| annotate_bound_field_gets(body, fields, binds, struct_with);
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } if is_bare_unwrapped_get(&value)
                && binds.get(&name) == Some(&1)
                && let Some(ty) = fields.get(&name).and_then(|f| struct_with(&value, f)) =>
            {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: annotate_with(value, &ty),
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
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
                body: rec(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
            other => other,
        })
        .collect()
}

/// `get(&k).unwrap().f` → `get::<_, S>(&k).unwrap().f`.
fn annotate_direct_field_get(
    e: SorobanExpr,
    struct_with: &dyn Fn(&SorobanExpr, &HashSet<String>) -> Option<String>,
) -> SorobanExpr {
    let e = map_subexprs(e, &|x| annotate_direct_field_get(x, struct_with));
    match e {
        SorobanExpr::FieldAccess { object, field } if is_bare_unwrapped_get(&object) => {
            let wanted = HashSet::from([field.clone()]);
            let object = match struct_with(&object, &wanted) {
                Some(ty) => Box::new(annotate_with(*object, &ty)),
                None => object,
            };
            SorobanExpr::FieldAccess { object, field }
        }
        other => other,
    }
}

/// Case 1: `RequireAuth(StorageGet)` / `RequireAuthForArgs { address:
/// StorageGet, .. }` → annotate the get `Address`. The value has `require_auth`
/// called on it, so it can only be an `Address`.
fn annotate_auth_target_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    map_exprs_in_stmts(stmts, &auth_target_expr)
}

fn auth_target_expr(expr: SorobanExpr) -> SorobanExpr {
    match expr {
        SorobanExpr::RequireAuth(inner) if matches!(*inner, SorobanExpr::StorageGet { .. }) => {
            SorobanExpr::RequireAuth(Box::new(annotate_with(*inner, "Address")))
        }
        SorobanExpr::RequireAuthForArgs { address, args }
            if matches!(*address, SorobanExpr::StorageGet { .. }) =>
        {
            SorobanExpr::RequireAuthForArgs {
                address: Box::new(annotate_with(*address, "Address")),
                args: Box::new(auth_target_expr(*args)),
            }
        }
        other => map_subexprs(other, &auth_target_expr),
    }
}

/// Case 2: annotate discarded / unused bare gets with `Val`. `tail_is_return` is
/// true when the *last* statement of this list is in tail (return) position —
/// only that statement, in a value-returning function, can be the inferable
/// return value; every earlier `Expr(StorageGet)` is discarded. Mirrors
/// codegen's tail handling: `if`/`match`/`block` propagate tail position into
/// their last statement; loop bodies never do.
fn annotate_gets(
    stmts: Vec<SorobanStmt>,
    tail_is_return: bool,
    used: &HashSet<String>,
    assign_kept: &HashSet<String>,
) -> Vec<SorobanStmt> {
    let last = stmts.len().saturating_sub(1);
    stmts
        .into_iter()
        .enumerate()
        .map(|(i, stmt)| {
            let this_is_tail = tail_is_return && i == last;
            match stmt {
                // Discarded get (not the inferable tail return).
                SorobanStmt::Expr(e)
                    if !this_is_tail && matches!(e, SorobanExpr::StorageGet { .. }) =>
                {
                    let ty = uninferable_get_type(&e);
                    SorobanStmt::Expr(annotate_with(e, ty))
                }
                // Get bound to a never-referenced local — its `V` is unconstrained.
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } if matches!(value, SorobanExpr::StorageGet { .. }) && !used.contains(&name) => {
                    let ty = uninferable_get_type(&value);
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value: annotate_with(value, ty),
                    }
                }
                // Get assigned to a variable whose value is never used, and
                // that only ever holds gets or a hole: nothing fixes its type
                // either (ybx-claim's `let mut claim = todo!(); .. claim =
                // get(..).unwrap();` fell back to `!`, a hard error).
                SorobanStmt::Assign { target, value }
                    if matches!(value, SorobanExpr::StorageGet { .. })
                        && !assign_kept.contains(&target) =>
                {
                    cov_mark::hit!(unused_assigned_get_annotated);
                    let ty = uninferable_get_type(&value);
                    SorobanStmt::Assign {
                        target,
                        value: annotate_with(value, ty),
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: annotate_gets(then_body, this_is_tail, used, assign_kept),
                    else_body: annotate_gets(else_body, this_is_tail, used, assign_kept),
                },
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: annotate_gets(a.body, this_is_tail, used, assign_kept),
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: annotate_gets(body, false, used, assign_kept),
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
                    body: annotate_gets(body, false, used, assign_kept),
                },
                SorobanStmt::Block(body) => {
                    SorobanStmt::Block(annotate_gets(body, this_is_tail, used, assign_kept))
                }
                other => other,
            }
        })
        .collect()
}

/// Wrap a storage get in `CastAs { .., ty }` — codegen lowers this to the
/// `get::<_, ty>(&key)` turbofish.
fn annotate_with(get: SorobanExpr, ty: &str) -> SorobanExpr {
    SorobanExpr::CastAs {
        value: Box::new(get),
        target_type: ty.to_string(),
    }
}

/// The annotation type for an un-inferable get. Plain gets take `Val`; a
/// recovered defaulting-collection getter (`on_missing: Map::new`/`Vec::new`)
/// must take a matching collection type — a `Val` turbofish would clash
/// with the `unwrap_or(C::new(&env))` default (E0308), while a fully-`Val`
/// element type lets the default's generics infer from the turbofish.
fn uninferable_get_type(get: &SorobanExpr) -> &'static str {
    match get {
        SorobanExpr::StorageGet {
            on_missing: Some(miss),
            ..
        } => match miss.as_ref() {
            SorobanExpr::CollectionNew(c) if c == "Map" => {
                "Map<soroban_sdk::Val, soroban_sdk::Val>"
            }
            SorobanExpr::CollectionNew(c) if c == "Vec" => "Vec<soroban_sdk::Val>",
            _ => "Val",
        },
        _ => "Val",
    }
}

// ---------------------------------------------------------------------------
// Un-inferable empty collections (`Map::new`/`Vec::new`) → `Map::<_, Val>` etc.
// ---------------------------------------------------------------------------

/// Value-type-agnostic collection methods: calling one tells rustc nothing about
/// the collection's *value* type, so an empty `Map::new`/`Vec::new` reached only
/// through them leaves `V` unconstrained (E0283). `keys`/`contains_key` are
/// Map-only and also pin the *key* type (from the arg / `Vec<K>` result), so the
/// `_` key placeholder still resolves. `get`/`set`/`values`/`iter`/`push_*` all
/// touch the value type and are deliberately excluded — a collection reached
/// through any of them has a constrained `V` and is left to inference.
fn is_value_agnostic_method(method: &str) -> bool {
    matches!(method, "keys" | "contains_key" | "len" | "is_empty")
}

/// An empty `Map::new(&env)` / `Vec::new(&env)` (a [`SorobanExpr::CollectionNew`]
/// of `"Map"`/`"Vec"`) — the only shape whose element types are unconstrained by
/// construction. A `map![..]`/`vec![..]` literal carries its elements' types.
fn is_empty_map_or_vec(expr: &SorobanExpr) -> bool {
    matches!(expr, SorobanExpr::CollectionNew(c) if c == "Map" || c == "Vec")
}

/// The variable name an expression denotes, if it is a bare variable reference.
/// `Local(i)` renders as `var_i` (see codegen), matching a `let` of that name.
fn var_name_of(expr: &SorobanExpr) -> Option<String> {
    match expr {
        SorobanExpr::Param(n) | SorobanExpr::NamedLocal(n) => Some(n.clone()),
        SorobanExpr::Local(i) => Some(format!("var_{i}")),
        _ => None,
    }
}

/// A storage key a variable holds is read as the key, where the variable
/// is then given something else.
///
/// The wasm local holds a key and then the value read under it (issue #68:
/// aqua-rewards asks its page cache with the key in a local, and writes the
/// page found into the same local). The lift binds the key, and where an
/// `if` gives the local another value it binds the name again, `let mut v
/// = v`, for the arms to assign. One variable cannot be both, and each pass
/// counting the readers of the first binding stops at the second.
///
/// The key is a list of symbols, holes, literals and parameters: it is the
/// same value wherever it is written. Every read of the variable that the
/// first binding reaches is written as the key; so is every read the second
/// reaches before the variable is assigned, where it is assigned a value
/// that is not a key, and the second binding then starts as a hole (a path
/// that assigns nothing would read the key there). Assigned only keys, the
/// second binding starts as the key.
pub fn keys_read_where_their_variable_held_them(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn fixed(e: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::SymbolLiteral(_)
            | SorobanExpr::Param(_)
            | SorobanExpr::BoolLiteral(_)
            | SorobanExpr::U32Literal(_)
            | SorobanExpr::I32Literal(_)
            | SorobanExpr::U64Literal(_)
            | SorobanExpr::I64Literal(_) => true,
            SorobanExpr::CastAs { value, .. } | SorobanExpr::ValConvert { value, .. } => {
                fixed(value)
            }
            e => e.is_never_rooted(),
        }
    }
    fn is_key(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::VecConstruct(items)
            if matches!(items.first(), Some(SorobanExpr::SymbolLiteral(_)))
                && items.iter().all(fixed))
    }
    fn read_as(e: SorobanExpr, idx: u32, key: &SorobanExpr) -> SorobanExpr {
        match e {
            SorobanExpr::Local(i) if i == idx => key.clone(),
            other => map_subexprs(other, &|x| read_as(x, idx, key)),
        }
    }
    /// `st` binds or assigns `name`, at any depth.
    fn writes(st: &SorobanStmt, name: &str) -> bool {
        let mut hit = false;
        for_each_stmt(std::slice::from_ref(st), &mut |s| {
            hit |= matches!(s,
                SorobanStmt::Let { name: n, .. } | SorobanStmt::Assign { target: n, .. }
                    if n == name);
        });
        hit
    }
    /// `st`, which does not write the variable, with its reads as the key.
    fn all_reads(st: SorobanStmt, idx: u32, key: &SorobanExpr) -> SorobanStmt {
        map_bodies(vec![st], &|b| {
            map_exprs_in_stmts(b, &|e| read_as(e, idx, key))
        })
        .pop()
        .expect("one statement in, one out")
    }
    /// `list` ends by leaving the function: nothing after the statement
    /// it is an arm of runs on its path. Not a `break` or a `continue`:
    /// before the optimizer, a loop body may still hold, after one, the
    /// code that runs once the loop is left.
    fn leaves(list: &[SorobanStmt]) -> bool {
        matches!(
            list.last(),
            Some(
                SorobanStmt::Return(_)
                    | SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_))
            )
        )
    }
    /// Rewrites the reads `list` makes before the variable is written.
    /// False once it may have been.
    fn until_written(list: &mut [SorobanStmt], name: &str, idx: u32, key: &SorobanExpr) -> bool {
        for st in list.iter_mut() {
            let taken = std::mem::replace(st, SorobanStmt::Break);
            match taken {
                SorobanStmt::Let {
                    name: n,
                    mutable,
                    value,
                } if n == name => {
                    *st = SorobanStmt::Let {
                        name: n,
                        mutable,
                        value: read_as(value, idx, key),
                    };
                    return false;
                }
                SorobanStmt::Assign { target, value } if target == name => {
                    *st = SorobanStmt::Assign {
                        target,
                        value: read_as(value, idx, key),
                    };
                    return false;
                }
                SorobanStmt::If {
                    condition,
                    mut then_body,
                    mut else_body,
                } => {
                    let condition = read_as(condition, idx, key);
                    // An arm that leaves the function writes nothing the
                    // code after the `if` reads (PR #300 review).
                    let a = until_written(&mut then_body, name, idx, key) || leaves(&then_body);
                    let b = until_written(&mut else_body, name, idx, key) || leaves(&else_body);
                    *st = SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    };
                    if !(a && b) {
                        return false;
                    }
                }
                // What a `match` asks is read before any arm runs, and each
                // arm runs alone (PR #300 review).
                SorobanStmt::Match {
                    scrutinee,
                    mut arms,
                } => {
                    let scrutinee = read_as(scrutinee, idx, key);
                    let mut held = true;
                    for arm in &mut arms {
                        let kept = until_written(&mut arm.body, name, idx, key);
                        held &= kept || leaves(&arm.body);
                    }
                    *st = SorobanStmt::Match { scrutinee, arms };
                    if !held {
                        return false;
                    }
                }
                // So are a `for`'s bounds, before its body's first pass.
                SorobanStmt::For {
                    var,
                    start,
                    end,
                    step,
                    body,
                } if body.iter().any(|s| writes(s, name)) => {
                    *st = SorobanStmt::For {
                        var,
                        start: read_as(start, idx, key),
                        end: read_as(end, idx, key),
                        step,
                        body,
                    };
                    return false;
                }
                other if writes(&other, name) => {
                    // A loop writing it: a read there may come after the
                    // write.
                    *st = other;
                    return false;
                }
                other => *st = all_reads(other, idx, key),
            }
        }
        true
    }
    /// `list` assigns the variable something that is not a key, before it
    /// binds the name again: an assignment after that is to the new
    /// variable, in the rest of the list and whatever it holds (PR #300
    /// review).
    fn given_another(list: &[SorobanStmt], name: &str) -> bool {
        for st in list {
            let inner = match st {
                SorobanStmt::Let { name: n, .. } if n == name => return false,
                SorobanStmt::Assign { target, value } => target == name && !is_key(value),
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => given_another(then_body, name) || given_another(else_body, name),
                SorobanStmt::Match { arms, .. } => {
                    arms.iter().any(|a| given_another(&a.body, name))
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => given_another(body, name),
                _ => false,
            };
            if inner {
                return true;
            }
        }
        false
    }
    map_bodies(stmts, &|mut body| {
        let mut i = 0;
        while i < body.len() {
            let SorobanStmt::Let {
                name,
                mutable: false,
                value: key,
            } = &body[i]
            else {
                i += 1;
                continue;
            };
            let Some(idx) = name
                .strip_prefix("var_")
                .and_then(|n| n.parse::<u32>().ok())
            else {
                i += 1;
                continue;
            };
            if !is_key(key) {
                i += 1;
                continue;
            }
            let (name, key) = (name.clone(), key.clone());
            // The next write of the name, at this level and reading only it.
            let Some(at) = body[i + 1..].iter().position(|s| writes(s, &name)) else {
                i += 1;
                continue;
            };
            let at = i + 1 + at;
            if !matches!(&body[at], SorobanStmt::Let { name: n, mutable: true, value }
                if *n == name && *value == SorobanExpr::Local(idx))
            {
                i += 1;
                continue;
            }
            cov_mark::hit!(key_read_where_its_variable_held_it);
            for st in &mut body[i + 1..at] {
                let taken = std::mem::replace(st, SorobanStmt::Break);
                *st = all_reads(taken, idx, &key);
            }
            let another = given_another(&body[at + 1..], &name);
            if let SorobanStmt::Let { value, .. } = &mut body[at] {
                *value = if another {
                    SorobanExpr::UnknownVal
                } else {
                    key.clone()
                };
            }
            if another {
                let mut rest = body.split_off(at + 1);
                until_written(&mut rest, &name, idx, &key);
                body.append(&mut rest);
            }
            i = at + 1;
        }
        body
    })
}

/// Each expression a body ends in as its value: a tail `Expr`, and the
/// tails of a final `if`, `match` or block, at any depth.
fn for_each_tail_expr(stmts: &[SorobanStmt], f: &mut dyn FnMut(&SorobanExpr)) {
    match stmts.last() {
        Some(SorobanStmt::Expr(tail)) => f(tail),
        Some(SorobanStmt::If {
            then_body,
            else_body,
            ..
        }) => {
            for_each_tail_expr(then_body, f);
            for_each_tail_expr(else_body, f);
        }
        Some(SorobanStmt::Match { arms, .. }) => {
            for arm in arms {
                for_each_tail_expr(&arm.body, f);
            }
        }
        Some(SorobanStmt::Block(body)) => for_each_tail_expr(body, f),
        _ => {}
    }
}

/// A storage key that keys a collection is a `Val` there.
///
/// A key is written as the list its variant encodes to (`vec![&env,
/// Symbol::new(&env, "RewardInvData"), pow, page]`), which a storage call
/// takes as it is. A contract that keeps what it read in a map under the
/// same key (aqua-rewards' cache of reward pages, issue #68) passes the
/// encoded key, one `Val`, to the map: written as the list, the key has the
/// list's type and the map's own keys another (E0308).
///
/// What says a list is a key is a payload: an item after the symbol that is
/// not a symbol. A list of symbols alone may be a list of symbols the
/// contract made (the key of a `Map<Vec<Symbol>, _>`, PR #299 review), and
/// is left as it is unless the same collection is keyed by a list with a
/// payload: then both are keys, and both are `Val`s, as is a name bound to
/// either.
///
/// Where the collection is also asked for a key of another kind (a symbol,
/// a number), it is not the one the contract keyed with this key: the lift
/// took one map for another (aqua-rewards' `get_rewards_info` builds its
/// `Map<Symbol, i128>` result next to the cache). Which key that collection
/// was asked for is not known, and the key is a hole.
///
/// Not for a collection whose type is declared: a parameter, a name made
/// from one, or one the function returns. Its declared type says what its
/// keys are, and a list may be one.
pub fn key_lists_keying_a_collection_are_vals(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    /// What a key argument is.
    #[derive(Clone, Copy, PartialEq)]
    enum Key {
        /// A list headed by a symbol, with a payload.
        Payload,
        /// A list of symbols alone.
        Symbols,
        /// Anything else that is not a hole.
        Other,
    }
    fn list_kind(e: &SorobanExpr) -> Option<Key> {
        let SorobanExpr::VecConstruct(items) = e else {
            return None;
        };
        if !matches!(items.first(), Some(SorobanExpr::SymbolLiteral(_))) {
            return None;
        }
        let symbols = items
            .iter()
            .all(|i| matches!(i, SorobanExpr::SymbolLiteral(_)));
        Some(if symbols { Key::Symbols } else { Key::Payload })
    }
    /// The name an argument is, a copy of it included.
    fn arg_name(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => var_name_of(object),
            e => var_name_of(e),
        }
    }
    /// What the key argument `arg` is, `None` for a hole. `bound` holds
    /// the names bound once to a key list.
    fn arg_kind(arg: &SorobanExpr, bound: &HashMap<String, Key>) -> Option<Key> {
        if arg.is_never_rooted() {
            return None;
        }
        Some(
            list_kind(arg)
                .or_else(|| arg_name(arg).and_then(|n| bound.get(&n).copied()))
                .unwrap_or(Key::Other),
        )
    }
    fn is_keyed(method: &str, args: usize) -> bool {
        matches!(
            (method, args),
            ("set", 2) | ("get" | "get_unchecked" | "contains_key" | "remove", 1)
        )
    }
    /// The expression a chain of updates starts from: `m` of `m.set(a,
    /// b).set(c, d)`, each call the collection with one more entry.
    fn chain_start(e: &SorobanExpr) -> &SorobanExpr {
        match e {
            SorobanExpr::MethodCall { object, method, .. }
                if matches!(method.as_str(), "set" | "remove" | "clone") =>
            {
                chain_start(object)
            }
            e => e,
        }
    }
    fn root(e: &SorobanExpr) -> Option<String> {
        var_name_of(chain_start(e))
    }
    /// `e` is a new map with entries: `Map::new(&env).set(a, b)`.
    fn made_here(e: &SorobanExpr) -> bool {
        matches!(chain_start(e), SorobanExpr::CollectionNew(c) if c == "Map")
            && matches!(e, SorobanExpr::MethodCall { .. })
    }
    fn walk(e: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
        f(e);
        for_each_subexpr(e, &mut |c| walk(c, f));
    }
    // Names bound once to a key list.
    let bound: HashMap<String, Key> = crate::ir::stored_types::single_lets(&stmts)
        .into_iter()
        .filter_map(|(n, v)| Some((n, list_kind(&v)?)))
        .collect();
    let kind = |arg: &SorobanExpr| arg_kind(arg, &bound);
    // The names keyed by a payload key, by another kind of key, and those
    // whose type is declared; and the names made from one another.
    let mut keyed: HashSet<String> = HashSet::new();
    let mut other: HashSet<String> = HashSet::new();
    let mut declared: HashSet<String> = HashSet::new();
    let mut made: Vec<(String, String)> = Vec::new();
    let mut keyed_made = HashSet::new();
    for_each_stmt(&stmts, &mut |s| {
        let mut note = |e: &SorobanExpr| {
            walk(e, &mut |x| {
                if let SorobanExpr::Param(n) = x {
                    declared.insert(n.clone());
                }
                if let SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } = x
                    && is_keyed(method, args.len())
                    && let Some(name) = root(object)
                {
                    match kind(&args[0]) {
                        Some(Key::Payload) => {
                            keyed.insert(name);
                        }
                        Some(Key::Other) => {
                            other.insert(name);
                        }
                        Some(Key::Symbols) | None => {}
                    }
                }
            })
        };
        match s {
            SorobanStmt::Let { name, value, .. }
            | SorobanStmt::Assign {
                target: name,
                value,
            } => {
                note(value);
                if let Some(from) = root(value)
                    && from != *name
                {
                    made.push((name.clone(), from));
                }
                // A map made with its first entries: they are the name's.
                let mut link = value;
                while made_here(value)
                    && let SorobanExpr::MethodCall {
                        object,
                        method,
                        args,
                    } = link
                {
                    if is_keyed(method, args.len())
                        && arg_kind(&args[0], &bound) == Some(Key::Payload)
                    {
                        keyed_made.insert(name.clone());
                    }
                    link = object;
                }
            }
            SorobanStmt::Return(Some(e)) => {
                note(e);
                declared.extend(root(e));
            }
            SorobanStmt::Expr(e)
            | SorobanStmt::If { condition: e, .. }
            | SorobanStmt::Match { scrutinee: e, .. } => note(e),
            SorobanStmt::For { start, end, .. } => {
                note(start);
                note(end);
            }
            _ => {}
        }
    });
    for_each_tail_expr(&stmts, &mut |e| declared.extend(root(e)));
    keyed.extend(keyed_made);
    if keyed.is_empty() {
        return stmts;
    }
    for set in [&mut keyed, &mut other, &mut declared] {
        loop {
            let before = set.len();
            for (a, b) in &made {
                if set.contains(a) || set.contains(b) {
                    set.insert(a.clone());
                    set.insert(b.clone());
                }
            }
            if set.len() == before {
                break;
            }
        }
    }
    struct Names {
        bound: HashMap<String, Key>,
        keyed: HashSet<String>,
        other: HashSet<String>,
        declared: HashSet<String>,
    }
    fn go(e: SorobanExpr, names: &Names) -> SorobanExpr {
        let (object, method, mut args) = match map_subexprs(e, &|x| go(x, names)) {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } => (object, method, args),
            e => return e,
        };
        let name = root(&object).filter(|n| {
            is_keyed(&method, args.len()) && names.keyed.contains(n) && !names.declared.contains(n)
        });
        match name.and_then(|n| Some((n, arg_kind(&args[0], &names.bound)?))) {
            Some((n, Key::Payload)) if names.other.contains(&n) => {
                cov_mark::hit!(key_list_keying_a_collection_of_other_keys_is_a_hole);
                args[0] = SorobanExpr::UnknownVal;
            }
            Some((n, Key::Payload | Key::Symbols)) if !names.other.contains(&n) => {
                cov_mark::hit!(key_list_keying_a_collection_is_a_val);
                let key = std::mem::replace(&mut args[0], SorobanExpr::UnknownVal);
                args[0] = if list_kind(&key).is_some() {
                    annotate_with(annotate_with(key, "Vec<Val>"), "Val")
                } else {
                    annotate_with(key, "Val")
                };
            }
            _ => {}
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        }
    }
    let names = Names {
        bound,
        keyed,
        other,
        declared,
    };
    /// Whether one of the entries a map is made with is under a key that
    /// is neither a key list nor a hole. Asked of the one binding: a later
    /// `let` of the name is another map (PR #300 review).
    fn made_with_another_key(e: &SorobanExpr, names: &Names) -> bool {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } => {
                (is_keyed(method, args.len())
                    && arg_kind(&args[0], &names.bound) == Some(Key::Other))
                    || made_with_another_key(object, names)
            }
            _ => false,
        }
    }
    /// The keys of a map made with its entries and bound to `name`; `mixed`
    /// where the map is also keyed by something that is no key list.
    fn made_keys(e: SorobanExpr, mixed: bool, names: &Names) -> SorobanExpr {
        let SorobanExpr::MethodCall {
            object,
            method,
            mut args,
        } = e
        else {
            return e;
        };
        let object = Box::new(made_keys(*object, mixed, names));
        if is_keyed(&method, args.len())
            && let Some(kind) = arg_kind(&args[0], &names.bound)
        {
            let key = std::mem::replace(&mut args[0], SorobanExpr::UnknownVal);
            args[0] = match kind {
                Key::Payload if mixed => SorobanExpr::UnknownVal,
                Key::Payload | Key::Symbols if !mixed => {
                    cov_mark::hit!(key_of_a_map_made_with_its_entries_is_a_val);
                    if list_kind(&key).is_some() {
                        annotate_with(annotate_with(key, "Vec<Val>"), "Val")
                    } else {
                        annotate_with(key, "Val")
                    }
                }
                _ => key,
            };
        }
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        }
    }
    let stmts = map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|st| match st {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } if made_here(&value)
                    && names.keyed.contains(&name)
                    && !names.declared.contains(&name) =>
                {
                    let mixed =
                        names.other.contains(&name) || made_with_another_key(&value, &names);
                    let value = made_keys(value, mixed, &names);
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    }
                }
                SorobanStmt::Assign { target, value }
                    if made_here(&value)
                        && names.keyed.contains(&target)
                        && !names.declared.contains(&target) =>
                {
                    let mixed =
                        names.other.contains(&target) || made_with_another_key(&value, &names);
                    let value = made_keys(value, mixed, &names);
                    SorobanStmt::Assign { target, value }
                }
                st => st,
            })
            .collect()
    });
    map_exprs_in_stmts(stmts, &|e| go(e, &names))
}

/// Annotate empty `Map::new`/`Vec::new` collections whose value type the lifter
/// lost and which no usage constrains, so rustc cannot infer `V` (E0283). Pins
/// only the value param to `Val` (`Map::<_, Val>` / `Vec::<Val>`), leaving the
/// key to inference — faithful, since every concrete `Map<K, V>`/`Vec<T>` is a
/// `Map<_, Val>`/`Vec<Val>` at the host level. Fires only when the collection is
/// reached *exclusively* through value-type-agnostic methods
/// ([`is_value_agnostic_method`]); a collection fed a typed value (`set`,
/// `push_back`) or whose `get` result is consumed typed has a constrained `V`
/// and is left untouched, so this can never over-constrain a typed collection
/// (worst case it is a no-op).
///
/// `referenced` / `value_pinned` are **scope-flat** — names accumulate into one
/// function-wide set, not per lexical scope. A same-name binding shadowed across
/// scopes (an outer pinned `m`, an inner agnostic `m`) would therefore leave the
/// inner `let` un-annotated. That direction is safe: it is an *under*-annotation
/// (a fixable `E0283` left honest), never a wrong `Val` pin on a typed
/// collection. The lifter's unique `var_N` local numbering makes such a collision
/// effectively impossible, so this stays a flat scan (matching the shipped
/// `annotate_uninferable_gets` machinery).
pub fn annotate_uninferable_collections(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let referenced = collect_referenced_names(&stmts);
    let mut value_pinned = HashSet::new();
    collect_value_pinning_names(&stmts, &mut value_pinned);
    // 1) Inline receivers — `Map::new(&env).keys()`, `Map::new(&env).contains_key(k)`.
    let stmts = map_exprs_in_stmts(stmts, &annotate_inline_collection);
    // 2) Let-bound collections no use types at all (issue #66): both
    //    params pinned, `Map::<Val, Val>`.
    let mut type_fixed = HashSet::new();
    collect_type_fixing_names(&stmts, &mut type_fixed);
    let stmts = annotate_type_free_lets(stmts, &type_fixed);
    // 3) Let-bound collections used only value-agnostically:
    //    `let m = Map::new(&env); … m.contains_key(k)`.
    annotate_let_collections(stmts, &referenced, &value_pinned)
}

/// The full `Val` type of an empty collection, or of a storage read that
/// defaults to one, whose key and value types nothing fixes: an unused
/// `let m = Map::new(&env)`, or aqua's `let reward_gauges_map =
/// get(&k).unwrap_or(Map::new(&env)); reward_gauges_map.values();` (E0282 /
/// E0283, issue #66). Faithful: the host stores a map of `Val`s, and the
/// SDK's conversion to any `Map<K, V>` / `Vec<T>` checks only that the
/// object is a map / vector, so a read traps exactly where the original's
/// did.
fn type_free_collection_type(value: &SorobanExpr) -> Option<&'static str> {
    let empty = |e: &SorobanExpr| match e {
        SorobanExpr::CollectionNew(c) if c == "Map" => Some("Map<Val, Val>"),
        SorobanExpr::CollectionNew(c) if c == "Vec" => Some("Vec<Val>"),
        _ => None,
    };
    match value {
        SorobanExpr::StorageGet {
            on_missing: Some(miss),
            ..
        } => empty(miss),
        other => empty(other),
    }
}

/// `v.first_index_of(x).unwrap()` right before an `if` on whether that
/// index was found is moved under the test.
///
/// The lift names the index of a decoded `first_index_of` result
/// `.unwrap()` and binds it where the contract loads it, which may be
/// ahead of the contract's own test for "not found". The contract makes no
/// call there: bound first, the `.unwrap()` trapped where the contract
/// goes on to its test (reflector's `expires` raises `AssetMissing` for an
/// asset that is not listed, and `extend_asset_ttl` likewise).
///
/// A discarded `.unwrap()` is dropped: the `if` decides what "not found"
/// does. A bound one moves to the start of the arm where the index was
/// found, or after the `if` where the other arm leaves and the found arm
/// is empty (an arm with statements may change the list the lookup reads,
/// and the lookup would then run on the changed list). It stays where it
/// is otherwise, and when the name is read where the index may not be
/// there.
pub fn bind_a_found_index_under_its_test(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    /// The `first_index_of` call `e` unwraps.
    fn unwrapped(e: &SorobanExpr) -> Option<&SorobanExpr> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "unwrap"
                && args.is_empty()
                && matches!(&**object, SorobanExpr::MethodCall { method, .. }
                    if method == "first_index_of") =>
            {
                Some(object)
            }
            _ => None,
        }
    }
    /// Whether `cond` holds exactly when `option` is `Some` (`true`) or
    /// exactly when it is `None` (`false`).
    fn tests(cond: &SorobanExpr, option: &SorobanExpr) -> Option<bool> {
        match cond {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if args.is_empty() && **object == *option => match method.as_str() {
                "is_some" => Some(true),
                "is_none" => Some(false),
                _ => None,
            },
            SorobanExpr::Not(inner) => tests(inner, option).map(|found| !found),
            SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            } => match (&**then_val, &**else_val) {
                (SorobanExpr::I32Literal(1), SorobanExpr::I32Literal(0)) => tests(cond, option),
                (SorobanExpr::I32Literal(0), SorobanExpr::I32Literal(1)) => {
                    tests(cond, option).map(|found| !found)
                }
                _ => None,
            },
            _ => None,
        }
    }
    fn leaves(list: &[SorobanStmt]) -> bool {
        list.iter().any(|s| {
            matches!(
                s,
                SorobanStmt::Return(_)
                    | SorobanStmt::Break
                    | SorobanStmt::Continue
                    | SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_))
            )
        })
    }
    map_bodies(stmts, &|list| {
        let mut out: Vec<SorobanStmt> = Vec::with_capacity(list.len());
        let mut rest = list.into_iter().peekable();
        while let Some(stmt) = rest.next() {
            let (value, name) = match &stmt {
                SorobanStmt::Expr(e) => (e, None),
                SorobanStmt::Let {
                    name,
                    mutable: false,
                    value,
                } => (value, Some(name.clone())),
                _ => {
                    out.push(stmt);
                    continue;
                }
            };
            let found = unwrapped(value).and_then(|option| match rest.peek() {
                Some(SorobanStmt::If { condition, .. }) => tests(condition, option),
                _ => None,
            });
            let Some(found) = found else {
                out.push(stmt);
                continue;
            };
            let Some(name) = name else {
                cov_mark::hit!(discarded_index_unwrap_before_its_test_dropped);
                continue;
            };
            let Some(SorobanStmt::If {
                condition,
                mut then_body,
                mut else_body,
            }) = rest.next()
            else {
                unreachable!("peeked an if");
            };
            let after: Vec<SorobanStmt> = rest.by_ref().collect();
            let reads = |list: &[SorobanStmt]| collect_referenced_names(list).contains(&name);
            let (found_arm, other_arm) = if found {
                (&mut then_body, &else_body)
            } else {
                (&mut else_body, &then_body)
            };
            let read_after = reads(&after);
            let place = if reads(other_arm) {
                0
            } else if !read_after {
                1
            } else if leaves(other_arm) && found_arm.is_empty() {
                2
            } else {
                0
            };
            match place {
                1 => {
                    cov_mark::hit!(index_unwrap_bound_under_its_test);
                    found_arm.insert(0, stmt);
                    out.push(SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    });
                }
                2 => {
                    cov_mark::hit!(index_unwrap_bound_after_its_test);
                    out.push(SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    });
                    out.push(stmt);
                }
                _ => {
                    out.push(stmt);
                    out.push(SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    });
                }
            }
            rest = after.into_iter().peekable();
        }
        out
    })
}

/// Applies `f` to every body in `stmts`, innermost first, and to `stmts`.
fn map_bodies(
    stmts: Vec<SorobanStmt>,
    f: &dyn Fn(Vec<SorobanStmt>) -> Vec<SorobanStmt>,
) -> Vec<SorobanStmt> {
    let rec = |b| map_bodies(b, f);
    f(stmts
        .into_iter()
        .map(|st| match st {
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
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
                body: rec(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
            other => other,
        })
        .collect())
}

/// Applies `f` to every statement in `stmts`, at any depth.
fn for_each_stmt(stmts: &[SorobanStmt], f: &mut dyn FnMut(&SorobanStmt)) {
    for st in stmts {
        f(st);
        match st {
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                for_each_stmt(then_body, f);
                for_each_stmt(else_body, f);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    for_each_stmt(&a.body, f);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => for_each_stmt(body, f),
            _ => {}
        }
    }
}

/// A statement `m.set(a, x).set(b, y);` runs one call after the other: the
/// SDK's mutators return `()`, so the chain is no Rust (E0599, issue #66:
/// aqua's `get_rewards_info`, blend's `bad_debt`). Only on a variable. A
/// `set` made again leaves the map as it was; an element pushed again does
/// not, so a chain of pushes one of which also runs as a statement of its
/// own (the lift may carry its result into the chain) is left as it is; with
/// a hole in it, neither run gets as far as pushing.
pub fn unfold_mutation_statements(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut ran = Vec::new();
    for_each_stmt(&stmts, &mut |s| {
        if let SorobanStmt::Expr(e) = s {
            ran.push(e.clone());
        }
    });
    let links = |e: &SorobanExpr| -> Option<Vec<SorobanStmt>> {
        let mut calls = Vec::new();
        let mut cur = e;
        while let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = cur
            && matches!(
                (method.as_str(), args.len()),
                ("set" | "insert", 2) | ("push_back" | "push_front", 1)
            )
        {
            let holed = |e: &SorobanExpr| expr_any(e, &|x| x.is_never_rooted());
            if cur != e && method != "set" && ran.contains(cur) && !holed(cur) {
                return None;
            }
            calls.push((method, args));
            cur = object;
        }
        if calls.len() < 2 || var_name_of(cur).is_none() {
            return None;
        }
        let link = |(method, args): (&String, &Vec<SorobanExpr>)| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(cur.clone()),
                method: method.clone(),
                args: args.clone(),
            })
        };
        Some(calls.into_iter().rev().map(link).collect())
    };
    map_bodies(stmts, &|body| {
        body.into_iter()
            .flat_map(|st| {
                let unfolded = match &st {
                    SorobanStmt::Expr(e) => links(e),
                    _ => None,
                };
                match unfolded {
                    Some(l) => {
                        cov_mark::hit!(mutation_statement_unfolded);
                        l
                    }
                    None => vec![st],
                }
            })
            .collect()
    })
}

/// An element read from a new vector nothing in its scope fills
/// (`let v = Vec::new(&env); … v.get_unchecked(0)`) always traps, which the
/// contract does not: the lift lost what fills it, or whose slot it is
/// (issue #66: blend-backstop's reward zone). The element is a hole.
///
/// On the finished body: only its `let`s are the scopes Rust sees.
pub fn hole_reads_of_unfilled_vectors(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn is(e: &SorobanExpr, name: &str) -> bool {
        var_name_of(e).as_deref() == Some(name)
    }
    fn element<'a>(e: &'a SorobanExpr, name: &str) -> Option<&'a [SorobanExpr]> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if matches!(method.as_str(), "get" | "get_unchecked")
                && args.len() == 1
                && is(object, name) =>
            {
                Some(args)
            }
            _ => None,
        }
    }
    // Is `name` used in `e` but to read an element or its length?
    fn filled(e: &SorobanExpr, name: &str) -> bool {
        if is(e, name) {
            return true;
        }
        if let Some(args) = element(e, name) {
            return args.iter().any(|a| filled(a, name));
        }
        if let SorobanExpr::MethodCall { object, method, .. } = e
            && matches!(method.as_str(), "len" | "is_empty")
            && is(object, name)
        {
            return false;
        }
        let mut any = false;
        for_each_subexpr(e, &mut |c| any = any || filled(c, name));
        any
    }
    fn hole(e: SorobanExpr, name: &str) -> SorobanExpr {
        if element(&e, name).is_some() {
            cov_mark::hit!(unfilled_vector_element_holed);
            return SorobanExpr::UnknownVal;
        }
        map_subexprs(e, &|c| hole(c, name))
    }
    map_bodies(stmts, &|mut body| {
        for i in 0..body.len() {
            let SorobanStmt::Let { name, value, .. } = &body[i] else {
                continue;
            };
            if !matches!(value, SorobanExpr::CollectionNew(c) if c == "Vec") {
                continue;
            }
            let name = name.clone();
            let end = body[i + 1..]
                .iter()
                .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if *n == name))
                .map_or(body.len(), |k| i + 1 + k);
            let scope = &body[i + 1..end];
            let mut any = false;
            for_each_stmt(scope, &mut |s| {
                any = any
                    || matches!(s, SorobanStmt::Assign { target, .. } | SorobanStmt::Let { name: target, .. }
                        if *target == name);
            });
            for_each_expr_in_stmts(scope, &mut |e| any = any || filled(e, &name));
            if !any {
                let held = map_exprs_in_stmts(body[i + 1..end].to_vec(), &|e| hole(e, &name));
                body.splice(i + 1..end, held);
            }
        }
        body
    })
}

/// A loop over a vector whose counter the lift lost reads element `0` on every
/// pass, and reads it before the exit test, itself lost: `loop { let x =
/// v.get_unchecked(0); if todo!() { break } .. }`. On an empty vector the
/// contract leaves the loop, and this trapped (issue #66: the blend pools'
/// `update_pool` and `new_auction`). The test comes first, and the element is
/// one of an unknown index. A vector the loop changes may well be read at its
/// head each time: only the order is fixed there.
pub fn read_loop_elements_after_the_exit_test(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // `v.get_unchecked(<constant>)` or `v.get(<constant>)`, and `v`.
    fn element(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if matches!(method.as_str(), "get" | "get_unchecked")
                && matches!(
                    args.as_slice(),
                    [SorobanExpr::U32Literal(_)
                        | SorobanExpr::I32Literal(_)
                        | SorobanExpr::I64Literal(_)]
                ) =>
            {
                var_name_of(object)
            }
            _ => None,
        }
    }
    fn changes(body: &[SorobanStmt], v: &str) -> bool {
        let mut found = false;
        for_each_stmt(body, &mut |s| {
            found = found
                || matches!(s, SorobanStmt::Assign { target, .. } | SorobanStmt::Let { name: target, .. }
                    if target == v);
        });
        for_each_expr_in_stmts(body, &mut |e| {
            found = found
                || expr_any(e, &|x| {
                    matches!(x, SorobanExpr::MethodCall { object, method, .. }
                        if (IN_PLACE_MUTATORS.contains(&method.as_str())
                            || matches!(method.as_str(), "pop_front" | "pop_back"))
                            && var_name_of(object).as_deref() == Some(v))
                });
        });
        found
    }
    let in_loop = |mut body: Vec<SorobanStmt>| {
        let reads = body
            .iter()
            .take_while(|s| matches!(s, SorobanStmt::Let { value, .. } if element(value).is_some()))
            .count();
        let exit = body.get(reads).is_some_and(|s| {
            matches!(s, SorobanStmt::If { condition, then_body, else_body }
                if condition.is_never_rooted()
                    && else_body.is_empty()
                    && matches!(then_body.as_slice(), [SorobanStmt::Break]))
        });
        if reads == 0 || !exit {
            return body;
        }
        cov_mark::hit!(loop_element_read_after_the_exit_test);
        let test = body.remove(reads);
        body.insert(0, test);
        for i in 1..=reads {
            let SorobanStmt::Let { value, .. } = &body[i] else {
                continue;
            };
            let unchanged = element(value).is_some_and(|v| !changes(&body, &v));
            if let SorobanStmt::Let {
                value: SorobanExpr::MethodCall { args, .. },
                ..
            } = &mut body[i]
                && unchanged
            {
                args[0] = SorobanExpr::UnknownVal;
            }
        }
        body
    };
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: in_loop(body),
                },
                s => s,
            })
            .collect()
    })
}

/// Does anything in `stmts`, at any depth, call another contract?
pub(crate) fn runs_a_contract_call(stmts: &[SorobanStmt]) -> bool {
    let mut found = false;
    for_each_expr_in_stmts(stmts, &mut |e| {
        found |= expr_any(e, &|e| {
            matches!(
                e,
                SorobanExpr::InvokeContract { .. } | SorobanExpr::TryInvokeContract { .. }
            )
        });
    });
    found
}

/// The value a function returns off a contract call it has already made as a
/// statement: the lift emits the call where it happens and repeats it where
/// its value is used, so aqua's `get_reserves` asked the pool twice where the
/// bytecode asks once (issue #66). The call is bound where it is made and the
/// value is read off the binding. A vector returned, or one of whose elements
/// is, has the type the signature gives it. Not across another contract call:
/// the value may be a second call's, made after it.
pub fn bind_returned_calls(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn call_in(e: &SorobanExpr) -> Option<&SorobanExpr> {
        match e {
            SorobanExpr::InvokeContract { .. } => Some(e),
            SorobanExpr::MethodCall { object, .. } => call_in(object),
            SorobanExpr::ValConvert { value, .. } => call_in(value),
            _ => None,
        }
    }
    fn replace(e: SorobanExpr, call: &SorobanExpr, with: &SorobanExpr) -> SorobanExpr {
        if e == *call {
            with.clone()
        } else {
            map_subexprs(e, &|c| replace(c, call, with))
        }
    }
    let Some(SorobanStmt::Expr(tail) | SorobanStmt::Return(Some(tail))) = stmts.last() else {
        return stmts;
    };
    let Some(call) = call_in(tail).cloned() else {
        return type_returned_collection(stmts);
    };
    // The value itself, or an element read off it.
    let element = |e: &SorobanExpr| {
        matches!(e, SorobanExpr::MethodCall { object, method, .. }
            if method == "get_unchecked" && **object == call
                || method == "unwrap" && matches!(object.as_ref(),
                    SorobanExpr::MethodCall { object, method, .. }
                        if method == "get" && **object == call))
    };
    let mut typed = call.clone();
    if (*tail == call || element(tail))
        && let SorobanExpr::InvokeContract { return_type, .. } = &mut typed
        && return_type.as_deref() == Some("Vec<Val>")
    {
        *return_type = Some("Vec<_>".into());
    }
    let last = stmts.len() - 1;
    let made = stmts[..last]
        .iter()
        .rposition(|s| matches!(s, SorobanStmt::Expr(e) if *e == call));
    let made = made.filter(|i| !runs_a_contract_call(&stmts[i + 1..last]));
    let used = |s: &SorobanStmt| collect_referenced_names(std::slice::from_ref(s));
    let value = match made {
        Some(i) if !stmts.iter().any(|s| used(s).contains("result")) => {
            cov_mark::hit!(returned_call_bound);
            stmts[i] = SorobanStmt::Let {
                name: "result".into(),
                mutable: false,
                value: typed,
            };
            SorobanExpr::NamedLocal("result".into())
        }
        _ => typed,
    };
    if let Some(SorobanStmt::Expr(tail) | SorobanStmt::Return(Some(tail))) = stmts.last_mut() {
        *tail = replace(tail.clone(), &call, &value);
    }
    stmts
}

/// `let v = invoke::<Vec<Val>>(..); .. v` (or an element read off `v`): the
/// signature types what is returned.
fn type_returned_collection(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn read_off(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::MethodCall { object, method, .. }
                if matches!(method.as_str(), "get_unchecked" | "get" | "unwrap") =>
            {
                read_off(object)
            }
            SorobanExpr::ValConvert { value, .. } => read_off(value),
            SorobanExpr::Param(_) => None,
            e => var_name_of(e),
        }
    }
    let returned = match stmts.last() {
        Some(SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e))) => read_off(e),
        _ => None,
    };
    let Some(returned) =
        returned.filter(|n| crate::ir::stored_types::single_lets(&stmts).contains_key(n))
    else {
        return stmts;
    };
    stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::Let {
                name,
                mutable,
                value:
                    SorobanExpr::InvokeContract {
                        address,
                        function,
                        args,
                        return_type: Some(ty),
                        site,
                    },
            } if name == returned && matches!(ty.as_str(), "Vec<Val>" | "Map<Val, Val>") => {
                cov_mark::hit!(returned_collection_typed_by_signature);
                let open = if ty.starts_with("Vec") {
                    "Vec<_>"
                } else {
                    "Map<_, _>"
                };
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: SorobanExpr::InvokeContract {
                        address,
                        function,
                        args,
                        return_type: Some(open.to_string()),
                        site,
                    },
                }
            }
            s => s,
        })
        .collect()
}

/// An element of a returned tuple read from a local of another type than the
/// signature's is another value's (issue #66: aqua's `init_standard_pool`
/// returned the payment amount, a `u128`, for the pool's hash). It is a hole.
pub fn hole_mistyped_tuple_elements(
    mut stmts: Vec<SorobanStmt>,
    ret: &ScSpecTypeDef,
) -> Vec<SorobanStmt> {
    let ScSpecTypeDef::Tuple(types) = ret else {
        return stmts;
    };
    let lets = crate::ir::stored_types::single_lets(&stmts);
    let mut stale: Vec<(String, String)> = Vec::new();
    if let Some(
        SorobanStmt::Expr(SorobanExpr::TupleConstruct(items))
        | SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(items))),
    ) = stmts.last_mut()
        && items.len() == types.value_types.len()
    {
        for (item, want) in items.iter_mut().zip(types.value_types.iter()) {
            let have = var_name_of(item).and_then(|n| match lets.get(&n) {
                Some(SorobanExpr::CastAs { target_type, .. }) => Some(target_type.as_str()),
                _ => None,
            });
            // A local that also held another value before: what it held then
            // was that value's, not the element (`let mut v = amount; if ..
            // { v = digest }`).
            if let Some(name) = var_name_of(item)
                && let Some(want) = crate::pipeline::spec_type_to_string(want)
            {
                stale.push((name, want));
            }
            // An element of a vector of `Val`s was decoded; the lift lost it.
            if let SorobanExpr::MethodCall { object, method, .. } = item
                && method == "get_unchecked"
                && let Some(n) = var_name_of(object)
                && matches!(lets.get(&n), Some(SorobanExpr::CastAs { target_type: t, .. }
                    | SorobanExpr::InvokeContract { return_type: Some(t), .. }) if t == "Vec<Val>")
                && !matches!(want, ScSpecTypeDef::Val)
            {
                cov_mark::hit!(undecoded_tuple_element_holed);
                *item = SorobanExpr::UnknownVal;
                continue;
            }
            let known = |t: &str| {
                matches!(
                    t,
                    "u32" | "i32" | "u64" | "i64" | "u128" | "i128" | "bool" | "Address"
                ) || t.starts_with("BytesN<")
            };
            if let Some(have) = have
                && let Some(want) = crate::pipeline::spec_type_to_string(want)
                && known(have)
                && known(&want)
                && have != want
            {
                cov_mark::hit!(mistyped_tuple_element_holed);
                *item = SorobanExpr::UnknownVal;
            }
        }
    }
    let number = |t: &str| matches!(t, "u32" | "i32" | "u64" | "i64" | "u128" | "i128");
    // The binding the tuple reads is the last of its name: one before it is a
    // value of its own.
    let read: HashMap<String, usize> = stmts
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match s {
            SorobanStmt::Let { name, .. } => Some((name.clone(), i)),
            _ => None,
        })
        .collect();
    for (i, s) in stmts.iter_mut().enumerate() {
        let SorobanStmt::Let {
            name,
            mutable: true,
            value,
        } = s
        else {
            continue;
        };
        if read.get(name.as_str()) != Some(&i) {
            continue;
        }
        let held = var_name_of(value).and_then(|n| match lets.get(&n) {
            Some(SorobanExpr::CastAs { target_type, .. }) => Some(target_type.as_str()),
            _ => None,
        });
        if held.is_some_and(number) && stale.iter().any(|(n, want)| n == name && !number(want)) {
            cov_mark::hit!(stale_tuple_element_holed);
            *value = SorobanExpr::UnknownVal;
        }
    }
    stmts
}

/// A new vector an element of which is compared to a number parameter holds
/// numbers of its type, which nothing else may say (E0282, issue #66: aqua's
/// `swap_chained_strict_receive`, `max_in >= amounts[0]`). An element of it
/// used as a collection is then another vector's: that use is a hole.
pub fn type_vectors_compared_to_params(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    // What a number has no method for. Others it may (`to_xdr`, `clone`).
    const COLLECTION_ONLY: &[&str] = &[
        "get",
        "get_unchecked",
        "len",
        "is_empty",
        "first",
        "first_unchecked",
        "last",
        "contains",
        "contains_key",
        "first_index_of",
        "last_index_of",
        "binary_search",
        "keys",
        "values",
        "iter",
        "slice",
        "set",
        "insert",
        "remove",
        "append",
        "push_back",
        "push_front",
        "pop_back",
        "pop_front",
    ];
    // `v[i]` as the IR writes it: `v.get_unchecked(i)`, `v.get(i).unwrap()`,
    // or the bare `v.get(i)` codegen renders as the first.
    fn element_of(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::ValConvert { value, .. } => element_of(value),
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if matches!(method.as_str(), "get_unchecked" | "get") && args.len() == 1 => {
                var_name_of(object)
            }
            SorobanExpr::MethodCall { object, method, .. } if method == "unwrap" => {
                element_of(object)
            }
            _ => None,
        }
    }
    let number = |e: &SorobanExpr| -> Option<&'static str> {
        let e = match e {
            SorobanExpr::ValConvert { value, .. } => value.as_ref(),
            e => e,
        };
        let name = var_name_of(e)?;
        match params.iter().find(|p| p.name == name)?.type_def {
            ScSpecTypeDef::U32 => Some("u32"),
            ScSpecTypeDef::U64 => Some("u64"),
            ScSpecTypeDef::U128 => Some("u128"),
            ScSpecTypeDef::I128 => Some("i128"),
            _ => None,
        }
    };
    let mut types: HashMap<String, HashSet<&'static str>> = HashMap::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        if let SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b) = e
        {
            for (x, y) in [(a, b), (b, a)] {
                if let (Some(v), Some(t)) = (element_of(x), number(y)) {
                    types.entry(v).or_default().insert(t);
                }
            }
        }
    });
    let lets = crate::ir::stored_types::single_lets(&stmts);
    types.retain(|name, t| {
        t.len() == 1 && matches!(lets.get(name), Some(SorobanExpr::CollectionNew(c)) if c == "Vec")
    });
    if types.is_empty() {
        return stmts;
    }
    let stmts = map_exprs_in_stmts(stmts, &|e| {
        fn go(e: SorobanExpr, types: &HashMap<String, HashSet<&'static str>>) -> SorobanExpr {
            if let SorobanExpr::MethodCall { object, method, .. } = &e
                && COLLECTION_ONLY.contains(&method.as_str())
                && element_of(object).is_some_and(|v| types.contains_key(&v))
            {
                cov_mark::hit!(number_used_as_a_collection_holed);
                return SorobanExpr::UnknownVal;
            }
            map_subexprs(e, &|c| go(c, types))
        }
        go(e, &types)
    });
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: value @ SorobanExpr::CollectionNew(_),
                } if types.contains_key(&name) => {
                    let ty = format!("Vec<{}>", types[&name].iter().next().expect("one"));
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value: annotate_with(value, &ty),
                    }
                }
                s => s,
            })
            .collect()
    })
}

/// An untyped contract call's result compared to the word `2`, the encoding
/// of `Void`, is `is_void()` (issue #66: aqua's config storage answers `None`
/// for a value it does not hold). Rust has no such comparison (E0369).
pub fn void_call_results(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let raw: HashSet<String> = crate::ir::stored_types::single_lets(&stmts)
        .into_iter()
        .filter(|(_, v)| is_raw_val_invoke(v))
        .map(|(n, _)| n)
        .collect();
    fn go(e: SorobanExpr, raw: &HashSet<String>) -> SorobanExpr {
        use SorobanExpr as E;
        let e = map_subexprs(e, &|c| go(c, raw));
        let equal = matches!(e, E::Eq(..));
        match e {
            E::Eq(a, b) | E::Ne(a, b)
                if matches!(*b, E::I64Literal(2))
                    && (is_raw_val_invoke(&a)
                        || var_name_of(&a).is_some_and(|n| raw.contains(&n))) =>
            {
                cov_mark::hit!(void_call_result_tested);
                let test = E::MethodCall {
                    object: a,
                    method: "is_void".to_string(),
                    args: Vec::new(),
                };
                if equal { test } else { E::Not(Box::new(test)) }
            }
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &raw))
}

/// The result of an untyped contract call, by what is done with it (issue
/// #66: aqua's calls to its pools and gauges):
///
/// - a key looked up in it: a `Map<_, Val>`; an element read by a constant
///   index: a `Vec<Val>` (a tuple is one too). The SDK checks only which
///   collection it is, as the contract did;
/// - a collection returned as it is: the signature's own collection type;
/// - compared to a number, its decode was lost: a hole (a test for `Void` is
///   [`void_call_results`]'s).
///
/// Only for a result bound once and never assigned.
pub fn type_call_results(stmts: Vec<SorobanStmt>, ret: Option<&ScSpecTypeDef>) -> Vec<SorobanStmt> {
    fn deep(e: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
        f(e);
        for_each_subexpr(e, &mut |c| deep(c, f));
    }
    let lets = crate::ir::stored_types::single_lets(&stmts);
    let raw: HashSet<String> = lets
        .iter()
        .filter(|(_, v)| is_raw_val_invoke(v))
        .map(|(n, _)| n.clone())
        .collect();
    let mut uses = MapUses::default();
    collect_map_uses(&stmts, &mut uses);
    // A result tested for `Void` is a `Val`: typed as a collection it would
    // trap on the `Void` the contract handles, and has no `is_void`.
    let mut tested: HashSet<String> = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            if let SorobanExpr::MethodCall { object, method, .. } = e
                && method == "is_void"
            {
                tested.extend(var_name_of(object));
            }
        })
    });
    let mut types: HashMap<String, String> = HashMap::new();
    let mut mixed: HashSet<String> = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            let SorobanExpr::MethodCall {
                object,
                method,
                args,
            } = e
            else {
                return;
            };
            let Some(name) = var_name_of(object).filter(|n| raw.contains(n)) else {
                return;
            };
            let ty = match (method.as_str(), args.as_slice()) {
                // Asked only for lost keys, its key type is open.
                ("contains_key", [_]) if uses.asked_only_for_holes(&name) => "Map<Val, Val>",
                ("contains_key", [_]) => "Map<_, Val>",
                ("get_unchecked", [SorobanExpr::U32Literal(_) | SorobanExpr::I32Literal(_)]) => {
                    "Vec<Val>"
                }
                _ => return,
            };
            if types
                .insert(name.clone(), ty.to_string())
                .is_some_and(|t| t != ty)
            {
                mixed.insert(name);
            }
        })
    });
    types.retain(|n, _| !mixed.contains(n) && !tested.contains(n));
    // What is read off a tested result was decoded; the lift lost it.
    fn undecoded(e: SorobanExpr, tested: &HashSet<String>) -> SorobanExpr {
        if let SorobanExpr::MethodCall { object, method, .. } = &e
            && matches!(
                method.as_str(),
                "contains_key" | "get" | "get_unchecked" | "len"
            )
            && var_name_of(object).is_some_and(|n| tested.contains(&n))
        {
            cov_mark::hit!(void_tested_result_read_holed);
            return SorobanExpr::UnknownVal;
        }
        map_subexprs(e, &|c| undecoded(c, tested))
    }
    tested.retain(|n| raw.contains(n));
    let stmts = if tested.is_empty() {
        stmts
    } else {
        map_exprs_in_stmts(stmts, &|e| undecoded(e, &tested))
    };
    // A collection the function returns as it is.
    if let Some(SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e))) = stmts.last()
        && let Some(name) = var_name_of(e)
        && let Some(SorobanExpr::InvokeContract { return_type, .. }) = lets.get(&name)
        && let Some(want) = ret.and_then(crate::pipeline::spec_type_to_string)
        && let Some(have) = return_type.as_deref()
        && have != want
        && ((have == "Vec<Val>" && want.starts_with("Vec<"))
            || (have == "Map<Val, Val>" && want.starts_with("Map<")))
    {
        cov_mark::hit!(returned_call_collection_typed);
        types.insert(name, want);
    }
    let word = |e: &SorobanExpr| {
        let mut e = e;
        while let SorobanExpr::ValConvert { value, .. } | SorobanExpr::SretResult(value) = e {
            e = value;
        }
        is_raw_val_invoke(e)
            || var_name_of(e).is_some_and(|n| raw.contains(&n) && !types.contains_key(&n))
    };
    fn compared(e: SorobanExpr, word: &dyn Fn(&SorobanExpr) -> bool) -> SorobanExpr {
        use SorobanExpr as E;
        let e = map_subexprs(e, &|c| compared(c, word));
        match &e {
            E::Eq(a, b) | E::Ne(a, b) | E::Lt(a, b) | E::Le(a, b) | E::Gt(a, b) | E::Ge(a, b)
                if (word(a) && !word(b)) || (word(b) && !word(a)) =>
            {
                cov_mark::hit!(undecoded_call_result_compared_holed);
                E::UnknownVal
            }
            _ => e,
        }
    }
    let stmts = map_exprs_in_stmts(stmts, &|e| compared(e, &word));
    if types.is_empty() {
        return stmts;
    }
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value:
                        SorobanExpr::InvokeContract {
                            address,
                            function,
                            args,
                            site,
                            ..
                        },
                } if types.contains_key(&name) => {
                    cov_mark::hit!(call_result_typed_by_use);
                    SorobanStmt::Let {
                        value: SorobanExpr::InvokeContract {
                            address,
                            function,
                            args,
                            return_type: Some(types[&name].clone()),
                            site,
                        },
                        name,
                        mutable,
                    }
                }
                s => s,
            })
            .collect()
    })
}

/// A `sha256` or `keccak256` digest is a `Hash<32>`, which nothing stores,
/// returns or keys a map with: there it is written as the `BytesN<32>` it
/// holds (issue #66: aqua keys its pools by the digest of their parameters).
pub fn digests_as_bytes(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use SorobanExpr as E;
    fn digest(e: E) -> E {
        match e {
            E::CryptoSha256(_) | E::CryptoKeccak256(_) => {
                cov_mark::hit!(digest_written_as_bytes);
                E::MethodCall {
                    object: Box::new(e),
                    method: "to_bytes".to_string(),
                    args: Vec::new(),
                }
            }
            e => e,
        }
    }
    fn go(e: E) -> E {
        match map_subexprs(e, &go) {
            E::MethodCall {
                object,
                method,
                mut args,
            } if method == "set" && args.len() == 2 => {
                let value = args.pop().expect("two");
                let key = args.pop().expect("two");
                E::MethodCall {
                    object,
                    method,
                    args: vec![digest(key), digest(value)],
                }
            }
            e => e,
        }
    }
    let stmts = map_exprs_in_stmts(stmts, &go);
    // Is the binding `body[i]` makes of `name` assigned before another takes
    // the name?
    fn reassigned(body: &[SorobanStmt], i: usize, name: &str) -> bool {
        let rest = &body[i + 1..];
        let end = rest
            .iter()
            .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if n == name))
            .unwrap_or(rest.len());
        let mut found = false;
        for_each_stmt(&rest[..end], &mut |s| {
            found |= matches!(s, SorobanStmt::Assign { target, .. } if target == name);
        });
        found
    }
    map_bodies(stmts, &|body| {
        // One variable, one type: a digest assigned over takes its first
        // value along.
        let first: Vec<bool> = body
            .iter()
            .enumerate()
            .map(|(i, s)| {
                matches!(s, SorobanStmt::Let { name, mutable: true, .. }
                    if reassigned(&body, i, name))
            })
            .collect();
        body.into_iter()
            .zip(first)
            .map(|(s, first)| match s {
                SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
                    target,
                    value: digest(value),
                },
                SorobanStmt::Let {
                    name,
                    mutable: true,
                    value,
                } if first => SorobanStmt::Let {
                    name,
                    mutable: true,
                    value: digest(value),
                },
                s => s,
            })
            .collect()
    })
}

/// [`digests_as_bytes`] for a digest bound to a name: the name is a
/// `Hash<32>` wherever it is read, and where it keys or fills a map, or is
/// returned as a declared `BytesN<N>` (alone or in a tuple), it is written
/// `name.to_bytes()` (E0277 and E0308, PR #293 review: aqua's
/// `init_standard_pool` binds the digest of its pool's parameters, keys the
/// pool's record with it and returns it beside the pool's address).
pub fn bound_digests_as_bytes(
    stmts: Vec<SorobanStmt>,
    ret: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    use SorobanExpr as E;
    let names: HashSet<String> = crate::ir::stored_types::single_lets(&stmts)
        .into_iter()
        .filter(|(_, v)| matches!(v, E::CryptoSha256(_) | E::CryptoKeccak256(_)))
        .map(|(n, _)| n)
        .collect();
    if names.is_empty() {
        return stmts;
    }
    /// `e` as bytes, if it is one of `names` or a copy of one.
    fn bytes(e: E, names: &HashSet<String>) -> E {
        let name = match &e {
            E::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => var_name_of(object),
            other => var_name_of(other),
        };
        if !name.is_some_and(|n| names.contains(&n)) {
            return e;
        }
        cov_mark::hit!(bound_digest_written_as_bytes);
        let object = match e {
            E::MethodCall { object, .. } => object,
            other => Box::new(other),
        };
        E::MethodCall {
            object,
            method: "to_bytes".to_string(),
            args: Vec::new(),
        }
    }
    fn go(e: E, names: &HashSet<String>) -> E {
        match map_subexprs(e, &|c| go(c, names)) {
            E::MethodCall {
                object,
                method,
                args,
            } if method == "set" && args.len() == 2 => E::MethodCall {
                object,
                method,
                args: args.into_iter().map(|a| bytes(a, names)).collect(),
            },
            e => e,
        }
    }
    fn declared(e: &mut E, ty: &ScSpecTypeDef, names: &HashSet<String>) {
        if matches!(ty, ScSpecTypeDef::BytesN(_)) {
            *e = bytes(std::mem::replace(e, E::UnknownVal), names);
        } else if let (ScSpecTypeDef::Tuple(t), E::TupleConstruct(items)) = (ty, e)
            && t.value_types.len() == items.len()
        {
            for (item, ty) in items.iter_mut().zip(t.value_types.iter()) {
                declared(item, ty, names);
            }
        }
    }
    fn returned(
        stmts: &mut [SorobanStmt],
        ret: &ScSpecTypeDef,
        is_tail: bool,
        names: &HashSet<String>,
    ) {
        let last = stmts.len().saturating_sub(1);
        for (i, stmt) in stmts.iter_mut().enumerate() {
            let tail = is_tail && i == last;
            match stmt {
                SorobanStmt::Return(Some(e)) => declared(e, ret, names),
                SorobanStmt::Expr(e) if tail => declared(e, ret, names),
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    returned(then_body, ret, tail, names);
                    returned(else_body, ret, tail, names);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        returned(&mut arm.body, ret, tail, names);
                    }
                }
                SorobanStmt::Block(body) => returned(body, ret, tail, names),
                SorobanStmt::Loop { body } | SorobanStmt::For { body, .. } => {
                    returned(body, ret, false, names)
                }
                _ => {}
            }
        }
    }
    let mut stmts = map_exprs_in_stmts(stmts, &|e| go(e, &names));
    if let Some(ret) = ret {
        returned(&mut stmts, ret, true, &names);
    }
    stmts
}

/// An element of a vector literal that is itself a stored vector, marked
/// with its type: beside an address, say, the literal holds values of
/// different types and each is written as a `Val` (E0308, issue #66: aqua
/// passes the tuple of its privileged addresses, the fifth of them a list, to
/// `initialize_all`). Only beside an element known to be no vector: a list of
/// vectors is one type.
pub fn mark_vector_elements(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
    registry: &TypeRegistry,
) -> Vec<SorobanStmt> {
    let lets = crate::ir::stored_types::single_lets(&stmts);
    let vectors: HashMap<String, String> = lets
        .iter()
        .filter_map(|(name, v)| match v {
            SorobanExpr::CastAs { value, target_type }
                if target_type.starts_with("Vec<")
                    && matches!(value.as_ref(), SorobanExpr::StorageGet { unwrap, on_missing, .. }
                        if *unwrap || on_missing.is_some()) =>
            {
                Some((name.clone(), target_type.clone()))
            }
            SorobanExpr::InvokeContract {
                return_type: Some(t),
                ..
            } if t.starts_with("Vec<") => Some((name.clone(), t.clone())),
            _ => None,
        })
        .collect();
    // Vectors of `Val`s: an element of one is a `Val`.
    let of_vals: HashSet<String> = lets
        .iter()
        .filter(|(_, v)| {
            matches!(v, SorobanExpr::CastAs { target_type: t, .. }
                | SorobanExpr::InvokeContract { return_type: Some(t), .. } if t == "Vec<Val>")
        })
        .map(|(n, _)| n.clone())
        .collect();
    if vectors.is_empty() && of_vals.is_empty() {
        return stmts;
    }
    let val_element = |e: &SorobanExpr| {
        matches!(e, SorobanExpr::MethodCall { object, method, .. }
            if method == "get_unchecked"
                && var_name_of(object).is_some_and(|n| of_vals.contains(&n)))
    };
    let mark = |e: &SorobanExpr| -> Option<String> {
        if val_element(e) {
            return Some("Val".to_string());
        }
        var_name_of(e).and_then(|n| vectors.get(&n).cloned())
    };
    // A type that is no vector, nor may give one when unwrapped.
    fn plain(t: &ScSpecTypeDef) -> bool {
        match t {
            ScSpecTypeDef::Vec(_) | ScSpecTypeDef::Val => false,
            ScSpecTypeDef::Option(o) => plain(&o.value_type),
            ScSpecTypeDef::Result(r) => plain(&r.ok_type),
            _ => true,
        }
    }
    // Known to be a value of another kind than a vector.
    fn no_vector(
        e: &SorobanExpr,
        lets: &HashMap<String, SorobanExpr>,
        params: &[FnParam],
        registry: &TypeRegistry,
    ) -> bool {
        use SorobanExpr as E;
        match e {
            E::Param(p) => params.iter().any(|q| q.name == *p && plain(&q.type_def)),
            E::Local(_) | E::NamedLocal(_) => {
                var_name_of(e).and_then(|n| lets.get(&n)).is_some_and(|v| {
                    matches!(v, E::CastAs { target_type: t, .. }
                        | E::InvokeContract { return_type: Some(t), .. }
                        if !t.contains("Vec<") && t != "Val" && !t.ends_with("::Val"))
                        // A field read bound to a name.
                        || matches!(v, E::FieldAccess { .. })
                            && no_vector(v, lets, params, registry)
                })
            }
            // No struct with a field of the name gives it a vector.
            E::FieldAccess { field, .. } => {
                let mut types = registry
                    .structs
                    .values()
                    .flat_map(|s| s.fields.iter())
                    .filter(|f| f.name.to_utf8_string().ok().as_deref() == Some(field))
                    .map(|f| &f.type_)
                    .peekable();
                types.peek().is_some() && types.all(plain)
            }
            E::Select {
                then_val, else_val, ..
            } => {
                no_vector(then_val, lets, params, registry)
                    || no_vector(else_val, lets, params, registry)
            }
            E::MethodCall { object, method, .. }
                if matches!(method.as_str(), "clone" | "unwrap") =>
            {
                no_vector(object, lets, params, registry)
            }
            E::U32Literal(_)
            | E::I32Literal(_)
            | E::U64Literal(_)
            | E::I64Literal(_)
            | E::U128Literal(_)
            | E::I128Literal(_)
            | E::BoolLiteral(_)
            | E::SymbolLiteral(_)
            | E::StringLiteral(_)
            | E::CurrentContractAddress
            | E::StructConstruct { .. } => true,
            _ => false,
        }
    }
    let no_vector = |e: &SorobanExpr| no_vector(e, &lets, params, registry);
    fn go(
        e: SorobanExpr,
        mark: &dyn Fn(&SorobanExpr) -> Option<String>,
        no_vector: &dyn Fn(&SorobanExpr) -> bool,
    ) -> SorobanExpr {
        let e = map_subexprs(e, &|c| go(c, mark, no_vector));
        let SorobanExpr::VecConstruct(items) = e else {
            return e;
        };
        let mixed = items.iter().any(no_vector);
        SorobanExpr::VecConstruct(
            items
                .into_iter()
                .map(|item| match mark(&item) {
                    Some(ty)
                        if (mixed || ty == "Val")
                            && !matches!(item, SorobanExpr::ValConvert { .. }) =>
                    {
                        cov_mark::hit!(vector_element_marked);
                        SorobanExpr::ValConvert {
                            value: Box::new(item),
                            target_type: ty,
                        }
                    }
                    _ => item,
                })
                .collect(),
        )
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &mark, &no_vector))
}

/// An element read off a vector of `Val`s tested as a condition: its `bool`
/// decode was lost (issue #66: aqua's `config_pool_rewards` tests the second
/// element of a stored pair). The condition is a hole.
pub fn hole_val_conditions(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn vals(e: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::CastAs { target_type, .. } => target_type.ends_with("Vec<Val>>"),
            SorobanExpr::MethodCall { object, method, .. } => {
                matches!(method.as_str(), "get" | "get_unchecked") && vals(object)
            }
            _ => false,
        }
    }
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } if vals(&condition) => {
                    cov_mark::hit!(val_condition_holed);
                    SorobanStmt::If {
                        condition: SorobanExpr::UnknownVal,
                        then_body,
                        else_body,
                    }
                }
                s => s,
            })
            .collect()
    })
}

/// A stored map read where it is used (`get(&k).unwrap().contains_key(x)`)
/// has no type of its own (E0282). `contains_key` says it is a map, and an
/// element read off what it holds that it holds vectors (issue #66: aqua's
/// `RewardTokensPoolsLiquidity`).
pub fn type_maps_read_in_place(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn deep(e: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
        f(e);
        for_each_subexpr(e, &mut |c| deep(c, f));
    }
    // Each map, and whether its values are read as vectors.
    let mut maps: Vec<(SorobanExpr, bool)> = Vec::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            if let SorobanExpr::MethodCall { object, method, .. } = e
                && method == "contains_key"
                && is_bare_unwrapped_get(object)
                && !maps.iter().any(|(m, _)| m == object.as_ref())
            {
                maps.push((object.as_ref().clone(), false));
            }
        })
    });
    if maps.is_empty() {
        return stmts;
    }
    for_each_expr_in_stmts(&stmts, &mut |e| {
        deep(e, &mut |e| {
            if let SorobanExpr::MethodCall { object, method, .. } = e
                && matches!(method.as_str(), "get" | "get_unchecked" | "len")
                && let SorobanExpr::MethodCall { object, method, .. } = object.as_ref()
                && method == "get_unchecked"
                && let Some((_, vectors)) = maps.iter_mut().find(|(m, _)| m == object.as_ref())
            {
                *vectors = true;
            }
        })
    });
    fn go(e: SorobanExpr, maps: &[(SorobanExpr, bool)]) -> SorobanExpr {
        // Already typed (a read thrown away is a `Val`).
        if matches!(&e, SorobanExpr::CastAs { value, .. } if is_bare_unwrapped_get(value)) {
            return e;
        }
        if let Some((_, vectors)) = maps.iter().find(|(m, _)| *m == e) {
            cov_mark::hit!(map_read_in_place_typed);
            let ty = if *vectors {
                "Map<_, Vec<Val>>"
            } else {
                "Map<_, Val>"
            };
            return annotate_with(e, ty);
        }
        map_subexprs(e, &|c| go(c, maps))
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &maps))
}

/// A collection put in a map with an element lost is a lost value: it is
/// never made, and a tuple is stored as a vector too, so what is left of it
/// may not even be one type (issue #66: aqua's `get_tokens_for_reward`
/// returns a map of tuples, `config_pool_rewards` stores `[todo!(), true]`).
pub fn hole_lost_collection_values(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn go(e: SorobanExpr) -> SorobanExpr {
        let e = map_subexprs(e, &go);
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                mut args,
            } if method == "set"
                && matches!(args.as_slice(), [_, SorobanExpr::VecConstruct(items)]
                    if items.iter().any(|i| i.is_never_rooted())
                        && items.iter().all(|i| i.is_effect_free() || i.is_never_rooted())) =>
            {
                cov_mark::hit!(lost_collection_value_holed);
                args[1] = SorobanExpr::UnknownVal;
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                }
            }
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &go)
}

/// A contract call's address or function name read from a local that holds a
/// number, a length or a numeric field: the lift gave it another value's slot
/// (issue #66: aqua's `swap_chained` pays out through `&len`,
/// `config_pool_rewards` calls the function `&voting_share`). The target is a
/// hole.
pub fn hole_numeric_call_targets(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    let numeric_type = |t: &ScSpecTypeDef| {
        matches!(
            t,
            ScSpecTypeDef::U32
                | ScSpecTypeDef::I32
                | ScSpecTypeDef::U64
                | ScSpecTypeDef::I64
                | ScSpecTypeDef::U128
                | ScSpecTypeDef::I128
        )
    };
    // Every struct with a field of the name gives it a number.
    let numeric_field = |field: &str| {
        let mut types = registry
            .structs
            .values()
            .flat_map(|s| s.fields.iter())
            .filter(|f| f.name.to_utf8_string().ok().as_deref() == Some(field))
            .map(|f| &f.type_)
            .peekable();
        types.peek().is_some() && types.all(numeric_type)
    };
    // Each name bound to a number at least once, and to nothing but numbers
    // and holes.
    let mut numbers: HashMap<String, (bool, bool)> = HashMap::new();
    // Vectors of numbers: an element of one is a number.
    let of_numbers: HashSet<String> = crate::ir::stored_types::single_lets(&stmts)
        .into_iter()
        .filter(|(_, v)| {
            matches!(v, SorobanExpr::CastAs { target_type: t, .. }
                if matches!(t.as_str(), "Vec<u32>" | "Vec<u64>" | "Vec<u128>" | "Vec<i128>"))
        })
        .map(|(n, _)| n)
        .collect();
    for_each_stmt(&stmts, &mut |s| {
        if let SorobanStmt::Let { name, value, .. }
        | SorobanStmt::Assign {
            target: name,
            value,
        } = s
        {
            let number = match value {
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } => {
                    (method == "len" && args.is_empty())
                        || (matches!(method.as_str(), "get_unchecked" | "get")
                            && var_name_of(object).is_some_and(|n| of_numbers.contains(&n)))
                }
                SorobanExpr::FieldAccess { field, .. } => numeric_field(field),
                SorobanExpr::I32Literal(_)
                | SorobanExpr::I64Literal(_)
                | SorobanExpr::U32Literal(_)
                | SorobanExpr::U64Literal(_) => true,
                _ => false,
            };
            let k = numbers.entry(name.clone()).or_default();
            k.0 |= number;
            k.1 |= !number && !value.is_never_rooted();
        }
    });
    // A call's target that is given a number once and an address elsewhere:
    // the number is another value's.
    let mut targets: HashSet<String> = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        fn note(e: &SorobanExpr, out: &mut HashSet<String>) {
            if let SorobanExpr::InvokeContract { address, .. } = e {
                out.extend(var_name_of(address));
            }
            for_each_subexpr(e, &mut |c| note(c, out));
        }
        note(e, &mut targets);
    });
    targets.retain(|n| {
        numbers
            .get(n)
            .is_some_and(|(number, other)| *number && *other)
    });
    let stmts = map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::Assign {
                    target,
                    value: SorobanExpr::MethodCall { object, method, .. },
                } if targets.contains(&target)
                    && matches!(method.as_str(), "get_unchecked" | "get")
                    && var_name_of(&object).is_some_and(|n| of_numbers.contains(&n)) =>
                {
                    cov_mark::hit!(number_given_to_a_call_target_holed);
                    SorobanStmt::Assign {
                        target,
                        value: SorobanExpr::UnknownVal,
                    }
                }
                s => s,
            })
            .collect()
    });
    numbers.retain(|_, (number, other)| *number && !*other);
    if numbers.is_empty() {
        return stmts;
    }
    fn go(e: SorobanExpr, numbers: &HashMap<String, (bool, bool)>) -> SorobanExpr {
        let e = map_subexprs(e, &|c| go(c, numbers));
        let target = |t: Box<SorobanExpr>| {
            // A parameter is the parameter, whatever a `let` of its name in
            // some other scope holds.
            let local = !matches!(*t, SorobanExpr::Param(_));
            if local && var_name_of(&t).is_some_and(|n| numbers.contains_key(&n)) {
                cov_mark::hit!(numeric_call_target_holed);
                Box::new(SorobanExpr::UnknownVal)
            } else {
                t
            }
        };
        match e {
            SorobanExpr::InvokeContract {
                address,
                function,
                args,
                return_type,
                site,
            } => SorobanExpr::InvokeContract {
                address: target(address),
                function: target(function),
                args,
                return_type,
                site,
            },
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &numbers))
}

/// A local that only ever holds a collection (or a hole, or an untyped read)
/// compared to a length or an integer: the lift gave it another value's slot
/// (issue #66: the blend pools' `gulp_emissions`, `map != vec.len()`). The
/// comparison is a hole.
pub fn hole_collections_compared_to_numbers(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut kinds: HashMap<String, (bool, bool)> = HashMap::new();
    for_each_stmt(&stmts, &mut |s| {
        if let SorobanStmt::Let { name, value, .. }
        | SorobanStmt::Assign {
            target: name,
            value,
        } = s
        {
            let new = match value {
                SorobanExpr::CastAs { value, .. } => value.as_ref(),
                v => v,
            };
            let collection = matches!(new, SorobanExpr::CollectionNew(_));
            let k = kinds.entry(name.clone()).or_default();
            k.0 |= collection;
            k.1 |= !collection && !value.is_never_rooted() && !is_bare_unwrapped_get(value);
        }
    });
    kinds.retain(|_, (collection, other)| *collection && !*other);
    if kinds.is_empty() {
        return stmts;
    }
    fn go(e: SorobanExpr, kinds: &HashMap<String, (bool, bool)>) -> SorobanExpr {
        if let SorobanExpr::Eq(a, b)
        | SorobanExpr::Ne(a, b)
        | SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b) = &e
        {
            let held = |e: &SorobanExpr| var_name_of(e).is_some_and(|n| kinds.contains_key(&n));
            let number = |e: &SorobanExpr| {
                matches!(
                    e,
                    SorobanExpr::I32Literal(_)
                        | SorobanExpr::I64Literal(_)
                        | SorobanExpr::U32Literal(_)
                        | SorobanExpr::U64Literal(_)
                ) || matches!(e, SorobanExpr::MethodCall { method, args, .. }
                        if method == "len" && args.is_empty())
            };
            if held(a) && number(b) || held(b) && number(a) {
                cov_mark::hit!(collection_compared_to_a_number_holed);
                return SorobanExpr::UnknownVal;
            }
        }
        map_subexprs(e, &|c| go(c, kinds))
    }
    map_exprs_in_stmts(stmts, &|e| go(e, &kinds))
}

/// Give a lost value its hole in each arm of the tail `match` or `if` that
/// ends in `()` where another arm does not (E0317 / E0308, issue #66: the
/// blend pools' `new_auction` matches on the auction type). A tail that is
/// `()` as a whole gets its hole after it, from codegen.
pub fn hole_unit_arms_of_a_value_tail(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let close = |body: Vec<SorobanStmt>| {
        let unit = body.last().is_none_or(crate::codegen::module::tail_is_unit);
        let mut body = hole_unit_arms_of_a_value_tail(body);
        if unit {
            cov_mark::hit!(unit_arm_of_a_value_tail_holed);
            body.push(SorobanStmt::Expr(SorobanExpr::UnknownVal));
        }
        body
    };
    if stmts
        .last()
        .is_none_or(crate::codegen::module::tail_is_unit)
    {
        return stmts;
    }
    let last = match stmts.pop() {
        Some(SorobanStmt::Match { scrutinee, arms }) => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|a| MatchArm {
                    pattern: a.pattern,
                    body: close(a.body),
                })
                .collect(),
        },
        Some(SorobanStmt::If {
            condition,
            then_body,
            else_body,
        }) if !else_body.is_empty() => SorobanStmt::If {
            condition,
            then_body: close(then_body),
            else_body: close(else_body),
        },
        Some(s) => s,
        None => return stmts,
    };
    stmts.push(last);
    stmts
}

/// A new collection takes `Val` where nothing in the scope of its `let`
/// gives the type (issue #66), which is what the host stores:
/// - a map every key of which is a hole (aqua's `map.contains_key(todo!())`)
///   has `Val` keys: rustc falls back to `()` there, a hard error;
/// - a vector given only holes, and then only stored or put in a map as it
///   is, has `Val` elements;
/// - a lost value used only as a storage key is a `Val`
///   ([`type_lost_storage_key`]);
/// - a slot given a new collection or a stored value, and never read, is that
///   collection of `Val`s ([`type_unread_collection`]);
/// - a collection no use types at all is all `Val`, though the name is also
///   some other `let`'s, whose uses [`annotate_uninferable_collections`]
///   cannot tell from this one's.
///
/// On the finished body: only its `let`s are the scopes Rust sees.
pub fn type_scoped_collections(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let stmts = map_exprs_in_stmts(stmts, &hole_keyed_inline_map);
    // Names some use of which may give a map's value type: any use but
    // asking for a key, or reading what is there.
    let mut filled = HashSet::new();
    fn fill(e: &SorobanExpr, out: &mut HashSet<String>) {
        if let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
            && matches!(method.as_str(), "contains_key" | "get_unchecked")
            && var_name_of(object).is_some()
        {
            args.iter().for_each(|a| fill(a, out));
            return;
        }
        out.extend(var_name_of(e));
        for_each_subexpr(e, &mut |c| fill(c, out));
    }
    for_each_expr_in_stmts(&stmts, &mut |e| fill(e, &mut filled));
    // Names an element of which is what the body ends in: the value of a
    // function that returns one, whose type the element then has (PR #299
    // review).
    let mut read_as_the_value: HashSet<String> = HashSet::new();
    for_each_tail_expr(&stmts, &mut |e| {
        if let SorobanExpr::MethodCall { object, method, .. } = e
            && matches!(method.as_str(), "get" | "get_unchecked")
        {
            read_as_the_value.extend(var_name_of(object));
        }
    });
    map_bodies(stmts, &|mut body| {
        for i in 0..body.len() {
            let SorobanStmt::Let { name, value, .. } = &body[i] else {
                continue;
            };
            if value.is_never_rooted() {
                let name = name.clone();
                type_lost_storage_key(&mut body[i..], &name, &filled);
                type_unread_collection(&mut body[i..], &name);
                continue;
            }
            let (new, annotated) = match value {
                SorobanExpr::CastAs { value, target_type } if target_type == "Val" => {
                    (&**value, true)
                }
                v => (v, false),
            };
            let is_map = match new {
                SorobanExpr::CollectionNew(c) if c == "Map" => true,
                SorobanExpr::CollectionNew(c) if c == "Vec" && !annotated => false,
                // A stored list, empty when missing (aqua's emergency pause
                // admins, handed to the new pool as they are).
                SorobanExpr::StorageGet {
                    on_missing: Some(d),
                    ..
                } if !annotated
                    && matches!(d.as_ref(), SorobanExpr::CollectionNew(c) if c == "Vec") =>
                {
                    false
                }
                _ => continue,
            };
            // Up to the next `let` of the name, whose value still reads this
            // one.
            let rest = &body[i + 1..];
            let end = rest
                .iter()
                .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if n == name))
                .map_or(rest.len(), |k| k + 1);
            let scope = &rest[..end];
            let mut fixed = HashSet::new();
            collect_type_fixing_names(scope, &mut fixed);
            let ty = if !annotated && !fixed.contains(name) {
                type_free_collection_type(new)
            } else if is_map && only_hole_keys(scope, name) {
                Some(
                    if annotated
                        || (!read_as_the_value.contains(name) && reads_go_nowhere(scope, name))
                    {
                        "Map<Val, Val>"
                    } else {
                        "Map<Val, _>"
                    },
                )
            } else if !is_map && only_hole_elements(scope, name) {
                Some("Vec<Val>")
            } else {
                None
            };
            if let Some(ty) = ty {
                cov_mark::hit!(collection_typed_in_its_scope);
                let new = annotate_with(new.clone(), ty);
                if let SorobanStmt::Let { value, .. } = &mut body[i] {
                    *value = new;
                }
            }
        }
        body
    })
}

/// `body` starts with `let mut m = todo!();`. When `m` is then given a new
/// map (or vector) or an untyped read, and nothing reads it, nothing gives
/// its type (E0283, issue #66: the blend pools' `gulp_emissions`): each is a
/// `Map<Val, Val>` (or a `Vec<Val>`).
fn type_unread_collection(body: &mut [SorobanStmt], name: &str) {
    let end = body[1..]
        .iter()
        .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if n == name))
        .map_or(body.len(), |k| k + 2);
    if collect_referenced_names(&body[1..end]).contains(name) {
        return;
    }
    let (mut kinds, mut ok) = (HashSet::new(), true);
    for_each_stmt(&body[1..end], &mut |s| {
        if let SorobanStmt::Assign { target, value } = s
            && target == name
        {
            match value {
                SorobanExpr::CollectionNew(_) => {
                    kinds.extend(type_free_collection_type(value));
                    ok = ok && type_free_collection_type(value).is_some();
                }
                v => ok = ok && (v.is_never_rooted() || is_bare_unwrapped_get(v)),
            }
        }
    });
    let (true, 1, Some(ty)) = (ok, kinds.len(), kinds.iter().next().copied()) else {
        return;
    };
    cov_mark::hit!(unread_collection_typed);
    let typed = map_bodies(body[1..end].to_vec(), &|b| {
        b.into_iter()
            .map(|s| match s {
                SorobanStmt::Assign { target, value }
                    if target == name && !value.is_never_rooted() =>
                {
                    SorobanStmt::Assign {
                        target,
                        value: annotate_with(value, ty),
                    }
                }
                s => s,
            })
            .collect()
    });
    for (to, from) in body[1..end].iter_mut().zip(typed) {
        *to = from;
    }
}

/// `body` starts with `let mut k = todo!();`. When `k` only ever holds holes
/// and untyped reads, and is only used as a storage key, nothing gives its
/// type and rustc falls back to `()`: a key is any `Val` (issue #66: aqua's
/// reward pages, whose key the lift lost, read it back into the same slot).
/// The reads are typed, or the hole itself when there is none.
///
/// It may also hold what a new map gives for a lost key, unless a use of the
/// map (a name in `filled`) may type its values.
fn type_lost_storage_key(body: &mut [SorobanStmt], name: &str, filled: &HashSet<String>) {
    let from_map = |e: &SorobanExpr| {
        let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
        else {
            return false;
        };
        method == "get_unchecked"
            && matches!(args.as_slice(), [k] if k.is_never_rooted())
            && match object.as_ref() {
                SorobanExpr::CastAs { value, target_type } => {
                    target_type.starts_with("Map<Val,")
                        && matches!(value.as_ref(), SorobanExpr::CollectionNew(_))
                }
                m => var_name_of(m).is_some_and(|m| !filled.contains(&m)),
            }
    };
    fn is(e: &SorobanExpr, name: &str) -> bool {
        var_name_of(e).as_deref() == Some(name)
    }
    // Every use of `name` in `e` but as a whole storage key, and whether
    // there is one of those.
    fn other_use(e: &SorobanExpr, name: &str, keyed: &mut bool) -> bool {
        if e.is_never_rooted() {
            return false;
        }
        if is(e, name) {
            return true;
        }
        let key = match e {
            SorobanExpr::StorageGet { key, .. }
            | SorobanExpr::StorageHas { key, .. }
            | SorobanExpr::StorageSet { key, .. }
            | SorobanExpr::StorageRemove { key, .. }
            | SorobanExpr::StorageExtendTtl { key, .. }
                if is(key, name) =>
            {
                *keyed = true;
                Some(key.as_ref())
            }
            _ => None,
        };
        let mut found = false;
        for_each_subexpr(e, &mut |c| {
            if !key.is_some_and(|k| std::ptr::eq(k, c)) {
                found = other_use(c, name, keyed) || found;
            }
        });
        found
    }
    let end = body[1..]
        .iter()
        .position(|s| matches!(s, SorobanStmt::Let { name: n, .. } if n == name))
        .map_or(body.len(), |k| k + 2);
    let (mut ok, mut keyed, mut read) = (true, false, false);
    for_each_stmt(&body[1..end], &mut |s| {
        let mut check = |e: &SorobanExpr| ok = !other_use(e, name, &mut keyed) && ok;
        match s {
            SorobanStmt::Assign { target, value } => {
                check(value);
                if target == name {
                    if is_bare_unwrapped_get(value) {
                        read = true;
                    } else {
                        ok = ok && (value.is_never_rooted() || from_map(value));
                    }
                }
            }
            SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Expr(e)
            | SorobanStmt::Return(Some(e))
            | SorobanStmt::If { condition: e, .. }
            | SorobanStmt::Match { scrutinee: e, .. } => check(e),
            SorobanStmt::For { start, end, .. } => {
                check(start);
                check(end);
            }
            _ => {}
        }
    });
    if !ok || !keyed {
        return;
    }
    cov_mark::hit!(lost_storage_key_typed);
    if !read {
        if let SorobanStmt::Let { value, .. } = &mut body[0] {
            *value = annotate_with(SorobanExpr::UnknownVal, "Val");
        }
        return;
    }
    for st in &mut body[1..end] {
        let one = map_bodies(vec![st.clone()], &|b| {
            b.into_iter()
                .map(|s| match s {
                    SorobanStmt::Assign { target, value }
                        if target == name && is_bare_unwrapped_get(&value) =>
                    {
                        SorobanStmt::Assign {
                            target,
                            value: annotate_with(value, "Val"),
                        }
                    }
                    s => s,
                })
                .collect()
        });
        if let [s] = one.as_slice() {
            *st = s.clone();
        }
    }
}

/// `Map::new(&env).contains_key(todo!())`, with nothing to give the key type.
fn hole_keyed_inline_map(e: SorobanExpr) -> SorobanExpr {
    let e = map_subexprs(e, &hole_keyed_inline_map);
    let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = e
    else {
        return e;
    };
    let ty = match object.as_ref() {
        _ if !matches!(method.as_str(), "contains_key" | "get" | "get_unchecked")
            || !matches!(args.as_slice(), [k] if k.is_never_rooted()) =>
        {
            None
        }
        SorobanExpr::CollectionNew(c) if c == "Map" => Some("Map<Val, _>"),
        SorobanExpr::CastAs { value, target_type }
            if target_type == "Val"
                && matches!(value.as_ref(), SorobanExpr::CollectionNew(c) if c == "Map") =>
        {
            Some("Map<Val, Val>")
        }
        _ => None,
    };
    let object = match (*object, ty) {
        (SorobanExpr::CastAs { value, .. }, Some(ty)) => Box::new(annotate_with(*value, ty)),
        (o, Some(ty)) => Box::new(annotate_with(o, ty)),
        (o, None) => Box::new(o),
    };
    SorobanExpr::MethodCall {
        object,
        method,
        args,
    }
}

/// Is every use of the vector `name` in `scope` a hole pushed onto it, an
/// element thrown away, its length, or the vector itself stored or `set` in a
/// map?
///
/// So may be a copy of the same name made in a nested body, whose uses are
/// all in `scope`; one that ends `scope` is used past it.
fn only_hole_elements(scope: &[SorobanStmt], name: &str) -> bool {
    let copy = |s: &SorobanStmt| {
        matches!(s, SorobanStmt::Let { name: n, value: SorobanExpr::MethodCall { object, method, args }, .. }
            if n == name
                && method == "clone"
                && args.is_empty()
                && var_name_of(object).as_deref() == Some(name))
    };
    fn ok(e: &SorobanExpr, name: &str) -> bool {
        let is = |e: &SorobanExpr| var_name_of(e).as_deref() == Some(name);
        let whole = |e: &SorobanExpr| match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => is(object),
            e => is(e),
        };
        match e {
            // Rendered `todo!()`, whatever it holds.
            e if e.is_never_rooted() => true,
            e if is(e) => false,
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if is(object) => match (method.as_str(), args.as_slice()) {
                ("push_back" | "push_front", [a]) => a.is_never_rooted(),
                ("set", [i, a]) => i.is_never_rooted() && a.is_never_rooted(),
                ("len" | "is_empty", []) => true,
                _ => false,
            },
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "set" && matches!(args.as_slice(), [_, v] if whole(v)) => {
                ok(object, name) && ok(&args[0], name)
            }
            SorobanExpr::StorageSet { key, value, .. } if whole(value) => ok(key, name),
            // An argument is encoded, whatever its elements.
            SorobanExpr::InvokeContract {
                address,
                function,
                args,
                ..
            } => {
                ok(address, name)
                    && ok(function, name)
                    && args.iter().all(|a| {
                        let mut a = a;
                        while let SorobanExpr::ValConvert { value, .. } = a {
                            a = value;
                        }
                        match a {
                            SorobanExpr::VecConstruct(items) => {
                                items.iter().all(|i| whole(i) || ok(i, name))
                            }
                            a => whole(a) || ok(a, name),
                        }
                    })
            }
            e => {
                let mut all = true;
                for_each_subexpr(e, &mut |c| all = all && ok(c, name));
                all
            }
        }
    }
    let mut all = true;
    for_each_stmt(scope, &mut |s| {
        all = all
            && match s {
                s if copy(s) => !scope.last().is_some_and(|l| std::ptr::eq(l, s)),
                // An element taken or read and thrown away.
                SorobanStmt::Expr(SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                }) if args.is_empty()
                    && matches!(method.as_str(), "first" | "last" | "pop_front" | "pop_back")
                    && var_name_of(object).as_deref() == Some(name) =>
                {
                    true
                }
                SorobanStmt::Assign { target, value } if target == name => value.is_never_rooted(),
                SorobanStmt::Let { value: e, .. }
                | SorobanStmt::Assign { value: e, .. }
                | SorobanStmt::Expr(e)
                | SorobanStmt::Return(Some(e))
                | SorobanStmt::If { condition: e, .. }
                | SorobanStmt::Match { scrutinee: e, .. } => ok(e, name),
                SorobanStmt::For { start, end, .. } => ok(start, name) && ok(end, name),
                _ => true,
            };
    });
    all
}

/// Every use of the map `name` asks whether a key is there, or reads an
/// element as a statement of its own: no element goes anywhere, so nothing
/// says what the map holds (issue #68: aqua-rewards' cache of reward pages
/// in a function that only looks a page up).
///
/// A statement the body ends in is not one of these where the function
/// returns a value: the caller, [`type_scoped_collections`], leaves out a
/// map read there.
fn reads_go_nowhere(scope: &[SorobanStmt], name: &str) -> bool {
    fn on(e: &SorobanExpr, name: &str, methods: &[&str]) -> bool {
        matches!(e, SorobanExpr::MethodCall { object, method, .. }
            if methods.contains(&method.as_str())
                && var_name_of(object).as_deref() == Some(name))
    }
    fn count(e: &SorobanExpr, name: &str, all: &mut usize, fine: &mut usize) {
        if var_name_of(e).as_deref() == Some(name) {
            *all += 1;
        }
        if on(e, name, &["contains_key"]) {
            *fine += 1;
        }
        for_each_subexpr(e, &mut |c| count(c, name, all, fine));
    }
    let (mut all, mut fine) = (0, 0);
    for_each_stmt(scope, &mut |s| {
        if let SorobanStmt::Expr(e) = s
            && on(e, name, &["get", "get_unchecked"])
        {
            fine += 1;
        }
        match s {
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Assign { value: e, .. }
            | SorobanStmt::Return(Some(e))
            | SorobanStmt::If { condition: e, .. }
            | SorobanStmt::Match { scrutinee: e, .. } => count(e, name, &mut all, &mut fine),
            SorobanStmt::For { start, end, .. } => {
                count(start, name, &mut all, &mut fine);
                count(end, name, &mut all, &mut fine);
            }
            _ => {}
        }
    });
    all > 0 && all == fine
}

/// Is every use of the map `name` in `scope` one that gives a hole for its
/// key, or none at all? A map made from it (`let n = name.set(k, v)`) has its
/// key type, so its uses count too.
fn only_hole_keys(scope: &[SorobanStmt], name: &str) -> bool {
    // A hole, or a key written as a `Val`
    // ([`key_lists_keying_a_collection_are_vals`]): no key type but `Val`.
    fn hole_or_val(k: &SorobanExpr) -> bool {
        k.is_never_rooted()
            || matches!(k, SorobanExpr::CastAs { target_type, .. } if target_type == "Val")
    }
    // The map a value is, or is made from by `set`s of hole keys.
    fn made_from(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if (method == "set" && matches!(args.as_slice(), [k, _] if hole_or_val(k)))
                || (method == "clone" && args.is_empty()) =>
            {
                made_from(object)
            }
            e => var_name_of(e),
        }
    }
    // Every use of `names` inside `e`, itself the value of no variable.
    fn uses_ok(e: &SorobanExpr, names: &HashSet<String>) -> bool {
        // Rendered `todo!()`, whatever it holds.
        if e.is_never_rooted() {
            return true;
        }
        if let Some(n) = var_name_of(e) {
            return !names.contains(&n);
        }
        if let SorobanExpr::MethodCall {
            object,
            method,
            args,
        } = e
            && made_from(object).is_some_and(|n| names.contains(&n))
            && set_args_ok(object, names)
        {
            let keyed = matches!(method.as_str(), "contains_key" | "get" | "get_unchecked")
                && matches!(args.as_slice(), [k] if hole_or_val(k) && uses_ok(k, names));
            return keyed || (matches!(method.as_str(), "len" | "is_empty") && args.is_empty());
        }
        let mut ok = true;
        for_each_subexpr(e, &mut |c| ok = ok && uses_ok(c, names));
        ok
    }
    // The values and keys `set` along the way.
    fn set_args_ok(e: &SorobanExpr, names: &HashSet<String>) -> bool {
        match e {
            SorobanExpr::MethodCall { object, args, .. } => {
                args.iter().all(|a| uses_ok(a, names)) && set_args_ok(object, names)
            }
            _ => true,
        }
    }
    let mut names = HashSet::from([name.to_string()]);
    loop {
        let before = names.len();
        for_each_stmt(scope, &mut |s| {
            if let SorobanStmt::Let { name: n, value, .. }
            | SorobanStmt::Assign { target: n, value } = s
                && made_from(value).is_some_and(|m| names.contains(&m))
            {
                names.insert(n.clone());
            }
        });
        if names.len() == before {
            break;
        }
    }
    let mut ok = true;
    for_each_stmt(scope, &mut |s| {
        let from = |e: &SorobanExpr| made_from(e).is_some_and(|m| names.contains(&m));
        ok = ok
            && match s {
                SorobanStmt::Let { name: n, value, .. }
                | SorobanStmt::Assign { target: n, value } => {
                    if from(value) {
                        set_args_ok(value, &names)
                    } else {
                        // Another `let` of `name` is another variable.
                        uses_ok(value, &names)
                            && (n == name && matches!(s, SorobanStmt::Let { .. })
                                || !names.contains(n)
                                || value.is_never_rooted())
                    }
                }
                SorobanStmt::Expr(SorobanExpr::StorageSet { key, value, .. }) if from(value) => {
                    uses_ok(key, &names) && set_args_ok(value, &names)
                }
                SorobanStmt::Expr(e) if from(e) => set_args_ok(e, &names),
                SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => uses_ok(e, &names),
                SorobanStmt::If { condition: e, .. } | SorobanStmt::Match { scrutinee: e, .. } => {
                    uses_ok(e, &names)
                }
                SorobanStmt::For { start, end, .. } => {
                    uses_ok(start, &names) && uses_ok(end, &names)
                }
                _ => true,
            };
    });
    ok
}

/// Annotate each `let` of a [`type_free_collection_type`] value whose name
/// is not in `type_fixed`.
fn annotate_type_free_lets(
    stmts: Vec<SorobanStmt>,
    type_fixed: &HashSet<String>,
) -> Vec<SorobanStmt> {
    let rec = |body: Vec<SorobanStmt>| annotate_type_free_lets(body, type_fixed);
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } if !type_fixed.contains(&name) && type_free_collection_type(&value).is_some() => {
                cov_mark::hit!(type_free_collection_annotated);
                let ty = type_free_collection_type(&value).expect("guarded");
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: annotate_with(value, ty),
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
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
                body: rec(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
            other => other,
        })
        .collect()
}

/// Names a use of which can fix a collection's key or value type: every
/// occurrence except as the receiver of `len()` / `is_empty()`, or of a
/// `values()` / `keys()` statement whose result is thrown away; and every
/// assignment target (the assigned value has a type of its own).
fn collect_type_fixing_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object,
                method,
                args,
            }) if matches!(method.as_str(), "values" | "keys")
                && args.is_empty()
                && var_name_of(object).is_some() => {}
            // A pushed hole coerces to any element type, so it fixes none:
            // band's `get_reference_data` fills a never-read vec with holes
            // only, and rustc falls back to `()` (a never-type-fallback lint
            // error) (issue #66).
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object,
                method,
                args,
            }) if matches!(method.as_str(), "push_back" | "push_front")
                && matches!(args.as_slice(), [a] if a.is_never_rooted())
                && var_name_of(object).is_some() =>
            {
                cov_mark::hit!(pushed_hole_fixes_no_type);
            }
            // An event's data is any value the host can take: published,
            // a collection's elements are fixed by nothing (issue #68:
            // aqua's `deposit` publishes a list it filled with lost
            // amounts).
            SorobanStmt::Expr(SorobanExpr::PublishEvent {
                event_name: None,
                topics,
                data,
            }) if var_name_of(data).is_some() => {
                cov_mark::hit!(published_collection_fixes_no_type);
                for t in topics {
                    visit_expr_type_fixing(t, out);
                }
            }
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Return(Some(e)) => visit_expr_type_fixing(e, out),
            SorobanStmt::Assign { target, value } => {
                out.insert(target.clone());
                visit_expr_type_fixing(value, out);
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                visit_expr_type_fixing(condition, out);
                collect_type_fixing_names(then_body, out);
                collect_type_fixing_names(else_body, out);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                visit_expr_type_fixing(scrutinee, out);
                for a in arms {
                    collect_type_fixing_names(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_type_fixing_names(body, out)
            }
            SorobanStmt::For {
                start, end, body, ..
            } => {
                visit_expr_type_fixing(start, out);
                visit_expr_type_fixing(end, out);
                collect_type_fixing_names(body, out);
            }
            SorobanStmt::Return(None)
            | SorobanStmt::Comment(_)
            | SorobanStmt::Break
            | SorobanStmt::Continue => {}
        }
    }
}

fn visit_expr_type_fixing(expr: &SorobanExpr, out: &mut HashSet<String>) {
    if let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = expr
        && matches!(method.as_str(), "len" | "is_empty")
        && args.is_empty()
        && var_name_of(object).is_some()
    {
        return;
    }
    if let Some(n) = var_name_of(expr) {
        out.insert(n);
    }
    for_each_subexpr(expr, &mut |child| visit_expr_type_fixing(child, out));
}

/// Wrap the receiver of `Map::new(&env).<agnostic>()` (and `Vec`) in
/// `CastAs { .., "Val" }` so codegen emits the `Map::<_, Val>::new` turbofish.
fn annotate_inline_collection(expr: SorobanExpr) -> SorobanExpr {
    match expr {
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if is_value_agnostic_method(&method) && is_empty_map_or_vec(&object) => {
            SorobanExpr::MethodCall {
                object: Box::new(annotate_with(*object, "Val")),
                method,
                args: args.into_iter().map(annotate_inline_collection).collect(),
            }
        }
        other => map_subexprs(other, &annotate_inline_collection),
    }
}

/// Annotate `let m = Map::new(&env)` whose binding is referenced but never in a
/// value-pinning position (every use is a value-agnostic method).
fn annotate_let_collections(
    stmts: Vec<SorobanStmt>,
    referenced: &HashSet<String>,
    value_pinned: &HashSet<String>,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } if is_empty_map_or_vec(&value)
                && referenced.contains(&name)
                && !value_pinned.contains(&name) =>
            {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: annotate_with(value, "Val"),
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: annotate_let_collections(then_body, referenced, value_pinned),
                else_body: annotate_let_collections(else_body, referenced, value_pinned),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: annotate_let_collections(a.body, referenced, value_pinned),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: annotate_let_collections(body, referenced, value_pinned),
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
                body: annotate_let_collections(body, referenced, value_pinned),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(annotate_let_collections(body, referenced, value_pinned))
            }
            other => other,
        })
        .collect()
}

/// Collect names whose *value* type a use constrains: every occurrence of a
/// variable except as the receiver of a value-agnostic method
/// ([`is_value_agnostic_method`]). Mirrors [`visit_stmt_names`]'s structure.
fn collect_value_pinning_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Assign { value: e, .. }
            | SorobanStmt::Return(Some(e)) => visit_expr_pinning(e, out),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                visit_expr_pinning(condition, out);
                collect_value_pinning_names(then_body, out);
                collect_value_pinning_names(else_body, out);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                visit_expr_pinning(scrutinee, out);
                for a in arms {
                    collect_value_pinning_names(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_value_pinning_names(body, out)
            }
            SorobanStmt::For {
                start, end, body, ..
            } => {
                visit_expr_pinning(start, out);
                visit_expr_pinning(end, out);
                collect_value_pinning_names(body, out);
            }
            SorobanStmt::Return(None)
            | SorobanStmt::Comment(_)
            | SorobanStmt::Break
            | SorobanStmt::Continue => {}
        }
    }
}

fn visit_expr_pinning(expr: &SorobanExpr, out: &mut HashSet<String>) {
    // `set<K, V>` stores any value: a variable written to storage does not
    // pin its value type (issue #66: comet's `init` builds `map`, fills it
    // with holes and stores it).
    if let SorobanExpr::StorageSet { key, value, .. } = expr
        && var_name_of(value).is_some()
    {
        cov_mark::hit!(stored_collection_pins_nothing);
        visit_expr_pinning(key, out);
        return;
    }
    // A hole stored as a value (`m.set(k, todo!())`, `v.push_back(todo!())`)
    // coerces to any value type, so it pins none; the key still does.
    if let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = expr
        && var_name_of(object).is_some()
        && match (method.as_str(), args.as_slice()) {
            ("set", [_, v]) => v.is_never_rooted(),
            ("push_back" | "push_front", [v]) => v.is_never_rooted(),
            _ => false,
        }
    {
        cov_mark::hit!(hole_value_pins_nothing);
        if let [k, _] = args.as_slice() {
            visit_expr_pinning(k, out);
        }
        return;
    }
    // A value-agnostic method call on a bare variable does not pin that
    // variable's value type — skip the receiver, but its args are normal
    // pinning positions.
    if let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = expr
        && is_value_agnostic_method(method)
        && var_name_of(object).is_some()
    {
        for a in args {
            visit_expr_pinning(a, out);
        }
        return;
    }
    if let Some(n) = var_name_of(expr) {
        out.insert(n);
    }
    for_each_subexpr(expr, &mut |child| visit_expr_pinning(child, out));
}

/// Every variable name referenced anywhere in the body. `Local(i)` renders as
/// `var_i` (see codegen), so it is normalised to that form to match a `let`
/// binding of the same name. A direct read-only walk over the borrowed body —
/// no allocation beyond the result set.
fn collect_referenced_names(stmts: &[SorobanStmt]) -> HashSet<String> {
    let mut names = HashSet::new();
    visit_stmt_names(stmts, &mut names);
    names
}

fn visit_stmt_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Assign { value: e, .. }
            | SorobanStmt::Return(Some(e)) => visit_expr_names(e, out),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                visit_expr_names(condition, out);
                visit_stmt_names(then_body, out);
                visit_stmt_names(else_body, out);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                visit_expr_names(scrutinee, out);
                for a in arms {
                    visit_stmt_names(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => visit_stmt_names(body, out),
            SorobanStmt::For {
                start, end, body, ..
            } => {
                visit_expr_names(start, out);
                visit_expr_names(end, out);
                visit_stmt_names(body, out);
            }
            SorobanStmt::Return(None)
            | SorobanStmt::Comment(_)
            | SorobanStmt::Break
            | SorobanStmt::Continue => {}
        }
    }
}

/// A variable or constant assigned to a name that nothing reads afterwards
/// is no statement: the assignment is dropped.
///
/// The lift joins the two paths into a wasm local with an assignment in
/// each, whatever the local held on either: one local may hold a string on
/// one path and an address on the other, and the assignment that joins them
/// has no type (E0308, issue #68: Blend's pool factory reuses the local of
/// the admin's strkey for its own address). Where nothing reads the name
/// after the assignment, in the rest of its block and of every block
/// around it, the value goes nowhere. An assignment inside a loop is kept:
/// the next pass of the loop may read it. So is any value but a variable or
/// a constant, which may do something where it stands (a hole panics
/// there).
///
/// A storage or collection read assigned to such a name is kept as a
/// statement, the read alone: with no reader the name gives the read no
/// type (issue #68: aqua-rewards' cached reward pages, read into a local
/// the next statement reuses), and as a statement it is typed like any
/// read whose value is discarded. This one is done inside a loop too. There
/// a name is read afterwards if the rest of the pass reads it, or the next
/// pass does before it is assigned, or the code after the loop does.
///
/// `ret` is the function's declared return type. Where the function
/// returns a value, a dropped assignment that was its last statement
/// leaves a hole (see `go`). A function that returns nothing, or a
/// `Result` whose success is `()`, returns no value its body writes: the
/// end of the first is `()`, and codegen writes the `Ok(())` of the second
/// itself, after whatever the body ends in. A hole there would stop a
/// call that succeeds (PR #293 review).
pub fn drop_assignments_nothing_reads(
    stmts: Vec<SorobanStmt>,
    ret: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    let returns = match ret {
        None | Some(ScSpecTypeDef::Void) => false,
        Some(ScSpecTypeDef::Result(r)) => !crate::codegen::module::is_unit_ok_type(&r.ok_type),
        Some(_) => true,
    };
    fn plain(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::Local(_)
                | SorobanExpr::NamedLocal(_)
                | SorobanExpr::Param(_)
                | SorobanExpr::U32Literal(_)
                | SorobanExpr::I32Literal(_)
                | SorobanExpr::U64Literal(_)
                | SorobanExpr::I64Literal(_)
                | SorobanExpr::BoolLiteral(_)
        ) || matches!(e, SorobanExpr::FieldAccess { object, .. } if plain(object))
    }
    /// A read that takes its type from the name it is assigned to: a
    /// storage read, or a collection's element.
    fn is_a_read(e: &SorobanExpr) -> bool {
        !e.is_never_rooted()
            && match e {
                SorobanExpr::StorageGet { .. } => true,
                SorobanExpr::MethodCall { method, args, .. } => {
                    matches!(method.as_str(), "get" | "get_unchecked") && args.len() == 1
                }
                _ => false,
            }
    }
    /// The read of a collection made where it is read, the collection one
    /// of `Val`s: nothing else says what it holds.
    fn typed_as_made(e: SorobanExpr) -> SorobanExpr {
        match e {
            SorobanExpr::MethodCall {
                object,
                mut method,
                args,
            } => {
                // Assigned, an element read under a key traps where the
                // element is missing ([`unchecked_element_reads`]); a
                // discarded `get` does not. Under a hole it stops there.
                if method == "get" && !args[0].is_never_rooted() {
                    cov_mark::hit!(unread_element_read_still_traps);
                    method = "get_unchecked".into();
                }
                // A new map's key is then a `Val` too.
                let mut args = args;
                if matches!(&*object, SorobanExpr::CollectionNew(c) if c == "Map")
                    && !args[0].is_never_rooted()
                {
                    let key = std::mem::replace(&mut args[0], SorobanExpr::UnknownVal);
                    args[0] = if matches!(key, SorobanExpr::VecConstruct(_)) {
                        annotate_with(annotate_with(key, "Vec<Val>"), "Val")
                    } else {
                        annotate_with(key, "Val")
                    };
                }
                let object = match *object {
                    SorobanExpr::CollectionNew(c) => {
                        let ty = if c == "Map" {
                            "Map<Val, Val>"
                        } else {
                            "Vec<Val>"
                        };
                        Box::new(annotate_with(SorobanExpr::CollectionNew(c), ty))
                    }
                    o => Box::new(o),
                };
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                }
            }
            e => e,
        }
    }
    /// The names `list` reads before it assigns or binds them: what is read
    /// from its start on when nothing is read after it. One walk, whatever
    /// the nesting (PR #299 review: asking `go` for it walked every loop
    /// inside a loop again, twice for each level).
    ///
    /// A jump adds nothing: it goes on where the names read are those read
    /// after the loop, or these.
    fn read_first(list: &[SorobanStmt], live: &mut HashSet<String>) {
        for st in list.iter().rev() {
            match st {
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let mut arms = HashSet::new();
                    read_first(then_body, &mut arms);
                    read_first(else_body, &mut arms);
                    live.extend(arms);
                }
                SorobanStmt::Match { arms, .. } => {
                    let mut read = HashSet::new();
                    for a in arms {
                        let mut arm = HashSet::new();
                        read_first(&a.body, &mut arm);
                        read.extend(arm);
                    }
                    live.extend(read);
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => {
                    let mut inner = HashSet::new();
                    read_first(body, &mut inner);
                    live.extend(inner);
                }
                _ => {}
            }
            match st {
                SorobanStmt::Let { name, .. } => {
                    live.remove(name);
                }
                SorobanStmt::Assign { target, .. } => {
                    live.remove(target);
                }
                _ => {}
            }
            match st {
                SorobanStmt::If { condition, .. } => visit_expr_names(condition, live),
                SorobanStmt::Match { scrutinee, .. } => visit_expr_names(scrutinee, live),
                SorobanStmt::Block(_) | SorobanStmt::Loop { .. } => {}
                SorobanStmt::For { start, end, .. } => {
                    visit_expr_names(start, live);
                    visit_expr_names(end, live);
                }
                other => visit_stmt_names(std::slice::from_ref(other), live),
            }
        }
    }
    /// The names read after a pass of a loop with this `body` ends, by a
    /// `break` or `continue` included: those read after the loop (`after`)
    /// and those the next pass reads before it assigns them. A name is in
    /// neither only if no pass reads it first and nothing after the loop
    /// reads it: the names the body reads first with nothing read after it
    /// are all the second kind there is.
    fn live_around_a_loop(body: &[SorobanStmt], after: &HashSet<String>) -> HashSet<String> {
        let mut around = HashSet::new();
        read_first(body, &mut around);
        around.extend(after.iter().cloned());
        around
    }
    /// `list` with the dead assignments gone, and the names read from its
    /// start on. `after` holds the names read after it; `kept`, the names
    /// declared with no value (`let mut x;`), whose type is that of what
    /// they are assigned: with every assignment gone the declaration has
    /// none (E0282, PR #293 review). `tail` says the list's last statement
    /// is where a function that returns a value ends: an assignment there
    /// is `()`, and without it the statement before would read as the
    /// value returned, so a hole stands in its place.
    /// `jump` holds the names read where a `break` or `continue` of the
    /// loop around the list goes on (see `live_around_a_loop`).
    /// What stays assigned though nothing reads it.
    struct Kept {
        /// Names every assignment to which stays.
        names: HashSet<String>,
        /// Names some use of which is an `Option`.
        options: HashSet<String>,
        /// Names bound, and whether every binding is a new collection and
        /// nothing is assigned to the name.
        made_new: HashMap<String, bool>,
    }
    impl Kept {
        /// An element read under a key, `value`, stays assigned to
        /// `target`:
        /// - where some use of the name is an `Option`: there the read is
        ///   the SDK's `get`, which does not trap, and the statement would
        ///   ([`unchecked_element_reads`]);
        /// - where the name may be all that gives the collection's type:
        ///   as a statement the read would leave it with none (PR #300
        ///   review). A new collection is typed where it is made, by
        ///   [`type_scoped_collections`] or here; a parameter's type is
        ///   declared.
        fn read_stays(&self, target: &str, value: &SorobanExpr) -> bool {
            let SorobanExpr::MethodCall {
                object,
                method,
                args,
            } = value
            else {
                return false;
            };
            if !matches!(args.as_slice(), [k] if !k.is_never_rooted()) {
                return false;
            }
            if method == "get" && self.options.contains(target) {
                cov_mark::hit!(element_read_into_an_option_stays_assigned);
                return true;
            }
            let typed = match &**object {
                SorobanExpr::CollectionNew(_) | SorobanExpr::Param(_) => true,
                on => var_name_of(on).is_some_and(|n| self.made_new.get(&n) == Some(&true)),
            };
            if !typed {
                cov_mark::hit!(element_read_that_types_its_collection_stays_assigned);
            }
            !typed
        }
    }
    fn go(
        list: Vec<SorobanStmt>,
        after: &HashSet<String>,
        kept: &Kept,
        in_loop: bool,
        tail: bool,
        jump: Option<&HashSet<String>>,
    ) -> (Vec<SorobanStmt>, HashSet<String>) {
        let mut live = after.clone();
        let mut out: Vec<SorobanStmt> = Vec::with_capacity(list.len());
        let last = list.len().saturating_sub(1);
        for (at, st) in list.into_iter().enumerate().rev() {
            let tail = tail && at == last;
            let st = match st {
                SorobanStmt::Assign { target, value }
                    if !in_loop
                        && plain(&value)
                        && !live.contains(&target)
                        && !kept.names.contains(&target) =>
                {
                    cov_mark::hit!(assignment_nothing_reads_dropped);
                    let _ = (target, value);
                    if tail {
                        cov_mark::hit!(dropped_tail_assignment_leaves_a_hole);
                        out.push(SorobanStmt::Expr(SorobanExpr::UnknownVal));
                    }
                    continue;
                }
                SorobanStmt::Assign { target, value }
                    if !tail
                        && is_a_read(&value)
                        && !live.contains(&target)
                        && !kept.names.contains(&target)
                        && !kept.read_stays(&target, &value) =>
                {
                    cov_mark::hit!(read_into_a_name_nothing_reads_is_a_statement);
                    SorobanStmt::Expr(typed_as_made(value))
                }
                SorobanStmt::Loop { body } => {
                    let around = live_around_a_loop(&body, &live);
                    let (body, head) = go(body, &around, kept, true, false, Some(&around));
                    live = around;
                    live.extend(head);
                    SorobanStmt::Loop { body }
                }
                SorobanStmt::For {
                    var,
                    start,
                    end,
                    step,
                    body,
                } => {
                    let around = live_around_a_loop(&body, &live);
                    let (body, head) = go(body, &around, kept, true, false, Some(&around));
                    live = around;
                    live.extend(head);
                    SorobanStmt::For {
                        var,
                        start,
                        end,
                        step,
                        body,
                    }
                }
                // A jump goes on at the loop's start or after the loop.
                st @ (SorobanStmt::Break | SorobanStmt::Continue) => {
                    if let Some(read) = jump {
                        live.extend(read.iter().cloned());
                    }
                    st
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    // An `if` with no `else` is no value: the function's
                    // end is written after it.
                    let tail = tail && !else_body.is_empty();
                    let (then_body, in_then) = go(then_body, &live, kept, in_loop, tail, jump);
                    let (else_body, in_else) = go(else_body, &live, kept, in_loop, tail, jump);
                    live.extend(in_then);
                    live.extend(in_else);
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    }
                }
                SorobanStmt::Match { scrutinee, arms } => {
                    let after_match = live.clone();
                    let arms = arms
                        .into_iter()
                        .map(|a| {
                            let (body, in_arm) =
                                go(a.body, &after_match, kept, in_loop, tail, jump);
                            live.extend(in_arm);
                            MatchArm {
                                pattern: a.pattern,
                                body,
                            }
                        })
                        .collect();
                    SorobanStmt::Match { scrutinee, arms }
                }
                SorobanStmt::Block(body) => {
                    let (body, in_block) = go(body, &live, kept, in_loop, tail, jump);
                    live.extend(in_block);
                    SorobanStmt::Block(body)
                }
                st => st,
            };
            // A `let` of a name ends what is read of it further up, unless
            // the name is read after this list: that is the binding around
            // it, which this one only shadows to the list's end.
            if let SorobanStmt::Let { name, .. } = &st {
                if after.contains(name) {
                    // Read after the list, whatever the shadow was assigned
                    // (PR #299 review): an assignment above this `let` is
                    // to the binding around it.
                    live.insert(name.clone());
                } else {
                    live.remove(name);
                }
            }
            // An assignment ends what is read of the name further up, the
            // names its value reads apart.
            if let SorobanStmt::Assign { target, .. } = &st {
                live.remove(target);
            }
            match &st {
                SorobanStmt::If { condition, .. } => visit_expr_names(condition, &mut live),
                SorobanStmt::Match { scrutinee, .. } => visit_expr_names(scrutinee, &mut live),
                SorobanStmt::Block(_) | SorobanStmt::Loop { .. } => {}
                SorobanStmt::For { start, end, .. } => {
                    visit_expr_names(start, &mut live);
                    visit_expr_names(end, &mut live);
                }
                other => visit_stmt_names(std::slice::from_ref(other), &mut live),
            }
            out.push(st);
        }
        out.reverse();
        (out, live)
    }
    let mut kept = HashSet::new();
    for_each_stmt(&stmts, &mut |st| {
        if let SorobanStmt::Let {
            name,
            value: SorobanExpr::Deferred,
            ..
        } = st
        {
            kept.insert(name.clone());
        }
    });
    // See `Kept::read_stays`.
    let mut options = HashSet::new();
    let mut aliases = Vec::new();
    collect_option_uses(&stmts, &mut options, &mut aliases);
    tail_value_names(&stmts, &mut options);
    let mut changed = true;
    while changed {
        changed = false;
        for (b, a) in &aliases {
            if options.contains(b) && options.insert(a.clone()) {
                changed = true;
            }
        }
    }
    let mut made_new: HashMap<String, bool> = HashMap::new();
    for_each_stmt(&stmts, &mut |st| match st {
        SorobanStmt::Let { name, value, .. } => {
            let new = matches!(
                match value {
                    SorobanExpr::CastAs { value, .. } => value,
                    v => v,
                },
                SorobanExpr::CollectionNew(_)
            );
            *made_new.entry(name.clone()).or_insert(true) &= new;
        }
        SorobanStmt::Assign { target, .. } => {
            made_new.insert(target.clone(), false);
        }
        _ => {}
    });
    let kept = Kept {
        names: kept,
        options,
        made_new,
    };
    go(stmts, &HashSet::new(), &kept, false, returns, None).0
}

/// A deployed contract's address is bound where the deployment is made, and
/// each reader reads the binding. One that takes it by value (a key's
/// payload, a list's item, an event's data, the value returned) moves it,
/// and a read after that is of a moved value (E0382, PR #293 review): Blend's
/// pool factory stores under `Contracts(pool)`, publishes `pool` and returns
/// it. The address is a handle, and a copy of it is the same address: every
/// such reader but the last read of all takes a copy.
pub fn clone_deployments_read_again(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let names: HashSet<String> = crate::ir::stored_types::single_lets(&stmts)
        .into_iter()
        .filter(|(_, v)| {
            matches!(v, SorobanExpr::MethodCall { method, .. }
                if matches!(method.as_str(), "deploy" | "deploy_v2"))
        })
        .map(|(n, _)| n)
        .collect();
    if names.is_empty() {
        return stmts;
    }
    fn reads(e: &SorobanExpr, name: &str) -> usize {
        let mut n = usize::from(var_name_of(e).as_deref() == Some(name));
        for_each_subexpr(e, &mut |c| n += reads(c, name));
        n
    }
    /// The statements in order, each with its number: `f` is given every
    /// expression a statement holds itself, and whether it is in a loop.
    fn walk(
        stmts: Vec<SorobanStmt>,
        in_loop: bool,
        ord: &mut usize,
        f: &mut dyn FnMut(usize, bool, SorobanExpr, bool) -> SorobanExpr,
    ) -> Vec<SorobanStmt> {
        stmts
            .into_iter()
            .map(|st| {
                let o = *ord;
                *ord += 1;
                match st {
                    SorobanStmt::Expr(e) => SorobanStmt::Expr(f(o, in_loop, e, true)),
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    } => SorobanStmt::Let {
                        name,
                        mutable,
                        value: f(o, in_loop, value, true),
                    },
                    SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
                        target,
                        value: f(o, in_loop, value, true),
                    },
                    SorobanStmt::Return(v) => {
                        SorobanStmt::Return(v.map(|e| f(o, in_loop, e, true)))
                    }
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        let condition = f(o, in_loop, condition, false);
                        SorobanStmt::If {
                            condition,
                            then_body: walk(then_body, in_loop, ord, f),
                            else_body: walk(else_body, in_loop, ord, f),
                        }
                    }
                    SorobanStmt::Match { scrutinee, arms } => {
                        let scrutinee = f(o, in_loop, scrutinee, false);
                        SorobanStmt::Match {
                            scrutinee,
                            arms: arms
                                .into_iter()
                                .map(|a| MatchArm {
                                    pattern: a.pattern,
                                    body: walk(a.body, in_loop, ord, f),
                                })
                                .collect(),
                        }
                    }
                    SorobanStmt::Loop { body } => SorobanStmt::Loop {
                        body: walk(body, true, ord, f),
                    },
                    SorobanStmt::For {
                        var,
                        start,
                        end,
                        step,
                        body,
                    } => {
                        let start = f(o, in_loop, start, false);
                        let end = f(o, in_loop, end, false);
                        SorobanStmt::For {
                            var,
                            start,
                            end,
                            step,
                            body: walk(body, true, ord, f),
                        }
                    }
                    SorobanStmt::Block(body) => SorobanStmt::Block(walk(body, in_loop, ord, f)),
                    other => other,
                }
            })
            .collect()
    }
    // The last statement that reads each name, and how often it does.
    let mut last: HashMap<String, (usize, usize)> = HashMap::new();
    let stmts = walk(stmts, false, &mut 0, &mut |o, _, e, _| {
        for name in &names {
            let n = reads(&e, name);
            if n > 0 {
                let at = last.entry(name.clone()).or_insert((o, 0));
                if at.0 != o {
                    *at = (o, 0);
                }
                at.1 += n;
            }
        }
        e
    });
    /// `e` with a copy taken where it takes one of `copied` by value.
    /// `whole` says `e` itself is taken so (a value bound, returned, or the
    /// function's last expression).
    fn copy(e: SorobanExpr, whole: bool, copied: &dyn Fn(&SorobanExpr) -> bool) -> SorobanExpr {
        let cloned = |e: SorobanExpr| {
            if copied(&e) {
                cov_mark::hit!(deployment_read_again_is_a_copy);
                SorobanExpr::MethodCall {
                    object: Box::new(e),
                    method: "clone".to_string(),
                    args: vec![],
                }
            } else {
                e
            }
        };
        if whole && copied(&e) {
            return cloned(e);
        }
        match map_subexprs(e, &|c| copy(c, false, copied)) {
            SorobanExpr::EnumConstruct {
                type_name,
                variant,
                fields,
            } => SorobanExpr::EnumConstruct {
                type_name,
                variant,
                fields: fields.into_iter().map(cloned).collect(),
            },
            SorobanExpr::StructConstruct { type_name, fields } => SorobanExpr::StructConstruct {
                type_name,
                fields: fields.into_iter().map(|(n, v)| (n, cloned(v))).collect(),
            },
            SorobanExpr::VecConstruct(items) => {
                SorobanExpr::VecConstruct(items.into_iter().map(cloned).collect())
            }
            SorobanExpr::TupleConstruct(items) => {
                SorobanExpr::TupleConstruct(items.into_iter().map(cloned).collect())
            }
            SorobanExpr::PublishEvent {
                event_name,
                topics,
                data,
            } => SorobanExpr::PublishEvent {
                event_name,
                topics: topics.into_iter().map(cloned).collect(),
                data: Box::new(cloned(*data)),
            },
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } => SorobanExpr::MethodCall {
                object,
                method,
                args: args.into_iter().map(cloned).collect(),
            },
            other => other,
        }
    }
    walk(stmts, false, &mut 0, &mut |o, in_loop, e, whole| {
        copy(e, whole, &|c| {
            var_name_of(c)
                .is_some_and(|n| names.contains(&n) && (in_loop || last.get(&n) != Some(&(o, 1))))
        })
    })
}

/// Whether `expr` reads the variable `name` (a parameter or local) anywhere.
pub(crate) fn expr_reads_name(expr: &SorobanExpr, name: &str) -> bool {
    let mut names = HashSet::new();
    visit_expr_names(expr, &mut names);
    names.contains(name)
}

/// True when `expr` reads the local binding `name`. A parameter of that name
/// is not the binding: it is what the name means until the binding's `let`.
pub(crate) fn expr_reads_binding(expr: &SorobanExpr, name: &str) -> bool {
    let here = match expr {
        SorobanExpr::NamedLocal(n) => n == name,
        SorobanExpr::Local(i) => format!("var_{i}") == name,
        _ => false,
    };
    if here {
        return true;
    }
    let mut found = false;
    for_each_subexpr(expr, &mut |child| {
        found = found || expr_reads_binding(child, name)
    });
    found
}

fn visit_expr_names(expr: &SorobanExpr, out: &mut HashSet<String>) {
    match expr {
        SorobanExpr::Param(n) | SorobanExpr::NamedLocal(n) => {
            out.insert(n.clone());
        }
        SorobanExpr::Local(i) => {
            out.insert(format!("var_{i}"));
        }
        _ => {}
    }
    for_each_subexpr(expr, &mut |child| visit_expr_names(child, out));
}

/// Borrowed read-only twin of [`map_subexprs`]: invoke `f` on each *direct*
/// sub-expression of `expr`. Kept structurally identical to `map_subexprs` —
/// update both together when a variant gains a sub-expression.
pub(crate) fn for_each_subexpr(expr: &SorobanExpr, f: &mut dyn FnMut(&SorobanExpr)) {
    use SorobanExpr as E;
    match expr {
        E::Add(a, b)
        | E::Sub(a, b)
        | E::Mul(a, b)
        | E::Shl(a, b)
        | E::Div(a, b)
        | E::Rem(a, b)
        | E::Eq(a, b)
        | E::Ne(a, b)
        | E::Lt(a, b)
        | E::Le(a, b)
        | E::Gt(a, b)
        | E::Ge(a, b)
        | E::And(a, b)
        | E::Or(a, b) => {
            f(a);
            f(b);
        }
        E::Not(a) | E::Some(a) | E::Try(a) => f(a),
        E::StorageGet { key, .. } | E::StorageHas { key, .. } | E::StorageRemove { key, .. } => {
            f(key)
        }
        E::StorageSet { key, value, .. } => {
            f(key);
            f(value);
        }
        E::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => {
            f(key);
            f(threshold);
            f(extend_to);
        }
        E::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => {
            f(threshold);
            f(extend_to);
        }
        E::RequireAuth(a) | E::AuthorizeAsCurrContract(a) => f(a),
        E::RequireAuthForArgs { address, args } => {
            f(address);
            f(args);
        }
        E::PublishEvent { topics, data, .. } => {
            topics.iter().for_each(&mut *f);
            f(data);
        }
        E::InvokeContract {
            address,
            function,
            args,
            ..
        }
        | E::TryInvokeContract {
            address,
            function,
            args,
            ..
        } => {
            f(address);
            f(function);
            args.iter().for_each(&mut *f);
        }
        E::StructConstruct { fields, .. } => fields.iter().for_each(|(_, e)| f(e)),
        E::EnumConstruct { fields, .. } => fields.iter().for_each(&mut *f),
        E::TupleConstruct(items) | E::VecConstruct(items) | E::Log(items) => {
            items.iter().for_each(&mut *f)
        }
        E::MapConstruct(pairs) => pairs.iter().for_each(|(k, v)| {
            f(k);
            f(v);
        }),
        E::FieldAccess { object, .. } => f(object),
        E::MethodCall { object, args, .. } => {
            f(object);
            args.iter().for_each(&mut *f);
        }
        E::ErrorFromCode(a)
        | E::PanicWithError(a)
        | E::CryptoSha256(a)
        | E::CryptoKeccak256(a)
        | E::PrngReseed(a)
        | E::PrngBytesNew(a)
        | E::PrngVecShuffle(a)
        | E::StrkeyToAddress(a)
        | E::AddressToStrkey(a)
        | E::SretResult(a)
        | E::ValTag(a)
        | E::ValConvert { value: a, .. }
        | E::CastAs { value: a, .. } => f(a),
        E::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            f(public_key);
            f(message);
            f(signature);
        }
        E::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            f(msg_digest);
            f(signature);
            f(recovery_id);
        }
        E::PrngU64InRange { low, high } => {
            f(low);
            f(high);
        }
        E::RawHostCall { args, .. } => args.iter().for_each(&mut *f),
        E::VecTryIterFold { vec, init } => {
            f(vec);
            f(init);
        }
        E::Select {
            cond,
            then_val,
            else_val,
        } => {
            f(cond);
            f(then_val);
            f(else_val);
        }
        // Leaves (literals, vars, ledger/contract constants, tag names, …).
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Clone non-Copy params reused by-value across enum (DataKey) constructions.
// ---------------------------------------------------------------------------

/// Whether a param type is a non-Copy Soroban host handle — moving it by value
/// twice is a use-after-move (E0382), and a `.clone()` is a faithful refcount
/// bump. Copy scalars/`Symbol`/`Val` are excluded (cloning them is redundant
/// churn and they never trigger E0382).
fn is_non_copy_param_type(t: &ScSpecTypeDef) -> bool {
    matches!(
        t,
        ScSpecTypeDef::Address
            | ScSpecTypeDef::Bytes
            | ScSpecTypeDef::BytesN(_)
            | ScSpecTypeDef::String
            | ScSpecTypeDef::Vec(_)
            | ScSpecTypeDef::Map(_)
            | ScSpecTypeDef::Udt(_)
    )
}

/// The Rust name of a non-Copy host handle type (see
/// [`is_non_copy_param_type`]), as a storage read is annotated with it.
fn is_non_copy_handle_type_name(ty: &str) -> bool {
    let head = ty.split('<').next().unwrap_or(ty).trim();
    matches!(
        head,
        "Address" | "Bytes" | "BytesN" | "String" | "Vec" | "Map"
    )
}

/// Husk a *type-impossible* comparison `<non-Copy-handle param> ==/!= <int
/// literal>` to an honest `UnknownVal`. An `Address`/`Bytes`/`Vec`/`Map`/… can
/// never be compared to an integer in real source (it would not type-check), so
/// such a comparison is always a lifter collapse of an inlined `Val` validity/tag
/// assertion whose operand degraded to the bare param and whose tag degraded to an
/// int literal (e.g. `if from != 0 { panic!() }` for an `Address` param, E0308
/// "expected Address, found integer"). Reducing it to a hole clears the error
/// *without* assuming the guard's outcome — we deliberately do NOT fold it to a
/// constant, because the original branch behaviour is unrecoverable. Gated to a
/// bare non-Copy `Param` operand (or `env.current_contract_address()`, which is
/// an `Address` the same way) against an integer literal, so it can never touch
/// a scalar param (where `!= 0` is real logic) or any compiling comparison.
pub fn husk_handle_int_comparisons(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    let handles: HashSet<String> = params
        .iter()
        .filter(|p| is_non_copy_param_type(&p.type_def))
        .map(|p| p.name.clone())
        .collect();
    map_exprs_in_stmts(stmts, &|e| husk_handle_int_cmp_expr(e, &handles))
}

/// Event data that is a vector of parameters of different spec types
/// becomes the tuple of them (issue #66): aqua-rewards's
/// `set_privileged_addrs` publishes `(rewards_admin, .., emergency_pause_admins,
/// system_fee_admin)`, `Address`es beside a `Vec<Address>`, which no
/// `vec![&env, ..]` can type. The SDK encodes a tuple as the vector of its
/// elements' `Val`s, the same `ScVec` the lift read.
pub fn tuple_mixed_param_event_data(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    let types: HashMap<&str, &ScSpecTypeDef> = params
        .iter()
        .map(|p| (p.name.as_str(), &p.type_def))
        .collect();
    map_exprs_in_stmts(stmts, &|e| tuple_mixed_param_event_expr(e, &types))
}

fn tuple_mixed_param_event_expr(
    expr: SorobanExpr,
    types: &HashMap<&str, &ScSpecTypeDef>,
) -> SorobanExpr {
    let expr = map_subexprs(expr, &|e| tuple_mixed_param_event_expr(e, types));
    let SorobanExpr::PublishEvent {
        event_name,
        topics,
        data,
    } = expr
    else {
        return expr;
    };
    // A parameter, seen through the `Val` conversion that renders as it
    // (blend pools' `update_pool` publishes `min_collateral` converted).
    fn param_of(e: &SorobanExpr) -> Option<&str> {
        match e {
            SorobanExpr::Param(p) => Some(p),
            SorobanExpr::ValConvert { value, .. } => match value.as_ref() {
                SorobanExpr::Param(p) => Some(p),
                _ => None,
            },
            _ => None,
        }
    }
    let data = match *data {
        SorobanExpr::VecConstruct(elems)
            if elems.len() >= 2
                && elems
                    .iter()
                    .all(|e| param_of(e).is_some_and(|p| types.contains_key(p)))
                && elems.iter().any(|e| {
                    let (Some(a), Some(b)) = (param_of(e), param_of(&elems[0])) else {
                        return false;
                    };
                    types[a] != types[b]
                }) =>
        {
            cov_mark::hit!(mixed_param_event_data_tupled);
            SorobanExpr::TupleConstruct(elems)
        }
        other => other,
    };
    SorobanExpr::PublishEvent {
        event_name,
        topics,
        data: Box::new(data),
    }
}

fn husk_handle_int_cmp_expr(expr: SorobanExpr, handles: &HashSet<String>) -> SorobanExpr {
    if let SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b) = &expr
        && (is_handle_vs_int(a, b, handles) || is_handle_vs_int(b, a, handles))
    {
        return SorobanExpr::UnknownVal;
    }
    map_subexprs(expr, &|e| husk_handle_int_cmp_expr(e, handles))
}

/// `param` is a bare non-Copy-handle `Param` (or the contract's own address)
/// and `lit` is an integer literal.
fn is_handle_vs_int(param: &SorobanExpr, lit: &SorobanExpr, handles: &HashSet<String>) -> bool {
    let is_handle = match param {
        SorobanExpr::Param(p) => handles.contains(p),
        SorobanExpr::CurrentContractAddress => true,
        _ => false,
    };
    if is_handle && matches!(param, SorobanExpr::CurrentContractAddress) {
        cov_mark::hit!(contract_address_int_comparison_holed);
    }
    is_handle
        && matches!(
            lit,
            SorobanExpr::I32Literal(_)
                | SorobanExpr::I64Literal(_)
                | SorobanExpr::U32Literal(_)
                | SorobanExpr::U64Literal(_)
                | SorobanExpr::I128Literal(_)
                | SorobanExpr::U128Literal(_)
        )
}

/// A union variant whose payload is a tuple, built from a `vec![..]` of as
/// many elements (issue #73): the payload is that tuple. A `contracttype`
/// tuple is encoded as the `Vec` of its elements, so the lifter sees the
/// vector the key was built from; rendered as one it is an E0308
/// (fxdao-liquidity-locking-pool's
/// `DepositsStorageKeys::Deposit(vec![&env, asset, caller])`, whose payload
/// is `(Address, Address)`). The tuple encodes to the same value.
pub fn tuple_payloads_from_vecs(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    map_exprs_in_stmts(stmts, &|e| tuple_payload_from_vec(e, registry))
}

fn tuple_payload_from_vec(
    expr: SorobanExpr,
    registry: &crate::spec::registry::TypeRegistry,
) -> SorobanExpr {
    let expr = map_subexprs(expr, &|e| tuple_payload_from_vec(e, registry));
    let SorobanExpr::EnumConstruct {
        type_name,
        variant,
        mut fields,
    } = expr
    else {
        return expr;
    };
    if let [SorobanExpr::VecConstruct(elems)] = fields.as_mut_slice()
        && let Some(ScSpecTypeDef::Tuple(t)) = registry.find_variant_data_type(&type_name, &variant)
        && t.value_types.len() == elems.len()
        && elems.len() > 1
    {
        cov_mark::hit!(tuple_payload_from_vec);
        fields = vec![SorobanExpr::TupleConstruct(std::mem::take(elems))];
    }
    SorobanExpr::EnumConstruct {
        type_name,
        variant,
        fields,
    }
}

/// `x.f.require_auth()` where every spec struct with a field `f` declares it
/// as something other than an `Address` (issue #66: soroban-domains'
/// `burn_offer` authorizes `.amount`, a `u128` in both offer structs): the
/// lifter named the wrong field. That read, and every other read of `f` off
/// the same `x` in the function (the same misread decode: burn_offer also
/// passes it as a transfer's recipient and as a `BytesN<32>` key payload),
/// is a hole.
pub fn hole_non_address_auth_fields(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    // The field reads proven wrong: `(object, field)`.
    let mut wrong: Vec<(SorobanExpr, String)> = Vec::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        if let SorobanExpr::RequireAuth(inner) = e
            && let SorobanExpr::FieldAccess { object, field } = inner.as_ref()
        {
            let mut declared = registry
                .structs
                .values()
                .flat_map(|st| st.fields.iter())
                .filter(|f| f.name.to_utf8_string_lossy() == *field)
                .peekable();
            if declared.peek().is_some()
                && declared.all(|f| !matches!(f.type_, ScSpecTypeDef::Address))
                && !wrong
                    .iter()
                    .any(|(o, f)| o == object.as_ref() && f == field)
            {
                wrong.push(((**object).clone(), field.clone()));
            }
        }
    });
    if wrong.is_empty() {
        return stmts;
    }
    // Every read of that field off that object came from the same decode
    // the lifter misread: each is a hole.
    fn rewrite(e: SorobanExpr, wrong: &[(SorobanExpr, String)]) -> SorobanExpr {
        if let SorobanExpr::FieldAccess { object, field } = &e
            && wrong
                .iter()
                .any(|(o, f)| o == object.as_ref() && f == field)
        {
            cov_mark::hit!(non_address_auth_field_holed);
            return SorobanExpr::UnknownVal;
        }
        map_subexprs(e, &|c| rewrite(c, wrong))
    }
    map_exprs_in_stmts(stmts, &|e| rewrite(e, &wrong))
}

/// A `panic!()` followed, in the same statement list, by a write the
/// contract makes (storage, an event, a contract call) is a trap whose
/// condition the lift lost: code after an unconditional trap never runs, so
/// the lift saw the contract go on past it (issue #243: reflector's
/// `set_fee_config` stores the new fee config after a lone `panic!()` that
/// cut the arm short, a silent divergence). Its condition is a hole.
///
/// So is that of a `panic!()` followed by a contract error the list goes on
/// to raise (issue #66: blend's reserve loader traps on overflow, and may
/// then fail with `InternalError`), at any depth (aqua's
/// `init_concentrated_pool` goes on to `if tokens.len() != 2 { fail }`), and
/// that of a contract error followed by a write (ybx's `claim` stopped at
/// `NoDistributionError` and never paid).
pub fn hole_conditions_of_mid_block_traps(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn writes(stmts: &[SorobanStmt]) -> bool {
        let mut found = false;
        for_each_expr_in_stmts(stmts, &mut |e| {
            found |= matches!(
                e,
                SorobanExpr::StorageSet { .. }
                    | SorobanExpr::StorageRemove { .. }
                    | SorobanExpr::PublishEvent { .. }
                    | SorobanExpr::InvokeContract { .. }
            );
        });
        found
    }
    let fails = |stmts: &[SorobanStmt]| {
        let mut found = false;
        for_each_expr_in_stmts(stmts, &mut |e| {
            found = found || expr_any(e, &|x| matches!(x, SorobanExpr::PanicWithError(_)));
        });
        found
    };
    let n = stmts.len();
    let later_writes: Vec<bool> = (0..n).map(|i| writes(&stmts[i + 1..])).collect();
    let later_fails: Vec<bool> = (0..n).map(|i| fails(&stmts[i + 1..])).collect();
    stmts
        .into_iter()
        .enumerate()
        .map(|(i, stmt)| match stmt {
            SorobanStmt::Expr(SorobanExpr::Panic) if later_writes[i] || later_fails[i] => {
                cov_mark::hit!(mid_block_trap_condition_holed);
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                    else_body: vec![],
                }
            }
            SorobanStmt::Expr(e @ SorobanExpr::PanicWithError(_)) if later_writes[i] => {
                cov_mark::hit!(mid_block_error_condition_holed);
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: vec![SorobanStmt::Expr(e)],
                    else_body: vec![],
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: hole_conditions_of_mid_block_traps(then_body),
                else_body: hole_conditions_of_mid_block_traps(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: hole_conditions_of_mid_block_traps(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: hole_conditions_of_mid_block_traps(body),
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
                body: hole_conditions_of_mid_block_traps(body),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(hole_conditions_of_mid_block_traps(body))
            }
            other => other,
        })
        .collect()
}

/// A union variant given a parameter of another spec type as its payload
/// (`OffersDataKeys::SaleOffer(caller)`, where the variant holds a
/// `BytesN<32>` and `caller` is an `Address`; issue #66: soroban-domains)
/// was given some other value: Rust would not have compiled the original
/// otherwise, so the lifter traced the payload to the wrong slot. The
/// payload is a hole. So is a field of a declared struct given a parameter
/// of another type than the field's (issue #68: a key's struct payload,
/// `PoolDataKey::Auction(AuctionKey { auct_type, user })`).
pub fn hole_mistyped_param_payloads(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    if params.is_empty() {
        return stmts;
    }
    map_exprs_in_stmts(stmts, &|e| hole_mistyped_param_payload(e, params, registry))
}

fn hole_mistyped_param_payload(
    expr: SorobanExpr,
    params: &[FnParam],
    registry: &crate::spec::registry::TypeRegistry,
) -> SorobanExpr {
    let expr = map_subexprs(expr, &|e| hole_mistyped_param_payload(e, params, registry));
    // The parameter a value is, passed along as it is: under a conversion
    // it is the parameter all the same (blend's `ResData(min_collateral)`,
    // an `i128` for an `Address`), and so is its clone.
    let param_type = |mut passed: &SorobanExpr| -> Option<&ScSpecTypeDef> {
        while let SorobanExpr::ValConvert { value, .. } = passed {
            passed = value;
        }
        let param = match passed {
            SorobanExpr::Param(p) => Some(p),
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => match object.as_ref() {
                SorobanExpr::Param(p) => Some(p),
                _ => None,
            },
            _ => None,
        };
        param
            .and_then(|p| params.iter().find(|fp| fp.name == *p))
            .map(|fp| &fp.type_def)
            .filter(|t| !matches!(t, ScSpecTypeDef::Val))
    };
    // An `Option<T>` given where `T` is taken is the `Some` value (the
    // host encodes `Some(x)` as `x`): the right slot, missing only its
    // unwrap (blend-backstop's `PoolBalance(to_remove)`).
    let differ = |pt: &ScSpecTypeDef, vt: &ScSpecTypeDef| {
        !matches!(pt, ScSpecTypeDef::Option(o) if *o.value_type == *vt)
            && matches!(
                (
                    crate::pipeline::spec_type_to_string(pt),
                    crate::pipeline::spec_type_to_string(vt),
                ),
                (Some(pt), Some(vt)) if pt != vt
            )
    };
    let expr = match expr {
        SorobanExpr::StructConstruct {
            type_name,
            mut fields,
        } => {
            if let Some(spec) = registry.structs.get(&type_name) {
                for (name, value) in fields.iter_mut() {
                    let declared = spec
                        .fields
                        .iter()
                        .find(|f| f.name.to_utf8_string().ok().as_deref() == Some(name.as_str()))
                        .map(|f| &f.type_)
                        .filter(|t| !matches!(t, ScSpecTypeDef::Val));
                    if let (Some(pt), Some(ft)) = (param_type(value), declared)
                        && differ(pt, ft)
                    {
                        cov_mark::hit!(mistyped_param_struct_field_holed);
                        *value = SorobanExpr::UnknownVal;
                    }
                }
            }
            return SorobanExpr::StructConstruct { type_name, fields };
        }
        other => other,
    };
    let SorobanExpr::EnumConstruct {
        type_name,
        variant,
        mut fields,
    } = expr
    else {
        return expr;
    };
    if let [field] = fields.as_mut_slice() {
        let payload_ty = registry
            .find_variant_data_type(&type_name, &variant)
            .filter(|t| !matches!(t, ScSpecTypeDef::Val));
        if let (Some(pt), Some(vt)) = (param_type(field), payload_ty)
            && differ(pt, &vt)
        {
            cov_mark::hit!(mistyped_param_payload_holed);
            *field = SorobanExpr::UnknownVal;
        }
    }
    SorobanExpr::EnumConstruct {
        type_name,
        variant,
        fields,
    }
}

/// Insert `.clone()` on a non-Copy param consumed by value in **multiple**
/// `EnumConstruct` payloads — the `DataKey::Variant(addr)` idiom where the same
/// `addr` keys several storage ops (`has`/`get`/`extend_ttl`), each move-ing it
/// (E0382: "use of moved value"). A Soroban host object is a reference-counted
/// handle, so `addr.clone()` is the same value — faithful, behaviour-preserving.
///
/// Fires only when a non-Copy param appears in **≥2** enum-construct fields, so
/// it never touches a single-use or Copy param (a correctly-lifted body cannot
/// contain an un-cloned double-move, so this is a no-op on compiling output).
///
/// A local bound once to a typed read of such a handle is a by-value move
/// the same way (issue #66): blend-emitter's `let backstop = get::<_,
/// Address>(..).unwrap()` keys both `has` and `get` of
/// `EmitterDataKey::LastDistro(backstop)`. So is one bound to an element of a
/// parameter whose elements are such handles (blend-backstop's `claim` walks
/// `pool_addresses: Vec<Address>`).
pub fn clone_reused_move_params(stmts: Vec<SorobanStmt>, params: &[FnParam]) -> Vec<SorobanStmt> {
    let mut eligible: HashSet<String> = params
        .iter()
        .filter(|p| is_non_copy_param_type(&p.type_def))
        .map(|p| p.name.clone())
        .collect();
    for (name, value) in crate::ir::stored_types::single_lets(&stmts) {
        if let SorobanExpr::CastAs { value, target_type } = &value
            && matches!(**value, SorobanExpr::StorageGet { unwrap: true, .. })
            && is_non_copy_handle_type_name(target_type)
            && !params.iter().any(|p| p.name == name)
        {
            eligible.insert(name);
            continue;
        }
        let element = match &value {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "get_unchecked" && args.len() == 1 => params
                .iter()
                .find(|p| Some(&p.name) == var_name_of(object).as_ref())
                .and_then(|p| match &p.type_def {
                    ScSpecTypeDef::Vec(v) => Some(v.element_type.as_ref()),
                    _ => None,
                }),
            _ => None,
        };
        if element.is_some_and(is_non_copy_param_type) && !params.iter().any(|p| p.name == name) {
            cov_mark::hit!(reused_element_of_a_parameter_cloned);
            eligible.insert(name);
        }
    }
    if eligible.is_empty() {
        return stmts;
    }
    let stmts = map_exprs_in_stmts(stmts, &|e| clone_elements_read_again(e, &eligible));
    let stmts = map_exprs_in_stmts(stmts, &|e| clone_picked_handles(e, &eligible));
    let mut counts: HashMap<String, u32> = HashMap::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        count_enum_field_params(e, &eligible, &mut counts)
    });
    // Moved into a key once and published after it (issue #66: the asset of
    // blend's `cancel_set_reserve`).
    let mut moved: HashMap<String, u32> = HashMap::new();
    let mut published: HashSet<String> = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| {
        if let SorobanExpr::PublishEvent { .. } = e {
            published.extend(moved.keys().filter(|n| expr_reads_name(e, n)).cloned());
        }
        count_enum_field_params(e, &eligible, &mut moved);
    });
    let to_clone: HashSet<String> = eligible
        .into_iter()
        .filter(|n| counts.get(n).copied().unwrap_or(0) >= 2 || published.contains(n))
        .collect();
    if to_clone.is_empty() {
        return stmts;
    }
    map_exprs_in_stmts(stmts, &|e| clone_enum_field_params(e, &to_clone))
}

/// `if a >= b { b } else { a }` moves the handle it picks, and the other
/// pick of the same two (`if a >= b { a } else { b }`, the pair in order)
/// reads both again (E0382, issue #68: soroswap's token pair): each arm
/// that is such a handle is a clone.
fn clone_picked_handles(e: SorobanExpr, eligible: &HashSet<String>) -> SorobanExpr {
    let e = map_subexprs(e, &|c| clone_picked_handles(c, eligible));
    let SorobanExpr::Select {
        cond,
        then_val,
        else_val,
    } = e
    else {
        return e;
    };
    let clone = |arm: Box<SorobanExpr>| match var_name_of(&arm) {
        Some(n) if eligible.contains(&n) => {
            cov_mark::hit!(picked_handle_cloned);
            Box::new(SorobanExpr::MethodCall {
                object: arm,
                method: "clone".to_string(),
                args: vec![],
            })
        }
        _ => arm,
    };
    SorobanExpr::Select {
        cond,
        then_val: clone(then_val),
        else_val: clone(else_val),
    }
}

/// `vec![&env, token, gauges.get(token)]` moves `token` into the vector before
/// its next element reads it (E0382, issue #66: the event of aqua's
/// `gauge_remove`): the element is a clone.
fn clone_elements_read_again(e: SorobanExpr, eligible: &HashSet<String>) -> SorobanExpr {
    let e = map_subexprs(e, &|c| clone_elements_read_again(c, eligible));
    let SorobanExpr::VecConstruct(items) = e else {
        return e;
    };
    let read_later: Vec<bool> = items
        .iter()
        .enumerate()
        .map(|(i, item)| {
            var_name_of(item).is_some_and(|n| {
                eligible.contains(&n) && items[i + 1..].iter().any(|l| expr_reads_name(l, &n))
            })
        })
        .collect();
    SorobanExpr::VecConstruct(
        items
            .into_iter()
            .zip(read_later)
            .map(|(item, again)| {
                if !again {
                    return item;
                }
                cov_mark::hit!(vector_element_read_again_cloned);
                SorobanExpr::MethodCall {
                    object: Box::new(item),
                    method: "clone".to_string(),
                    args: vec![],
                }
            })
            .collect(),
    )
}

/// Count bare-variable occurrences of `eligible` names in `EnumConstruct` field
/// positions (the by-value move sites), recursing through all sub-expressions.
fn count_enum_field_params(
    expr: &SorobanExpr,
    eligible: &HashSet<String>,
    counts: &mut HashMap<String, u32>,
) {
    // Struct literal fields are by-value move sites too (comet's
    // `DataKeyToken::Allowance(AllowanceDataKey { from, spender })`, built
    // once to read and once to write the allowance — campaign stage 3b).
    let fields: Vec<&SorobanExpr> = match expr {
        // A tuple payload's elements are moved into it the same way
        // (`tuple_payloads_from_vecs`).
        SorobanExpr::EnumConstruct { fields, .. } => fields
            .iter()
            .flat_map(|f| match f {
                SorobanExpr::TupleConstruct(items) => items.iter().collect::<Vec<_>>(),
                other => vec![other],
            })
            .collect(),
        SorobanExpr::StructConstruct { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => {
            for_each_subexpr(expr, &mut |c| count_enum_field_params(c, eligible, counts));
            return;
        }
    };
    // The fields are the construct's only sub-expressions: walking them again
    // through `for_each_subexpr` would count a nested construct's move twice
    // (PR #95 review).
    for field in fields {
        match var_name_of(field) {
            Some(n) if eligible.contains(&n) => *counts.entry(n).or_insert(0) += 1,
            _ => count_enum_field_params(field, eligible, counts),
        }
    }
}

/// Wrap every bare `to_clone` variable that appears as an `EnumConstruct` field
/// in `.clone()`. Cloning every occurrence (including the last) is harmless — a
/// redundant handle clone still yields the same value and compiles — and avoids
/// threading evaluation-order state through the rewrite.
fn clone_enum_field_params(expr: SorobanExpr, to_clone: &HashSet<String>) -> SorobanExpr {
    let clone_field = |field: SorobanExpr| match var_name_of(&field) {
        Some(n) if to_clone.contains(&n) => SorobanExpr::MethodCall {
            object: Box::new(field),
            method: "clone".to_string(),
            args: vec![],
        },
        _ => clone_enum_field_params(field, to_clone),
    };
    match expr {
        SorobanExpr::StructConstruct { type_name, fields } => SorobanExpr::StructConstruct {
            type_name,
            fields: fields
                .into_iter()
                .map(|(name, value)| (name, clone_field(value)))
                .collect(),
        },
        SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields,
        } => SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields: fields
                .into_iter()
                .map(|f| match f {
                    SorobanExpr::TupleConstruct(items) => {
                        SorobanExpr::TupleConstruct(items.into_iter().map(clone_field).collect())
                    }
                    other => clone_field(other),
                })
                .collect(),
        },
        other => map_subexprs(other, &|e| clone_enum_field_params(e, to_clone)),
    }
}

/// Apply `f` to every expression appearing directly in `stmts`, recursing into
/// nested statement bodies — the borrowed read-only counterpart of
/// [`map_exprs_in_stmts`].
pub(crate) fn for_each_expr_in_stmts(stmts: &[SorobanStmt], f: &mut dyn FnMut(&SorobanExpr)) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Assign { value: e, .. }
            | SorobanStmt::Return(Some(e)) => f(e),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                f(condition);
                for_each_expr_in_stmts(then_body, f);
                for_each_expr_in_stmts(else_body, f);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                f(scrutinee);
                for a in arms {
                    for_each_expr_in_stmts(&a.body, f);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                for_each_expr_in_stmts(body, f)
            }
            SorobanStmt::For {
                start, end, body, ..
            } => {
                f(start);
                f(end);
                for_each_expr_in_stmts(body, f);
            }
            SorobanStmt::Return(None)
            | SorobanStmt::Comment(_)
            | SorobanStmt::Break
            | SorobanStmt::Continue => {}
        }
    }
}

/// Does `stmts` unpack a struct or tuple value into its fields
/// (`map_unpack_to_linear_memory` / `vec_unpack_to_linear_memory`)?
pub fn unpacks_an_aggregate(stmts: &[SorobanStmt]) -> bool {
    fn visit(e: &SorobanExpr, found: &mut bool) {
        if let SorobanExpr::RawHostCall { function, .. } = e
            && function.contains("unpack_to_linear_memory")
        {
            *found = true;
        }
        for_each_subexpr(e, &mut |c| visit(c, found));
    }
    let mut found = false;
    for_each_expr_in_stmts(stmts, &mut |e| visit(e, &mut found));
    found
}

/// Number of storage, instance and code lifetime extensions anywhere in
/// `stmts`.
pub fn count_lifetime_extensions(stmts: &[SorobanStmt]) -> usize {
    fn count(e: &SorobanExpr, n: &mut usize) {
        if matches!(
            e,
            SorobanExpr::StorageExtendTtl { .. } | SorobanExpr::ExtendInstanceAndCodeTtl { .. }
        ) {
            *n += 1;
        }
        for_each_subexpr(e, &mut |c| count(c, n));
    }
    let mut n = 0;
    for_each_expr_in_stmts(stmts, &mut |e| count(e, &mut n));
    n
}

/// The lifetime extensions a getter performs for the entry it reads, as the
/// lifted body shows them: the first `if <storage>.has(&key) { .. }` for the
/// same storage and key (at any depth, the raw body nests it under argument
/// checks), and inside it every `extend_ttl` of that entry, or of the
/// instance for an instance read, that runs whenever the entry exists.
/// An extension behind a further condition is not returned. Returns the
/// guarded statement to put in front of a rebuilt read, with the number of
/// extensions it holds.
pub fn lifetime_extensions_under_has(
    stmts: &[SorobanStmt],
    storage_type: &StorageType,
    key: &SorobanExpr,
) -> Option<(SorobanStmt, usize)> {
    fn is_has(e: &SorobanExpr, st: &StorageType, key: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::StorageHas {
                storage_type,
                key: k,
            } => storage_type == st && **k == *key,
            // The raw form compares the host's boolean with `1`.
            SorobanExpr::Eq(a, b) => {
                matches!(**b, SorobanExpr::I64Literal(1) | SorobanExpr::I32Literal(1))
                    && is_has(a, st, key)
            }
            _ => false,
        }
    }
    fn find<'a>(
        stmts: &'a [SorobanStmt],
        st: &StorageType,
        key: &SorobanExpr,
    ) -> Option<&'a [SorobanStmt]> {
        for s in stmts {
            let found = match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    if is_has(condition, st, key) {
                        return Some(then_body);
                    }
                    find(then_body, st, key).or_else(|| find(else_body, st, key))
                }
                SorobanStmt::Match { arms, .. } => arms.iter().find_map(|a| find(&a.body, st, key)),
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => find(body, st, key),
                _ => None,
            };
            if found.is_some() {
                return found;
            }
        }
        None
    }
    fn is_ours(e: &SorobanExpr, st: &StorageType, key: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::StorageExtendTtl {
                storage_type,
                key: k,
                ..
            } => storage_type == st && **k == *key,
            SorobanExpr::ExtendInstanceAndCodeTtl { .. } => matches!(st, StorageType::Instance),
            _ => false,
        }
    }
    /// Can control leave `stmts` other than by falling off the end (or
    /// trapping)? `in_loop`: a `break`/`continue` here stays inside a loop
    /// that is itself part of `stmts`.
    fn can_leave(stmts: &[SorobanStmt], in_loop: bool) -> bool {
        stmts.iter().any(|s| match s {
            SorobanStmt::Return(_) => true,
            SorobanStmt::Break | SorobanStmt::Continue => !in_loop,
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => can_leave(then_body, in_loop) || can_leave(else_body, in_loop),
            SorobanStmt::Match { arms, .. } => arms.iter().any(|a| can_leave(&a.body, in_loop)),
            SorobanStmt::Block(body) => can_leave(body, in_loop),
            SorobanStmt::Loop { body } | SorobanStmt::For { body, .. } => can_leave(body, true),
            _ => false,
        })
    }
    /// Only extensions that run every time the guarded body does: direct
    /// statements of it (or of a plain block in it), with nothing before
    /// them that can leave the body early. An extension under a further
    /// condition, in a loop or after an early exit is NOT collected; the
    /// caller sees it as unaccounted for and declines the rebuild.
    fn collect(
        stmts: &[SorobanStmt],
        st: &StorageType,
        key: &SorobanExpr,
        out: &mut Vec<SorobanStmt>,
    ) -> bool {
        for s in stmts {
            match s {
                SorobanStmt::Expr(e) if is_ours(e, st, key) => out.push(s.clone()),
                SorobanStmt::Block(body) => {
                    if !collect(body, st, key, out) {
                        return false;
                    }
                }
                other => {
                    if can_leave(std::slice::from_ref(other), false) {
                        return false;
                    }
                }
            }
        }
        true
    }
    let guarded = find(stmts, storage_type, key)?;
    let mut kept = Vec::new();
    collect(guarded, storage_type, key, &mut kept);
    if kept.is_empty() {
        return None;
    }
    let n = kept.len();
    Some((
        SorobanStmt::If {
            condition: SorobanExpr::StorageHas {
                storage_type: *storage_type,
                key: Box::new(key.clone()),
            },
            then_body: kept,
            else_body: Vec::new(),
        },
        n,
    ))
}

/// A local written only integer literals (a flag a joined value block left,
/// such as a `Result` getter's `0` / `1` tag) and tested bare as an `if`
/// condition reads `if x != 0`, and `if !x` reads `if x == 0`: Rust tests a
/// `bool`, and the WASM `if` tests the integer for non-zero.
/// A `match` on a hole over some of an enum's variants gets a `_ =>
/// todo!()` arm (issue #149). The walk built arms for the variants it
/// followed; which one runs is unknown, and so is what the others do. Left
/// out, the `match` does not compile (E0004), and an empty arm would claim
/// the other variants do nothing (reflector's `base()` decodes a stored
/// `Asset` and followed only `Stellar`). The same holds for a `match` on a
/// known value (issue #66: fxdao-vault's `evict` matches its `prev_key`
/// argument and followed only `Some`): which arm runs is known, what the
/// variants the walk did not follow do is not.
pub fn complete_hole_scrutinee_matches(
    stmts: Vec<SorobanStmt>,
    registry: &TypeRegistry,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|s| complete_hole_match_stmt(s, registry))
        .collect()
}

fn complete_hole_match_stmt(stmt: SorobanStmt, registry: &TypeRegistry) -> SorobanStmt {
    let rec = |b: Vec<SorobanStmt>| complete_hole_scrutinee_matches(b, registry);
    match stmt {
        SorobanStmt::Match { scrutinee, arms } => {
            let mut arms: Vec<MatchArm> = arms
                .into_iter()
                .map(|a| MatchArm {
                    pattern: a.pattern,
                    body: rec(a.body),
                })
                .collect();
            if let Some(MatchPattern::EnumVariant { type_name, .. }) =
                arms.first().map(|a| &a.pattern)
                && let Some(spec) = registry.unions.get(type_name)
            {
                let mut covered: Vec<&str> = Vec::new();
                let all_variants = arms.iter().all(|a| match &a.pattern {
                    MatchPattern::EnumVariant {
                        type_name: t,
                        variant,
                        ..
                    } if t == type_name => {
                        covered.push(variant);
                        true
                    }
                    _ => false,
                });
                covered.sort_unstable();
                covered.dedup();
                if all_variants && covered.len() < spec.cases.len() {
                    arms.push(MatchArm {
                        pattern: MatchPattern::Wildcard,
                        body: vec![SorobanStmt::Expr(SorobanExpr::UnknownVal)],
                    });
                }
            } else if !arms.is_empty()
                && arms.iter().all(|a| {
                    matches!(&a.pattern, MatchPattern::Literal(l)
                        if !matches!(l, SorobanExpr::BoolLiteral(_)))
                })
            {
                // Integer literals never cover an integer: the arm for the
                // other values is lost, and is a hole (issue #66:
                // soroban-domains' `match todo!() { 1 => .. }`, which panics
                // at its scrutinee anyway; blend pools' `match pool_status`
                // over `0..=4`).
                cov_mark::hit!(hole_literal_match_completed);
                arms.push(MatchArm {
                    pattern: MatchPattern::Wildcard,
                    body: vec![SorobanStmt::Expr(SorobanExpr::UnknownVal)],
                });
            }
            SorobanStmt::Match { scrutinee, arms }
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
        SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
            body: rec(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
        other => other,
    }
}

pub fn integer_flag_conditions(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::HashMap;
    fn is_int_literal(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::I32Literal(_)
                | SorobanExpr::U32Literal(_)
                | SorobanExpr::I64Literal(_)
                | SorobanExpr::U64Literal(_)
        )
    }
    // name -> the values written to it.
    fn writes(stmts: &[SorobanStmt], out: &mut HashMap<String, Vec<SorobanExpr>>) {
        for s in stmts {
            match s {
                SorobanStmt::Let { name, value, .. } => {
                    if !matches!(value, SorobanExpr::Deferred) {
                        out.entry(name.clone()).or_default().push(value.clone());
                    }
                }
                SorobanStmt::Assign { target, value } => {
                    out.entry(target.clone()).or_default().push(value.clone());
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    writes(then_body, out);
                    writes(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        writes(&a.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::For { body, .. }
                | SorobanStmt::Block(body) => writes(body, out),
                _ => {}
            }
        }
    }
    fn name_of(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::Local(n) => Some(format!("var_{n}")),
            SorobanExpr::NamedLocal(s) => Some(s.clone()),
            _ => None,
        }
    }
    fn rewrite(stmts: Vec<SorobanStmt>, flags: &HashMap<String, bool>) -> Vec<SorobanStmt> {
        // A collection's `len()` is a `u32`: as a branch condition the
        // WASM tests it nonzero (issue #66: blend's `new_auction` rendered
        // `if positions.len() { panic_with_error!(InvalidBid) }`, E0308).
        let is_len = |e: &SorobanExpr| {
            matches!(e, SorobanExpr::MethodCall { method, args, .. }
                if method == "len" && args.is_empty())
        };
        let is_flag =
            |e: &SorobanExpr| is_len(e) || name_of(e).is_some_and(|n| flags.get(&n) == Some(&true));
        stmts
            .into_iter()
            .map(|s| match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    let zero = || Box::new(SorobanExpr::I32Literal(0));
                    let condition = match condition {
                        c if is_flag(&c) => SorobanExpr::Ne(Box::new(c), zero()),
                        SorobanExpr::Not(inner) if is_flag(&inner) => {
                            SorobanExpr::Eq(inner, zero())
                        }
                        c => c,
                    };
                    SorobanStmt::If {
                        condition,
                        then_body: rewrite(then_body, flags),
                        else_body: rewrite(else_body, flags),
                    }
                }
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|mut a| {
                            a.body = rewrite(std::mem::take(&mut a.body), flags);
                            a
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: rewrite(body, flags),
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
                    body: rewrite(body, flags),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(rewrite(body, flags)),
                other => other,
            })
            .collect()
    }
    // A value a flag may hold: an integer literal, another flag (`flag`
    // decides), a hole (the same `i32` in the bytecode, whatever it is; `!`
    // takes the literal's type), or a `select` of those.
    fn admissible(v: &SorobanExpr, flag: &dyn Fn(&str) -> bool) -> bool {
        match v {
            SorobanExpr::Select {
                then_val, else_val, ..
            } => admissible(then_val, flag) && admissible(else_val, flag),
            v if v.is_never_rooted() => true,
            v => is_int_literal(v) || name_of(v).is_some_and(|m| flag(&m)),
        }
    }
    // Does `v` carry an integer (not only holes)?
    fn has_integer(v: &SorobanExpr) -> bool {
        match v {
            SorobanExpr::Select {
                then_val, else_val, ..
            } => has_integer(then_val) || has_integer(else_val),
            v => is_int_literal(v) || name_of(v).is_some(),
        }
    }
    let mut written = HashMap::new();
    writes(&stmts, &mut written);
    // A flag is written integer literals, copies of other flags (a join of
    // joins) or holes, and at least once an integer; refine to the greatest
    // fixpoint.
    let mut flags: HashMap<String, bool> = written
        .iter()
        .map(|(n, vs)| {
            let ok = vs.iter().all(|v| admissible(v, &|_| true)) && vs.iter().any(has_integer);
            (n.clone(), ok)
        })
        .collect();
    loop {
        let mut changed = false;
        for (n, vs) in &written {
            if flags[n]
                && !vs
                    .iter()
                    .all(|v| admissible(v, &|m| flags.get(m) == Some(&true)))
            {
                flags.insert(n.clone(), false);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    rewrite(stmts, &flags)
}

// ---------------------------------------------------------------------------
// Minimal generic walkers (the IR has no shared visitor; these stay local).
// ---------------------------------------------------------------------------

/// Apply `f` to every expression that appears directly in `stmts`, recursing
/// into nested statement bodies. `f` is responsible for its own sub-expression
/// recursion (it receives whole expressions).
pub(crate) fn map_exprs_in_stmts(
    stmts: Vec<SorobanStmt>,
    f: &dyn Fn(SorobanExpr) -> SorobanExpr,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Expr(e) => SorobanStmt::Expr(f(e)),
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } => SorobanStmt::Let {
                name,
                mutable,
                value: f(value),
            },
            SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
                target,
                value: f(value),
            },
            SorobanStmt::Return(v) => SorobanStmt::Return(v.map(f)),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition: f(condition),
                then_body: map_exprs_in_stmts(then_body, f),
                else_body: map_exprs_in_stmts(else_body, f),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee: f(scrutinee),
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: map_exprs_in_stmts(a.body, f),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: map_exprs_in_stmts(body, f),
            },
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => SorobanStmt::For {
                var,
                start: f(start),
                end: f(end),
                step,
                body: map_exprs_in_stmts(body, f),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(map_exprs_in_stmts(body, f)),
            other @ (SorobanStmt::Comment(_) | SorobanStmt::Break | SorobanStmt::Continue) => other,
        })
        .collect()
}

/// Apply `f` to the *direct* sub-expressions of `expr`, rebuilding it. Used as
/// the recursion fall-through for expression rewriters that only special-case a
/// few node kinds. Leaf nodes are returned unchanged.
pub(crate) fn map_subexprs(
    expr: SorobanExpr,
    f: &dyn Fn(SorobanExpr) -> SorobanExpr,
) -> SorobanExpr {
    use SorobanExpr as E;
    let b = |e: Box<SorobanExpr>, f: &dyn Fn(SorobanExpr) -> SorobanExpr| Box::new(f(*e));
    match expr {
        E::Add(a, c) => E::Add(b(a, f), b(c, f)),
        E::Sub(a, c) => E::Sub(b(a, f), b(c, f)),
        E::Mul(a, c) => E::Mul(b(a, f), b(c, f)),
        E::Div(a, c) => E::Div(b(a, f), b(c, f)),
        E::Rem(a, c) => E::Rem(b(a, f), b(c, f)),
        E::Eq(a, c) => E::Eq(b(a, f), b(c, f)),
        E::Ne(a, c) => E::Ne(b(a, f), b(c, f)),
        E::Lt(a, c) => E::Lt(b(a, f), b(c, f)),
        E::Le(a, c) => E::Le(b(a, f), b(c, f)),
        E::Gt(a, c) => E::Gt(b(a, f), b(c, f)),
        E::Ge(a, c) => E::Ge(b(a, f), b(c, f)),
        E::And(a, c) => E::And(b(a, f), b(c, f)),
        E::Or(a, c) => E::Or(b(a, f), b(c, f)),
        E::Not(a) => E::Not(b(a, f)),
        E::Some(a) => E::Some(b(a, f)),
        E::Shl(a, c) => E::Shl(b(a, f), b(c, f)),
        E::Try(a) => E::Try(b(a, f)),
        E::StorageGet {
            storage_type,
            key,
            unwrap,
            on_missing,
        } => E::StorageGet {
            storage_type,
            key: b(key, f),
            unwrap,
            on_missing,
        },
        E::StorageSet {
            storage_type,
            key,
            value,
        } => E::StorageSet {
            storage_type,
            key: b(key, f),
            value: b(value, f),
        },
        E::StorageHas { storage_type, key } => E::StorageHas {
            storage_type,
            key: b(key, f),
        },
        E::StorageRemove { storage_type, key } => E::StorageRemove {
            storage_type,
            key: b(key, f),
        },
        E::StorageExtendTtl {
            storage_type,
            key,
            threshold,
            extend_to,
        } => E::StorageExtendTtl {
            storage_type,
            key: b(key, f),
            threshold: b(threshold, f),
            extend_to: b(extend_to, f),
        },
        E::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => E::ExtendInstanceAndCodeTtl {
            threshold: b(threshold, f),
            extend_to: b(extend_to, f),
        },
        E::RequireAuth(a) => E::RequireAuth(b(a, f)),
        E::RequireAuthForArgs { address, args } => E::RequireAuthForArgs {
            address: b(address, f),
            args: b(args, f),
        },
        E::AuthorizeAsCurrContract(a) => E::AuthorizeAsCurrContract(b(a, f)),
        E::PublishEvent {
            event_name,
            topics,
            data,
        } => E::PublishEvent {
            event_name,
            topics: topics.into_iter().map(f).collect(),
            data: b(data, f),
        },
        E::InvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => E::InvokeContract {
            address: b(address, f),
            function: b(function, f),
            args: args.into_iter().map(f).collect(),
            return_type,
            site,
        },
        E::TryInvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => E::TryInvokeContract {
            address: b(address, f),
            function: b(function, f),
            args: args.into_iter().map(f).collect(),
            return_type,
            site,
        },
        E::StructConstruct { type_name, fields } => E::StructConstruct {
            type_name,
            fields: fields.into_iter().map(|(n, e)| (n, f(e))).collect(),
        },
        E::EnumConstruct {
            type_name,
            variant,
            fields,
        } => E::EnumConstruct {
            type_name,
            variant,
            fields: fields.into_iter().map(f).collect(),
        },
        E::TupleConstruct(items) => E::TupleConstruct(items.into_iter().map(f).collect()),
        E::VecConstruct(items) => E::VecConstruct(items.into_iter().map(f).collect()),
        E::MapConstruct(pairs) => {
            E::MapConstruct(pairs.into_iter().map(|(k, v)| (f(k), f(v))).collect())
        }
        E::FieldAccess { object, field } => E::FieldAccess {
            object: b(object, f),
            field,
        },
        E::MethodCall {
            object,
            method,
            args,
        } => E::MethodCall {
            object: b(object, f),
            method,
            args: args.into_iter().map(f).collect(),
        },
        E::ErrorFromCode(a) => E::ErrorFromCode(b(a, f)),
        E::PanicWithError(a) => E::PanicWithError(b(a, f)),
        E::CryptoSha256(a) => E::CryptoSha256(b(a, f)),
        E::CryptoKeccak256(a) => E::CryptoKeccak256(b(a, f)),
        E::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => E::CryptoEd25519Verify {
            public_key: b(public_key, f),
            message: b(message, f),
            signature: b(signature, f),
        },
        E::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => E::CryptoSecp256k1Recover {
            msg_digest: b(msg_digest, f),
            signature: b(signature, f),
            recovery_id: b(recovery_id, f),
        },
        E::PrngReseed(a) => E::PrngReseed(b(a, f)),
        E::PrngBytesNew(a) => E::PrngBytesNew(b(a, f)),
        E::PrngU64InRange { low, high } => E::PrngU64InRange {
            low: b(low, f),
            high: b(high, f),
        },
        E::PrngVecShuffle(a) => E::PrngVecShuffle(b(a, f)),
        E::StrkeyToAddress(a) => E::StrkeyToAddress(b(a, f)),
        E::AddressToStrkey(a) => E::AddressToStrkey(b(a, f)),
        E::Log(items) => E::Log(items.into_iter().map(f).collect()),
        E::RawHostCall {
            module,
            function,
            args,
        } => E::RawHostCall {
            module,
            function,
            args: args.into_iter().map(f).collect(),
        },
        E::SretResult(a) => E::SretResult(b(a, f)),
        E::ValTag(a) => E::ValTag(b(a, f)),
        E::ValConvert { value, target_type } => E::ValConvert {
            value: b(value, f),
            target_type,
        },
        E::CastAs { value, target_type } => E::CastAs {
            value: b(value, f),
            target_type,
        },
        E::VecTryIterFold { vec, init } => E::VecTryIterFold {
            vec: b(vec, f),
            init: b(init, f),
        },
        E::Select {
            cond,
            then_val,
            else_val,
        } => E::Select {
            cond: b(cond, f),
            then_val: b(then_val, f),
            else_val: b(else_val, f),
        },
        // Leaves (literals, vars, ledger/contract constants, tag names, …) and
        // already-terminal nodes have no sub-expressions to rewrite.
        leaf => leaf,
    }
}

// ---------------------------------------------------------------------------
// Lever 2: a fabricated literal in a `Result<T, E>` success value whose type
// contradicts a scalar `T` (rustc E0308).
// ---------------------------------------------------------------------------
//
// When the lifter loses a function's success value it sometimes fabricates a
// stand-in literal — e.g. unknown-oracle's `get_gas_cost_in_native_token`
// returns `Ok(false)` for a `-> Result<u128, E>`. A literal whose scalar class
// can never unify with the declared ok-type is a *guaranteed* compile error, so
// it cannot be the real value: replace it with an honest `todo!()` (`UnknownVal`,
// emitted bare and coercing to the return type). The class comparison collapses
// every integer width to "numeric" because unsuffixed integer literals coerce —
// so a genuinely-recovered constant return such as `Ok(0)` in `-> Result<i128, E>`
// is **never** touched.

/// Husk a type-mismatched literal in the returned-value position(s): the ok
/// type of a `Result<T, E>` function, or the declared type of any other
/// value-returning function (`return 0` in `-> Address` is the same fabrication
/// as `Ok(false)` in `-> Result<u128, E>`). No-op for unit / `Option` / `Val`
/// and other types a literal could plausibly convert into, and for any literal
/// whose class unifies with `T`.
pub fn husk_type_mismatched_ok_literal(
    mut stmts: Vec<SorobanStmt>,
    return_type: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    let value_type = match return_type {
        Some(ScSpecTypeDef::Result(r)) => &*r.ok_type,
        Some(t) => t,
        None => return stmts,
    };
    let Some(ok_class) = scalar_ok_class(value_type) else {
        return stmts;
    };
    // `return Ok(<lit>)` at any depth.
    husk_mismatched_returns(&mut stmts, ok_class);
    // The function-level tail `Ok(<lit>)` is an `Expr(<lit>)` (the `Ok` wrap is
    // synthesized at codegen).
    if let Some(SorobanStmt::Expr(e)) = stmts.last_mut()
        && literal_mismatches(e, ok_class)
    {
        *e = SorobanExpr::UnknownVal;
    }
    stmts
}

/// A storage read whose own key is a hole, used as the key of another
/// storage operation (`get(&get(todo!()).unwrap())`), is typed `Val`: a key
/// takes any type, so nothing else types it (E0283; issue #66: lightecho's
/// `get_internal_assets`). The read never runs (its key panics first).
pub fn type_hole_keyed_reads_used_as_keys(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn type_key(key: SorobanExpr) -> Box<SorobanExpr> {
        let hole_keyed = matches!(
            &key,
            SorobanExpr::StorageGet { key, unwrap: true, on_missing: None, .. }
                if key.is_never_rooted()
        );
        if hole_keyed {
            cov_mark::hit!(hole_keyed_read_used_as_key_is_val);
            Box::new(SorobanExpr::CastAs {
                value: Box::new(key),
                target_type: "Val".into(),
            })
        } else {
            Box::new(key)
        }
    }
    fn rewrite(e: SorobanExpr) -> SorobanExpr {
        let e = map_subexprs(e, &rewrite);
        match e {
            SorobanExpr::StorageGet {
                storage_type,
                key,
                unwrap,
                on_missing,
            } => SorobanExpr::StorageGet {
                storage_type,
                key: type_key(*key),
                unwrap,
                on_missing,
            },
            SorobanExpr::StorageHas { storage_type, key } => SorobanExpr::StorageHas {
                storage_type,
                key: type_key(*key),
            },
            SorobanExpr::StorageRemove { storage_type, key } => SorobanExpr::StorageRemove {
                storage_type,
                key: type_key(*key),
            },
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &rewrite)
}

/// A hole passed where a parameter's collection takes an element or key
/// (`assets.first_index_of(todo!())` on `assets: Vec<Asset>`) is typed as
/// that element or key: the method is generic over `impl Borrow<T>` /
/// `IntoVal`, so an untyped hole leaves rustc nothing to infer from
/// (never-type fallback, E0277; issue #66: lightecho's `remove_assets`). The
/// hole still panics where it did, before the call.
pub fn type_holes_from_param_collections(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    if params.is_empty() {
        return stmts;
    }
    map_exprs_in_stmts(stmts, &|e| type_hole_args(e, params))
}

fn type_hole_args(e: SorobanExpr, params: &[FnParam]) -> SorobanExpr {
    let e = map_subexprs(e, &|c| type_hole_args(c, params));
    let SorobanExpr::MethodCall {
        object,
        method,
        mut args,
    } = e
    else {
        return e;
    };
    let receiver = match object.as_ref() {
        SorobanExpr::Param(p) => Some(p),
        SorobanExpr::MethodCall {
            object: o,
            method: m,
            args: a,
        } if m == "clone" && a.is_empty() => match o.as_ref() {
            SorobanExpr::Param(p) => Some(p),
            _ => None,
        },
        _ => None,
    };
    let def = receiver.and_then(|p| params.iter().find(|fp| fp.name == *p));
    // (argument index, the spec type it takes) per method.
    let slots: Vec<(usize, &ScSpecTypeDef)> = match def.map(|fp| &fp.type_def) {
        Some(ScSpecTypeDef::Vec(v)) => match (method.as_str(), args.len()) {
            (
                "push_back" | "push_front" | "first_index_of" | "last_index_of" | "contains"
                | "binary_search",
                1,
            ) => vec![(0, &v.element_type)],
            ("set" | "insert", 2) => vec![(1, &v.element_type)],
            _ => vec![],
        },
        Some(ScSpecTypeDef::Map(m)) => match (method.as_str(), args.len()) {
            ("contains_key" | "get" | "get_unchecked" | "remove" | "remove_unchecked", 1) => {
                vec![(0, &m.key_type)]
            }
            ("set", 2) => vec![(0, &m.key_type), (1, &m.value_type)],
            _ => vec![],
        },
        _ => vec![],
    };
    for (i, ty) in slots {
        // A vec of nothing but holes panics at its first element, before
        // the vec is built: that hole is the whole value (the lifter's
        // rendering of a lost enum value, `[tag, payload]`).
        if let SorobanExpr::VecConstruct(items) = &mut args[i]
            && !items.is_empty()
            && items.iter().all(SorobanExpr::is_never_rooted)
        {
            args[i] = items.swap_remove(0);
        }
        if !args[i].is_never_rooted() || matches!(args[i], SorobanExpr::CastAs { .. }) {
            continue;
        }
        if matches!(ty, ScSpecTypeDef::Val) {
            continue;
        }
        if let Some(t) = crate::pipeline::spec_type_to_string(ty) {
            cov_mark::hit!(hole_arg_typed_from_param_collection);
            let hole = std::mem::replace(&mut args[i], SorobanExpr::UnknownVal);
            args[i] = SorobanExpr::CastAs {
                value: Box::new(hole),
                target_type: t,
            };
        }
    }
    SorobanExpr::MethodCall {
        object,
        method,
        args,
    }
}

/// The host encodes an `Option<T>` result as `Void` for `None` and as the
/// `T` itself for `Some`. A function returning `Option<T>` whose returned
/// value is a `select` of `Void` and a value that is never `Void` (an
/// object the function builds) is `if c { None } else { Some(x) }`, and a
/// bare `Void` is `None` (issue #66: reflector's `prices`, whose tail
/// rendered `if vec.len() <= 0 { () } else { vec }`, E0308 ×2). The lifter
/// lowers the same encoding at an exact join
/// (`sink_option_return_into_branches`); this is the plain tail.
///
/// "Never `Void`" is a local every `let` of which binds a new collection, or
/// such a collection directly.
pub fn option_results_from_void_selects(
    mut stmts: Vec<SorobanStmt>,
    return_type: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    use std::collections::HashMap;
    let returns_option = match return_type {
        Some(ScSpecTypeDef::Option(_)) => true,
        Some(ScSpecTypeDef::Result(r)) => matches!(&*r.ok_type, ScSpecTypeDef::Option(_)),
        _ => false,
    };
    if !returns_option {
        return stmts;
    }
    fn is_new_collection(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::CollectionNew(_)
                | SorobanExpr::VecConstruct(_)
                | SorobanExpr::MapConstruct(_)
        )
    }
    fn collect(stmts: &[SorobanStmt], out: &mut HashMap<String, bool>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, value, .. } => {
                    let ok = is_new_collection(value);
                    out.entry(name.clone())
                        .and_modify(|v| *v &= ok)
                        .or_insert(ok);
                }
                SorobanStmt::Assign { target, value } => {
                    // A collection local is rebound by its own mutator
                    // copies; anything else may be `Void`.
                    if !is_new_collection(value) {
                        out.insert(target.clone(), false);
                    }
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, out);
                    collect(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => collect(body, out),
                _ => {}
            }
        }
    }
    let mut objects = HashMap::new();
    collect(&stmts, &mut objects);
    let never_void = |e: &SorobanExpr| match e {
        SorobanExpr::NamedLocal(n) => objects.get(n).copied().unwrap_or(false),
        other => is_new_collection(other),
    };
    let lower = |e: &mut SorobanExpr| {
        let new = match &*e {
            SorobanExpr::Void => Some(SorobanExpr::None),
            SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            } => match (&**then_val, &**else_val) {
                (SorobanExpr::Void, x) if never_void(x) => Some(SorobanExpr::Select {
                    cond: cond.clone(),
                    then_val: Box::new(SorobanExpr::None),
                    else_val: Box::new(SorobanExpr::Some(Box::new(x.clone()))),
                }),
                (x, SorobanExpr::Void) if never_void(x) => Some(SorobanExpr::Select {
                    cond: cond.clone(),
                    then_val: Box::new(SorobanExpr::Some(Box::new(x.clone()))),
                    else_val: Box::new(SorobanExpr::None),
                }),
                _ => None,
            },
            _ => None,
        };
        if let Some(new) = new {
            cov_mark::hit!(option_result_from_void_select);
            *e = new;
        }
    };
    fn returns(stmts: &mut [SorobanStmt], f: &dyn Fn(&mut SorobanExpr)) {
        for stmt in stmts.iter_mut() {
            match stmt {
                SorobanStmt::Return(Some(e)) => f(e),
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    returns(then_body, f);
                    returns(else_body, f);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms.iter_mut() {
                        returns(&mut a.body, f);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => returns(body, f),
                _ => {}
            }
        }
    }
    returns(&mut stmts, &lower);
    // The function-level tail is an `Expr` (see `husk_type_mismatched_ok_literal`).
    if let Some(SorobanStmt::Expr(e)) = stmts.last_mut() {
        lower(e);
    }
    stmts
}

/// Every value a returned local can hold is a literal its type cannot → each of
/// them is a hole (campaign stage 3d).
///
/// One wasm local is a slot that carries several values, and reflector's
/// `base()` fills one with two values the declared return type can hold
/// neither of:
///
/// ```text
/// let mut var_2 = String::from_str(&env, "base_asset");   // the storage KEY
/// if env.storage().instance().has(&String::from_str(&env, "base_asset")) {
///     env.storage().instance().get::<_, Val>(&..).unwrap();   // value discarded
///     var_2 = 1;                                          // a lost value
/// }
/// var_2                                                   // -> Asset
/// ```
///
/// An `Asset` holds neither a string nor an integer, so BOTH values are
/// fabrications: the key adopted as the lost default arm (stage 4m6 holes that
/// one), and a `1` standing in for the read whose value the lifter dropped into
/// a discarded statement one line above.
///
/// What makes this provable without a live-range analysis is that the slot's
/// WHOLE value set is wrong. If every value a returned local can hold is a
/// literal of a class the return type can never hold, then no live range of
/// that slot carries the real value, and which range a given read belongs to
/// stops mattering — each of those literals is a hole.
///
/// The gate, therefore:
///
/// - the function's returned type must have a decidable literal class
///   (`scalar_ok_class`: `Option`, `Val`, tuples and the rest return `None`),
/// - the local must be RETURNED — `return <local>` at any depth, or the body's
///   own last statement. A tail that codegen propagates INTO an `if` or a
///   `match` arm is deliberately not followed: missing one only withholds the
///   husk, and the error it leaves stays visible in the soundness ratchet,
/// - it must be bound EXACTLY once. A name bound twice may be two separate Rust
///   variables, since a `let` inside a block shadows rather than writes, and the
///   inner one carries a type of its own that the literal may genuinely hold. A
///   name bound no times at all is a function PARAMETER — wasm parameters are
///   locals 0..n and are reused as slots like any other, so a write to one is
///   an ordinary shape here. Its type is the one the parameter declares, not
///   the one the function returns, so this pass has nothing to judge a literal
///   written to it by, and leaves it alone,
/// - every `let` and every write of it must be either a hole or a literal of a
///   class the return type cannot hold. One real value anywhere — a matching
///   literal, an expression, a read — and the pass does nothing: the slot may
///   then genuinely carry that value, and holing a mismatching literal
///   elsewhere in it would be a live-range claim this pass does not make.
///
/// Numeric against numeric never fires (unsuffixed integer literals coerce
/// between widths), so a recovered constant return is never touched.
pub fn husk_wholly_fabricated_returned_locals(
    mut stmts: Vec<SorobanStmt>,
    return_type: Option<&ScSpecTypeDef>,
) -> Vec<SorobanStmt> {
    use std::collections::{HashMap, HashSet};

    let value_type = match return_type {
        Some(ScSpecTypeDef::Result(r)) => &*r.ok_type,
        Some(t) => t,
        None => return stmts,
    };
    let Some(ok_class) = scalar_ok_class(value_type) else {
        return stmts;
    };

    /// The local name an expression IS, for the two spellings of a local read.
    /// Anything else (a projection, a call, a literal) is not a returned local.
    fn local_name(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::Local(i) => Some(format!("var_{i}")),
            SorobanExpr::NamedLocal(n) => Some(n.clone()),
            _ => None,
        }
    }

    /// Names in returned position: `return <local>` at any depth.
    fn returned(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Return(Some(e)) => {
                    if let Some(name) = local_name(e) {
                        out.insert(name);
                    }
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    returned(then_body, out);
                    returned(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        returned(&arm.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => returned(body, out),
                _ => {}
            }
        }
    }

    /// `true` once the name holds a value this pass may not touch: anything
    /// that is neither a hole nor a literal of a class the return type cannot
    /// hold. `lets` counts the bindings of each name, because a name bound
    /// twice may be two SEPARATE Rust variables (a `let` inside a block shadows
    /// rather than writes, and the inner one carries a type of its own), and
    /// holing a literal in the shadow would throw away a value that type
    /// genuinely holds.
    fn scan(
        stmts: &[SorobanStmt],
        ok_class: &str,
        real: &mut HashMap<String, bool>,
        lets: &mut HashMap<String, u32>,
    ) {
        let note = |name: &str, value: &SorobanExpr, real: &mut HashMap<String, bool>| {
            let huskable = value.is_never_rooted() || literal_mismatches(value, ok_class);
            let entry = real.entry(name.to_string()).or_insert(false);
            *entry |= !huskable;
        };
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, value, .. } => {
                    *lets.entry(name.clone()).or_insert(0) += 1;
                    note(name, value, real)
                }
                SorobanStmt::Assign { target, value } => note(target, value, real),
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    scan(then_body, ok_class, real, lets);
                    scan(else_body, ok_class, real, lets);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        scan(&arm.body, ok_class, real, lets);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => scan(body, ok_class, real, lets),
                _ => {}
            }
        }
    }

    fn rewrite(stmts: &mut [SorobanStmt], ok_class: &str, wholly: &HashSet<String>) {
        for stmt in stmts.iter_mut() {
            match stmt {
                SorobanStmt::Let { name, value, .. }
                    if wholly.contains(name) && literal_mismatches(value, ok_class) =>
                {
                    cov_mark::hit!(wholly_fabricated_returned_local_holed);
                    *value = SorobanExpr::UnknownVal;
                }
                SorobanStmt::Assign { target, value }
                    if wholly.contains(target) && literal_mismatches(value, ok_class) =>
                {
                    cov_mark::hit!(wholly_fabricated_returned_local_holed);
                    *value = SorobanExpr::UnknownVal;
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    rewrite(then_body, ok_class, wholly);
                    rewrite(else_body, ok_class, wholly);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        rewrite(&mut arm.body, ok_class, wholly);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => rewrite(body, ok_class, wholly),
                _ => {}
            }
        }
    }

    let mut names = HashSet::new();
    returned(&stmts, &mut names);
    // The body's tail is the returned value too, when the body supplies one.
    if let Some(SorobanStmt::Expr(e)) = stmts.last()
        && let Some(name) = local_name(e)
    {
        names.insert(name);
    }
    if names.is_empty() {
        return stmts;
    }
    let mut real = HashMap::new();
    let mut lets = HashMap::new();
    scan(&stmts, ok_class, &mut real, &mut lets);
    let wholly: HashSet<String> = names
        .into_iter()
        .filter(|name| real.get(name) == Some(&false) && lets.get(name).copied() == Some(1))
        .collect();
    if wholly.is_empty() {
        return stmts;
    }
    rewrite(&mut stmts, ok_class, &wholly);
    stmts
}

/// A `try_invoke_contract` result in value position → the call, then an
/// honest hole for the value.
///
/// `try_call` hands the contract a raw result; what the original did with it
/// (which callee error became which value, what a failed conversion turned
/// into) is user code the lifter does not recover. Rendering the call as the
/// function's result needs *some* mapping, and any fixed one is a guess: the
/// former `.map(|r| r.unwrap()).map_err(|e| e.unwrap())` panicked on the very
/// failures the original mapped to an error value (`import_contract`'s
/// `safe_add_with`). So the call stays — it is real — and the value it was
/// turned into becomes `todo!()`.
///
/// `returns_value`: also treat a `try_invoke_contract` that is the body's last
/// statement as the returned value.
pub fn hole_try_invoke_results(
    mut stmts: Vec<SorobanStmt>,
    returns_value: bool,
) -> Vec<SorobanStmt> {
    fn is_try(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::TryInvokeContract { .. })
    }
    fn walk(stmts: &mut Vec<SorobanStmt>) {
        let mut out: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
        for mut stmt in std::mem::take(stmts) {
            match &mut stmt {
                SorobanStmt::Return(Some(e)) if is_try(e) => {
                    cov_mark::hit!(try_invoke_result_mapping_holed);
                    let call = std::mem::replace(e, SorobanExpr::UnknownVal);
                    out.push(SorobanStmt::Expr(call));
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk(then_body);
                    walk(else_body);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        walk(&mut arm.body);
                    }
                }
                SorobanStmt::Loop { body, .. }
                | SorobanStmt::For { body, .. }
                | SorobanStmt::Block(body) => walk(body),
                _ => {}
            }
            out.push(stmt);
        }
        *stmts = out;
    }
    walk(&mut stmts);
    if returns_value && matches!(stmts.last(), Some(SorobanStmt::Expr(e)) if is_try(e)) {
        cov_mark::hit!(try_invoke_result_mapping_holed);
        stmts.push(SorobanStmt::Return(Some(SorobanExpr::UnknownVal)));
    }
    stmts
}

/// A field read off an empty `Map::new`/`Vec::new` is a hole (issue #66).
///
/// A collection has no named fields, so `Map::new(&env).status` (or a read
/// of `.status` off a local every binding of which is such a constructor)
/// can only mean the read's object was lost and an empty constructor took its
/// place: blend's `gulp` reads its `Config`'s `status`, decoded into the
/// frame, through a local the lift last bound to a fabricated `Map::new`. The
/// read is a hole; the code around it is kept.
///
/// The same holds for an element read (`get`, `first`, `last`, or their
/// `_unchecked` forms) off such a local whose every use is an element read:
/// nothing ever fills it, so what the read stands for is a lost value, not
/// the absent element of an empty collection (blend-backstop's `distribute`
/// keys its `RzEmis` writes by an element of a fresh `Vec::new(&env)` no
/// code pushes to; the binding was un-inferable, E0282). A hole never
/// stands for a wrong value, whatever the original held.
pub fn hole_field_reads_of_empty_collections(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut empty = HashSet::new();
    let mut other = HashSet::new();
    collect_empty_collection_names(&stmts, &mut empty, &mut other);
    let names: HashSet<String> = empty.difference(&other).cloned().collect();
    // Element reads only off a local nothing but such reads uses.
    let (mut total, mut reads) = (HashMap::new(), HashMap::new());
    for_each_expr_in_stmts(&stmts, &mut |e| {
        count_element_reads(e, &mut total, &mut reads)
    });
    let read_only: HashSet<String> = names
        .iter()
        .filter(|n| {
            total
                .get(*n)
                .is_some_and(|t| *t > 0 && reads.get(*n) == Some(t))
        })
        .cloned()
        .collect();
    let stmts = map_exprs_in_stmts(stmts, &|e| {
        hole_empty_collection_element_read(e, &read_only)
    });
    map_exprs_in_stmts(stmts, &|e| hole_empty_collection_field_read(e, &names))
}

fn is_unchecked_element_read(method: &str) -> bool {
    matches!(
        method,
        "get" | "get_unchecked" | "first" | "first_unchecked" | "last" | "last_unchecked"
    )
}

fn local_name(e: &SorobanExpr) -> Option<String> {
    match e {
        SorobanExpr::NamedLocal(n) => Some(n.clone()),
        SorobanExpr::Local(i) => Some(format!("var_{i}")),
        _ => None,
    }
}

fn count_element_reads(
    e: &SorobanExpr,
    total: &mut HashMap<String, usize>,
    reads: &mut HashMap<String, usize>,
) {
    if let SorobanExpr::MethodCall {
        object,
        method,
        args,
    } = e
        && is_unchecked_element_read(method)
        && let Some(n) = local_name(object)
    {
        *total.entry(n.clone()).or_default() += 1;
        *reads.entry(n).or_default() += 1;
        for a in args {
            count_element_reads(a, total, reads);
        }
        return;
    }
    if let Some(n) = local_name(e) {
        *total.entry(n).or_default() += 1;
    }
    for_each_subexpr(e, &mut |c| count_element_reads(c, total, reads));
}

fn hole_empty_collection_element_read(e: SorobanExpr, names: &HashSet<String>) -> SorobanExpr {
    match e {
        SorobanExpr::MethodCall {
            ref object,
            ref method,
            ..
        } if is_unchecked_element_read(method)
            && local_name(object).is_some_and(|n| names.contains(&n)) =>
        {
            cov_mark::hit!(empty_collection_element_read_holed);
            SorobanExpr::UnknownVal
        }
        other => map_subexprs(other, &|x| hole_empty_collection_element_read(x, names)),
    }
}

fn hole_empty_collection_field_read(e: SorobanExpr, names: &HashSet<String>) -> SorobanExpr {
    match e {
        SorobanExpr::FieldAccess { object, .. }
            if match object.as_ref() {
                SorobanExpr::CollectionNew(_) => true,
                SorobanExpr::NamedLocal(n) => names.contains(n),
                SorobanExpr::Local(i) => names.contains(&format!("var_{i}")),
                _ => false,
            } =>
        {
            cov_mark::hit!(empty_collection_field_read_holed);
            SorobanExpr::UnknownVal
        }
        other => map_subexprs(other, &|x| hole_empty_collection_field_read(x, names)),
    }
}

/// Names bound by a `let` of an empty collection constructor (`empty`), and
/// names bound any other way (`other`): another `let`, an assignment, a
/// `match` binding or a `for` variable.
fn collect_empty_collection_names(
    stmts: &[SorobanStmt],
    empty: &mut HashSet<String>,
    other: &mut HashSet<String>,
) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                if matches!(value, SorobanExpr::CollectionNew(_)) {
                    empty.insert(name.clone());
                } else {
                    other.insert(name.clone());
                }
            }
            SorobanStmt::Assign { target, .. } => {
                other.insert(target.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_empty_collection_names(then_body, empty, other);
                collect_empty_collection_names(else_body, empty, other);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    if let super::soroban_ir::MatchPattern::EnumVariant { bindings, .. } =
                        &a.pattern
                    {
                        other.extend(bindings.iter().cloned());
                    }
                    collect_empty_collection_names(&a.body, empty, other);
                }
            }
            SorobanStmt::For { var, body, .. } => {
                other.insert(var.clone());
                collect_empty_collection_names(body, empty, other);
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_empty_collection_names(body, empty, other);
            }
            _ => {}
        }
    }
}

/// Issue #36: husk a fabricated empty-collection function tail.
///
/// Shape: the function's tail value is a bare `Map::new`/`Vec::new`
/// constructor while the body also contains a *discarded* storage load — a
/// `get(&key)` whose value went nowhere. That pairing is the residue of
/// `get(&key).unwrap_or_else(|| Map::new(&env))` collapsing to its default
/// arm: the loaded value was lost, so the "always empty" tail is silent-wrong
/// (it compiles and reads as an intentional empty collection). Retreat to the
/// honest hole.
///
/// The faithful variant is excluded on two signals: a `return` that carries a
/// storage-loaded value (`if has { return get(&k).unwrap(); } Vec::new(&env)`
/// — the empty constructor is then a genuine per-path default arm), and a
/// `let`/assignment binding a load (the value may reach the tail through the
/// binding). Only a provably discarded load triggers the husk.
pub fn husk_fabricated_empty_collection_tail(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let tail_is_empty_collection = matches!(
        stmts.last(),
        Some(SorobanStmt::Expr(SorobanExpr::CollectionNew(_)))
            | Some(SorobanStmt::Return(Some(SorobanExpr::CollectionNew(_))))
    );
    if !tail_is_empty_collection {
        return stmts;
    }
    let mut discarded_load = false;
    let mut escaping_load = false;
    scan_storage_loads(
        &stmts[..stmts.len() - 1],
        &mut discarded_load,
        &mut escaping_load,
    );
    if discarded_load && !escaping_load {
        match stmts.last_mut() {
            Some(SorobanStmt::Expr(e)) | Some(SorobanStmt::Return(Some(e))) => {
                *e = SorobanExpr::UnknownVal;
            }
            _ => unreachable!("guarded by tail_is_empty_collection"),
        }
    }
    stmts
}

/// Classify storage loads in a statement tree: `discarded` = a load whose
/// value is dropped (`Expr` statement position); `escaping` = a load whose
/// value flows onward (returned, or bound by a `let`/assignment).
fn scan_storage_loads(stmts: &[SorobanStmt], discarded: &mut bool, escaping: &mut bool) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e) => {
                if expr_contains_storage_get(e) {
                    *discarded = true;
                }
            }
            SorobanStmt::Return(Some(e)) => {
                if expr_contains_storage_get(e) {
                    *escaping = true;
                }
            }
            SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => {
                if expr_contains_storage_get(value) {
                    *escaping = true;
                }
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_storage_loads(then_body, discarded, escaping);
                scan_storage_loads(else_body, discarded, escaping);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms.iter() {
                    scan_storage_loads(&arm.body, discarded, escaping);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::For { body, .. }
            | SorobanStmt::Block(body) => {
                scan_storage_loads(body, discarded, escaping);
            }
            _ => {}
        }
    }
}

/// True when the expression is (or wraps) a `StorageGet`.
///
/// The traversal covers every compound variant that can carry a value, not
/// just the common `MethodCall` wrappers: missing an *escaping* load here
/// (e.g. one buried in an arithmetic op or an invoke argument) would make
/// [`husk_fabricated_empty_collection_tail`] husk a collection tail that is
/// actually backed by a real load — an over-conservative hole where the
/// empty collection is genuine.
fn expr_contains_storage_get(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::StorageGet { .. } => true,
        SorobanExpr::CastAs { value, .. } | SorobanExpr::ValConvert { value, .. } => {
            expr_contains_storage_get(value)
        }
        SorobanExpr::Try(inner)
        | SorobanExpr::Some(inner)
        | SorobanExpr::Not(inner)
        | SorobanExpr::RequireAuth(inner)
        | SorobanExpr::ErrorFromCode(inner)
        | SorobanExpr::PanicWithError(inner) => expr_contains_storage_get(inner),
        SorobanExpr::Add(a, b)
        | SorobanExpr::Sub(a, b)
        | SorobanExpr::Mul(a, b)
        | SorobanExpr::Div(a, b)
        | SorobanExpr::Rem(a, b)
        | SorobanExpr::Eq(a, b)
        | SorobanExpr::Ne(a, b)
        | SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b)
        | SorobanExpr::And(a, b)
        | SorobanExpr::Or(a, b) => expr_contains_storage_get(a) || expr_contains_storage_get(b),
        SorobanExpr::MethodCall { object, args, .. } => {
            expr_contains_storage_get(object) || args.iter().any(expr_contains_storage_get)
        }
        SorobanExpr::FieldAccess { object, .. } => expr_contains_storage_get(object),
        SorobanExpr::InvokeContract {
            address,
            function,
            args,
            ..
        }
        | SorobanExpr::TryInvokeContract {
            address,
            function,
            args,
            ..
        } => {
            expr_contains_storage_get(address)
                || expr_contains_storage_get(function)
                || args.iter().any(expr_contains_storage_get)
        }
        SorobanExpr::RawHostCall { args, .. } => args.iter().any(expr_contains_storage_get),
        SorobanExpr::TupleConstruct(elems) | SorobanExpr::VecConstruct(elems) => {
            elems.iter().any(expr_contains_storage_get)
        }
        SorobanExpr::MapConstruct(entries) => entries
            .iter()
            .any(|(k, v)| expr_contains_storage_get(k) || expr_contains_storage_get(v)),
        SorobanExpr::StructConstruct { fields, .. } => {
            fields.iter().any(|(_, v)| expr_contains_storage_get(v))
        }
        _ => false,
    }
}

fn husk_mismatched_returns(stmts: &mut [SorobanStmt], ok_class: &str) {
    for stmt in stmts.iter_mut() {
        match stmt {
            SorobanStmt::Return(Some(e)) if literal_mismatches(e, ok_class) => {
                *e = SorobanExpr::UnknownVal;
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                husk_mismatched_returns(then_body, ok_class);
                husk_mismatched_returns(else_body, ok_class);
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                husk_mismatched_returns(body, ok_class);
            }
            SorobanStmt::For { body, .. } => husk_mismatched_returns(body, ok_class),
            SorobanStmt::Match { arms, .. } => {
                for arm in arms.iter_mut() {
                    husk_mismatched_returns(&mut arm.body, ok_class);
                }
            }
            _ => {}
        }
    }
}

fn literal_mismatches(e: &SorobanExpr, ok_class: &str) -> bool {
    // Look through a `ValConvert` — the lifter wraps a fabricated lost value as
    // `ValConvert { value: <lit>, target_type }` and renders it as the bare inner
    // literal (so `ValConvert { false, "u128" }` surfaces as `false`, the E0308).
    // A real `CastAs` (`false as u128`) is a *valid* cast and is deliberately NOT
    // unwrapped here.
    let inner = match e {
        SorobanExpr::ValConvert { value, .. } => value.as_ref(),
        other => other,
    };
    literal_scalar_class(inner).is_some_and(|c| c != ok_class)
}

/// A local whose type a typed storage read pins, assigned a literal that type
/// can never hold → the literal is a hole.
///
/// soroban-domains' `transfer_record` reads the oracle address
/// (`let mut oracle = get::<_, Address>(&CoreDataKeys::Oracle).unwrap();`) and
/// then writes `oracle = 10` on a branch whose real value the lifter lost. The
/// `10` is not the contract's: an `Address` holds no integer, so the assignment
/// is a guaranteed E0308 and a fabricated value at the same time. The read stays
/// and the written value becomes `todo!()`.
///
/// Gate: the local's type must be PROVEN by the annotation this campaign derives
/// (`CastAs { StorageGet, T }` — stage 3a/3b), it must be bound exactly once, and
/// the written value must be a literal of a class `T` can never hold. Numeric
/// against numeric never fires (unsuffixed integer literals coerce between
/// widths), and a type whose class is not decidable is left alone.
pub fn husk_type_mismatched_assignments(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::HashMap;

    /// Class of a type NAME, for the types where a literal of another class is a
    /// guaranteed error — the name-level mirror of [`scalar_ok_class`].
    fn type_name_class(name: &str) -> Option<&'static str> {
        match name {
            "u32" | "i32" | "u64" | "i64" | "u128" | "i128" => Some("numeric"),
            "bool" => Some("bool"),
            "Symbol" => Some("symbol"),
            "String" => Some("string"),
            "Bytes" => Some("bytes"),
            "Address" => Some("handle"),
            n if n.starts_with("BytesN<") => Some("bytes"),
            n if n.starts_with("Vec<") || n.starts_with("Map<") => Some("handle"),
            // `Val`, `Option<..>`, tuples, U256/I256 and the time types hold
            // more than one literal class, or a literal of any class.
            "Val" | "Void" => None,
            n if n.starts_with("Option<") || n.starts_with('(') => None,
            // A user type (a struct, union or enum of the contract's spec)
            // starts upper-case and holds no literal.
            n if n.starts_with(char::is_uppercase) => Some("handle"),
            _ => None,
        }
    }

    /// Locals bound once to a read of a proven type, by that type's class. A
    /// local bound more than once, or bound to anything else, is dropped.
    fn collect(stmts: &[SorobanStmt], out: &mut HashMap<String, Option<&'static str>>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, value, .. } => {
                    let class = match value {
                        SorobanExpr::CastAs { value, target_type }
                            if matches!(strip_unwrap(value), SorobanExpr::StorageGet { .. }) =>
                        {
                            type_name_class(target_type)
                        }
                        // A constructed contract type pins the local to that
                        // type, which holds no literal (soroswap factory:
                        // `let mut key = DataKey::PairWasmHash;` then
                        // `key = 201` on the branch whose real exit — the
                        // `Err(FactoryError::NotInitialized)` 201 encodes —
                        // the lifter lost).
                        SorobanExpr::EnumConstruct { .. } | SorobanExpr::StructConstruct { .. } => {
                            cov_mark::hit!(constructed_local_holds_no_literal);
                            Some("handle")
                        }
                        // A length holds a number (blend-backstop's `claim`:
                        // a map given to the slot of a length).
                        SorobanExpr::MethodCall { method, args, .. }
                            if method == "len" && args.is_empty() =>
                        {
                            Some("numeric")
                        }
                        _ => None,
                    };
                    out.entry(name.clone())
                        .and_modify(|slot| *slot = None)
                        .or_insert(class);
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, out);
                    collect(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        collect(&arm.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => collect(body, out),
                _ => {}
            }
        }
    }

    fn strip_unwrap(e: &SorobanExpr) -> &SorobanExpr {
        match e {
            SorobanExpr::MethodCall { object, method, .. } if method == "unwrap" => {
                strip_unwrap(object)
            }
            other => other,
        }
    }

    fn rewrite(stmts: &mut [SorobanStmt], classes: &HashMap<String, &'static str>) {
        for stmt in stmts.iter_mut() {
            match stmt {
                SorobanStmt::Assign { target, value } => {
                    // What `set` or a push gives is a collection.
                    let collection = matches!(value, SorobanExpr::MethodCall { method, .. }
                        if matches!(method.as_str(), "set" | "push_back" | "push_front"));
                    if let Some(class) = classes.get(target)
                        && (literal_mismatches(value, class) || collection && *class == "numeric")
                    {
                        cov_mark::hit!(type_mismatched_assignment_holed);
                        *value = SorobanExpr::UnknownVal;
                    }
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    rewrite(then_body, classes);
                    rewrite(else_body, classes);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        rewrite(&mut arm.body, classes);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => rewrite(body, classes),
                _ => {}
            }
        }
    }

    let mut bound = HashMap::new();
    collect(&stmts, &mut bound);
    let classes: HashMap<String, &'static str> = bound
        .into_iter()
        .filter_map(|(name, class)| class.map(|c| (name, c)))
        .collect();
    if classes.is_empty() {
        return stmts;
    }
    rewrite(&mut stmts, &classes);
    stmts
}

/// Literal class of a returned type, but **only** for types where a literal of
/// another class is a guaranteed E0308 (so husking is always safe). Integer
/// widths collapse to `"numeric"` (unsuffixed integer literals coerce between
/// them). `Symbol`, `String` and `Bytes`/`BytesN` accept only their own literal
/// form; `Address`, collections and user types accept no literal at all
/// (`"handle"` matches no literal class). `Option`/`Val`/`U256`/`I256`/time
/// types/tuples return `None` → the pass never fires on them.
fn scalar_ok_class(ok: &ScSpecTypeDef) -> Option<&'static str> {
    match ok {
        ScSpecTypeDef::U32
        | ScSpecTypeDef::I32
        | ScSpecTypeDef::U64
        | ScSpecTypeDef::I64
        | ScSpecTypeDef::U128
        | ScSpecTypeDef::I128 => Some("numeric"),
        ScSpecTypeDef::Bool => Some("bool"),
        ScSpecTypeDef::Symbol => Some("symbol"),
        ScSpecTypeDef::String => Some("string"),
        ScSpecTypeDef::Bytes | ScSpecTypeDef::BytesN(_) => Some("bytes"),
        ScSpecTypeDef::Address
        | ScSpecTypeDef::Vec(_)
        | ScSpecTypeDef::Map(_)
        | ScSpecTypeDef::Udt(_) => Some("handle"),
        _ => None,
    }
}

/// Scalar class of a primitive literal expression — mirrors [`scalar_ok_class`].
/// Returns `None` for any non-literal expression (so only literals are huskable).
/// The Rust type of `e`, for the expressions whose type is certain whatever
/// surrounds them: literals (by class), and the SDK calls that return one
/// type (`current_contract_address()` an `Address`, `to_string()` on an
/// address a `String`).
fn certain_type_class(e: &SorobanExpr) -> Option<&'static str> {
    match e {
        SorobanExpr::CurrentContractAddress | SorobanExpr::StrkeyToAddress(_) => Some("address"),
        SorobanExpr::AddressToStrkey(_) => Some("string"),
        other => literal_scalar_class(other),
    }
}

/// A variable stored values of two different certain types cannot type
/// (E0308), and at most one of them is the value the original holds, with
/// nothing to say which: every such store is a hole. Likewise the two arms of
/// a conditional value. Conditions stay, so their evaluation is kept (issue
/// #66: blend pool factory's `deploy` stores `admin.to_string()`, a `String`,
/// and then, when its length is 56, `env.current_contract_address()`, an
/// `Address`; the original copies the 56-byte strkey into a buffer and
/// panics on any other length).
///
/// Variables are grouped by name, so a name bound by more than one `let`
/// (shadowing: separate variables) is left alone. Only effect-free values
/// are holed, so no call is dropped.
pub fn hole_clashing_stores(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::{HashMap, HashSet};
    fn holeable(e: &SorobanExpr) -> Option<&'static str> {
        let free = match e {
            SorobanExpr::AddressToStrkey(a) | SorobanExpr::StrkeyToAddress(a) => a.is_effect_free(),
            other => other.is_effect_free(),
        };
        certain_type_class(e).filter(|_| free)
    }
    #[derive(Default)]
    struct Stores {
        lets: usize,
        classes: HashSet<&'static str>,
    }
    fn collect(stmts: &[SorobanStmt], out: &mut HashMap<String, Stores>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, value, .. } => {
                    let e = out.entry(name.clone()).or_default();
                    e.lets += 1;
                    e.classes.extend(holeable(value));
                }
                SorobanStmt::Assign { target, value } => {
                    out.entry(target.clone())
                        .or_default()
                        .classes
                        .extend(holeable(value));
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, out);
                    collect(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => collect(body, out),
                _ => {}
            }
        }
    }
    fn rewrite(stmts: &mut [SorobanStmt], clash: &HashSet<String>) {
        for stmt in stmts.iter_mut() {
            match stmt {
                SorobanStmt::Let { name, value, .. }
                | SorobanStmt::Assign {
                    target: name,
                    value,
                } if clash.contains(name.as_str()) && holeable(value).is_some() => {
                    cov_mark::hit!(clashing_stores_holed);
                    *value = SorobanExpr::UnknownVal;
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    rewrite(then_body, clash);
                    rewrite(else_body, clash);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms.iter_mut() {
                        rewrite(&mut a.body, clash);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => rewrite(body, clash),
                _ => {}
            }
        }
    }
    fn walk(e: SorobanExpr) -> SorobanExpr {
        match map_subexprs(e, &walk) {
            SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            } if matches!(
                (holeable(&then_val), holeable(&else_val)),
                (Some(a), Some(b)) if a != b
            ) =>
            {
                cov_mark::hit!(clashing_select_arms_holed);
                SorobanExpr::Select {
                    cond,
                    then_val: Box::new(SorobanExpr::UnknownVal),
                    else_val: Box::new(SorobanExpr::UnknownVal),
                }
            }
            other => other,
        }
    }
    let mut stores = HashMap::new();
    collect(&stmts, &mut stores);
    let clash: HashSet<String> = stores
        .into_iter()
        .filter(|(_, s)| s.lets <= 1 && s.classes.len() > 1)
        .map(|(n, _)| n)
        .collect();
    let mut stmts = map_exprs_in_stmts(stmts, &walk);
    if !clash.is_empty() {
        rewrite(&mut stmts, &clash);
    }
    stmts
}

/// A variable nothing reads holds no value the output uses, so a later
/// store of a call's result to it is only that call being made: the store
/// becomes the expression as a statement. The variable keeps its first
/// value and its one type (issue #68: blend's `get_reserve_emissions` keeps
/// the raw read of its entry in a slot, then decodes the entry's first field
/// into the same slot; one variable for both is an `Option<Val>` assigned a
/// `u64`, E0308).
///
/// What is left alone:
///
/// - a name bound by more than one `let` (shadowing: separate variables);
/// - a variable whose `let` gives it no type (a deferred binding or a
///   hole): its stores are what types it;
/// - a store of a value with no effect (soroban-domains'
///   `vp = core_data.adm`): it says where the value went, and removing it
///   would leave nothing of it;
/// - a store of a new collection, which a later pass types from the
///   variable it is stored to, and a store of a storage read with no value
///   type written on it, which takes its type from the variable;
/// - a store that is the last statement of the function, or of an arm
///   that is: an expression there is printed as the value the function
///   returns, which a store is not.
pub fn unread_variable_stores_are_statements(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::{HashMap, HashSet};
    #[derive(Default)]
    struct Lets {
        count: usize,
        untyped: bool,
    }
    fn collect(
        stmts: &[SorobanStmt],
        lets: &mut HashMap<String, Lets>,
        stored: &mut HashSet<String>,
    ) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, value, .. } => {
                    let l = lets.entry(name.clone()).or_default();
                    l.count += 1;
                    l.untyped |= matches!(value, SorobanExpr::Deferred) || value.is_never_rooted();
                }
                SorobanStmt::Assign { target, .. } => {
                    stored.insert(target.clone());
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, lets, stored);
                    collect(else_body, lets, stored);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.body, lets, stored);
                    }
                }
                SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                    collect(body, lets, stored)
                }
                SorobanStmt::For { var, body, .. } => {
                    // The loop's own variable is bound by the loop.
                    lets.entry(var.clone()).or_default().count += 2;
                    collect(body, lets, stored);
                }
                _ => {}
            }
        }
    }
    // A storage read whose value type only its destination fixes: one not
    // written with a type (`CastAs` directly around it).
    fn has_untyped_storage_get(e: &SorobanExpr) -> bool {
        let inner = match e {
            SorobanExpr::StorageGet { .. } => return true,
            SorobanExpr::CastAs { value, .. }
                if matches!(**value, SorobanExpr::StorageGet { .. }) =>
            {
                value.as_ref()
            }
            other => other,
        };
        let mut found = false;
        for_each_subexpr(inner, &mut |c| found |= has_untyped_storage_get(c));
        found
    }
    // `tail`: the last statement of `stmts` is where the function's value
    // is read from.
    fn rewrite(stmts: Vec<SorobanStmt>, unread: &HashSet<String>, tail: bool) -> Vec<SorobanStmt> {
        let last = stmts.len().saturating_sub(1);
        let mut out = Vec::with_capacity(stmts.len());
        for (i, stmt) in stmts.into_iter().enumerate() {
            let tail = tail && i == last;
            match stmt {
                SorobanStmt::Assign { target, value }
                    if unread.contains(&target)
                        && !value.is_effect_free()
                        && !value.is_never_rooted()
                        && !matches!(value, SorobanExpr::CollectionNew(_))
                        && !has_untyped_storage_get(&value) =>
                {
                    if tail {
                        cov_mark::hit!(store_to_an_unread_variable_in_tail_position_kept);
                        out.push(SorobanStmt::Assign { target, value });
                    } else {
                        cov_mark::hit!(store_to_an_unread_variable_is_a_statement);
                        out.push(SorobanStmt::Expr(value));
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => out.push(SorobanStmt::If {
                    condition,
                    then_body: rewrite(then_body, unread, tail),
                    else_body: rewrite(else_body, unread, tail),
                }),
                SorobanStmt::Match {
                    scrutinee,
                    mut arms,
                } => {
                    for a in arms.iter_mut() {
                        a.body = rewrite(std::mem::take(&mut a.body), unread, tail);
                    }
                    out.push(SorobanStmt::Match { scrutinee, arms });
                }
                SorobanStmt::Loop { body } => out.push(SorobanStmt::Loop {
                    body: rewrite(body, unread, false),
                }),
                SorobanStmt::Block(body) => {
                    out.push(SorobanStmt::Block(rewrite(body, unread, tail)))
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
                    body: rewrite(body, unread, false),
                }),
                other => out.push(other),
            }
        }
        out
    }
    let (mut lets, mut stored) = (HashMap::new(), HashSet::new());
    collect(&stmts, &mut lets, &mut stored);
    stored.retain(|n| lets.get(n).is_some_and(|l| l.count == 1 && !l.untyped));
    if stored.is_empty() {
        return stmts;
    }
    let mut read = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| visit_expr_names(e, &mut read));
    stored.retain(|n| !read.contains(n));
    if stored.is_empty() {
        return stmts;
    }
    rewrite(stmts, &stored, true)
}

fn literal_scalar_class(e: &SorobanExpr) -> Option<&'static str> {
    match e {
        SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_) => Some("numeric"),
        SorobanExpr::BoolLiteral(_) => Some("bool"),
        SorobanExpr::SymbolLiteral(_) => Some("symbol"),
        SorobanExpr::StringLiteral(_) => Some("string"),
        SorobanExpr::BytesLiteral(_) => Some("bytes"),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Detector 4: uses of unbound or `!`-bound locals (rustc E0425 / E0308 `&!`).
// ---------------------------------------------------------------------------
//
// Lost loop/phi dataflow leaves two shapes a correctly-lifted body can never
// contain:
//
//   1. An expression referencing a local with **no visible binding** — most
//      often a self-referential residue of a lost accumulation loop
//      (`let var_2 = var_2.append(t.to_xdr(&env));` from a lost
//      `for t in tokens { salt.append(&t.to_xdr(&env)) }`), or a use after the
//      join of a binding that only exists inside one branch. E0425 — and the
//      value at the use site is genuinely unknown (its defining flow was not
//      threaded), so `todo!("unknown value")` is the honest render.
//
//   2. A use of a local **every** binding of which is `!`-rooted
//      (`let var_5 = todo!("unknown value"); f(&var_5);`). The binding panics
//      before any use executes, so replacing the uses with `UnknownVal` is
//      exact — and necessary, because a `!`-typed *variable* breaks in ways a
//      bare `todo!()` does not (`&var_5` is `&!`, E0308; operator traits fall
//      back to `()`, E0277). A local with at least one real binding is left
//      alone: its `let` unifies to the real type and a `todo!()` init coerces.
//
// Conservative by construction: shape 1 requires a name no visible binding
// introduces (rustc would reject it — there is no working code to disturb) and
// shape 2 requires every assignment to be `!`-rooted, so the pass is a strict
// no-op on compiling bodies.
//
// Shadowing note (deliberate conservatism): pass 2 groups bindings by NAME
// across the whole function, not by lexical binding. Under shadowing this can
// only ever *withhold* a husk, never mis-apply one: a name husks only when
// EVERY binding of it is `!`-rooted, which is exact regardless of which
// binding dominates a given use (each one panics at its own execution) — while
// a single real binding anywhere disqualifies the name, leaving a genuinely
// `!`-typed shadowed sibling un-husked. That miss keeps today's render (the
// error stays visible in the soundness ratchet, nothing silently wrong), and
// the corpus has zero such sites — scope-identity tracking can be added if one
// ever appears.

pub fn husk_unbound_local_uses(
    mut stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    // Pass 1: scope-accurate walk replacing uses of names with no visible
    // binding at the use site.
    let mut scope: Vec<HashSet<String>> = vec![params.iter().map(|p| p.name.clone()).collect()];
    subst_undeclared_uses(&mut stmts, &mut scope);

    // Pass 2: find locals whose every binding is `!`-rooted. Monotone fixpoint:
    // a binding like `let b = a.method();` only shows as `!`-rooted once `a` is
    // known never-bound, so grow the set until stable.
    let mut bindings: HashMap<String, Vec<SorobanExpr>> = HashMap::new();
    let mut real_bound: HashSet<String> = HashSet::new();
    collect_bindings(&stmts, &mut bindings, &mut real_bound);
    let mut never: HashSet<String> = HashSet::new();
    loop {
        let mut changed = false;
        for (name, rhss) in &bindings {
            if never.contains(name) || real_bound.contains(name) {
                continue;
            }
            if rhss.iter().all(|e| never_rooted_with(e, &never)) {
                never.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Pass 3: replace every use of a never-bound local with `UnknownVal`. The
    // binding itself stays (its `!`-rooted initializer already renders as
    // `todo!()` via the codegen chain husk).
    if !never.is_empty() {
        for stmt in &mut stmts {
            subst_never_uses_stmt(stmt, &never);
        }
    }
    stmts
}

/// Canonical codegen name of a variable-reference expression.
/// (`Local(3)` renders as `var_3`; `NamedLocal` renders its string.)
fn local_use_name(e: &SorobanExpr) -> Option<String> {
    match e {
        SorobanExpr::Local(i) => Some(format!("var_{i}")),
        SorobanExpr::NamedLocal(n) => Some(n.clone()),
        _ => None,
    }
}

fn declare(scope: &mut [HashSet<String>], name: &str) {
    if let Some(top) = scope.last_mut() {
        top.insert(name.to_string());
    }
}

fn is_visible(scope: &[HashSet<String>], name: &str) -> bool {
    scope.iter().any(|frame| frame.contains(name))
}

fn subst_undeclared_expr(e: &mut SorobanExpr, scope: &[HashSet<String>]) {
    if let Some(name) = local_use_name(e) {
        if !is_visible(scope, &name) {
            *e = SorobanExpr::UnknownVal;
        }
        return;
    }
    for c in crate::pipeline::child_exprs_mut(e) {
        subst_undeclared_expr(c, scope);
    }
}

fn subst_undeclared_uses(stmts: &mut [SorobanStmt], scope: &mut Vec<HashSet<String>>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                // The initializer is evaluated before the binding exists, so a
                // self-reference inside it is an undeclared use.
                subst_undeclared_expr(value, scope);
                declare(scope, name);
            }
            SorobanStmt::Assign { target, value } => {
                subst_undeclared_expr(value, scope);
                // An assign to an undeclared target is Detector 3's problem
                // (`declare_undeclared_assignments`); uses are ours.
                let _ = target;
            }
            SorobanStmt::Expr(e) => subst_undeclared_expr(e, scope),
            SorobanStmt::Return(Some(e)) => subst_undeclared_expr(e, scope),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                subst_undeclared_expr(condition, scope);
                scope.push(HashSet::new());
                subst_undeclared_uses(then_body, scope);
                scope.pop();
                scope.push(HashSet::new());
                subst_undeclared_uses(else_body, scope);
                scope.pop();
            }
            SorobanStmt::Match { scrutinee, arms } => {
                subst_undeclared_expr(scrutinee, scope);
                for arm in arms {
                    scope.push(HashSet::new());
                    if let super::soroban_ir::MatchPattern::EnumVariant { bindings, .. } =
                        &arm.pattern
                    {
                        for b in bindings {
                            declare(scope, b);
                        }
                    }
                    subst_undeclared_uses(&mut arm.body, scope);
                    scope.pop();
                }
            }
            SorobanStmt::Loop { body } => {
                scope.push(HashSet::new());
                subst_undeclared_uses(body, scope);
                scope.pop();
            }
            SorobanStmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                subst_undeclared_expr(start, scope);
                subst_undeclared_expr(end, scope);
                scope.push(HashSet::new());
                declare(scope, var);
                subst_undeclared_uses(body, scope);
                scope.pop();
            }
            SorobanStmt::Block(body) => {
                scope.push(HashSet::new());
                subst_undeclared_uses(body, scope);
                scope.pop();
            }
            _ => {}
        }
    }
}

/// Collect every RHS written to each name (`let` inits and assignments), and
/// the names bound by non-expression constructs (`for` variables, match-arm
/// destructurings) — those are always real values, never `!`.
fn collect_bindings(
    stmts: &[SorobanStmt],
    bindings: &mut HashMap<String, Vec<SorobanExpr>>,
    real_bound: &mut HashSet<String>,
) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                bindings
                    .entry(name.clone())
                    .or_default()
                    .push(value.clone());
            }
            SorobanStmt::Assign { target, value } => {
                bindings
                    .entry(target.clone())
                    .or_default()
                    .push(value.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_bindings(then_body, bindings, real_bound);
                collect_bindings(else_body, bindings, real_bound);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    if let super::soroban_ir::MatchPattern::EnumVariant { bindings: bs, .. } =
                        &arm.pattern
                    {
                        real_bound.extend(bs.iter().cloned());
                    }
                    collect_bindings(&arm.body, bindings, real_bound);
                }
            }
            SorobanStmt::For { var, body, .. } => {
                real_bound.insert(var.clone());
                collect_bindings(body, bindings, real_bound);
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_bindings(body, bindings, real_bound);
            }
            _ => {}
        }
    }
}

/// [`SorobanExpr::is_never_rooted`] extended with "a reference to a local in
/// `never` is `!`-rooted" — needed because never-ness flows through bindings
/// (`let b = a.method();` is `!`-rooted once `a` is known never-bound).
fn never_rooted_with(e: &SorobanExpr, never: &HashSet<String>) -> bool {
    if let Some(name) = local_use_name(e) {
        return never.contains(&name);
    }
    match e {
        // `e.is_never_rooted()` too: a push chain on a fresh `Vec` whose
        // first effect is a hole has no `!` root of its own.
        SorobanExpr::MethodCall { object, .. } | SorobanExpr::FieldAccess { object, .. } => {
            never_rooted_with(object, never) || e.is_never_rooted()
        }
        SorobanExpr::ValConvert { value, .. } => never_rooted_with(value, never),
        SorobanExpr::Add(a, b)
        | SorobanExpr::Sub(a, b)
        | SorobanExpr::Mul(a, b)
        | SorobanExpr::Div(a, b)
        | SorobanExpr::Rem(a, b)
        | SorobanExpr::Eq(a, b)
        | SorobanExpr::Ne(a, b)
        | SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b) => {
            never_rooted_with(a, never) || (never_rooted_with(b, never) && a.is_effect_free())
        }
        SorobanExpr::Not(a) => never_rooted_with(a, never),
        _ => e.is_never_rooted(),
    }
}

fn subst_never_expr(e: &mut SorobanExpr, never: &HashSet<String>) {
    if let Some(name) = local_use_name(e) {
        if never.contains(&name) {
            *e = SorobanExpr::UnknownVal;
        }
        return;
    }
    for c in crate::pipeline::child_exprs_mut(e) {
        subst_never_expr(c, never);
    }
}

fn subst_never_uses_stmt(stmt: &mut SorobanStmt, never: &HashSet<String>) {
    match stmt {
        SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => {
            subst_never_expr(value, never)
        }
        SorobanStmt::Expr(e) => subst_never_expr(e, never),
        SorobanStmt::Return(Some(e)) => subst_never_expr(e, never),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            subst_never_expr(condition, never);
            for s in then_body.iter_mut().chain(else_body.iter_mut()) {
                subst_never_uses_stmt(s, never);
            }
        }
        SorobanStmt::Match { scrutinee, arms } => {
            subst_never_expr(scrutinee, never);
            for arm in arms {
                for s in &mut arm.body {
                    subst_never_uses_stmt(s, never);
                }
            }
        }
        SorobanStmt::For {
            start, end, body, ..
        } => {
            subst_never_expr(start, never);
            subst_never_expr(end, never);
            for s in body {
                subst_never_uses_stmt(s, never);
            }
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
            for s in body {
                subst_never_uses_stmt(s, never);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Element reads: `vec_get` / `map_get` trap where the SDK's `get` is `None`
// ---------------------------------------------------------------------------

/// Methods whose receiver is an `Option`: a `get` read through one of them is
/// the SDK's `Option`-returning `get`, kept as it is.
const OPTION_METHODS: &[&str] = &[
    "unwrap",
    "unwrap_optimized",
    "expect",
    "is_some",
    "is_none",
    "unwrap_or",
    "unwrap_or_else",
    "unwrap_or_default",
    "ok_or",
    "ok_or_else",
    "map",
    "and_then",
    "or",
    "or_else",
    "filter",
    "take",
    "iter",
    "copied",
    "cloned",
    "as_ref",
];

fn is_option_literal(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::None | SorobanExpr::Some(_))
}

/// A tuple is a `Vec` of its elements to the host, and the SDK reads its
/// field `N` as `vec_get(t, N)`. Lifted, that read renders as the vector
/// read `t.get_unchecked(N)`, which is no method of a Rust tuple (issue #73:
/// aqua-amm's swap chains, aqua-rewards' reward config, band's symbol rates).
/// Where the receiver is known to be a tuple and `N` is a constant within
/// it, the read is the field `t.N`.
///
/// A receiver's type comes from what the function declares: a parameter,
/// the element of a `Vec` parameter, a field of a tuple, or a `let` bound to
/// one of those. A name bound to two different types is not known.
pub fn tuple_field_reads(stmts: Vec<SorobanStmt>, params: &[FnParam]) -> Vec<SorobanStmt> {
    let params: HashMap<&str, &ScSpecTypeDef> = params
        .iter()
        .map(|p| (p.name.as_str(), &p.type_def))
        .collect();
    let mut lets: HashMap<String, Option<ScSpecTypeDef>> = HashMap::new();
    collect_let_types(&stmts, &params, &mut lets);
    let types = TupleTypes {
        params: &params,
        lets: &lets,
    };
    map_exprs_in_stmts(stmts, &|e| rewrite_tuple_field_reads(e, &types))
}

fn is_raw_val_invoke(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::InvokeContract { return_type, .. }
        if crate::pipeline::is_raw_val_type(return_type))
}

/// A field read off a storage read whose key is a hole is a hole: the key
/// is evaluated before the read (`env.storage().temporary()` has no effect),
/// so the read, and the field read on it, never happen. Nothing fixes the
/// stored type either: no key says what is stored, so no struct can be
/// named (stage 3b leaves such a read untyped), E0282 (issue #66: band's
/// `instance_threshold`, blend pools' auction `bid`/`block`, reflector's
/// `mask`). The hole loses the field's name, not any behaviour.
pub fn hole_field_reads_of_hole_keyed_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn rewrite(e: SorobanExpr) -> SorobanExpr {
        match map_subexprs(e, &rewrite) {
            SorobanExpr::FieldAccess { object, .. }
                if matches!(
                    object.as_ref(),
                    SorobanExpr::StorageGet { key, .. } if key.is_never_rooted()
                ) =>
            {
                cov_mark::hit!(hole_keyed_field_read_holed);
                SorobanExpr::UnknownVal
            }
            other => other,
        }
    }
    map_exprs_in_stmts(stmts, &rewrite)
}

/// A comparison of a hole with an integer literal is a hole: the hole is
/// evaluated whichever side it is on (a literal has no effect), so the
/// comparison never completes. That includes a chain rooted at a hole
/// (`todo!().slice(0, 16).len()`, rendered `todo!()`): its root is
/// evaluated first. Rust cannot type it (`!` falls back to `()`, E0277;
/// issue #66: comet's `while todo!() >= 1`).
pub fn hole_hole_literal_comparisons(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // What renders as a hole: also a conversion of one, and a query on the
    // value of a mutator (`m.set(k, v).len()`).
    fn holed(e: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::SretResult(v) | SorobanExpr::ValConvert { value: v, .. } => holed(v),
            SorobanExpr::MethodCall { object, method, .. }
                if !IN_PLACE_MUTATORS.contains(&method.as_str())
                    && crate::codegen::functions::is_mutated_local_value(object) =>
            {
                true
            }
            e => e.is_never_rooted(),
        }
    }
    fn int_lit(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::U32Literal(_)
                | SorobanExpr::I32Literal(_)
                | SorobanExpr::U64Literal(_)
                | SorobanExpr::I64Literal(_)
                | SorobanExpr::U128Literal(_)
                | SorobanExpr::I128Literal(_)
        )
    }
    fn rewrite(e: SorobanExpr) -> SorobanExpr {
        match map_subexprs(e, &rewrite) {
            SorobanExpr::Eq(a, b)
            | SorobanExpr::Ne(a, b)
            | SorobanExpr::Lt(a, b)
            | SorobanExpr::Le(a, b)
            | SorobanExpr::Gt(a, b)
            | SorobanExpr::Ge(a, b)
                if (holed(&a) && int_lit(&b)) || (int_lit(&a) && holed(&b)) =>
            {
                cov_mark::hit!(hole_literal_comparison_holed);
                SorobanExpr::UnknownVal
            }
            SorobanExpr::Not(inner) if matches!(*inner, SorobanExpr::UnknownVal) => {
                SorobanExpr::UnknownVal
            }
            other => other,
        }
    }
    map_exprs_in_stmts(stmts, &rewrite)
}

/// A method only a `Vec` has.
fn is_vec_only_method(method: &str) -> bool {
    matches!(
        method,
        "push_back" | "push_front" | "first_index_of" | "last_index_of" | "binary_search"
    )
}

/// A hole, or a vec of nothing but holes (it panics at its first element).
fn is_hole_value(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::VecConstruct(items) => {
            !items.is_empty() && items.iter().all(SorobanExpr::is_never_rooted)
        }
        e => e.is_never_rooted(),
    }
}

/// `let d = get(&k).unwrap();` whose every use writes it back to the same
/// key (`set(&k, &d)`) is read as a `Val`: the stored value goes back
/// unchanged, whatever its type. One whose every use is
/// `d.contains_key(p)`, `p` a parameter of spec type `T`, is read as a
/// `Map<T, Val>`: the keys are what the parameter proves, and the values
/// are never read (issue #66: comet's `AllRecordData` reads). Neither has a
/// use that fixes the value type (E0282/E0283/E0284). Like the `Val` read
/// of a discarded get, the read accepts any stored value where the
/// original's decode might trap; the contract stores only what it decodes.
pub fn annotate_round_trip_and_membership_gets(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    #[derive(Default)]
    struct Uses {
        total: usize,
        writes_back: Vec<(StorageType, SorobanExpr)>,
        member_keys: Vec<Option<String>>,
        /// `d.push_back(hole)`, `d.first_index_of(hole)`, ..: a method only
        /// a `Vec` has, given only holes.
        vec_hole_uses: usize,
    }
    fn key_type(e: &SorobanExpr, params: &[FnParam]) -> Option<String> {
        let p = match e {
            SorobanExpr::Param(p) => p,
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => match object.as_ref() {
                SorobanExpr::Param(p) => p,
                _ => return None,
            },
            _ => return None,
        };
        let fp = params.iter().find(|fp| fp.name == *p)?;
        crate::pipeline::spec_type_to_string(&fp.type_def)
    }
    fn count(e: &SorobanExpr, params: &[FnParam], uses: &mut HashMap<String, Uses>) {
        match e {
            SorobanExpr::StorageSet {
                storage_type,
                key,
                value,
            } if local_name(value).is_some() => {
                let n = local_name(value).expect("guarded");
                let u = uses.entry(n).or_default();
                u.total += 1;
                u.writes_back.push((*storage_type, (**key).clone()));
                count(key, params, uses);
                return;
            }
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "contains_key" && args.len() == 1 && local_name(object).is_some() => {
                let n = local_name(object).expect("guarded");
                let t = key_type(&args[0], params);
                let u = uses.entry(n).or_default();
                u.total += 1;
                u.member_keys.push(t);
                count(&args[0], params, uses);
                return;
            }
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if is_vec_only_method(method)
                && !args.is_empty()
                && args.iter().all(is_hole_value)
                && local_name(object).is_some() =>
            {
                let n = local_name(object).expect("guarded");
                let u = uses.entry(n).or_default();
                u.total += 1;
                u.vec_hole_uses += 1;
                return;
            }
            SorobanExpr::NamedLocal(_) | SorobanExpr::Local(_) => {
                let n = local_name(e).expect("a local");
                uses.entry(n).or_default().total += 1
            }
            _ => {}
        }
        for_each_subexpr(e, &mut |c| count(c, params, uses));
    }
    let lets = super::stored_types::single_lets(&stmts);
    let mut uses: HashMap<String, Uses> = HashMap::new();
    for_each_expr_in_stmts(&stmts, &mut |e| count(e, params, &mut uses));
    // The annotation for each binding, decided once.
    let mut ann: HashMap<String, String> = HashMap::new();
    for (name, value) in &lets {
        let SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap: true,
            on_missing: None,
        } = value
        else {
            continue;
        };
        let Some(u) = uses.get(name) else { continue };
        if u.total == 0 {
            continue;
        }
        if u.writes_back.len() == u.total
            && u.writes_back
                .iter()
                .all(|(st, k)| st == storage_type && k == key.as_ref())
        {
            ann.insert(name.clone(), "Val".into());
        } else if u.member_keys.len() == u.total
            && let Some(Some(t)) = u.member_keys.first()
            && u.member_keys
                .iter()
                .all(|k| k.as_deref() == Some(t.as_str()))
        {
            ann.insert(name.clone(), format!("Map<{t}, Val>"));
        } else if u.vec_hole_uses > 0
            && u.vec_hole_uses + u.writes_back.len() == u.total
            && u.writes_back
                .iter()
                .all(|(st, k)| st == storage_type && k == key.as_ref())
        {
            // Only a `Vec` has these methods, and they are given only holes:
            // the elements are never typed. A `Vec<Val>` decodes the same
            // vectors the original's `Vec<T>` does (the element type is
            // checked on access, not on decode).
            cov_mark::hit!(vec_given_only_holes_is_vec_of_val);
            ann.insert(name.clone(), "Vec<Val>".into());
        }
    }
    if ann.is_empty() {
        return stmts;
    }
    fn walk(stmts: Vec<SorobanStmt>, ann: &HashMap<String, String>) -> Vec<SorobanStmt> {
        stmts
            .into_iter()
            .map(|stmt| match stmt {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } if ann.contains_key(&name) && matches!(value, SorobanExpr::StorageGet { .. }) => {
                    cov_mark::hit!(round_trip_or_membership_get_annotated);
                    let ty = ann[&name].clone();
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value: SorobanExpr::CastAs {
                            value: Box::new(value),
                            target_type: ty,
                        },
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: walk(then_body, ann),
                    else_body: walk(else_body, ann),
                },
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: walk(a.body, ann),
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: walk(body, ann),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(walk(body, ann)),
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
                    body: walk(body, ann),
                },
                other => other,
            })
            .collect()
    }
    let vec_names: HashSet<String> = ann
        .iter()
        .filter(|(_, t)| t.as_str() == "Vec<Val>")
        .map(|(n, _)| n.clone())
        .collect();
    let stmts = walk(stmts, &ann);
    if vec_names.is_empty() {
        return stmts;
    }
    // The element is a `Val` now: a vec of holes given as one is its first
    // hole (it panics there, before the vec is built), typed `Val` for the
    // methods that take `impl Borrow<T>`.
    fn collapse(e: SorobanExpr, names: &HashSet<String>) -> SorobanExpr {
        let e = map_subexprs(e, &|c| collapse(c, names));
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if is_vec_only_method(&method)
                && local_name(&object).is_some_and(|n| names.contains(&n)) =>
            {
                let args = args
                    .into_iter()
                    .map(|a| match a {
                        SorobanExpr::VecConstruct(mut items)
                            if !items.is_empty()
                                && items.iter().all(SorobanExpr::is_never_rooted) =>
                        {
                            SorobanExpr::CastAs {
                                value: Box::new(items.swap_remove(0)),
                                target_type: "Val".into(),
                            }
                        }
                        a if a.is_never_rooted() => SorobanExpr::CastAs {
                            value: Box::new(a),
                            target_type: "Val".into(),
                        },
                        a => a,
                    })
                    .collect();
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                }
            }
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &|e| collapse(e, &vec_names))
}

/// Every value each name of `stmts` is bound to, or `None` for a name
/// ever assigned or a loop variable.
fn name_bindings<'a>(
    stmts: &'a [SorobanStmt],
    out: &mut HashMap<&'a str, Option<Vec<&'a SorobanExpr>>>,
) {
    for st in stmts {
        match st {
            SorobanStmt::Let { name, value, .. } => {
                if let Some(values) = out.entry(name).or_insert_with(|| Some(Vec::new())) {
                    values.push(value);
                }
            }
            SorobanStmt::Assign { target, .. } => {
                out.insert(target, None);
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                name_bindings(then_body, out);
                name_bindings(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    name_bindings(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => name_bindings(body, out),
            SorobanStmt::For { var, body, .. } => {
                out.insert(var, None);
                name_bindings(body, out);
            }
            _ => {}
        }
    }
}

/// `x == 0` is `!x` and `x == 1` is `x` (`!=` the other way) for a name `x`
/// bound only to `bool`s and never assigned: the wasm compares the host
/// call's `i32`, which the optimizer folds where the `bool` is written in
/// place but not behind a name (E0308; issue #66: soroban-domains'
/// `burn_offer`, whose one `has` is tested on two paths).
pub fn compare_bool_names_as_bools(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let before = stmts.clone();
    let mut bound = HashMap::new();
    name_bindings(&before, &mut bound);
    let bools: HashSet<String> = bound
        .iter()
        .filter(|(_, values)| {
            values.as_ref().is_some_and(|v| {
                !v.is_empty() && v.iter().all(|e| crate::ir::optimizer::is_bool_typed(e))
            })
        })
        .map(|(name, _)| name.to_string())
        .collect();
    if bools.is_empty() {
        return stmts;
    }
    fn rewrite(e: SorobanExpr, bools: &HashSet<String>) -> SorobanExpr {
        let e = map_subexprs(e, &|x| rewrite(x, bools));
        let (a, b, eq) = match &e {
            SorobanExpr::Eq(a, b) => (a, b, true),
            SorobanExpr::Ne(a, b) => (a, b, false),
            _ => return e,
        };
        let one = match b.as_ref() {
            SorobanExpr::I32Literal(0) | SorobanExpr::I64Literal(0) => false,
            SorobanExpr::I32Literal(1) | SorobanExpr::I64Literal(1) => true,
            _ => return e,
        };
        if matches!(a.as_ref(), SorobanExpr::Param(_))
            || !var_name_of(a).is_some_and(|n| bools.contains(&n))
        {
            return e;
        }
        cov_mark::hit!(bool_name_compared_as_bool);
        if eq == one {
            (**a).clone()
        } else {
            SorobanExpr::Not(a.clone())
        }
    }
    map_exprs_in_stmts(stmts, &|e| rewrite(e, &bools))
}

/// A contract call whose address is an integer (a collection's `len()`, an
/// integer literal) lost its address: no integer is a contract, so the lift
/// read the wrong value (issue #239: phoenix-amm's `simulate_reverse_swap`
/// read the pool from a stale local holding `operations.len()`). The address
/// is a hole. So is an integer or `bool` field of a stored struct, read
/// there or through a name every binding of which is one (issue #66:
/// soroban-domains' `set_offer` called `transfer` on `CoreData`'s
/// `min_duration`).
pub fn hole_integer_call_addresses(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    let before = stmts.clone();
    let mut bound = HashMap::new();
    name_bindings(&before, &mut bound);
    let struct_read = |e: &SorobanExpr| -> Option<String> {
        match e {
            SorobanExpr::CastAs { value, target_type }
                if matches!(value.as_ref(), SorobanExpr::StorageGet { .. }) =>
            {
                Some(target_type.clone())
            }
            _ => None,
        }
    };
    // The struct a name holds: the one every binding of it reads.
    let struct_of = |e: &SorobanExpr| -> Option<String> {
        if let Some(ty) = struct_read(e) {
            return Some(ty);
        }
        let name = var_name_of(e).filter(|_| !matches!(e, SorobanExpr::Param(_)))?;
        let values = bound.get(name.as_str())?.as_ref()?;
        let ty = struct_read(values.first()?)?;
        values
            .iter()
            .all(|v| struct_read(v).as_ref() == Some(&ty))
            .then_some(ty)
    };
    let number_field = |e: &SorobanExpr| -> bool {
        // A value the contract decodes as a number is one.
        let e = match e {
            SorobanExpr::ValConvert { target_type, .. }
                if matches!(
                    target_type.as_str(),
                    "bool" | "u32" | "i32" | "u64" | "i64" | "u128" | "i128"
                ) =>
            {
                return true;
            }
            SorobanExpr::ValConvert { value, .. } => value.as_ref(),
            e => e,
        };
        let SorobanExpr::FieldAccess { object, field } = e else {
            return false;
        };
        struct_of(object)
            .and_then(|ty| registry.structs.get(&ty))
            .is_some_and(|s| {
                s.fields.iter().any(|f| {
                    f.name.to_utf8_string().ok().as_deref() == Some(field.as_str())
                        && matches!(
                            f.type_,
                            ScSpecTypeDef::Bool
                                | ScSpecTypeDef::U32
                                | ScSpecTypeDef::I32
                                | ScSpecTypeDef::U64
                                | ScSpecTypeDef::I64
                                | ScSpecTypeDef::U128
                                | ScSpecTypeDef::I128
                        )
                })
            })
    };
    let numbers: HashSet<String> = bound
        .iter()
        .filter(|(_, values)| {
            values
                .as_ref()
                .is_some_and(|v| !v.is_empty() && v.iter().all(|e| number_field(e)))
        })
        .map(|(name, _)| name.to_string())
        .collect();
    let integer = |e: &SorobanExpr| -> bool {
        match e {
            SorobanExpr::MethodCall { method, args, .. } => method == "len" && args.is_empty(),
            SorobanExpr::I32Literal(_)
            | SorobanExpr::I64Literal(_)
            | SorobanExpr::U32Literal(_)
            | SorobanExpr::U64Literal(_) => true,
            e => {
                number_field(e)
                    || !matches!(e, SorobanExpr::Param(_))
                        && var_name_of(e).is_some_and(|n| numbers.contains(&n))
            }
        }
    };
    fn rewrite(e: SorobanExpr, integer: &dyn Fn(&SorobanExpr) -> bool) -> SorobanExpr {
        let e = map_subexprs(e, &|x| rewrite(x, integer));
        match e {
            SorobanExpr::InvokeContract {
                address,
                function,
                args,
                return_type,
                site,
            } if integer(&address) => {
                cov_mark::hit!(integer_call_address_holed);
                SorobanExpr::InvokeContract {
                    address: Box::new(SorobanExpr::UnknownVal),
                    function,
                    args,
                    return_type,
                    site,
                }
            }
            e => e,
        }
    }
    map_exprs_in_stmts(stmts, &|e| rewrite(e, &integer))
}

/// A hole searched for in a local bound once to a read typed `Vec<T>` is
/// typed `T`, as one searched for in the read itself is at codegen (issue
/// #66: reflector's `add_assets` tests `assets.first_index_of(todo!())
/// .is_none()`, where the SDK's `impl Borrow<Asset>` leaves the bare hole to
/// fall back to `()`, E0277).
pub fn type_holes_searched_in_typed_vec_locals(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn vec_element(e: &SorobanExpr) -> Option<String> {
        let e = match e {
            SorobanExpr::MethodCall { object, method, .. }
                if matches!(method.as_str(), "unwrap" | "unwrap_or" | "unwrap_or_else") =>
            {
                object.as_ref()
            }
            e => e,
        };
        let SorobanExpr::CastAs { value, target_type } = e else {
            return None;
        };
        if !matches!(value.as_ref(), SorobanExpr::StorageGet { .. }) {
            return None;
        }
        let t = target_type.replace(' ', "");
        let elem = t
            .strip_prefix("Option<")
            .and_then(|r| r.strip_suffix('>'))
            .unwrap_or(&t);
        let elem = elem.strip_prefix("Vec<")?.strip_suffix('>')?;
        (!elem.is_empty() && elem != "_").then(|| elem.to_string())
    }
    fn collect(stmts: &[SorobanStmt], out: &mut HashMap<String, Option<String>>) {
        for s in stmts {
            match s {
                SorobanStmt::Let { name, value, .. } => {
                    // Bound twice: which binding a use reads is not known.
                    let t = vec_element(value);
                    out.entry(name.clone())
                        .and_modify(|v| *v = None)
                        .or_insert(t);
                }
                SorobanStmt::Assign { target, .. } => {
                    out.insert(target.clone(), None);
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect(then_body, out);
                    collect(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => collect(body, out),
                _ => {}
            }
        }
    }
    let mut bound = HashMap::new();
    collect(&stmts, &mut bound);
    let typed: HashMap<String, String> = bound
        .into_iter()
        .filter_map(|(n, t)| Some((n, t?)))
        .collect();
    if typed.is_empty() {
        return stmts;
    }
    let rewrite = |e: SorobanExpr| -> SorobanExpr {
        fn go(e: SorobanExpr, typed: &HashMap<String, String>) -> SorobanExpr {
            let e = map_subexprs(e, &|x| go(x, typed));
            match e {
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } if matches!(
                    method.as_str(),
                    "first_index_of" | "last_index_of" | "contains" | "binary_search"
                ) && matches!(args.as_slice(), [a] if a.is_never_rooted())
                    && local_name(&object).is_some_and(|n| typed.contains_key(&n)) =>
                {
                    cov_mark::hit!(hole_searched_in_typed_vec_local_typed);
                    let elem = local_name(&object)
                        .and_then(|n| typed.get(&n).cloned())
                        .unwrap_or_default();
                    SorobanExpr::MethodCall {
                        object,
                        method,
                        args: args
                            .into_iter()
                            .map(|a| SorobanExpr::CastAs {
                                value: Box::new(a),
                                target_type: elem.clone(),
                            })
                            .collect(),
                    }
                }
                e => e,
            }
        }
        go(e, &typed)
    };
    map_exprs_in_stmts(stmts, &rewrite)
}

/// A `bool` field of a spec struct given the integer `0` or `1`: the byte
/// rustc stores for `false` / `true` (issue #66: fxdao's `clone_pool` builds
/// its `Pool` with `active` stored as the byte `0`). Rendered as an integer
/// it does not compile. An integer given to a field that holds no number is
/// something else's (aqua's `total_liquidity: 12`, a `U256`, is a `Val` tag):
/// the field is a hole.
pub fn type_bool_struct_fields(
    stmts: Vec<SorobanStmt>,
    registry: &TypeRegistry,
) -> Vec<SorobanStmt> {
    let rewrite = |e: SorobanExpr| -> SorobanExpr {
        fn go(e: SorobanExpr, registry: &TypeRegistry) -> SorobanExpr {
            let e = map_subexprs(e, &|x| go(x, registry));
            let SorobanExpr::StructConstruct { type_name, fields } = e else {
                return e;
            };
            let Some(spec) = registry.get_struct(&type_name) else {
                return SorobanExpr::StructConstruct { type_name, fields };
            };
            let fields = fields
                .into_iter()
                .map(|(name, value)| {
                    let is_bool = spec.fields.iter().any(|f| {
                        f.name.to_utf8_string().ok().as_deref() == Some(name.as_str())
                            && matches!(f.type_, ScSpecTypeDef::Bool)
                    });
                    let object = spec.fields.iter().any(|f| {
                        f.name.to_utf8_string().ok().as_deref() == Some(name.as_str())
                            && matches!(
                                f.type_,
                                ScSpecTypeDef::Address
                                    | ScSpecTypeDef::String
                                    | ScSpecTypeDef::Symbol
                                    | ScSpecTypeDef::Bytes
                                    | ScSpecTypeDef::BytesN(_)
                                    | ScSpecTypeDef::Vec(_)
                                    | ScSpecTypeDef::Map(_)
                                    | ScSpecTypeDef::U256
                                    | ScSpecTypeDef::I256
                            )
                    });
                    let integer = matches!(
                        value,
                        SorobanExpr::I32Literal(_)
                            | SorobanExpr::I64Literal(_)
                            | SorobanExpr::U32Literal(_)
                            | SorobanExpr::U64Literal(_)
                            | SorobanExpr::I128Literal(_)
                            | SorobanExpr::U128Literal(_)
                    );
                    // A field of an integer enum: the value names its case
                    // (issue #66: aqua's `pool_type: 3`).
                    let case = spec
                        .fields
                        .iter()
                        .find(|f| f.name.to_utf8_string().ok().as_deref() == Some(name.as_str()))
                        .and_then(|f| match &f.type_ {
                            ScSpecTypeDef::Udt(u) => u.name.to_utf8_string().ok(),
                            _ => None,
                        })
                        .and_then(|ty| {
                            let v = match &value {
                                SorobanExpr::I32Literal(v) => u32::try_from(*v).ok()?,
                                SorobanExpr::U32Literal(v) => *v,
                                _ => return None,
                            };
                            let case = registry
                                .get_enum(&ty)?
                                .cases
                                .iter()
                                .find(|c| c.value == v)?;
                            Some(SorobanExpr::EnumConstruct {
                                type_name: ty,
                                variant: case.name.to_utf8_string().ok()?,
                                fields: Vec::new(),
                            })
                        });
                    if let Some(case) = case {
                        cov_mark::hit!(enum_struct_field_named);
                        return (name, case);
                    }
                    if object && integer {
                        cov_mark::hit!(integer_in_an_object_field_holed);
                        return (name, SorobanExpr::UnknownVal);
                    }
                    let bit = match &value {
                        SorobanExpr::I32Literal(v @ (0 | 1)) => Some(*v == 1),
                        SorobanExpr::I64Literal(v @ (0 | 1)) => Some(*v == 1),
                        SorobanExpr::U32Literal(v @ (0 | 1)) => Some(*v == 1),
                        SorobanExpr::U64Literal(v @ (0 | 1)) => Some(*v == 1),
                        _ => None,
                    };
                    match bit {
                        Some(b) if is_bool => {
                            cov_mark::hit!(bool_struct_field_typed);
                            (name, SorobanExpr::BoolLiteral(b))
                        }
                        _ => (name, value),
                    }
                })
                .collect();
            SorobanExpr::StructConstruct { type_name, fields }
        }
        go(e, registry)
    };
    map_exprs_in_stmts(stmts, &rewrite)
}

#[cfg(test)]
mod bool_struct_field_tests {
    use super::*;

    #[test]
    fn a_length_tested_as_a_condition_is_tested_nonzero() {
        let len = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(3)),
            method: "len".into(),
            args: vec![],
        };
        let iff = |c| SorobanStmt::If {
            condition: c,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let out =
            integer_flag_conditions(vec![iff(len.clone()), iff(SorobanExpr::Not(Box::new(len)))]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::If {
                    condition: SorobanExpr::Ne(..),
                    ..
                }
            ),
            "{out:?}"
        );
        assert!(
            matches!(
                &out[1],
                SorobanStmt::If {
                    condition: SorobanExpr::Eq(..),
                    ..
                }
            ),
            "{out:?}"
        );
    }

    #[test]
    fn a_hole_searched_in_a_typed_vec_local_is_typed() {
        cov_mark::check!(hole_searched_in_typed_vec_local_typed);
        let read = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::CastAs {
                value: Box::new(SorobanExpr::StorageGet {
                    storage_type: StorageType::Instance,
                    key: Box::new(SorobanExpr::SymbolLiteral("assets".into())),
                    unwrap: false,
                    on_missing: None,
                }),
                target_type: "Vec<Asset>".into(),
            }),
            method: "unwrap_or".into(),
            args: vec![SorobanExpr::CollectionNew("Vec".into())],
        };
        let search = |arg| SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(7)),
            method: "first_index_of".into(),
            args: vec![arg],
        };
        let body = vec![
            SorobanStmt::Let {
                name: "var_7".into(),
                mutable: false,
                value: read,
            },
            SorobanStmt::Expr(search(SorobanExpr::UnknownVal)),
            SorobanStmt::Expr(search(SorobanExpr::Param("a".into()))),
        ];
        let out = type_holes_searched_in_typed_vec_locals(body);
        let arg = |s: &SorobanStmt| match s {
            SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) => args[0].clone(),
            other => panic!("{other:?}"),
        };
        assert!(
            matches!(&arg(&out[1]), SorobanExpr::CastAs { target_type, .. } if target_type == "Asset"),
            "{out:?}"
        );
        // Not a hole: left alone.
        assert!(matches!(arg(&out[2]), SorobanExpr::Param(_)), "{out:?}");
    }

    #[test]
    fn a_bool_field_given_a_byte_is_a_bool() {
        cov_mark::check!(bool_struct_field_typed);
        let pool = stellar_xdr::ScSpecUdtStructV0 {
            doc: Default::default(),
            lib: Default::default(),
            name: "Pool".try_into().unwrap(),
            fields: vec![
                stellar_xdr::ScSpecUdtStructFieldV0 {
                    doc: Default::default(),
                    name: "active".try_into().unwrap(),
                    type_: ScSpecTypeDef::Bool,
                },
                stellar_xdr::ScSpecUdtStructFieldV0 {
                    doc: Default::default(),
                    name: "factor".try_into().unwrap(),
                    type_: ScSpecTypeDef::U32,
                },
            ]
            .try_into()
            .unwrap(),
        };
        let registry = TypeRegistry {
            functions: Default::default(),
            structs: [("Pool".to_string(), pool)].into_iter().collect(),
            unions: Default::default(),
            enums: Default::default(),
            error_enums: Default::default(),
            events: Default::default(),
            meta: Vec::new(),
            spec_entries: Vec::new(),
            synthetic_structs: Default::default(),
        };
        let body = vec![SorobanStmt::Expr(SorobanExpr::StructConstruct {
            type_name: "Pool".into(),
            fields: vec![
                ("active".into(), SorobanExpr::I32Literal(0)),
                ("factor".into(), SorobanExpr::I32Literal(1)),
            ],
        })];
        let out = type_bool_struct_fields(body, &registry);
        let [SorobanStmt::Expr(SorobanExpr::StructConstruct { fields, .. })] = out.as_slice()
        else {
            panic!("{out:?}");
        };
        assert!(
            matches!(fields[0].1, SorobanExpr::BoolLiteral(false)),
            "{fields:?}"
        );
        // Not a bool field: left alone.
        assert!(
            matches!(fields[1].1, SorobanExpr::I32Literal(1)),
            "{fields:?}"
        );
    }
}

/// An untyped contract call whose result is the address of the very next
/// call: `let q = invoke::<Val>(..); <invoke>(&q, ..)`, or the same with
/// `q` copied into `v` as the whole body of an `if` right before
/// `<invoke>(&v, ..)` (issue #66: phoenix-amm's `swap` calls the pool its
/// factory's `query_for_pool_by_token_pair` returned). Every path from the
/// result reaches the call, and the host traps calling anything but an
/// address, so the call returns an `Address`: typing it so traps on the
/// same states. Rust needs it to (E0308, `&Val` for `&Address`).
pub fn type_called_addresses(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn call_on(stmt: &SorobanStmt) -> Option<String> {
        let e = match stmt {
            SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => e,
            SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => value,
            _ => return None,
        };
        let e = match e {
            SorobanExpr::CastAs { value, .. } => value.as_ref(),
            e => e,
        };
        match e {
            SorobanExpr::InvokeContract { address, .. }
            | SorobanExpr::TryInvokeContract { address, .. } => match address.as_ref() {
                SorobanExpr::NamedLocal(n) => Some(n.clone()),
                SorobanExpr::Local(i) => Some(format!("var_{i}")),
                _ => None,
            },
            _ => None,
        }
    }
    fn type_let(stmt: &mut SorobanStmt, want: &str) -> bool {
        if let SorobanStmt::Let {
            name,
            value: SorobanExpr::InvokeContract { return_type, .. },
            ..
        } = stmt
            && name == want
            && crate::pipeline::is_raw_val_type(return_type)
        {
            cov_mark::hit!(called_address_typed);
            *return_type = Some("Address".into());
            return true;
        }
        false
    }
    fn walk(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
        for i in 0..stmts.len().saturating_sub(1) {
            let Some(target) = call_on(&stmts[i + 1]) else {
                continue;
            };
            match &mut stmts[i] {
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } if else_body.is_empty() && then_body.len() == 2 => {
                    let copied = match &then_body[1] {
                        SorobanStmt::Assign {
                            target: v,
                            value: SorobanExpr::NamedLocal(q),
                        } if *v == target => q.clone(),
                        _ => continue,
                    };
                    type_let(&mut then_body[0], &copied);
                }
                stmt => {
                    type_let(stmt, &target);
                }
            }
        }
        stmts
            .into_iter()
            .map(|stmt| match stmt {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => SorobanStmt::If {
                    condition,
                    then_body: walk(then_body),
                    else_body: walk(else_body),
                },
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: walk(a.body),
                        })
                        .collect(),
                },
                SorobanStmt::Loop { body } => SorobanStmt::Loop { body: walk(body) },
                SorobanStmt::Block(body) => SorobanStmt::Block(walk(body)),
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
                    body: walk(body),
                },
                other => other,
            })
            .collect()
    }
    walk(stmts)
}

/// `let x = get(&k);` inside `if has(&k) { .. }` (or `if exists`, with
/// `let exists = has(&k)`), where every use of `x` reads a field: the read
/// is `Some` there, and a field is read off the value, so the read is
/// `get(&k).unwrap()` (issue #66: blend-emitter's `get_queued_swap`, whose
/// twin `cancel_swap_backstop` already lifts with the unwrap). Rust has no
/// field on the `Option` (E0609). A removal of a key ends what its `has`
/// proved for the rest of that block.
pub fn unwrap_present_field_read_gets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    type Guard = (StorageType, SorobanExpr);
    fn count(
        e: &SorobanExpr,
        total: &mut HashMap<String, usize>,
        field: &mut HashMap<String, usize>,
    ) {
        match e {
            SorobanExpr::FieldAccess { object, .. } => {
                if let SorobanExpr::NamedLocal(n) = object.as_ref() {
                    *field.entry(n.clone()).or_default() += 1;
                    *total.entry(n.clone()).or_default() += 1;
                    return;
                }
            }
            SorobanExpr::NamedLocal(n) => *total.entry(n.clone()).or_default() += 1,
            _ => {}
        }
        for_each_subexpr(e, &mut |c| count(c, total, field));
    }
    fn guard_of(cond: &SorobanExpr, lets: &HashMap<String, SorobanExpr>) -> Option<Guard> {
        match cond {
            SorobanExpr::StorageHas { storage_type, key } => Some((*storage_type, (**key).clone())),
            SorobanExpr::NamedLocal(n) => match lets.get(n)? {
                SorobanExpr::StorageHas { storage_type, key } => {
                    Some((*storage_type, (**key).clone()))
                }
                _ => None,
            },
            _ => None,
        }
    }
    fn removes(stmt: &SorobanStmt) -> bool {
        let mut found = false;
        let body = std::slice::from_ref(stmt);
        for_each_expr_in_stmts(body, &mut |e| {
            fn walk(e: &SorobanExpr, found: &mut bool) {
                if matches!(e, SorobanExpr::StorageRemove { .. }) {
                    *found = true;
                }
                for_each_subexpr(e, &mut |c| walk(c, found));
            }
            walk(e, &mut found);
        });
        found
    }
    fn unwrapped(value: &SorobanExpr, guards: &[Guard]) -> Option<SorobanExpr> {
        match value {
            SorobanExpr::StorageGet {
                storage_type,
                key,
                unwrap: false,
                on_missing: None,
            } if guards
                .iter()
                .any(|(st, k)| st == storage_type && k == key.as_ref()) =>
            {
                Some(SorobanExpr::StorageGet {
                    storage_type: *storage_type,
                    key: key.clone(),
                    unwrap: true,
                    on_missing: None,
                })
            }
            SorobanExpr::CastAs { value, target_type } => Some(SorobanExpr::CastAs {
                value: Box::new(unwrapped(value, guards)?),
                target_type: target_type.clone(),
            }),
            _ => None,
        }
    }
    struct Ctx<'a> {
        lets: &'a HashMap<String, SorobanExpr>,
        total: &'a HashMap<String, usize>,
        field: &'a HashMap<String, usize>,
    }
    fn walk(stmts: Vec<SorobanStmt>, guards: &[Guard], cx: &Ctx) -> Vec<SorobanStmt> {
        let mut guards = guards.to_vec();
        let mut out = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            if removes(&stmt) {
                guards.clear();
            }
            out.push(match stmt {
                SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } => {
                    let all_fields = cx
                        .total
                        .get(&name)
                        .is_some_and(|t| *t > 0 && cx.field.get(&name) == Some(t))
                        && cx.lets.contains_key(&name);
                    match unwrapped(&value, &guards).filter(|_| all_fields) {
                        Some(value) => {
                            cov_mark::hit!(present_field_read_get_unwrapped);
                            SorobanStmt::Let {
                                name,
                                mutable,
                                value,
                            }
                        }
                        None => SorobanStmt::Let {
                            name,
                            mutable,
                            value,
                        },
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    let mut inner = guards.clone();
                    inner.extend(guard_of(&condition, cx.lets));
                    SorobanStmt::If {
                        condition,
                        then_body: walk(then_body, &inner, cx),
                        else_body: walk(else_body, &guards, cx),
                    }
                }
                SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: walk(a.body, &guards, cx),
                        })
                        .collect(),
                },
                SorobanStmt::Block(body) => SorobanStmt::Block(walk(body, &guards, cx)),
                // A loop body runs again after its own removals: no guard
                // from outside is carried in.
                SorobanStmt::Loop { body } => SorobanStmt::Loop {
                    body: walk(body, &[], cx),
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
                    body: walk(body, &[], cx),
                },
                other => other,
            });
        }
        out
    }
    let lets = super::stored_types::single_lets(&stmts);
    let (mut total, mut field) = (HashMap::new(), HashMap::new());
    for_each_expr_in_stmts(&stmts, &mut |e| count(e, &mut total, &mut field));
    let cx = Ctx {
        lets: &lets,
        total: &total,
        field: &field,
    };
    walk(stmts, &[], &cx)
}

/// Arithmetic on a `bool` literal: the lift typed an integer it lost as
/// `false`/`true` (issue #66: reflector's `false - resolution * records <
/// false`, aqua-amm's `false + false`). Rust has no arithmetic on `bool`
/// (E0369), and which integer it was is not known, so the arithmetic is a
/// hole.
pub fn hole_bool_arithmetic(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn is_bool(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::BoolLiteral(_))
    }
    fn rewrite(e: SorobanExpr) -> SorobanExpr {
        match e {
            SorobanExpr::Add(a, b)
            | SorobanExpr::Sub(a, b)
            | SorobanExpr::Mul(a, b)
            | SorobanExpr::Div(a, b)
            | SorobanExpr::Rem(a, b)
                if is_bool(&a) || is_bool(&b) =>
            {
                cov_mark::hit!(bool_arithmetic_holed);
                SorobanExpr::UnknownVal
            }
            other => map_subexprs(other, &rewrite),
        }
    }
    map_exprs_in_stmts(stmts, &rewrite)
}

/// `let n = arg.len();` where `arg` is a parameter of a contract type and
/// nothing reads `n`: the SDK's decode of an enum argument reads the length
/// of its encoding (issue #66: reflector's `set_fee_config`), which the
/// typed argument already did. The SDK type has no `len()` (E0599), and the
/// unread length has no effect, so the binding goes.
pub fn drop_unread_contract_type_lengths(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    let mut read = HashSet::new();
    for_each_expr_in_stmts(&stmts, &mut |e| visit_expr_names(e, &mut read));
    fn walk(
        stmts: Vec<SorobanStmt>,
        params: &[FnParam],
        read: &HashSet<String>,
    ) -> Vec<SorobanStmt> {
        let go = |b: Vec<SorobanStmt>| walk(b, params, read);
        stmts
            .into_iter()
            .filter_map(|stmt| match stmt {
                SorobanStmt::Let {
                    ref name,
                    value:
                        SorobanExpr::MethodCall {
                            ref object,
                            ref method,
                            ref args,
                        },
                    ..
                } if method == "len"
                    && args.is_empty()
                    && !read.contains(name)
                    && matches!(object.as_ref(), SorobanExpr::Param(p)
                        if params.iter().any(|fp| fp.name == *p
                            && matches!(fp.type_def, ScSpecTypeDef::Udt(_)))) =>
                {
                    cov_mark::hit!(unread_contract_type_length_dropped);
                    None
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => Some(SorobanStmt::If {
                    condition,
                    then_body: go(then_body),
                    else_body: go(else_body),
                }),
                SorobanStmt::Match { scrutinee, arms } => Some(SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|a| MatchArm {
                            pattern: a.pattern,
                            body: go(a.body),
                        })
                        .collect(),
                }),
                SorobanStmt::Loop { body } => Some(SorobanStmt::Loop { body: go(body) }),
                SorobanStmt::Block(body) => Some(SorobanStmt::Block(go(body))),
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
                    body: go(body),
                }),
                other => Some(other),
            })
            .collect()
    }
    walk(stmts, params, &read)
}

/// A `Val` tag check the earlier passes could not prove redundant, nor
/// recognize as a trap to drop, still reads `x.get_tag() == Tag::Name`:
/// neither `get_tag()` nor `Tag` is public SDK surface, so it can never
/// compile (E0433, and E0599 when `x` is itself a hole). Which way the check
/// goes is what the lift did not recover, so the comparison is a hole and
/// both paths it chooses between are kept (issue #66: soroswap's
/// `create_pair`, aqua-amm, blend-backstop).
pub fn hole_val_tag_comparisons(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn is_tag(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::ValTag(_) | SorobanExpr::ValTagName(_))
    }
    fn rewrite(e: SorobanExpr) -> SorobanExpr {
        match e {
            SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b) if is_tag(&a) || is_tag(&b) => {
                cov_mark::hit!(val_tag_comparison_holed);
                SorobanExpr::UnknownVal
            }
            other => match map_subexprs(other, &rewrite) {
                // `!todo!()` does not compile; the negated hole is a hole.
                SorobanExpr::Not(inner) if matches!(*inner, SorobanExpr::UnknownVal) => {
                    SorobanExpr::UnknownVal
                }
                other => other,
            },
        }
    }
    map_exprs_in_stmts(stmts, &rewrite)
}

/// A comparison of two integers of proven, different types cannot be what
/// the contract computed: a `u128` and a `u32` are different values to the
/// host, and Rust compares neither (E0308/E0277). One operand is a value
/// the lift lost (issue #66: aqua-rewards' `swap_strict_receive` compares
/// its `ReserveA` read, a `u128`, with the `u32` indices `in_idx` and
/// `out_idx`). The comparison is a hole; the code it guards is kept.
///
/// A type is proven only for a parameter the body never rebinds (its spec
/// type), a local bound once to a typed storage read, or such a read
/// itself. An untyped operand, a literal, or arithmetic is never judged.
pub fn hole_cross_width_comparisons(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    fn int_name(t: &ScSpecTypeDef) -> Option<&'static str> {
        Some(match t {
            ScSpecTypeDef::U32 => "u32",
            ScSpecTypeDef::I32 => "i32",
            ScSpecTypeDef::U64 => "u64",
            ScSpecTypeDef::I64 => "i64",
            ScSpecTypeDef::U128 => "u128",
            ScSpecTypeDef::I128 => "i128",
            _ => return None,
        })
    }
    fn read_int(e: &SorobanExpr) -> Option<String> {
        let SorobanExpr::CastAs { value, target_type } = e else {
            return None;
        };
        if !matches!(value.as_ref(), SorobanExpr::StorageGet { .. }) {
            return None;
        }
        let t: String = target_type.chars().filter(|c| !c.is_whitespace()).collect();
        matches!(t.as_str(), "u32" | "i32" | "u64" | "i64" | "u128" | "i128").then_some(t)
    }
    fn rebound(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
        for s in stmts {
            match s {
                SorobanStmt::Let { name, .. } => {
                    out.insert(name.clone());
                }
                SorobanStmt::Assign { target, .. } => {
                    out.insert(target.clone());
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    rebound(then_body, out);
                    rebound(else_body, out);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        rebound(&a.body, out);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => rebound(body, out),
                _ => {}
            }
        }
    }
    let mut rebinds = HashSet::new();
    rebound(&stmts, &mut rebinds);
    let mut types: HashMap<String, String> = params
        .iter()
        .filter(|p| !rebinds.contains(&p.name))
        .filter_map(|p| Some((p.name.clone(), int_name(&p.type_def)?.to_string())))
        .collect();
    for (name, value) in crate::ir::stored_types::single_lets(&stmts) {
        if params.iter().any(|p| p.name == name) {
            continue;
        }
        if let Some(t) = read_int(&value) {
            types.insert(name, t);
        }
    }
    let type_of = |e: &SorobanExpr| -> Option<String> {
        match e {
            SorobanExpr::Param(n) | SorobanExpr::NamedLocal(n) => types.get(n).cloned(),
            SorobanExpr::Local(i) => types.get(&format!("var_{i}")).cloned(),
            other => read_int(other),
        }
    };
    fn rewrite(e: SorobanExpr, type_of: &dyn Fn(&SorobanExpr) -> Option<String>) -> SorobanExpr {
        match &e {
            SorobanExpr::Eq(a, b)
            | SorobanExpr::Ne(a, b)
            | SorobanExpr::Lt(a, b)
            | SorobanExpr::Le(a, b)
            | SorobanExpr::Gt(a, b)
            | SorobanExpr::Ge(a, b)
                if matches!((type_of(a), type_of(b)), (Some(x), Some(y)) if x != y) =>
            {
                cov_mark::hit!(cross_width_comparison_holed);
                SorobanExpr::UnknownVal
            }
            // A contract call's untyped result is a `Val`, which Rust does
            // not compare at all (E0369): `invoke::<Val>(..) != 2` tests the
            // raw Void payload, a check the lift did not recover.
            SorobanExpr::Eq(a, b)
            | SorobanExpr::Ne(a, b)
            | SorobanExpr::Lt(a, b)
            | SorobanExpr::Le(a, b)
            | SorobanExpr::Gt(a, b)
            | SorobanExpr::Ge(a, b)
                if is_raw_val_invoke(a) || is_raw_val_invoke(b) =>
            {
                cov_mark::hit!(raw_val_comparison_holed);
                SorobanExpr::UnknownVal
            }
            _ => map_subexprs(e, &|c| rewrite(c, type_of)),
        }
    }
    map_exprs_in_stmts(stmts, &|e| rewrite(e, &type_of))
}

/// A local bound to a length (`let mut len = calls.len();`, a `u32`) and
/// later assigned a value the function declares as no integer at all (a
/// `Val`, an `Address`, a tuple, ..) holds the wrong value: the lift wrote
/// one wasm local's two uses into one name (issue #73: arb-bot's `yeet`
/// stores a call tuple's `Val` field into the loop's `len`). The value is a
/// hole. A value of another integer width is left alone: that may be the
/// lift's typing, not a wrong value.
pub fn hole_non_integer_length_writes(
    stmts: Vec<SorobanStmt>,
    params: &[FnParam],
) -> Vec<SorobanStmt> {
    let params: HashMap<&str, &ScSpecTypeDef> = params
        .iter()
        .map(|p| (p.name.as_str(), &p.type_def))
        .collect();
    let mut lets: HashMap<String, Option<ScSpecTypeDef>> = HashMap::new();
    collect_let_types(&stmts, &params, &mut lets);
    let types = TupleTypes {
        params: &params,
        lets: &lets,
    };
    let mut lengths: HashMap<String, bool> = HashMap::new();
    collect_length_lets(&stmts, &mut lengths);
    let lengths: HashSet<String> = lengths
        .into_iter()
        .filter_map(|(n, once)| once.then_some(n))
        .collect();
    hole_length_writes(stmts, &lengths, &types)
}

/// Locals each `let` binds, `true` for one bound exactly once to a `.len()`.
fn collect_length_lets(stmts: &[SorobanStmt], out: &mut HashMap<String, bool>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                let len = matches!(
                    value,
                    SorobanExpr::MethodCall { method, args, .. }
                        if method == "len" && args.is_empty()
                );
                out.entry(name.clone())
                    .and_modify(|once| *once = false)
                    .or_insert(len);
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_length_lets(then_body, out);
                collect_length_lets(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    collect_length_lets(&a.body, out);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => collect_length_lets(body, out),
            _ => {}
        }
    }
}

fn hole_length_writes(
    stmts: Vec<SorobanStmt>,
    lengths: &HashSet<String>,
    types: &TupleTypes,
) -> Vec<SorobanStmt> {
    let is_integer = |t: &ScSpecTypeDef| {
        matches!(
            t,
            ScSpecTypeDef::U32
                | ScSpecTypeDef::I32
                | ScSpecTypeDef::U64
                | ScSpecTypeDef::I64
                | ScSpecTypeDef::U128
                | ScSpecTypeDef::I128
        )
    };
    let rec = |b: Vec<SorobanStmt>| hole_length_writes(b, lengths, types);
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Assign { target, value }
                if lengths.contains(&target)
                    && types.of(&value).is_some_and(|t| !is_integer(&t)) =>
            {
                cov_mark::hit!(non_integer_length_write_holed);
                SorobanStmt::Assign {
                    target,
                    value: SorobanExpr::UnknownVal,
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
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rec(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: rec(body) },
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
                body: rec(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(rec(body)),
            other => other,
        })
        .collect()
}

struct TupleTypes<'a> {
    params: &'a HashMap<&'a str, &'a ScSpecTypeDef>,
    lets: &'a HashMap<String, Option<ScSpecTypeDef>>,
}

impl TupleTypes<'_> {
    fn of(&self, e: &SorobanExpr) -> Option<ScSpecTypeDef> {
        match e {
            SorobanExpr::Param(n) => self.params.get(n.as_str()).map(|t| (*t).clone()),
            SorobanExpr::Local(_) | SorobanExpr::NamedLocal(_) => {
                self.lets.get(&local_use_name(e)?)?.clone()
            }
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "get_unchecked" && args.len() == 1 => match self.of(object)? {
                ScSpecTypeDef::Vec(v) => Some(*v.element_type),
                ScSpecTypeDef::Tuple(t) => {
                    let i = constant_index(&args[0])?;
                    t.value_types.get(i).cloned()
                }
                _ => None,
            },
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "unwrap" && args.is_empty() => match object.as_ref() {
                SorobanExpr::MethodCall {
                    object,
                    method,
                    args,
                } if method == "get" && args.len() == 1 => match self.of(object)? {
                    ScSpecTypeDef::Vec(v) => Some(*v.element_type),
                    ScSpecTypeDef::Tuple(t) => {
                        t.value_types.get(constant_index(&args[0])?).cloned()
                    }
                    _ => None,
                },
                _ => None,
            },
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if method == "clone" && args.is_empty() => self.of(object),
            SorobanExpr::FieldAccess { object, field } => match self.of(object)? {
                ScSpecTypeDef::Tuple(t) => t.value_types.get(field.parse::<usize>().ok()?).cloned(),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The index a constant element read names.
fn constant_index(e: &SorobanExpr) -> Option<usize> {
    match e {
        SorobanExpr::U32Literal(v) => usize::try_from(*v).ok(),
        SorobanExpr::I32Literal(v) => usize::try_from(*v).ok(),
        SorobanExpr::U64Literal(v) => usize::try_from(*v).ok(),
        SorobanExpr::I64Literal(v) => usize::try_from(*v).ok(),
        _ => None,
    }
}

fn collect_let_types(
    stmts: &[SorobanStmt],
    params: &HashMap<&str, &ScSpecTypeDef>,
    lets: &mut HashMap<String, Option<ScSpecTypeDef>>,
) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                let ty = TupleTypes {
                    params,
                    lets: &*lets,
                }
                .of(value);
                match lets.get(name) {
                    Some(seen) if *seen != ty => {
                        lets.insert(name.clone(), None);
                    }
                    Some(_) => {}
                    None => {
                        lets.insert(name.clone(), ty);
                    }
                }
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_let_types(then_body, params, lets);
                collect_let_types(else_body, params, lets);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    collect_let_types(&a.body, params, lets);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => collect_let_types(body, params, lets),
            _ => {}
        }
    }
}

fn rewrite_tuple_field_reads(e: SorobanExpr, types: &TupleTypes) -> SorobanExpr {
    let e = map_subexprs(e, &|c| rewrite_tuple_field_reads(c, types));
    let target = match &e {
        // `t.get_unchecked(N)`
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "get_unchecked" && args.len() == 1 => {
            tuple_index(object, &args[0], types).map(|i| (object.clone(), i))
        }
        // `t.get(N).unwrap()`: a read the function returns keeps the
        // `Option` form and its `unwrap`.
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "unwrap" && args.is_empty() => match object.as_ref() {
            SorobanExpr::MethodCall {
                object: inner,
                method: get,
                args: index,
            } if get == "get" && index.len() == 1 => {
                tuple_index(inner, &index[0], types).map(|i| (inner.clone(), i))
            }
            _ => None,
        },
        _ => None,
    };
    let Some((object, i)) = target else {
        return e;
    };
    let ty = match types.of(&object) {
        Some(ScSpecTypeDef::Tuple(t)) => t.value_types[i].clone(),
        _ => unreachable!("tuple_index proved a tuple"),
    };
    let field = SorobanExpr::FieldAccess {
        object,
        field: i.to_string(),
    };
    // `get_unchecked` hands back a value of its own. A field of a named
    // tuple is moved out of it instead, and a second read of a field that
    // is not `Copy` would not compile: that read is a clone. A field of a
    // value the expression makes (an element just read) is its own.
    let named = |mut e: &SorobanExpr| loop {
        match e {
            SorobanExpr::FieldAccess { object, .. } => e = object,
            other => {
                break matches!(
                    other,
                    SorobanExpr::Param(_) | SorobanExpr::Local(_) | SorobanExpr::NamedLocal(_)
                );
            }
        }
    };
    if !is_copy_type(&ty)
        && let SorobanExpr::FieldAccess { object, .. } = &field
        && named(object)
    {
        cov_mark::hit!(tuple_field_of_a_named_tuple_cloned);
        SorobanExpr::MethodCall {
            object: Box::new(field),
            method: "clone".to_string(),
            args: Vec::new(),
        }
    } else {
        field
    }
}

/// The field a constant element read of a tuple names, when `object` is
/// known to be a tuple that has it.
fn tuple_index(object: &SorobanExpr, index: &SorobanExpr, types: &TupleTypes) -> Option<usize> {
    let i = constant_index(index)?;
    match types.of(object)? {
        ScSpecTypeDef::Tuple(t) if i < t.value_types.len() => Some(i),
        _ => None,
    }
}

/// Whether the Rust type of a contract value of this spec type is `Copy`.
fn is_copy_type(ty: &ScSpecTypeDef) -> bool {
    matches!(
        ty,
        ScSpecTypeDef::Bool
            | ScSpecTypeDef::Void
            | ScSpecTypeDef::U32
            | ScSpecTypeDef::I32
            | ScSpecTypeDef::U64
            | ScSpecTypeDef::I64
            | ScSpecTypeDef::U128
            | ScSpecTypeDef::I128
            | ScSpecTypeDef::Val
    )
}

/// A `vec.get(i)` / `map.get(k)` read is the host's `vec_get` / `map_get`,
/// which traps where the element is missing: the SDK's `get_unchecked`, not
/// its `Option`-returning `get` (issue #73). Read as the element (a key
/// payload, a field, an argument, an operand), `get` is a type error
/// (`expected Address, found Option<Address>`) and `None` where the
/// contract traps. Each such read becomes `get_unchecked`, bound ones only
/// when no use of the binding is an `Option`: the receiver of an `Option`
/// method, a `match` scrutinee, a comparison with `None` / `Some`, a
/// returned value, or an alias. A read in those positions, or discarded, is
/// left alone.
pub fn unchecked_element_reads(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut option_names = HashSet::new();
    let mut aliases = Vec::new();
    collect_option_uses(&stmts, &mut option_names, &mut aliases);
    tail_value_names(&stmts, &mut option_names);
    // `let b = a;`: what `b` is used as, `a` is too. A copy into a name
    // only read as the element is the element (issue #73: arb-bot's swap
    // call names, copied out of the decoded call tuple).
    let mut changed = true;
    while changed {
        changed = false;
        for (b, a) in &aliases {
            if option_names.contains(b) && option_names.insert(a.clone()) {
                changed = true;
            }
        }
    }
    rewrite_element_reads_stmts(stmts, &option_names)
}

/// Names a body returns as its value into `out`: a tail `Expr`, and the
/// tails of a final `if`, `match` or block, at any depth (PR #160 review).
/// Their type is the function's, which may be the `Option` itself:
/// `let b = a; if c { b } else { None }` returns `b`, so `a` stays `get`.
fn tail_value_names(stmts: &[SorobanStmt], out: &mut HashSet<String>) {
    match stmts.last() {
        Some(SorobanStmt::Expr(tail)) => {
            if let Some(n) = local_use_name(tail) {
                out.insert(n);
            }
        }
        Some(SorobanStmt::If {
            then_body,
            else_body,
            ..
        }) => {
            tail_value_names(then_body, out);
            tail_value_names(else_body, out);
        }
        Some(SorobanStmt::Match { arms, .. }) => {
            for arm in arms {
                tail_value_names(&arm.body, out);
            }
        }
        Some(SorobanStmt::Block(body)) => tail_value_names(body, out),
        _ => {}
    }
}

/// Names used as an `Option` into `out`; each copy `b = a` of one name into
/// another into `aliases` as `(b, a)`.
fn collect_option_uses(
    stmts: &[SorobanStmt],
    out: &mut HashSet<String>,
    aliases: &mut Vec<(String, String)>,
) {
    let name_of = |e: &SorobanExpr, out: &mut HashSet<String>| {
        if let Some(n) = local_use_name(e) {
            out.insert(n);
        }
    };
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e) => collect_option_uses_expr(e, out),
            SorobanStmt::Let { name: b, value, .. } | SorobanStmt::Assign { target: b, value } => {
                if let Some(a) = local_use_name(value) {
                    aliases.push((b.clone(), a));
                }
                collect_option_uses_expr(value, out);
            }
            SorobanStmt::Return(v) => {
                if let Some(v) = v {
                    name_of(v, out);
                    collect_option_uses_expr(v, out);
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                name_of(condition, out);
                collect_option_uses_expr(condition, out);
                collect_option_uses(then_body, out, aliases);
                collect_option_uses(else_body, out, aliases);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                name_of(scrutinee, out);
                collect_option_uses_expr(scrutinee, out);
                for arm in arms {
                    collect_option_uses(&arm.body, out, aliases);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_option_uses(body, out, aliases)
            }
            SorobanStmt::For {
                start, end, body, ..
            } => {
                collect_option_uses_expr(start, out);
                collect_option_uses_expr(end, out);
                collect_option_uses(body, out, aliases);
            }
            SorobanStmt::Comment(_) | SorobanStmt::Break | SorobanStmt::Continue => {}
        }
    }
}

fn collect_option_uses_expr(e: &SorobanExpr, out: &mut HashSet<String>) {
    match e {
        SorobanExpr::MethodCall { object, method, .. }
            if OPTION_METHODS.contains(&method.as_str()) =>
        {
            if let Some(n) = local_use_name(object) {
                out.insert(n);
            }
        }
        SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b) => {
            for (x, y) in [(a, b), (b, a)] {
                if is_option_literal(y)
                    && let Some(n) = local_use_name(x)
                {
                    out.insert(n);
                }
            }
        }
        _ => {}
    }
    for_each_subexpr(e, &mut |c| collect_option_uses_expr(c, out));
}

fn rewrite_element_reads_stmts(
    stmts: Vec<SorobanStmt>,
    option_names: &HashSet<String>,
) -> Vec<SorobanStmt> {
    let rw = |e: SorobanExpr, as_element: bool| rewrite_element_reads(e, as_element);
    stmts
        .into_iter()
        .map(|stmt| match stmt {
            SorobanStmt::Expr(e) => SorobanStmt::Expr(rw(e, false)),
            SorobanStmt::Let {
                name,
                mutable,
                value,
            } => {
                let as_element = !option_names.contains(&name);
                SorobanStmt::Let {
                    name,
                    mutable,
                    value: rw(value, as_element),
                }
            }
            SorobanStmt::Assign { target, value } => {
                let as_element = !option_names.contains(&target);
                SorobanStmt::Assign {
                    target,
                    value: rw(value, as_element),
                }
            }
            SorobanStmt::Return(v) => SorobanStmt::Return(v.map(|v| rw(v, false))),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition: rw(condition, false),
                then_body: rewrite_element_reads_stmts(then_body, option_names),
                else_body: rewrite_element_reads_stmts(else_body, option_names),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee: rw(scrutinee, false),
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: rewrite_element_reads_stmts(a.body, option_names),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: rewrite_element_reads_stmts(body, option_names),
            },
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => SorobanStmt::For {
                var,
                start: rw(start, false),
                end: rw(end, false),
                step,
                body: rewrite_element_reads_stmts(body, option_names),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(rewrite_element_reads_stmts(body, option_names))
            }
            other @ (SorobanStmt::Comment(_) | SorobanStmt::Break | SorobanStmt::Continue) => other,
        })
        .collect()
}

/// `as_element`: `e` is read as the element, not as an `Option`.
fn rewrite_element_reads(e: SorobanExpr, as_element: bool) -> SorobanExpr {
    match e {
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => {
            let object = Box::new(rewrite_element_reads(
                *object,
                !OPTION_METHODS.contains(&method.as_str()),
            ));
            let args: Vec<SorobanExpr> = args
                .into_iter()
                .map(|a| rewrite_element_reads(a, true))
                .collect();
            let method = if as_element && method == "get" && args.len() == 1 {
                "get_unchecked".to_string()
            } else {
                method
            };
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            }
        }
        // Kept as an `Option` against `None` / `Some`.
        SorobanExpr::Eq(a, b) if is_option_literal(&a) || is_option_literal(&b) => SorobanExpr::Eq(
            Box::new(rewrite_element_reads(*a, false)),
            Box::new(rewrite_element_reads(*b, false)),
        ),
        SorobanExpr::Ne(a, b) if is_option_literal(&a) || is_option_literal(&b) => SorobanExpr::Ne(
            Box::new(rewrite_element_reads(*a, false)),
            Box::new(rewrite_element_reads(*b, false)),
        ),
        // Rendered as their operand: what it is read as, the operand is.
        SorobanExpr::SretResult(_) | SorobanExpr::ValConvert { .. } => {
            map_subexprs(e, &|c| rewrite_element_reads(c, as_element))
        }
        other => map_subexprs(other, &|c| rewrite_element_reads(c, true)),
    }
}

/// Collection methods that mutate their receiver in place in the SDK, while
/// the host function under them (`map_put`, `vec_push_back`, `map_del`, …)
/// returns the new collection. The lift writes the host's result as the
/// method call, so `x.set(k, v)` in value position means "`x` after the
/// set". In Rust it is `()` (or, for `remove`, the removed `Option`).
const IN_PLACE_MUTATORS: &[&str] = &[
    "set",
    "push_back",
    "push_front",
    "remove",
    "append",
    "insert",
];

/// A binding a statement changes in place (`m.remove(k);`) is `let mut`
/// (E0596, issue #66: aqua's `remove_pool`).
pub fn mutated_bindings_are_mut(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut changed: HashSet<String> = HashSet::new();
    for_each_stmt(&stmts, &mut |s| {
        if let SorobanStmt::Expr(e) = s
            && is_in_place_mutation(e)
        {
            changed.extend(receiver_name(e));
        }
    });
    if changed.is_empty() {
        return stmts;
    }
    map_bodies(stmts, &|body| {
        body.into_iter()
            .map(|s| match s {
                SorobanStmt::Let {
                    name,
                    mutable: false,
                    value,
                } if changed.contains(&name) => {
                    cov_mark::hit!(mutated_binding_made_mut);
                    SorobanStmt::Let {
                        name,
                        mutable: true,
                        value,
                    }
                }
                s => s,
            })
            .collect()
    })
}

fn is_in_place_mutation(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::MethodCall { object, method, .. }
            if IN_PLACE_MUTATORS.contains(&method.as_str())
                && matches!(object.as_ref(), SorobanExpr::NamedLocal(_) | SorobanExpr::Local(_))
    )
}

fn receiver_name(e: &SorobanExpr) -> Option<String> {
    match e {
        SorobanExpr::MethodCall { object, .. } => match object.as_ref() {
            SorobanExpr::NamedLocal(n) => Some(n.clone()),
            SorobanExpr::Local(i) => Some(format!("var_{i}")),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn expr_any(e: &SorobanExpr, pred: &dyn Fn(&SorobanExpr) -> bool) -> bool {
    if pred(e) {
        return true;
    }
    let found = std::cell::Cell::new(false);
    map_subexprs(e.clone(), &|x| {
        if !found.get() && expr_any(&x, pred) {
            found.set(true);
        }
        x
    });
    found.get()
}

fn names_of(e: &SorobanExpr) -> HashSet<String> {
    let mut out = HashSet::new();
    visit_expr_names(e, &mut out);
    out
}

/// Methods known to leave their receiver as it was. Any other method called
/// on a watched name (`pop_back`, `pop_front`, `set`, `truncate`, a method
/// the lift names that is not listed) counts as a write to it.
const READ_ONLY_METHODS: &[&str] = &[
    "get",
    "get_unchecked",
    "try_get",
    "try_get_unchecked",
    "len",
    "is_empty",
    "contains_key",
    "contains",
    "keys",
    "values",
    "first",
    "last",
    "first_unchecked",
    "last_unchecked",
    "try_first",
    "try_last",
    "first_index_of",
    "last_index_of",
    "binary_search",
    "iter",
    "clone",
    "slice",
    "to_val",
    "into_val",
    "to_xdr",
    "to_string",
    "require_auth",
    "require_auth_for_args",
    // Integer and `Option`/`Result` methods, which take their receiver by
    // value (the lifter writes checked arithmetic as `checked_add`, ...).
    "checked_add",
    "checked_sub",
    "checked_mul",
    "checked_div",
    "checked_rem",
    "checked_pow",
    "checked_neg",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "pow",
    "abs",
    "min",
    "max",
    "unwrap",
    "unwrap_or",
    "unwrap_or_default",
    "expect",
    "is_some",
    "is_none",
    "is_ok",
    "is_err",
    "ok",
    "ok_or",
];

/// Does any statement bind, assign or change one of `names`? A method call
/// on one of them is a change unless the method is known to only read.
fn stmts_write_any(stmts: &[SorobanStmt], names: &HashSet<String>) -> bool {
    let mutates = |e: &SorobanExpr| {
        expr_any(e, &|x| {
            matches!(x, SorobanExpr::MethodCall { method, .. }
                if !READ_ONLY_METHODS.contains(&method.as_str()))
                && receiver_name(x).is_some_and(|n| names.contains(&n))
        })
    };
    stmts.iter().any(|s| match s {
        SorobanStmt::Let { name, value, .. }
        | SorobanStmt::Assign {
            target: name,
            value,
        } => names.contains(name) || mutates(value),
        SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => mutates(e),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            mutates(condition)
                || stmts_write_any(then_body, names)
                || stmts_write_any(else_body, names)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            mutates(scrutinee) || arms.iter().any(|a| stmts_write_any(&a.body, names))
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => stmts_write_any(body, names),
        SorobanStmt::For {
            var,
            start,
            end,
            body,
            ..
        } => names.contains(var) || mutates(start) || mutates(end) || stmts_write_any(body, names),
        SorobanStmt::Return(None)
        | SorobanStmt::Comment(_)
        | SorobanStmt::Break
        | SorobanStmt::Continue => false,
    })
}

/// The in-place mutations a statement uses as values, outside any operand
/// that is evaluated only on some paths (`&&`, `||`, a `select`).
fn unconditional_mutation_values(e: &SorobanExpr, out: &mut Vec<SorobanExpr>) {
    if is_in_place_mutation(e) {
        if !out.contains(e) {
            out.push(e.clone());
        }
        return;
    }
    if matches!(
        e,
        SorobanExpr::And(..) | SorobanExpr::Or(..) | SorobanExpr::Select { .. }
    ) {
        return;
    }
    let found = std::cell::RefCell::new(Vec::new());
    map_subexprs(e.clone(), &|x| {
        unconditional_mutation_values(&x, &mut found.borrow_mut());
        x
    });
    for x in found.into_inner() {
        if !out.contains(&x) {
            out.push(x);
        }
    }
}

fn replace_expr(e: SorobanExpr, from: &SorobanExpr, to: &SorobanExpr) -> SorobanExpr {
    if &e == from {
        return to.clone();
    }
    map_subexprs(e, &|x| replace_expr(x, from, to))
}

fn replace_in_stmt(s: SorobanStmt, from: &SorobanExpr, to: &SorobanExpr) -> SorobanStmt {
    match s {
        SorobanStmt::Expr(e) => SorobanStmt::Expr(replace_expr(e, from, to)),
        SorobanStmt::Return(Some(e)) => SorobanStmt::Return(Some(replace_expr(e, from, to))),
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => SorobanStmt::Let {
            name,
            mutable,
            value: replace_expr(value, from, to),
        },
        SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
            target,
            value: replace_expr(value, from, to),
        },
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition: replace_expr(condition, from, to),
            then_body,
            else_body,
        },
        other => other,
    }
}

/// The value expressions of a statement itself (not of the bodies it holds).
fn stmt_own_exprs(s: &SorobanStmt) -> Vec<&SorobanExpr> {
    match s {
        SorobanStmt::Expr(e)
        | SorobanStmt::Return(Some(e))
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. } => vec![e],
        SorobanStmt::If { condition, .. } => vec![condition],
        _ => vec![],
    }
}

/// A collection mutated in place and used as a value in the same breath
/// (issue #80). The host's `map_put(m, k, v)` returns the new map and the
/// SDK's `m.set(k, v)` stores it back into `m`; the lift renders the host
/// result as the call, so comet's `gulp` stored `&records.set(t, rec)`.
/// That compiles (`()` is a `Val`) and stores void where the contract
/// stores the map, and `&gauges.remove(token)` stores the removed entry.
///
/// The value is the receiver after the call. It becomes the receiver:
/// - when the same call already ran as a statement earlier in this body,
///   with no write to the receiver or the call's arguments in between and
///   no hole among the arguments (two holes are not provably one value);
/// - otherwise, by running the call as a statement just before, when the
///   statement stores or returns exactly that value, the call did not run
///   as a statement before (then the value is a hole: it may be that run's
///   value or a second run), and the receiver is not read afterwards (a
///   later read could mean the collection before the call). Elsewhere a `()` does not compile, so it is not silently wrong,
///   and the lift's receivers there are often mistyped already.
///
/// A chain (`m.set(a, x).set(b, y)`) unfolds one call at a time. Only a
/// receiver the function binds is taken: an unbound one becomes a hole
/// later, and so would the statement made from it.
pub fn materialize_in_place_mutation_values(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut bound = HashSet::new();
    collect_let_names(&stmts, &mut bound);
    let stmts = keep_collections_read_after_a_mutation(stmts, &bound);
    materialize_in(stmts, &bound, &HashSet::new(), false, &[])
}

/// The lift's collections are the host's: `m.remove(k)` is the new map, and
/// `m.get(k)` after it still reads the old one. Run in place, the removal
/// would come first (issue #66: aqua's `gauge_remove` publishes the gauge it
/// has just removed, and the read trapped). Those reads take a copy made
/// before the change.
///
/// Only where the lift is seen to hold the new collection as the call's value:
/// the call runs as a statement and a later statement of the same body uses
/// its value. A loop's own collection is one variable, changed in place.
fn keep_collections_read_after_a_mutation(
    stmts: Vec<SorobanStmt>,
    bound: &HashSet<String>,
) -> Vec<SorobanStmt> {
    const READS: &[&str] = &[
        "get",
        "get_unchecked",
        "contains_key",
        "contains",
        "len",
        "is_empty",
        "keys",
        "values",
        "first",
        "first_unchecked",
        "last",
        "first_index_of",
        "last_index_of",
        "binary_search",
        "slice",
    ];
    // `name` read other than by a mutation: `name.get(..)`, `name.len()`. Not
    // inside `call`, which is the mutation, or stands for the value it left.
    fn reads(e: &SorobanExpr, name: &str, call: &SorobanExpr) -> bool {
        if e == call {
            return false;
        }
        if let SorobanExpr::MethodCall { object, method, .. } = e
            && READS.contains(&method.as_str())
            && var_name_of(object).as_deref() == Some(name)
        {
            return true;
        }
        let mut found = false;
        for_each_subexpr(e, &mut |c| found |= reads(c, name, call));
        found
    }
    fn reread(e: SorobanExpr, name: &str, call: &SorobanExpr, copy: &SorobanExpr) -> SorobanExpr {
        if e == *call {
            return e;
        }
        match map_subexprs(e, &|c| reread(c, name, call, copy)) {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if READS.contains(&method.as_str())
                && var_name_of(&object).as_deref() == Some(name) =>
            {
                SorobanExpr::MethodCall {
                    object: Box::new(copy.clone()),
                    method,
                    args,
                }
            }
            e => e,
        }
    }
    let lets = crate::ir::stored_types::single_lets(&stmts);
    let mut out: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
    let mut rest = stmts;
    // Names a copy may not take: what is bound, and the parameters read.
    let mut taken: HashSet<String> = bound.clone();
    for_each_expr_in_stmts(&rest, &mut |e| {
        fn params(e: &SorobanExpr, out: &mut HashSet<String>) {
            if let SorobanExpr::Param(p) = e {
                out.insert(p.clone());
            }
            for_each_subexpr(e, &mut |c| params(c, out));
        }
        params(e, &mut taken);
    });
    while !rest.is_empty() {
        let stmt = rest.remove(0);
        if let SorobanStmt::Expr(call) = &stmt
            && is_in_place_mutation(call)
            && let Some(name) = receiver_name(call)
            && lets.contains_key(&name)
        {
            let mut used = false;
            let mut read = false;
            for_each_expr_in_stmts(&rest, &mut |e| {
                used |= expr_any(e, &|e| e == call);
                read |= reads(e, &name, call);
            });
            // As a statement again, at any depth, it is a second change, not a
            // value.
            let mut again = false;
            for_each_stmt(&rest, &mut |s| {
                again |= matches!(s, SorobanStmt::Expr(e) if e == call);
            });
            if used && read && !again {
                let mut copy = format!("{name}_before");
                let mut n = 2;
                while !taken.insert(copy.clone()) {
                    copy = format!("{name}_before_{n}");
                    n += 1;
                }
                cov_mark::hit!(collection_read_after_its_mutation);
                let SorobanExpr::MethodCall { object, .. } = call else {
                    unreachable!("a mutation is a call");
                };
                out.push(SorobanStmt::Let {
                    name: copy.clone(),
                    mutable: false,
                    value: SorobanExpr::MethodCall {
                        object: object.clone(),
                        method: "clone".to_string(),
                        args: Vec::new(),
                    },
                });
                let copy = SorobanExpr::NamedLocal(copy);
                rest = map_exprs_in_stmts(rest, &|e| reread(e, &name, call, &copy));
            }
        }
        out.push(stmt);
    }
    out
}

/// Does `s` hold a body of statements?
fn has_body(s: &SorobanStmt) -> bool {
    matches!(
        s,
        SorobanStmt::If { .. }
            | SorobanStmt::Match { .. }
            | SorobanStmt::Loop { .. }
            | SorobanStmt::Block(_)
            | SorobanStmt::For { .. }
    )
}

/// The expressions `stmts` run as statements of their own, at their top
/// level.
fn statement_exprs(stmts: &[SorobanStmt]) -> impl Iterator<Item = &SorobanExpr> {
    stmts.iter().filter_map(|s| match s {
        SorobanStmt::Expr(e) => Some(e),
        _ => None,
    })
}

/// `read_after` holds the names read by what runs after this body ends (the
/// rest of every enclosing body); `in_loop` says this body may run again,
/// so its own earlier statements may also run after it. `ran` holds the
/// statements of enclosing bodies that may have run before this body
/// (earlier in an enclosing body, or anywhere in an enclosing loop's body):
/// the lift runs a host call as a statement and carries its result into the
/// arms that follow, so a stored call may be one of those (PR #157 review).
/// It is one slice per enclosing body, each body's statements copied once.
fn materialize_in(
    stmts: Vec<SorobanStmt>,
    bound: &HashSet<String>,
    read_after: &HashSet<String>,
    in_loop: bool,
    ran: &[&[SorobanExpr]],
) -> Vec<SorobanStmt> {
    let n = stmts.len();
    // This body's own statements, once, and how many of them precede each
    // index. Only a statement holding a body needs its history or what is
    // read after it.
    let history: Vec<SorobanExpr> = statement_exprs(&stmts).cloned().collect();
    let mut nested: Vec<Option<(HashSet<String>, usize)>> = Vec::with_capacity(n);
    let mut ran_before = 0;
    for i in 0..n {
        nested.push(has_body(&stmts[i]).then(|| {
            let mut after = read_after.clone();
            after.extend(collect_referenced_names(&stmts[i + 1..]));
            (after, ran_before)
        }));
        if matches!(stmts[i], SorobanStmt::Expr(_)) {
            ran_before += 1;
        }
    }
    let stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .zip(nested)
        .map(|(s, nested)| {
            let Some((after, k)) = nested else {
                return s;
            };
            let mut before: Vec<&[SorobanExpr]> = ran.to_vec();
            before.push(&history[..k]);
            materialize_nested(s, bound, &after, in_loop, &before)
        })
        .collect();

    let mut out: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
    for i in 0..stmts.len() {
        let mut stmt = stmts[i].clone();
        // Each pass takes the innermost calls of a chain; the next sees the
        // call that was on top of them.
        for _ in 0..32 {
            let mut progress = false;
            // A statement that is itself the call is the mutation, not a
            // value: only its arguments are looked at. So is a statement
            // chain `m.set(a, x).set(b, y);`: it is no value anyone stores,
            // and it does not compile as it stands (`().set`), so it is not
            // silently wrong; unfolding it would only show rustc each link
            // of a receiver the lift mistyped.
            let own_call = matches!(&stmt, SorobanStmt::Expr(SorobanExpr::MethodCall { method, .. })
                if IN_PLACE_MUTATORS.contains(&method.as_str()));
            let mut calls = Vec::new();
            for e in stmt_own_exprs(&stmt) {
                match e {
                    SorobanExpr::MethodCall { args, .. } if own_call => {
                        for a in args {
                            unconditional_mutation_values(a, &mut calls);
                        }
                    }
                    _ => unconditional_mutation_values(e, &mut calls),
                }
            }
            for call in calls {
                let Some(recv_name) = receiver_name(&call).filter(|n| bound.contains(n)) else {
                    continue;
                };
                let SorobanExpr::MethodCall { object, args, .. } = &call else {
                    continue;
                };
                let receiver = object.as_ref().clone();
                let mut watched = names_of(&call);
                watched.insert(recv_name.clone());
                // Case 1: the same call ran as a statement earlier.
                let holed = args.iter().any(|a| expr_any(a, &|x| x.is_never_rooted()));
                let earlier = (!holed)
                    .then(|| {
                        out.iter()
                            .rposition(|s| matches!(s, SorobanStmt::Expr(e) if *e == call))
                    })
                    .flatten();
                if let Some(j) = earlier
                    && !stmts_write_any(&out[j + 1..], &watched)
                {
                    cov_mark::hit!(in_place_mutation_value_is_receiver);
                    stmt = replace_in_stmt(stmt, &call, &receiver);
                    progress = true;
                    continue;
                }
                // Case 2: run it first, when the statement stores or returns
                // exactly the call's value (where a `()` is accepted and so
                // silently wrong; anywhere else it does not compile), and
                // nothing reads the receiver after: not the statements that
                // follow, not the rest of this one, and, for a store, not
                // what follows the enclosing bodies nor a next iteration of
                // an enclosing loop (a `return` leaves all of those behind).
                let (stored, returned) = match &stmt {
                    SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. }) => {
                        (chain_rooted_at(value, &call), false)
                    }
                    SorobanStmt::Return(Some(e)) => (false, *e == call),
                    _ => (false, false),
                };
                if !(stored || returned) {
                    continue;
                }
                // The same call ran as a statement earlier, but it is not
                // proven to be this one (a hole among its arguments, or the
                // receiver changed since, or it ran in an enclosing body):
                // this may be its value, or a second run. Neither is assumed
                // (PR #158 and #157 reviews).
                let ran_earlier = ran.iter().any(|body| body.contains(&call));
                if statement_exprs(&out).any(|e| *e == call) || ran_earlier {
                    if ran_earlier {
                        cov_mark::hit!(in_place_mutation_ran_in_enclosing_body);
                    }
                    cov_mark::hit!(in_place_mutation_value_ambiguous);
                    stmt = replace_in_stmt(stmt, &call, &SorobanExpr::UnknownVal);
                    progress = true;
                    continue;
                }
                if stored && (in_loop || read_after.contains(&recv_name)) {
                    continue;
                }
                let mut later = stmts[i + 1..].to_vec();
                later.push(replace_in_stmt(
                    stmt.clone(),
                    &call,
                    &SorobanExpr::UnknownVal,
                ));
                if !collect_referenced_names(&later).contains(&recv_name) {
                    cov_mark::hit!(in_place_mutation_value_hoisted);
                    out.push(SorobanStmt::Expr(call.clone()));
                    stmt = replace_in_stmt(stmt, &call, &receiver);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        out.push(stmt);
    }
    out
}

/// Is `value` the call `call`, or a chain of in-place mutations on it
/// (`m.set(a, x).set(b, y)` stored whole: comet's `swap_exact_amount_in`
/// writes both records back that way, issue #66)? Each link mutates the
/// value the previous one left, so running the innermost link first, then
/// the next, stores the same map.
fn chain_rooted_at(value: &SorobanExpr, call: &SorobanExpr) -> bool {
    let mut cur = value;
    loop {
        if cur == call {
            return true;
        }
        match cur {
            SorobanExpr::MethodCall { object, method, .. }
                if IN_PLACE_MUTATORS.contains(&method.as_str()) =>
            {
                cur = object;
            }
            _ => return false,
        }
    }
}

/// [`materialize_in`] for the bodies `s` holds: `after` is what is read after
/// `s`, `before` the statements that may have run before it.
fn materialize_nested(
    s: SorobanStmt,
    bound: &HashSet<String>,
    after: &HashSet<String>,
    in_loop: bool,
    before: &[&[SorobanExpr]],
) -> SorobanStmt {
    match s {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: materialize_in(then_body, bound, after, in_loop, before),
            else_body: materialize_in(else_body, bound, after, in_loop, before),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|a| super::soroban_ir::MatchArm {
                    pattern: a.pattern,
                    body: materialize_in(a.body, bound, after, in_loop, before),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => {
            let own: Vec<SorobanExpr> = statement_exprs(&body).cloned().collect();
            let mut before = before.to_vec();
            before.push(&own);
            SorobanStmt::Loop {
                body: materialize_in(body, bound, after, true, &before),
            }
        }
        SorobanStmt::Block(body) => {
            SorobanStmt::Block(materialize_in(body, bound, after, in_loop, before))
        }
        SorobanStmt::For {
            var,
            start,
            end,
            step,
            body,
        } => {
            let own: Vec<SorobanExpr> = statement_exprs(&body).cloned().collect();
            let mut before = before.to_vec();
            before.push(&own);
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: materialize_in(body, bound, after, true, &before),
            }
        }
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A list of untyped reads that stays bound and is an event's data is
    /// a list of `Val`s, as it is written in the event itself (PR #292
    /// review: with nothing to fix its items' type the output did not
    /// compile). Read anywhere else, its type is that reader's to fix.
    fn dbg68<T: std::fmt::Debug>(t: &T) -> String {
        format!("{t:?}")
    }

    /// Issue #68: the lift's `.unwrap()` of a `first_index_of` result,
    /// right before the `if` on whether the index was found, goes under
    /// that test; it stays where its name is read on the other path.
    #[test]
    fn an_index_unwrap_right_before_its_test_is_bound_under_it() {
        let option = || SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("list".into())),
            method: "first_index_of".into(),
            args: vec![SorobanExpr::Param("asset".into())],
        };
        let call = |method: &str, object: SorobanExpr| SorobanExpr::MethodCall {
            object: Box::new(object),
            method: method.into(),
            args: vec![],
        };
        let bind = || issue68_let(7, false, call("unwrap", option()));
        let read = || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(7))));
        let fail = || {
            SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
                SorobanExpr::U32Literal(2),
            )))
        };
        let test = |condition, then_body, else_body| SorobanStmt::If {
            condition,
            then_body,
            else_body,
        };
        let run = |list: Vec<SorobanStmt>| dbg68(&bind_a_found_index_under_its_test(list));
        // Found in the then arm: bound at its start.
        {
            cov_mark::check!(index_unwrap_bound_under_its_test);
            assert_eq!(
                run(vec![
                    bind(),
                    test(call("is_some", option()), vec![read()], vec![]),
                    fail(),
                ]),
                dbg68(&vec![
                    test(call("is_some", option()), vec![bind(), read()], vec![]),
                    fail(),
                ])
            );
        }
        // The same test as the lift leaves it, and negated: the else arm.
        let as_lifted = || SorobanExpr::Select {
            cond: Box::new(call("is_none", option())),
            then_val: Box::new(SorobanExpr::I32Literal(1)),
            else_val: Box::new(SorobanExpr::I32Literal(0)),
        };
        assert_eq!(
            run(vec![bind(), test(as_lifted(), vec![fail()], vec![read()])]),
            dbg68(&vec![test(as_lifted(), vec![fail()], vec![bind(), read()])])
        );
        // "Not found" leaves, and the name is read after the `if`.
        {
            cov_mark::check!(index_unwrap_bound_after_its_test);
            assert_eq!(
                run(vec![
                    bind(),
                    test(call("is_none", option()), vec![fail()], vec![]),
                    read(),
                ]),
                dbg68(&vec![
                    test(call("is_none", option()), vec![fail()], vec![]),
                    bind(),
                    read(),
                ])
            );
        }
        // Discarded: the `if` decides what "not found" does.
        {
            cov_mark::check!(discarded_index_unwrap_before_its_test_dropped);
            assert_eq!(
                run(vec![
                    SorobanStmt::Expr(call("unwrap", option())),
                    test(call("is_none", option()), vec![fail()], vec![]),
                ]),
                dbg68(&vec![test(call("is_none", option()), vec![fail()], vec![])])
            );
        }
        // Left as they are: the name read where the index may be missing
        // (in the other arm; after an `if` whose other arm falls through),
        // a test of another lookup, and a statement in between.
        let other = || SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("list".into())),
            method: "first_index_of".into(),
            args: vec![SorobanExpr::Param("base".into())],
        };
        for kept in [
            vec![
                bind(),
                test(call("is_some", option()), vec![], vec![read()]),
            ],
            // The found arm has a statement of its own, which may change
            // the list: the lookup is not moved past it.
            vec![
                bind(),
                test(
                    call("is_none", option()),
                    vec![fail()],
                    vec![SorobanStmt::Expr(SorobanExpr::MethodCall {
                        object: Box::new(SorobanExpr::Param("list".into())),
                        method: "push_front".into(),
                        args: vec![SorobanExpr::Param("base".into())],
                    })],
                ),
                read(),
            ],
            vec![
                bind(),
                test(call("is_none", option()), vec![], vec![]),
                read(),
            ],
            vec![bind(), test(call("is_some", other()), vec![read()], vec![])],
            vec![
                bind(),
                fail(),
                test(call("is_some", option()), vec![read()], vec![]),
            ],
        ] {
            cov_mark::check_count!(index_unwrap_bound_under_its_test, 0);
            cov_mark::check_count!(index_unwrap_bound_after_its_test, 0);
            assert_eq!(run(kept.clone()), dbg68(&kept));
        }
    }

    fn issue68_read(key: &str) -> SorobanExpr {
        SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral(key.into())),
            unwrap: true,
            on_missing: None,
        }
    }

    fn issue68_let(n: u32, mutable: bool, value: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Let {
            name: format!("var_{n}"),
            mutable,
            value,
        }
    }

    fn issue68_call(object: SorobanExpr, method: &str, args: Vec<SorobanExpr>) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(object),
            method: method.into(),
            args,
        }
    }

    fn issue68_publish(topics: SorobanExpr, data: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![topics],
            data: Box::new(data),
        })
    }

    fn issue68_param(name: &str) -> SorobanExpr {
        SorobanExpr::Param(name.into())
    }

    /// At `opt-level = "z"` the first of a published list's two reads is
    /// bound before the second is made (issue #68).
    #[test]
    fn a_named_read_that_only_a_published_list_reads_is_a_val() {
        let first = || issue68_let(2, false, issue68_read("A"));
        let list = || {
            issue68_let(
                3,
                false,
                SorobanExpr::VecConstruct(vec![SorobanExpr::Local(2), issue68_read("B")]),
            )
        };
        let publish = || {
            issue68_publish(
                SorobanExpr::SymbolLiteral("sync".into()),
                SorobanExpr::Local(3),
            )
        };
        let is_val = |s: &SorobanStmt| {
            matches!(s, SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                if target_type == "Val")
        };
        {
            cov_mark::check!(published_list_named_read_annotated);
            let out = annotate_published_list_gets(vec![first(), list(), publish()]);
            assert!(is_val(&out[0]), "{out:?}");
        }
        // Read by something else too: its type may be fixed there.
        let also = SorobanStmt::Expr(issue68_call(SorobanExpr::Local(2), "len", vec![]));
        let out = annotate_published_list_gets(vec![first(), list(), also, publish()]);
        assert!(!is_val(&out[0]), "{out:?}");
    }

    #[test]
    fn a_one_arm_match_on_a_lost_value_is_a_hole_test() {
        cov_mark::check!(never_rooted_one_arm_match_is_a_hole_condition);
        let arm = |bindings: Vec<String>| MatchArm {
            pattern: MatchPattern::EnumVariant {
                type_name: "LiquidityPoolType".into(),
                variant: "StableSwap".into(),
                bindings,
            },
            body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
        };
        let out = husk_integer_conditions(vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::UnknownVal,
            arms: vec![arm(vec![])],
        }]);
        assert!(
            matches!(&out[0], SorobanStmt::If { condition: SorobanExpr::UnknownVal, then_body, else_body }
                if then_body.len() == 1 && else_body.is_empty()),
            "{out:?}"
        );
        // A binding the arm reads would be left undeclared.
        let out = husk_integer_conditions(vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::UnknownVal,
            arms: vec![arm(vec!["x".into()])],
        }]);
        assert!(matches!(&out[0], SorobanStmt::Match { .. }), "{out:?}");
    }

    /// Reflector's `extend_asset_ttl` writes the lost new expiration at the
    /// asset's index (issue #68).
    #[test]
    fn a_list_with_a_hole_set_at_a_place_is_a_list_of_vals() {
        let stmts = |coll: &str| {
            vec![
                issue68_let(
                    5,
                    true,
                    SorobanExpr::StorageGet {
                        storage_type: StorageType::Instance,
                        key: Box::new(SorobanExpr::SymbolLiteral("expiration".into())),
                        unwrap: false,
                        on_missing: Some(Box::new(SorobanExpr::CollectionNew(coll.into()))),
                    },
                ),
                SorobanStmt::Expr(issue68_call(
                    SorobanExpr::Local(5),
                    "set",
                    vec![issue68_param("i"), SorobanExpr::UnknownVal],
                )),
                SorobanStmt::Expr(SorobanExpr::StorageSet {
                    storage_type: StorageType::Instance,
                    key: Box::new(SorobanExpr::SymbolLiteral("expiration".into())),
                    value: Box::new(SorobanExpr::Local(5)),
                }),
            ]
        };
        let typed = |s: &SorobanStmt| {
            matches!(
                s,
                SorobanStmt::Let {
                    value: SorobanExpr::CastAs { .. },
                    ..
                }
            )
        };
        {
            cov_mark::check!(hole_set_at_a_place_of_a_list_fixes_no_type);
            let out = annotate_hole_filled_collection_gets(stmts("Vec"));
            assert!(typed(&out[0]), "{out:?}");
        }
        // A map's key has a type of its own.
        let out = annotate_hole_filled_collection_gets(stmts("Map"));
        assert!(!typed(&out[0]), "{out:?}");
    }

    /// Issue #68: a read assigned to a name nothing reads is the read
    /// alone, which is typed as a discarded read is.
    #[test]
    fn a_read_into_a_name_nothing_reads_is_a_statement() {
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value,
        };
        let in_if = |body: Vec<SorobanStmt>| SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: body,
            else_body: vec![],
        };
        let use_it =
            || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(1))));
        let start = || issue68_let(1, true, SorobanExpr::UnknownVal);
        let again = || issue68_let(1, true, SorobanExpr::CollectionNew("Vec".into()));
        let assigned = |out: &[SorobanStmt]| format!("{out:?}").contains("Assign");
        let read = || issue68_read("A");
        {
            cov_mark::check!(read_into_a_name_nothing_reads_is_a_statement);
            let out = drop_assignments_nothing_reads(
                vec![start(), in_if(vec![assign(read())]), again(), use_it()],
                None,
            );
            assert!(!assigned(&out), "{out:?}");
            // The read is still made.
            assert!(format!("{out:?}").contains("StorageGet"), "{out:?}");
        }
        // Read before the name is bound again.
        let out = drop_assignments_nothing_reads(
            vec![start(), in_if(vec![assign(read())]), use_it(), again()],
            None,
        );
        assert!(assigned(&out), "{out:?}");
        // An assignment after it is the value read from there on.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                assign(read()),
                assign(issue68_param("b")),
                use_it(),
            ],
            None,
        );
        assert_eq!(format!("{out:?}").matches("Assign").count(), 1, "{out:?}");
        // An element read under a hole stops at the hole. Of a collection
        // made where it is read, the collection holds `Val`s.
        let element =
            |of: SorobanExpr, key: SorobanExpr| issue68_call(of, "get_unchecked", vec![key]);
        let made = || SorobanExpr::CollectionNew("Map".into());
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                assign(element(made(), SorobanExpr::UnknownVal)),
                again(),
            ],
            None,
        );
        assert!(!assigned(&out), "{out:?}");
        assert!(format!("{out:?}").contains("Map<Val, Val>"), "{out:?}");
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                assign(element(issue68_param("m"), SorobanExpr::UnknownVal)),
                again(),
            ],
            None,
        );
        assert!(!assigned(&out), "{out:?}");
        // Under a key it traps where the element is missing, and so does
        // the statement ([`an_unread_element_read_still_traps`]).
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                assign(element(issue68_param("m"), issue68_param("k"))),
                again(),
            ],
            None,
        );
        assert!(!assigned(&out), "{out:?}");
        assert!(format!("{out:?}").contains("get_unchecked"), "{out:?}");
        // The last statement of a function that returns a value.
        let out = drop_assignments_nothing_reads(
            vec![start(), assign(read())],
            Some(&ScSpecTypeDef::U32),
        );
        assert!(assigned(&out), "{out:?}");
    }

    /// In a loop a name is read afterwards if the rest of the pass reads
    /// it, the next pass does before it is assigned, or the code after the
    /// loop does.
    #[test]
    fn a_read_into_a_name_is_followed_through_a_loop() {
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value,
        };
        let in_if = |body: Vec<SorobanStmt>| SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: body,
            else_body: vec![],
        };
        let use_it =
            || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(1))));
        let start = || issue68_let(1, true, SorobanExpr::UnknownVal);
        let again = || issue68_let(1, true, SorobanExpr::CollectionNew("Vec".into()));
        let assigned = |out: &[SorobanStmt]| format!("{out:?}").contains("Assign");
        let read = || issue68_read("A");
        let looped = |body: Vec<SorobanStmt>| SorobanStmt::Loop { body };
        // Bound and bound again inside one pass: nothing reads it.
        let out = drop_assignments_nothing_reads(
            vec![looped(vec![start(), assign(read()), again(), use_it()])],
            None,
        );
        assert!(!assigned(&out), "{out:?}");
        // The next pass reads it before assigning it.
        let out = drop_assignments_nothing_reads(
            vec![start(), looped(vec![use_it(), assign(read())])],
            None,
        );
        assert!(assigned(&out), "{out:?}");
        // The code after the loop reads it, reached by a `break`.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                looped(vec![
                    assign(read()),
                    in_if(vec![SorobanStmt::Break]),
                    assign(issue68_param("b")),
                ]),
                use_it(),
            ],
            None,
        );
        assert!(format!("{out:?}").contains("StorageGet"), "{out:?}");
        assert_eq!(format!("{out:?}").matches("Assign").count(), 2, "{out:?}");
        // A `continue` goes to the next pass, which reads it.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                looped(vec![
                    use_it(),
                    assign(read()),
                    in_if(vec![SorobanStmt::Continue]),
                    assign(issue68_param("b")),
                ]),
            ],
            None,
        );
        assert_eq!(format!("{out:?}").matches("Assign").count(), 2, "{out:?}");
        // Nothing reads it in the loop or after: the read alone.
        let out = drop_assignments_nothing_reads(
            vec![start(), looped(vec![assign(read()), SorobanStmt::Break])],
            None,
        );
        assert!(!assigned(&out), "{out:?}");
    }

    /// PR #299 review: loops inside loops are each walked once. Asking the
    /// pass itself for the names a loop reads first walked every loop
    /// inside it again, twice for each level: forty levels never ended.
    #[test]
    fn a_read_into_a_name_walks_deep_loops_once() {
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value,
        };
        let use_it =
            || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(1))));
        // The innermost pass reads the name before it assigns it.
        let mut body = vec![use_it(), assign(issue68_read("A"))];
        for _ in 0..40 {
            body = vec![
                SorobanStmt::Loop { body },
                SorobanStmt::If {
                    condition: issue68_param("c"),
                    then_body: vec![SorobanStmt::Break],
                    else_body: vec![],
                },
            ];
        }
        let mut list = vec![issue68_let(1, true, SorobanExpr::UnknownVal)];
        list.extend(body);
        let out = drop_assignments_nothing_reads(list, None);
        assert!(format!("{out:?}").contains("Assign"), "{out:?}");
    }

    /// PR #299 review: an assignment above a `let` that shadows the name is
    /// to the binding around it, which the code after the block reads.
    #[test]
    fn an_assignment_above_a_shadowing_let_is_still_read() {
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value,
        };
        let use_it =
            || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(1))));
        let shadow = || issue68_let(1, true, issue68_param("x"));
        for first in [issue68_param("a"), issue68_read("A")] {
            let out = drop_assignments_nothing_reads(
                vec![
                    issue68_let(1, true, SorobanExpr::UnknownVal),
                    SorobanStmt::If {
                        condition: issue68_param("c"),
                        then_body: vec![
                            assign(first),
                            shadow(),
                            assign(issue68_param("b")),
                            use_it(),
                        ],
                        else_body: vec![],
                    },
                    use_it(),
                ],
                None,
            );
            assert_eq!(format!("{out:?}").matches("Assign").count(), 2, "{out:?}");
        }
        // Nothing reads the name after the block: the first is dead.
        let out = drop_assignments_nothing_reads(
            vec![
                issue68_let(1, true, SorobanExpr::UnknownVal),
                SorobanStmt::If {
                    condition: issue68_param("c"),
                    then_body: vec![
                        assign(issue68_param("a")),
                        shadow(),
                        assign(issue68_param("b")),
                        use_it(),
                    ],
                    else_body: vec![],
                },
            ],
            None,
        );
        assert_eq!(format!("{out:?}").matches("Assign").count(), 1, "{out:?}");
    }

    /// Issue #68: a map only asked whether a key is there, its elements
    /// read as statements, holds `Val`s: nothing else says what.
    #[test]
    fn a_map_whose_reads_go_nowhere_holds_vals() {
        let map = || SorobanExpr::NamedLocal("map".into());
        let made = || SorobanStmt::Let {
            name: "map".into(),
            mutable: false,
            value: SorobanExpr::CollectionNew("Map".into()),
        };
        let has = || SorobanStmt::If {
            condition: issue68_call(map(), "contains_key", vec![SorobanExpr::UnknownVal]),
            then_body: vec![SorobanStmt::Expr(issue68_call(
                map(),
                "get",
                vec![SorobanExpr::UnknownVal],
            ))],
            else_body: vec![],
        };
        let end = || SorobanStmt::Return(None);
        let out = type_scoped_collections(vec![made(), has(), end()]);
        assert!(format!("{:?}", out[0]).contains("Map<Val, Val>"), "{out:?}");
        // An element that is bound goes somewhere: its reader types it.
        let bound = SorobanStmt::Let {
            name: "page".into(),
            mutable: false,
            value: issue68_call(map(), "get_unchecked", vec![SorobanExpr::UnknownVal]),
        };
        let out = type_scoped_collections(vec![made(), has(), bound, end()]);
        assert!(format!("{:?}", out[0]).contains("Map<Val, _>"), "{out:?}");
        // So does one the body ends in, which is the value of a function
        // that returns one (PR #299 review): at the end of an `if` too.
        let out = type_scoped_collections(vec![made(), has()]);
        assert!(format!("{:?}", out[0]).contains("Map<Val, _>"), "{out:?}");
    }

    /// Issue #68: a variable that holds a storage key and is then given the
    /// value read under it is read as the key while it holds it.
    #[test]
    fn a_key_is_read_where_its_variable_held_it() {
        let key = || {
            SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral("Page".into()),
                SorobanExpr::UnknownVal,
                issue68_param("n"),
            ])
        };
        let v = || SorobanExpr::Local(7);
        let cache = || SorobanExpr::NamedLocal("cache".into());
        let bind = |value: SorobanExpr| SorobanStmt::Let {
            name: "var_7".into(),
            mutable: false,
            value,
        };
        let again = || SorobanStmt::Let {
            name: "var_7".into(),
            mutable: true,
            value: v(),
        };
        let asked = || SorobanStmt::Expr(issue68_call(cache(), "contains_key", vec![v()]));
        let found = |value: SorobanExpr| SorobanStmt::If {
            condition: issue68_call(cache(), "contains_key", vec![v()]),
            then_body: vec![
                SorobanStmt::Expr(issue68_call(cache(), "len", vec![v()])),
                SorobanStmt::Assign {
                    target: "var_7".into(),
                    value,
                },
                SorobanStmt::Expr(v()),
            ],
            else_body: vec![SorobanStmt::Expr(v())],
        };
        let page = || issue68_call(cache(), "get", vec![v()]);
        let after = || SorobanStmt::Expr(issue68_call(v(), "len", vec![]));
        let reads = |out: &[SorobanStmt]| format!("{out:?}").matches("Local(7)").count();
        let keys = |out: &[SorobanStmt]| {
            format!("{out:?}")
                .matches("SymbolLiteral(\"Page\")")
                .count()
        };
        let lists = || vec![bind(key()), asked(), again(), found(page()), after()];
        {
            cov_mark::check!(key_read_where_its_variable_held_it);
            let out = keys_read_where_their_variable_held_them(lists());
            // The second binding starts as a hole, and what reads the
            // variable after it was assigned still reads it: in the arm,
            // and after the `if`.
            assert!(
                matches!(&out[2], SorobanStmt::Let { value, mutable: true, .. }
                    if *value == SorobanExpr::UnknownVal),
                "{out:?}"
            );
            assert_eq!(reads(&out), 2, "{out:?}");
            // The first binding, the question, the test, the arm's first
            // read and the assigned read, and the other arm's read.
            assert_eq!(keys(&out), 6, "{out:?}");
        }
        // Given only keys, it starts as the key and is read as it is.
        let out = keys_read_where_their_variable_held_them(vec![
            bind(key()),
            asked(),
            again(),
            found(key()),
            after(),
        ]);
        assert!(
            matches!(&out[2], SorobanStmt::Let { value, .. } if *value == key()),
            "{out:?}"
        );
        assert_eq!(reads(&out), 5, "{out:?}");
        // A loop that assigns it: a read there may come after.
        let looped = SorobanStmt::Loop {
            body: vec![found(page()), SorobanStmt::Break],
        };
        let out =
            keys_read_where_their_variable_held_them(vec![bind(key()), again(), looped, after()]);
        assert_eq!(reads(&out), 6, "{out:?}");
        // Untouched: a key with a part that may change, a value that is no
        // key, a second binding that is not of the first alone, and a
        // write in between.
        let moving = SorobanExpr::VecConstruct(vec![
            SorobanExpr::SymbolLiteral("Page".into()),
            SorobanExpr::Local(3),
        ]);
        for first in [bind(moving), bind(issue68_param("n"))] {
            let list = vec![first, asked(), again(), found(page()), after()];
            assert_eq!(
                format!(
                    "{:?}",
                    keys_read_where_their_variable_held_them(list.clone())
                ),
                format!("{list:?}")
            );
        }
        let other = SorobanStmt::Let {
            name: "var_7".into(),
            mutable: true,
            value: issue68_call(v(), "clone", vec![]),
        };
        let list = vec![bind(key()), asked(), other, found(page()), after()];
        assert_eq!(
            format!(
                "{:?}",
                keys_read_where_their_variable_held_them(list.clone())
            ),
            format!("{list:?}")
        );
        let written = SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: vec![SorobanStmt::Assign {
                target: "var_7".into(),
                value: issue68_param("n"),
            }],
            else_body: vec![],
        };
        let list = vec![bind(key()), written, again(), found(page()), after()];
        assert_eq!(
            format!(
                "{:?}",
                keys_read_where_their_variable_held_them(list.clone())
            ),
            format!("{list:?}")
        );
        // PR #300 review. An arm that assigns it and leaves the function
        // writes nothing the code after the `if` reads: that still reads
        // the key.
        let leaving = |last: SorobanStmt| SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: vec![
                SorobanStmt::Assign {
                    target: "var_7".into(),
                    value: page(),
                },
                last,
            ],
            else_body: vec![],
        };
        for last in [
            SorobanStmt::Return(None),
            SorobanStmt::Expr(SorobanExpr::Panic),
        ] {
            let out = keys_read_where_their_variable_held_them(vec![
                bind(key()),
                again(),
                leaving(last),
                after(),
            ]);
            assert_eq!(reads(&out), 0, "{out:?}");
        }
        // A `break` does not count: before the optimizer the code after it
        // may be what runs once the loop is left.
        let out = keys_read_where_their_variable_held_them(vec![
            bind(key()),
            again(),
            leaving(SorobanStmt::Break),
            after(),
        ]);
        assert_eq!(reads(&out), 1, "{out:?}");
        // What a `match` asks is read before any arm runs; so are a
        // `for`'s bounds before its body.
        let asked_in_a_match = SorobanStmt::Match {
            scrutinee: issue68_call(cache(), "get", vec![v()]),
            arms: vec![MatchArm {
                pattern: MatchPattern::Wildcard,
                body: vec![SorobanStmt::Assign {
                    target: "var_7".into(),
                    value: page(),
                }],
            }],
        };
        let out = keys_read_where_their_variable_held_them(vec![
            bind(key()),
            again(),
            asked_in_a_match,
            after(),
        ]);
        // Left reading the variable: the statement after the `match`.
        assert_eq!(reads(&out), 1, "{out:?}");
        let counted = SorobanStmt::For {
            var: "i".into(),
            start: SorobanExpr::U32Literal(0),
            end: issue68_call(cache(), "get", vec![v()]),
            step: 1,
            body: vec![SorobanStmt::Assign {
                target: "var_7".into(),
                value: page(),
            }],
        };
        let out =
            keys_read_where_their_variable_held_them(vec![bind(key()), again(), counted, after()]);
        assert_eq!(reads(&out), 2, "{out:?}");
        // A third binding is another variable: what it is given says
        // nothing of the second, which starts as the key.
        let given_a_key = SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: vec![SorobanStmt::Assign {
                target: "var_7".into(),
                value: key(),
            }],
            else_body: vec![],
        };
        let out = keys_read_where_their_variable_held_them(vec![
            bind(key()),
            again(),
            given_a_key,
            after(),
            again(),
            found(page()),
        ]);
        assert!(
            matches!(&out[1], SorobanStmt::Let { value, .. } if *value == key()),
            "{out:?}"
        );
        // So is one bound in a block inside.
        let inner = SorobanStmt::Block(vec![again(), found(page())]);
        let out = keys_read_where_their_variable_held_them(vec![bind(key()), again(), inner]);
        assert!(
            matches!(&out[1], SorobanStmt::Let { value, .. } if *value == key()),
            "{out:?}"
        );
    }

    /// Issue #68: an element read under a key, assigned to a name nothing
    /// reads, is a statement that traps where the element is missing as
    /// the assignment did; of a new map, its key is a `Val` as the map's.
    #[test]
    fn an_unread_element_read_still_traps() {
        let key = || {
            SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral("Page".into()),
                issue68_param("n"),
            ])
        };
        let assign = |on: SorobanExpr, k: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value: issue68_call(on, "get", vec![k]),
        };
        let list = |st: SorobanStmt| {
            vec![
                SorobanStmt::Let {
                    name: "var_1".into(),
                    mutable: true,
                    value: SorobanExpr::UnknownVal,
                },
                st,
                SorobanStmt::Return(None),
            ]
        };
        let cache = || SorobanExpr::NamedLocal("cache".into());
        let is_a_statement = |out: &[SorobanStmt], at: usize| {
            matches!(&out[at], SorobanStmt::Expr(SorobanExpr::MethodCall { method, args, .. })
                if method == "get_unchecked" && args[0] == key())
        };
        {
            cov_mark::check!(unread_element_read_still_traps);
            let out = drop_assignments_nothing_reads(list(assign(issue68_param("m"), key())), None);
            assert!(is_a_statement(&out, 1), "{out:?}");
        }
        // Of a collection made new, which is typed where it is made.
        let new_cache = || SorobanStmt::Let {
            name: "cache".into(),
            mutable: false,
            value: SorobanExpr::CollectionNew("Map".into()),
        };
        let mut body = list(assign(cache(), key()));
        body.insert(0, new_cache());
        let out = drop_assignments_nothing_reads(body, None);
        assert!(is_a_statement(&out, 2), "{out:?}");
        // The name may be all that types any other collection (PR #300
        // review): the read stays assigned.
        {
            cov_mark::check!(element_read_that_types_its_collection_stays_assigned);
            let out = drop_assignments_nothing_reads(list(assign(cache(), key())), None);
            assert!(matches!(&out[1], SorobanStmt::Assign { .. }), "{out:?}");
        }
        // A storage read into the same name is still a statement.
        let stored = SorobanStmt::Assign {
            target: "var_1".into(),
            value: SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(key()),
                unwrap: true,
                on_missing: None,
            },
        };
        let mut body = list(assign(cache(), key()));
        body.insert(2, stored);
        let out = drop_assignments_nothing_reads(body, None);
        assert!(matches!(&out[1], SorobanStmt::Assign { .. }), "{out:?}");
        assert!(matches!(&out[2], SorobanStmt::Expr(_)), "{out:?}");
        // A name read as an `Option` elsewhere holds what the SDK's `get`
        // gives, which does not trap: the assignment stays.
        {
            cov_mark::check!(element_read_into_an_option_stays_assigned);
            let mut body = list(assign(issue68_param("m"), key()));
            body.insert(
                2,
                SorobanStmt::Assign {
                    target: "var_1".into(),
                    value: issue68_call(issue68_param("m"), "get", vec![issue68_param("k")]),
                },
            );
            body.insert(
                3,
                SorobanStmt::Expr(issue68_call(SorobanExpr::Local(1), "is_some", vec![])),
            );
            let out = drop_assignments_nothing_reads(body, None);
            assert!(
                matches!(&out[1], SorobanStmt::Assign { target, .. } if target == "var_1"),
                "{out:?}"
            );
        }
        // Under a hole it stops at the hole.
        let out =
            drop_assignments_nothing_reads(list(assign(cache(), SorobanExpr::UnknownVal)), None);
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::MethodCall { method, .. })
                if method == "get"),
            "{out:?}"
        );
        let new = SorobanExpr::CollectionNew("Map".into());
        let out = drop_assignments_nothing_reads(list(assign(new, key())), None);
        let text = format!("{:?}", out[1]);
        assert!(text.contains("Map<Val, Val>"), "{text}");
        assert!(text.contains("target_type: \"Vec<Val>\""), "{text}");
    }

    /// Issue #68: a map bound with its first entries has the key type its
    /// later entries have.
    #[test]
    fn a_map_made_with_its_entries_has_val_keys() {
        let key = || {
            SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral("Page".into()),
                issue68_param("n"),
            ])
        };
        let new = || SorobanExpr::CollectionNew("Map".into());
        let made = |k: SorobanExpr| SorobanStmt::Let {
            name: "var_2".into(),
            mutable: true,
            value: issue68_call(new(), "set", vec![k, issue68_param("v")]),
        };
        let set = |k: SorobanExpr| {
            SorobanStmt::Expr(issue68_call(
                SorobanExpr::Local(2),
                "set",
                vec![k, issue68_param("v")],
            ))
        };
        let vals = |st: &SorobanStmt| format!("{st:?}").matches("target_type: \"Val\"").count();
        let end = || SorobanStmt::Return(None);
        {
            cov_mark::check!(key_of_a_map_made_with_its_entries_is_a_val);
            let out = key_lists_keying_a_collection_are_vals(vec![made(key()), set(key()), end()]);
            assert_eq!((vals(&out[0]), vals(&out[1])), (1, 1), "{out:?}");
        }
        // Made with the key alone.
        let out = key_lists_keying_a_collection_are_vals(vec![made(key()), end()]);
        assert_eq!(vals(&out[0]), 1, "{out:?}");
        // Keyed by something else as well, its key is a hole.
        let out = key_lists_keying_a_collection_are_vals(vec![
            made(key()),
            set(issue68_param("k")),
            end(),
        ]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::MethodCall { args, .. }, .. }
                if args[0] == SorobanExpr::UnknownVal),
            "{out:?}"
        );
        // One the function returns keeps its declared keys.
        let out = key_lists_keying_a_collection_are_vals(vec![
            made(key()),
            SorobanStmt::Return(Some(SorobanExpr::Local(2))),
        ]);
        assert_eq!(vals(&out[0]), 0, "{out:?}");
        // PR #300 review: an earlier map bound to the name with an entry
        // under another key is another map. The later one's key stays.
        let again = SorobanStmt::Let {
            name: "var_2".into(),
            mutable: true,
            value: new(),
        };
        let out = key_lists_keying_a_collection_are_vals(vec![
            made(issue68_param("id")),
            again,
            set(key()),
            end(),
        ]);
        assert_eq!(vals(&out[2]), 1, "{out:?}");
        assert_eq!(vals(&out[0]), 0, "{out:?}");
        // Made with both kinds of key, the key list is a hole.
        let both = SorobanStmt::Let {
            name: "var_2".into(),
            mutable: true,
            value: issue68_call(
                issue68_call(new(), "set", vec![issue68_param("id"), issue68_param("v")]),
                "set",
                vec![key(), issue68_param("v")],
            ),
        };
        let out = key_lists_keying_a_collection_are_vals(vec![both, end()]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::MethodCall { args, .. }, .. }
                if args[0] == SorobanExpr::UnknownVal),
            "{out:?}"
        );
    }

    /// Issue #68: a map keyed only by keys written as a `Val`, its elements
    /// read as statements, holds `Val`s under `Val`s.
    #[test]
    fn a_map_keyed_by_vals_whose_reads_go_nowhere_holds_vals() {
        let map = || SorobanExpr::NamedLocal("map".into());
        let key = || annotate_with(issue68_param("k"), "Val");
        let made = || SorobanStmt::Let {
            name: "map".into(),
            mutable: false,
            value: SorobanExpr::CollectionNew("Map".into()),
        };
        let has = |k: SorobanExpr| SorobanStmt::If {
            condition: issue68_call(map(), "contains_key", vec![k.clone()]),
            then_body: vec![SorobanStmt::Expr(issue68_call(
                map(),
                "get_unchecked",
                vec![k],
            ))],
            else_body: vec![],
        };
        let end = || SorobanStmt::Return(None);
        let out = type_scoped_collections(vec![made(), has(key()), end()]);
        assert!(format!("{:?}", out[0]).contains("Map<Val, Val>"), "{out:?}");
        // A key of another type gives the map's.
        let out = type_scoped_collections(vec![made(), has(issue68_param("k")), end()]);
        assert!(!format!("{:?}", out[0]).contains("Map<Val"), "{out:?}");
    }

    /// Issue #68: a storage key that keys a collection is one `Val` there.
    #[test]
    fn a_key_list_keying_a_collection_is_a_val() {
        let key = || {
            SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral("Page".into()),
                issue68_param("n"),
            ])
        };
        let set = |on: SorobanExpr, k: SorobanExpr| {
            SorobanStmt::Expr(issue68_call(on, "set", vec![k, issue68_param("v")]))
        };
        let cache = || SorobanExpr::NamedLocal("cache".into());
        let is_val = |out: &[SorobanStmt]| {
            let text = format!("{out:?}");
            text.contains("target_type: \"Vec<Val>\"") && text.contains("target_type: \"Val\"")
        };
        let end = || SorobanStmt::Return(None);
        let unit = || SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("Admin".into())]);
        let hole_key = |out: &[SorobanStmt], at: usize| {
            matches!(&out[at], SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. })
                if args[0] == SorobanExpr::UnknownVal)
        };
        {
            cov_mark::check!(key_list_keying_a_collection_is_a_val);
            let out = key_lists_keying_a_collection_are_vals(vec![set(cache(), key()), end()]);
            assert!(is_val(&out), "{out:?}");
        }
        // Inside another expression too.
        let inner = SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(issue68_call(
            cache(),
            "get_unchecked",
            vec![key()],
        ))));
        let out = key_lists_keying_a_collection_are_vals(vec![inner, end()]);
        assert!(is_val(&out), "{out:?}");
        // A storage call takes the key as the list.
        let stored = SorobanStmt::Expr(SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: Box::new(key()),
        });
        let out = key_lists_keying_a_collection_are_vals(vec![stored, end()]);
        assert!(!is_val(&out), "{out:?}");
        // A declared type says what the keys are (PR #299 review): a
        // parameter's, that of a name made from one, and the function's
        // own, of the collection it returns or ends in.
        let out =
            key_lists_keying_a_collection_are_vals(vec![set(issue68_param("m"), key()), end()]);
        assert!(!is_val(&out), "{out:?}");
        let copy = SorobanStmt::Let {
            name: "cache".into(),
            mutable: true,
            value: issue68_call(issue68_param("m"), "clone", vec![]),
        };
        let out = key_lists_keying_a_collection_are_vals(vec![copy, set(cache(), key()), end()]);
        assert!(!is_val(&out), "{out:?}");
        let out = key_lists_keying_a_collection_are_vals(vec![
            set(cache(), key()),
            SorobanStmt::Return(Some(cache())),
        ]);
        assert!(!is_val(&out), "{out:?}");
        let out = key_lists_keying_a_collection_are_vals(vec![
            set(cache(), key()),
            SorobanStmt::Expr(cache()),
        ]);
        assert!(!is_val(&out), "{out:?}");
        // A list of symbols alone may be a list of symbols the contract
        // made, the key of a `Map<Vec<Symbol>, _>` (PR #299 review).
        let symbols = SorobanExpr::VecConstruct(vec![
            SorobanExpr::SymbolLiteral("a".into()),
            SorobanExpr::SymbolLiteral("b".into()),
        ]);
        for list in [unit(), symbols] {
            let out = key_lists_keying_a_collection_are_vals(vec![set(cache(), list), end()]);
            assert!(!is_val(&out), "{out:?}");
        }
        // Next to a key with a payload it is a key (PR #299 review), and so
        // is a name bound to one: each is a `Val`, none a hole.
        let named = SorobanStmt::Let {
            name: "var_9".into(),
            mutable: false,
            value: key(),
        };
        let by_name = set(
            cache(),
            issue68_call(SorobanExpr::Local(9), "clone", vec![]),
        );
        let out = key_lists_keying_a_collection_are_vals(vec![
            named,
            set(cache(), unit()),
            by_name,
            set(cache(), key()),
            end(),
        ]);
        for at in 1..4 {
            assert!(!hole_key(&out, at), "{out:?}");
            assert!(
                format!("{:?}", out[at]).contains("target_type: \"Val\""),
                "{out:?}"
            );
        }
        // A collection asked for a symbol too is another collection: which
        // key it was asked for is not known. So is one made from it.
        cov_mark::check!(key_list_keying_a_collection_of_other_keys_is_a_hole);
        let by_symbol = set(cache(), SorobanExpr::SymbolLiteral("tps".into()));
        let made = SorobanStmt::Let {
            name: "next".into(),
            mutable: true,
            value: issue68_call(
                cache(),
                "set",
                vec![SorobanExpr::UnknownVal, issue68_param("v")],
            ),
        };
        let out = key_lists_keying_a_collection_are_vals(vec![
            by_symbol,
            made,
            set(SorobanExpr::NamedLocal("next".into()), key()),
            end(),
        ]);
        assert!(!is_val(&out), "{out:?}");
        assert!(hole_key(&out, 2), "{out:?}");
    }

    #[test]
    fn an_assignment_nothing_reads_is_dropped() {
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "var_1".into(),
            value,
        };
        let in_if = |body: Vec<SorobanStmt>| SorobanStmt::If {
            condition: issue68_param("c"),
            then_body: body,
            else_body: vec![],
        };
        let read = || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(1))));
        let start = || issue68_let(1, true, issue68_param("a"));
        let kept = |out: &[SorobanStmt]| format!("{out:?}").contains("Assign");
        {
            cov_mark::check!(assignment_nothing_reads_dropped);
            let out = drop_assignments_nothing_reads(
                vec![start(), in_if(vec![assign(issue68_param("b"))])],
                None,
            );
            assert!(!kept(&out), "{out:?}");
        }
        // Read afterwards.
        let out = drop_assignments_nothing_reads(
            vec![start(), in_if(vec![assign(issue68_param("b"))]), read()],
            None,
        );
        assert!(kept(&out), "{out:?}");
        // The next pass of a loop may read it.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                SorobanStmt::Loop {
                    body: vec![assign(issue68_param("b")), SorobanStmt::Break],
                },
            ],
            None,
        );
        assert!(kept(&out), "{out:?}");
        // A hole panics where it stands.
        let out =
            drop_assignments_nothing_reads(vec![start(), assign(SorobanExpr::UnknownVal)], None);
        assert!(kept(&out), "{out:?}");
        // A later `let` of the name is another variable: its reads are not
        // reads of this one.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                in_if(vec![assign(issue68_param("b"))]),
                issue68_let(1, false, issue68_param("c")),
                read(),
            ],
            None,
        );
        assert!(!kept(&out), "{out:?}");
        // A `let` inside a block shadows the name to the block's end only:
        // the assignment before it is read after the block.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                SorobanStmt::Block(vec![
                    assign(issue68_param("b")),
                    issue68_let(1, false, issue68_param("c")),
                    read(),
                ]),
                read(),
            ],
            None,
        );
        assert!(kept(&out), "{out:?}");
    }

    /// PR #293 review: the last statement of a function that returns a
    /// value is where its value is read; an assignment dropped there leaves
    /// a hole, or the call before it would read as the value returned.
    #[test]
    fn a_dropped_assignment_at_a_value_functions_end_leaves_a_hole() {
        let call = || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(issue68_param("a"))));
        let assign = || SorobanStmt::Assign {
            target: "var_1".into(),
            value: issue68_param("b"),
        };
        let start = || issue68_let(1, true, issue68_param("a"));
        let hole = dbg68(&SorobanStmt::Expr(SorobanExpr::UnknownVal));
        {
            cov_mark::check!(dropped_tail_assignment_leaves_a_hole);
            let out = drop_assignments_nothing_reads(
                vec![start(), call(), assign()],
                Some(&ScSpecTypeDef::U32),
            );
            assert_eq!(out.len(), 3, "{out:?}");
            assert_eq!(dbg68(&out[2]), hole);
        }
        // A function that returns nothing ends in nothing. Neither does
        // one declared `Void`, nor a `Result<(), E>`: codegen writes its
        // `Ok(())` after the body, and a hole before it would stop a call
        // that succeeds (PR #293 review).
        let unit = |ok: ScSpecTypeDef| {
            ScSpecTypeDef::Result(Box::new(stellar_xdr::ScSpecTypeResult {
                ok_type: Box::new(ok),
                error_type: Box::new(ScSpecTypeDef::Error),
            }))
        };
        let empty = ScSpecTypeDef::Tuple(Box::new(stellar_xdr::ScSpecTypeTuple {
            value_types: Vec::new().try_into().unwrap(),
        }));
        for ret in [
            None,
            Some(ScSpecTypeDef::Void),
            Some(unit(ScSpecTypeDef::Void)),
            Some(unit(empty)),
        ] {
            let out = drop_assignments_nothing_reads(vec![start(), call(), assign()], ret.as_ref());
            assert_eq!(out.len(), 2, "{ret:?}: {out:?}");
        }
        // A `Result` with a value is a value.
        let out = drop_assignments_nothing_reads(
            vec![start(), call(), assign()],
            Some(&unit(ScSpecTypeDef::U32)),
        );
        assert_eq!(out.len(), 3, "{out:?}");
        assert_eq!(dbg68(&out[2]), hole);
        // Both arms of an `if` that ends the function are its end.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                SorobanStmt::If {
                    condition: issue68_param("c"),
                    then_body: vec![call(), assign()],
                    else_body: vec![call()],
                },
            ],
            Some(&ScSpecTypeDef::U32),
        );
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(dbg68(&then_body[1]), hole, "{out:?}");
        // An `if` with no `else` is no value: the end is written after it.
        let out = drop_assignments_nothing_reads(
            vec![
                start(),
                SorobanStmt::If {
                    condition: issue68_param("c"),
                    then_body: vec![call(), assign()],
                    else_body: vec![],
                },
            ],
            Some(&ScSpecTypeDef::U32),
        );
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(then_body.len(), 1, "{out:?}");
        // Not the last statement: nothing stands in its place.
        let out = drop_assignments_nothing_reads(
            vec![start(), assign(), call()],
            Some(&ScSpecTypeDef::U32),
        );
        assert_eq!(out.len(), 2, "{out:?}");
    }

    /// PR #293 review: `let mut x;` takes its type from what it is assigned.
    /// With both assignments dropped it has none (E0282).
    #[test]
    fn an_assignment_to_a_name_declared_with_no_value_is_kept() {
        let assign = |v: &str| SorobanStmt::Assign {
            target: "var_1".into(),
            value: issue68_param(v),
        };
        let out = drop_assignments_nothing_reads(
            vec![
                issue68_let(1, true, SorobanExpr::Deferred),
                SorobanStmt::If {
                    condition: issue68_param("c"),
                    then_body: vec![assign("a")],
                    else_body: vec![assign("b")],
                },
            ],
            None,
        );
        assert_eq!(dbg68(&out).matches("Assign").count(), 2, "{out:?}");
    }

    /// PR #293 review: a list bound in each arm of an `if` and published
    /// there is typed in each.
    #[test]
    fn a_published_list_bound_in_two_arms_is_typed_in_both() {
        let arm = || {
            vec![
                issue68_let(
                    3,
                    false,
                    SorobanExpr::VecConstruct(vec![issue68_read("A"), issue68_read("B")]),
                ),
                issue68_publish(
                    SorobanExpr::SymbolLiteral("sync".into()),
                    SorobanExpr::Local(3),
                ),
            ]
        };
        let body = |extra: Vec<SorobanStmt>| {
            let mut out = vec![SorobanStmt::If {
                condition: issue68_param("c"),
                then_body: arm(),
                else_body: arm(),
            }];
            out.extend(extra);
            out
        };
        let out = annotate_published_list_gets(body(vec![]));
        assert_eq!(
            dbg68(&out).matches("target_type: \"Val\"").count(),
            4,
            "{out:?}"
        );
        // Assigned as well, the name is not one list.
        let out = annotate_published_list_gets(body(vec![SorobanStmt::Assign {
            target: "var_3".into(),
            value: issue68_param("a"),
        }]));
        assert!(!dbg68(&out).contains("target_type"), "{out:?}");
    }

    /// PR #293 review: a read among a constructor's arguments, or among the
    /// items of a list written out as `Val`s, has no other type.
    #[test]
    fn a_read_among_values_written_as_vals_is_a_val() {
        let deploy = issue68_call(
            issue68_param("deployer"),
            "deploy_v2",
            vec![
                issue68_param("hash"),
                SorobanExpr::VecConstruct(vec![issue68_param("admin"), issue68_read("A")]),
            ],
        );
        let out = annotate_gets_in_place(deploy);
        let SorobanExpr::MethodCall { args, .. } = &out else {
            panic!("{out:?}");
        };
        let SorobanExpr::VecConstruct(items) = &args[1] else {
            panic!("{out:?}");
        };
        assert!(matches!(&items[0], SorobanExpr::Param(_)), "{out:?}");
        assert!(
            matches!(&items[1], SorobanExpr::CastAs { target_type, .. } if target_type == "Val"),
            "{out:?}"
        );
        let list = SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral("deposit".into()),
                issue68_read("A"),
            ])),
            target_type: "Vec<Val>".into(),
        };
        let out = annotate_gets_in_place(list);
        assert_eq!(
            dbg68(&out).matches("target_type: \"Val\"").count(),
            1,
            "{out:?}"
        );
    }

    /// PR #293 review: a pushed read that has a default takes its type from
    /// the default (`0` is no `Val`), and its result is converted.
    #[test]
    fn a_pushed_read_with_a_default_keeps_its_type_and_is_converted() {
        let with_default = |miss: SorobanExpr| SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("K".into())),
            unwrap: false,
            on_missing: Some(Box::new(miss)),
        };
        let body = |pushed: SorobanExpr| {
            vec![
                issue68_let(
                    4,
                    true,
                    SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("deposit".into())]),
                ),
                SorobanStmt::Expr(issue68_call(
                    SorobanExpr::Local(4),
                    "push_back",
                    vec![pushed],
                )),
                issue68_publish(SorobanExpr::Local(4), issue68_param("amount")),
            ]
        };
        let pushed = |out: &[SorobanStmt]| {
            let SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) = &out[1] else {
                panic!("{out:?}");
            };
            args[0].clone()
        };
        let own_type = |e: &SorobanExpr| match e {
            SorobanExpr::CastAs { value, target_type } if target_type == "Val" => match &**value {
                SorobanExpr::CastAs { value, target_type }
                    if matches!(**value, SorobanExpr::StorageGet { .. }) =>
                {
                    Some(target_type.clone())
                }
                _ => None,
            },
            _ => None,
        };
        {
            cov_mark::check!(pushed_read_with_a_default_is_converted);
            let out = val_lists_grown_by_pushes(body(with_default(SorobanExpr::U32Literal(0))));
            assert_eq!(own_type(&pushed(&out)).as_deref(), Some("_"), "{out:?}");
        }
        let out =
            val_lists_grown_by_pushes(body(with_default(SorobanExpr::CollectionNew("Vec".into()))));
        assert_eq!(
            own_type(&pushed(&out)).as_deref(),
            Some("Vec<Val>"),
            "{out:?}"
        );
        // A read with no default is a `Val` itself.
        let out = val_lists_grown_by_pushes(body(issue68_read("K")));
        assert!(
            matches!(pushed(&out), SorobanExpr::CastAs { value, target_type }
                if target_type == "Val" && matches!(*value, SorobanExpr::StorageGet { .. })),
            "{out:?}"
        );
    }

    /// PR #293 review: a deployed contract's address, bound once, is moved
    /// by each reader that takes it by value. Every one but the last read
    /// takes a copy.
    #[test]
    fn a_deployed_address_read_again_is_a_copy() {
        let deployed = || SorobanExpr::Local(7);
        let bind = || {
            issue68_let(
                7,
                false,
                issue68_call(
                    issue68_param("deployer"),
                    "deploy_v2",
                    vec![issue68_param("hash"), SorobanExpr::VecConstruct(vec![])],
                ),
            )
        };
        let store = || {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::EnumConstruct {
                    type_name: "Key".into(),
                    variant: "Contracts".into(),
                    fields: vec![deployed()],
                }),
                value: Box::new(SorobanExpr::BoolLiteral(true)),
            })
        };
        let publish = || issue68_publish(SorobanExpr::SymbolLiteral("deploy".into()), deployed());
        let copies = |out: &[SorobanStmt]| dbg68(&out).matches("method: \"clone\"").count();
        {
            cov_mark::check!(deployment_read_again_is_a_copy);
            let out = clone_deployments_read_again(vec![
                bind(),
                store(),
                publish(),
                SorobanStmt::Return(Some(deployed())),
            ]);
            assert_eq!(copies(&out), 2, "{out:?}");
            assert_eq!(
                dbg68(&out[3]),
                dbg68(&SorobanStmt::Return(Some(deployed()))),
                "the last read takes the address itself"
            );
        }
        // Read once: no copy.
        let out = clone_deployments_read_again(vec![bind(), SorobanStmt::Expr(deployed())]);
        assert_eq!(copies(&out), 0, "{out:?}");
        // In a loop every pass reads it again.
        let out = clone_deployments_read_again(vec![
            bind(),
            SorobanStmt::Loop {
                body: vec![publish(), SorobanStmt::Break],
            },
        ]);
        assert_eq!(copies(&out), 1, "{out:?}");
        // Read by reference after the last reader by value: that one copies.
        let out = clone_deployments_read_again(vec![
            bind(),
            publish(),
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(deployed()))),
        ]);
        assert_eq!(copies(&out), 1, "{out:?}");
        // Another address is left alone.
        let out = clone_deployments_read_again(vec![
            issue68_let(7, false, issue68_param("admin")),
            store(),
            publish(),
        ]);
        assert_eq!(copies(&out), 0, "{out:?}");
    }

    /// PR #293 review: a digest bound to a name keys a map and is returned
    /// as the bytes it holds.
    #[test]
    fn a_bound_digest_is_bytes_where_it_keys_a_map_or_is_returned() {
        use stellar_xdr::{ScSpecTypeBytesN, ScSpecTypeTuple};
        let digest = || SorobanExpr::Local(13);
        let bind = |value: SorobanExpr| issue68_let(13, false, value);
        let sha = || SorobanExpr::CryptoSha256(Box::new(issue68_param("b")));
        let set = || {
            SorobanStmt::Expr(issue68_call(
                issue68_param("pools"),
                "set",
                vec![
                    issue68_call(digest(), "clone", vec![]),
                    issue68_param("pool"),
                ],
            ))
        };
        let pair = ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: vec![
                ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 32 }),
                ScSpecTypeDef::Address,
            ]
            .try_into()
            .unwrap(),
        }));
        let tail = || {
            SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![
                digest(),
                issue68_param("pool"),
            ]))
        };
        let as_bytes = |out: &[SorobanStmt]| dbg68(&out).matches("method: \"to_bytes\"").count();
        {
            cov_mark::check!(bound_digest_written_as_bytes);
            let out = bound_digests_as_bytes(vec![bind(sha()), set(), tail()], Some(&pair));
            assert_eq!(as_bytes(&out), 2, "{out:?}");
            assert!(!dbg68(&out).contains("method: \"clone\""), "{out:?}");
        }
        // Returned as anything else, it is left alone.
        let out = bound_digests_as_bytes(vec![bind(sha()), tail()], None);
        assert_eq!(as_bytes(&out), 0, "{out:?}");
        // A name bound to something else is no digest.
        let out =
            bound_digests_as_bytes(vec![bind(issue68_param("h")), set(), tail()], Some(&pair));
        assert_eq!(as_bytes(&out), 0, "{out:?}");
    }

    #[test]
    fn a_returned_list_of_holes_is_one_hole() {
        let holes = || SorobanExpr::VecConstruct(vec![SorobanExpr::UnknownVal; 2]);
        {
            cov_mark::check!(returned_list_of_holes_is_a_hole);
            let out = hole_returned_lists_of_holes(vec![SorobanStmt::Expr(holes())], true);
            assert_eq!(
                dbg68(&out),
                dbg68(&vec![SorobanStmt::Expr(SorobanExpr::UnknownVal)])
            );
        }
        let out = hole_returned_lists_of_holes(
            vec![SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![
                holes(),
                issue68_param("shares"),
            ]))],
            true,
        );
        assert_eq!(
            dbg68(&out),
            dbg68(&vec![SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![
                SorobanExpr::UnknownVal,
                issue68_param("shares")
            ]))])
        );
        // Not the function's value: a statement, or a function returning
        // nothing.
        let stmts = vec![
            SorobanStmt::Expr(holes()),
            SorobanStmt::Expr(issue68_param("x")),
        ];
        assert_eq!(
            dbg68(&hole_returned_lists_of_holes(stmts.clone(), true)),
            dbg68(&stmts)
        );
        let stmts = vec![SorobanStmt::Expr(holes())];
        assert_eq!(
            dbg68(&hole_returned_lists_of_holes(stmts.clone(), false)),
            dbg68(&stmts)
        );
    }

    /// aqua's `deposit` starts its event's topics with the event's name and
    /// pushes the pool's two token addresses (issue #68).
    #[test]
    fn a_topics_list_grown_by_pushes_is_a_list_of_vals() {
        let stmts = |extra: Option<SorobanStmt>| {
            let mut v = vec![
                issue68_let(
                    4,
                    true,
                    SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("deposit".into())]),
                ),
                SorobanStmt::Loop {
                    body: vec![
                        SorobanStmt::Expr(issue68_call(
                            SorobanExpr::Local(4),
                            "push_back",
                            vec![issue68_param("token")],
                        )),
                        SorobanStmt::Break,
                    ],
                },
            ];
            v.extend(extra);
            v.push(issue68_publish(
                SorobanExpr::Local(4),
                issue68_param("amounts"),
            ));
            v
        };
        {
            cov_mark::check!(pushed_topics_list_is_a_list_of_vals);
            let out = val_lists_grown_by_pushes(stmts(None));
            assert!(
                matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                    if target_type == "Vec<Val>"),
                "{out:?}"
            );
            let text = format!("{:?}", out[1]);
            assert!(
                text.contains("CastAs { value: Param(\"token\"), target_type: \"Val\" }"),
                "{text}"
            );
        }
        // Another reader may need the items' own type.
        let len = SorobanStmt::Expr(issue68_call(SorobanExpr::Local(4), "len", vec![]));
        let before = stmts(Some(len));
        assert_eq!(
            dbg68(&val_lists_grown_by_pushes(before.clone())),
            dbg68(&before)
        );
    }

    #[test]
    fn values_of_an_impossible_type_are_holes() {
        let call = |return_type: Option<&str>| {
            issue68_let(
                2,
                false,
                SorobanExpr::InvokeContract {
                    address: Box::new(issue68_param("gauge")),
                    function: Box::new(SorobanExpr::SymbolLiteral("get_reward_token".into())),
                    args: vec![],
                    return_type: return_type.map(str::to_string),
                    site: crate::ir::CallSite::NONE,
                },
            )
        };
        let publish = || issue68_publish(SorobanExpr::Local(2), issue68_param("data"));
        {
            cov_mark::check!(scalar_call_result_is_no_topics);
            let out = hole_values_of_an_impossible_type(vec![call(Some("Address")), publish()]);
            assert_eq!(
                dbg68(&out[1]),
                dbg68(&issue68_publish(
                    SorobanExpr::UnknownVal,
                    issue68_param("data")
                ))
            );
        }
        // A call of an unknown type may return the topics.
        let before = vec![call(None), publish()];
        assert_eq!(
            dbg68(&hole_values_of_an_impossible_type(before.clone())),
            dbg68(&before)
        );
        {
            cov_mark::check!(collection_stored_into_itself_is_a_hole);
            let into_itself = SorobanStmt::Expr(issue68_call(
                SorobanExpr::Local(3),
                "set",
                vec![
                    SorobanExpr::UnknownVal,
                    issue68_call(SorobanExpr::Local(3), "clone", vec![]),
                ],
            ));
            let out = hole_values_of_an_impossible_type(vec![into_itself]);
            assert_eq!(
                dbg68(&out),
                dbg68(&vec![SorobanStmt::Expr(SorobanExpr::UnknownVal)])
            );
        }
        let other = SorobanStmt::Expr(issue68_call(
            SorobanExpr::Local(3),
            "set",
            vec![SorobanExpr::UnknownVal, SorobanExpr::Local(4)],
        ));
        assert_eq!(
            dbg68(&hole_values_of_an_impossible_type(vec![other.clone()])),
            dbg68(&vec![other])
        );
    }

    /// aqua's `deposit` publishes a list it filled with lost amounts
    /// (issue #68).
    #[test]
    fn a_published_list_of_pushed_holes_is_a_list_of_vals() {
        cov_mark::check!(published_collection_fixes_no_type);
        let out = annotate_uninferable_collections(vec![
            issue68_let(6, true, SorobanExpr::CollectionNew("Vec".into())),
            SorobanStmt::Expr(issue68_call(
                SorobanExpr::Local(6),
                "push_back",
                vec![SorobanExpr::UnknownVal],
            )),
            issue68_publish(SorobanExpr::UnknownVal, SorobanExpr::Local(6)),
        ]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::CastAs { .. },
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// aqua's `apply_upgrade` passes the stored future wasm hash to its
    /// share token's `upgrade` (issue #68).
    #[test]
    fn a_read_passed_to_a_contract_call_is_a_val() {
        let out = annotate_gets_in_place(SorobanExpr::InvokeContract {
            address: Box::new(issue68_param("token")),
            function: Box::new(SorobanExpr::SymbolLiteral("upgrade".into())),
            args: vec![issue68_param("me"), issue68_read("TokenFutureWASM")],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        });
        let SorobanExpr::InvokeContract { args, .. } = out else {
            panic!("{out:?}");
        };
        assert_eq!(args[0], issue68_param("me"));
        assert!(
            matches!(&args[1], SorobanExpr::CastAs { target_type, .. } if target_type == "Val"),
            "{args:?}"
        );
    }

    #[test]
    fn reads_of_a_bound_list_that_is_published_are_vals() {
        let read = |key: &str| SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral(key.into())),
            unwrap: true,
            on_missing: None,
        };
        let list = || SorobanStmt::Let {
            name: "var_3".into(),
            mutable: false,
            value: SorobanExpr::VecConstruct(vec![read("A"), read("B")]),
        };
        let store = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("N".into())),
            value: Box::new(SorobanExpr::Param("n".into())),
        });
        let publish = SorobanStmt::Expr(SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![SorobanExpr::SymbolLiteral("sync".into())],
            data: Box::new(SorobanExpr::Local(3)),
        });
        let typed = |stmts: &[SorobanStmt]| {
            match &stmts[0] {
            SorobanStmt::Let {
                value: SorobanExpr::VecConstruct(items),
                ..
            } => items
                .iter()
                .filter(|i| {
                    matches!(i, SorobanExpr::CastAs { target_type, .. } if target_type == "Val")
                })
                .count(),
            other => panic!("{other:?}"),
        }
        };
        {
            cov_mark::check!(published_list_reads_annotated);
            let out = annotate_published_list_gets(vec![list(), store.clone(), publish.clone()]);
            assert_eq!(typed(&out), 2, "{out:?}");
        }
        // Read by something else too: left as it is.
        let also_read = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(3)),
            method: "len".into(),
            args: vec![],
        });
        let out = annotate_published_list_gets(vec![list(), also_read, publish.clone()]);
        assert_eq!(typed(&out), 0, "{out:?}");
        // Not published: left as it is.
        let out = annotate_published_list_gets(vec![list(), store]);
        assert_eq!(typed(&out), 0, "{out:?}");
    }

    /// A comparison of two integers of proven, different types is a hole
    /// (issue #66): a `u128` read against a `u32` parameter. Same-type
    /// comparisons, a rebound parameter, and a literal operand are left
    /// alone; the `if` keeps its body.
    /// A comparison with a contract call's untyped (`Val`) result is a
    /// hole (issue #66): aqua-amm's `get_value` readers tested
    /// `invoke::<Val>(..) != 2`, the raw Void payload (E0369). A typed
    /// call's result is compared as written.
    #[test]
    fn a_comparison_with_an_untyped_call_result_is_a_hole() {
        let call = |return_type: Option<&str>| {
            Box::new(SorobanExpr::InvokeContract {
                address: Box::new(SorobanExpr::Param("c".into())),
                function: Box::new(SorobanExpr::SymbolLiteral("get_value".into())),
                args: vec![],
                return_type: return_type.map(Into::into),
                site: crate::ir::CallSite::NONE,
            })
        };
        let guard = |cond| SorobanStmt::If {
            condition: cond,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let two = || Box::new(SorobanExpr::U32Literal(2));
        let body = vec![
            guard(SorobanExpr::Ne(call(None), two())),
            guard(SorobanExpr::Ne(call(Some("u128")), two())),
        ];
        let out = {
            cov_mark::check!(raw_val_comparison_holed);
            hole_cross_width_comparisons(body, &[])
        };
        let cond = |i: usize| match &out[i] {
            SorobanStmt::If {
                condition,
                then_body,
                ..
            } => {
                assert_eq!(then_body.len(), 1, "{out:?}");
                condition.clone()
            }
            other => panic!("not an if: {other:?}"),
        };
        assert_eq!(cond(0), SorobanExpr::UnknownVal, "{out:?}");
        assert!(matches!(cond(1), SorobanExpr::Ne(..)), "{out:?}");
    }

    #[test]
    fn a_val_tag_comparison_is_a_hole_and_both_paths_stay() {
        let tag = |e: SorobanExpr| {
            SorobanExpr::Eq(
                Box::new(SorobanExpr::ValTag(Box::new(e))),
                Box::new(SorobanExpr::ValTagName("VecObject".into())),
            )
        };
        let publish = || SorobanStmt::Expr(SorobanExpr::Param("publish".into()));
        let body = vec![
            SorobanStmt::If {
                condition: tag(SorobanExpr::UnknownVal),
                then_body: vec![publish()],
                else_body: vec![SorobanStmt::Return(None)],
            },
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(tag(SorobanExpr::Param("x".into())))),
                then_body: vec![publish()],
                else_body: vec![],
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![publish()],
                else_body: vec![],
            },
        ];
        let out = {
            cov_mark::check!(val_tag_comparison_holed);
            hole_val_tag_comparisons(body)
        };
        let parts = |i: usize| match &out[i] {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => (condition.clone(), then_body.len(), else_body.len()),
            other => panic!("not an if: {other:?}"),
        };
        assert_eq!(parts(0), (SorobanExpr::UnknownVal, 1, 1), "{out:?}");
        assert_eq!(parts(1), (SorobanExpr::UnknownVal, 1, 0), "{out:?}");
        assert_eq!(parts(2), (SorobanExpr::Param("c".into()), 1, 0), "{out:?}");
    }

    #[test]
    fn a_field_read_of_a_get_its_has_guards_is_unwrapped() {
        let key = || SorobanExpr::SymbolLiteral("Swap".into());
        let get = || SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(key()),
                unwrap: false,
                on_missing: None,
            }),
            target_type: "Swap".into(),
        };
        let has = || SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: Box::new(key()),
        };
        let field = |n: &str| SorobanExpr::FieldAccess {
            object: Box::new(SorobanExpr::NamedLocal(n.into())),
            field: "unlock_time".into(),
        };
        let let_ = |n: &str, value| SorobanStmt::Let {
            name: n.into(),
            mutable: false,
            value,
        };
        let body = vec![
            let_("exists", has()),
            SorobanStmt::If {
                condition: SorobanExpr::NamedLocal("exists".into()),
                then_body: vec![
                    let_("swap", get()),
                    let_("t", field("swap")),
                    // Read whole: stays an `Option`.
                    let_("whole", get()),
                    SorobanStmt::Return(Some(SorobanExpr::NamedLocal("whole".into()))),
                ],
                else_body: vec![],
            },
            // Not under the guard.
            let_("bare", get()),
            let_("u", field("bare")),
        ];
        let out = {
            cov_mark::check!(present_field_read_get_unwrapped);
            unwrap_present_field_read_gets(body)
        };
        let unwraps = |s: &SorobanStmt| {
            matches!(s, SorobanStmt::Let { value: SorobanExpr::CastAs { value, .. }, .. }
                if matches!(value.as_ref(), SorobanExpr::StorageGet { unwrap: true, .. }))
        };
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}")
        };
        assert!(unwraps(&then_body[0]), "{out:?}");
        assert!(!unwraps(&then_body[2]), "{out:?}");
        assert!(!unwraps(&out[2]), "{out:?}");
    }

    #[test]
    fn an_untyped_call_result_called_next_is_an_address() {
        let call = |address: SorobanExpr, f: &str| SorobanExpr::InvokeContract {
            address: Box::new(address),
            function: Box::new(SorobanExpr::SymbolLiteral(f.into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let let_call = |n: &str| SorobanStmt::Let {
            name: n.into(),
            mutable: false,
            value: call(SorobanExpr::Param("factory".into()), "query"),
        };
        let body = vec![
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![
                    let_call("q"),
                    SorobanStmt::Assign {
                        target: "var_17".into(),
                        value: SorobanExpr::NamedLocal("q".into()),
                    },
                ],
                else_body: vec![],
            },
            SorobanStmt::Expr(call(SorobanExpr::Local(17), "swap")),
            let_call("p"),
            SorobanStmt::Expr(call(SorobanExpr::NamedLocal("p".into()), "swap")),
            // Not called next: left alone.
            let_call("r"),
            SorobanStmt::Expr(SorobanExpr::Param("other".into())),
            SorobanStmt::Expr(call(SorobanExpr::NamedLocal("r".into()), "swap")),
        ];
        let out = {
            cov_mark::check!(called_address_typed);
            type_called_addresses(body)
        };
        let ret = |s: &SorobanStmt| match s {
            SorobanStmt::Let {
                value: SorobanExpr::InvokeContract { return_type, .. },
                ..
            } => return_type.clone(),
            other => panic!("{other:?}"),
        };
        let SorobanStmt::If { then_body, .. } = &out[0] else {
            panic!("{out:?}")
        };
        assert_eq!(ret(&then_body[0]).as_deref(), Some("Address"));
        assert_eq!(ret(&out[2]).as_deref(), Some("Address"));
        assert_eq!(ret(&out[4]), None);
    }

    #[test]
    fn a_field_read_off_a_hole_keyed_get_is_a_hole() {
        let read = |key: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::StorageGet {
                    storage_type: StorageType::Temporary,
                    key: Box::new(key),
                    unwrap: true,
                    on_missing: None,
                }),
                field: "bid".into(),
            })
        };
        let out = {
            cov_mark::check!(hole_keyed_field_read_holed);
            hole_field_reads_of_hole_keyed_gets(vec![
                read(SorobanExpr::UnknownVal),
                read(SorobanExpr::Param("k".into())),
            ])
        };
        assert!(
            matches!(out[0], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        assert!(
            matches!(out[1], SorobanStmt::Expr(SorobanExpr::FieldAccess { .. })),
            "a known key is kept: {out:?}"
        );
    }

    #[test]
    fn a_comparison_of_a_hole_with_a_literal_is_a_hole() {
        let b = |e| Box::new(e);
        let rooted = SorobanExpr::MethodCall {
            object: b(SorobanExpr::ValConvert {
                value: b(SorobanExpr::UnknownVal),
                target_type: "i256_div".into(),
            }),
            method: "len".into(),
            args: vec![],
        };
        let body = vec![
            SorobanStmt::Expr(SorobanExpr::Ge(b(rooted), b(SorobanExpr::I64Literal(1)))),
            SorobanStmt::Expr(SorobanExpr::Lt(
                b(SorobanExpr::Param("x".into())),
                b(SorobanExpr::I64Literal(1)),
            )),
        ];
        let out = {
            cov_mark::check!(hole_literal_comparison_holed);
            hole_hole_literal_comparisons(body)
        };
        assert!(
            matches!(out[0], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        assert!(
            matches!(out[1], SorobanStmt::Expr(SorobanExpr::Lt(..))),
            "{out:?}"
        );
    }

    #[test]
    fn a_round_trip_or_membership_only_read_is_typed() {
        let key = || SorobanExpr::EnumConstruct {
            type_name: "DataKey".into(),
            variant: "AllRecordData".into(),
            fields: vec![],
        };
        let get = || SorobanExpr::StorageGet {
            storage_type: StorageType::Persistent,
            key: Box::new(key()),
            unwrap: true,
            on_missing: None,
        };
        let let_ = |n: &str| SorobanStmt::Let {
            name: n.into(),
            mutable: false,
            value: get(),
        };
        let set = |n: &str| {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Persistent,
                key: Box::new(key()),
                value: Box::new(SorobanExpr::NamedLocal(n.into())),
            })
        };
        let has = |n: &str, p: &str| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal(n.into())),
                method: "contains_key".into(),
                args: vec![SorobanExpr::Param(p.into())],
            })
        };
        let params = [FnParam {
            name: "token".into(),
            type_def: ScSpecTypeDef::Address,
        }];
        let body = vec![
            let_("rt"),
            set("rt"),
            let_("m"),
            has("m", "token"),
            // Used otherwise as well: left to inference.
            let_("other"),
            has("other", "token"),
            SorobanStmt::Return(Some(SorobanExpr::NamedLocal("other".into()))),
        ];
        let out = {
            cov_mark::check!(round_trip_or_membership_get_annotated);
            annotate_round_trip_and_membership_gets(body, &params)
        };
        let ann = |i: usize| match &out[i] {
            SorobanStmt::Let {
                value: SorobanExpr::CastAs { target_type, .. },
                ..
            } => Some(target_type.clone()),
            _ => None,
        };
        assert_eq!(ann(0).as_deref(), Some("Val"));
        assert_eq!(ann(2).as_deref(), Some("Map<Address, Val>"));
        assert_eq!(ann(4), None);
    }

    #[test]
    fn arithmetic_on_a_bool_literal_is_a_hole() {
        let b = |e| Box::new(e);
        let body = vec![SorobanStmt::Return(Some(SorobanExpr::Lt(
            b(SorobanExpr::Sub(
                b(SorobanExpr::BoolLiteral(false)),
                b(SorobanExpr::Param("x".into())),
            )),
            b(SorobanExpr::Add(
                b(SorobanExpr::Param("x".into())),
                b(SorobanExpr::U32Literal(1)),
            )),
        )))];
        let out = {
            cov_mark::check!(bool_arithmetic_holed);
            hole_bool_arithmetic(body)
        };
        let SorobanStmt::Return(Some(SorobanExpr::Lt(l, r))) = &out[0] else {
            panic!("{out:?}");
        };
        assert_eq!(**l, SorobanExpr::UnknownVal, "{out:?}");
        assert!(matches!(**r, SorobanExpr::Add(..)), "{out:?}");
    }

    #[test]
    fn an_unread_length_of_a_contract_type_argument_is_dropped() {
        let udt = ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
            name: "FeeConfig".try_into().unwrap(),
        });
        let params = [
            FnParam {
                name: "cfg".into(),
                type_def: udt,
            },
            FnParam {
                name: "v".into(),
                type_def: ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                    element_type: Box::new(ScSpecTypeDef::U32),
                })),
            },
        ];
        let len_of = |name: &str, of: &str| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value: SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::Param(of.into())),
                method: "len".into(),
                args: vec![],
            },
        };
        let body = vec![
            len_of("len", "cfg"),
            len_of("n", "cfg"),
            len_of("m", "v"),
            SorobanStmt::Return(Some(SorobanExpr::Add(
                Box::new(SorobanExpr::NamedLocal("n".into())),
                Box::new(SorobanExpr::NamedLocal("m".into())),
            ))),
        ];
        let out = {
            cov_mark::check!(unread_contract_type_length_dropped);
            drop_unread_contract_type_lengths(body, &params)
        };
        // `len` goes; `n` is read; `m` is the length of a real `Vec`.
        assert_eq!(out.len(), 3, "{out:?}");
        assert!(matches!(&out[0], SorobanStmt::Let { name, .. } if name == "n"));
        assert!(matches!(&out[1], SorobanStmt::Let { name, .. } if name == "m"));
    }

    #[test]
    fn a_comparison_of_two_integer_widths_is_a_hole() {
        let param = |name: &str, t| FnParam {
            name: name.into(),
            type_def: t,
        };
        let params = [
            param("idx", ScSpecTypeDef::U32),
            param("other", ScSpecTypeDef::U32),
        ];
        let read = SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: Box::new(SorobanExpr::SymbolLiteral("R".into())),
                unwrap: true,
                on_missing: None,
            }),
            target_type: "u128".into(),
        };
        let guard = |cond| SorobanStmt::If {
            condition: cond,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let r = || Box::new(SorobanExpr::NamedLocal("reserve".into()));
        let body = vec![
            SorobanStmt::Let {
                name: "reserve".into(),
                mutable: false,
                value: read,
            },
            guard(SorobanExpr::Select {
                cond: Box::new(SorobanExpr::Eq(
                    r(),
                    Box::new(SorobanExpr::Param("idx".into())),
                )),
                then_val: Box::new(SorobanExpr::BoolLiteral(true)),
                else_val: Box::new(SorobanExpr::BoolLiteral(false)),
            }),
            guard(SorobanExpr::Lt(r(), Box::new(SorobanExpr::U32Literal(3)))),
            guard(SorobanExpr::Eq(
                Box::new(SorobanExpr::Param("idx".into())),
                Box::new(SorobanExpr::Param("other".into())),
            )),
        ];
        let out = {
            cov_mark::check!(cross_width_comparison_holed);
            hole_cross_width_comparisons(body, &params)
        };
        let cond = |i: usize| match &out[i] {
            SorobanStmt::If {
                condition,
                then_body,
                ..
            } => {
                assert_eq!(then_body.len(), 1, "{out:?}");
                condition.clone()
            }
            other => panic!("not an if: {other:?}"),
        };
        assert!(
            matches!(cond(1), SorobanExpr::Select { cond, .. } if *cond == SorobanExpr::UnknownVal),
            "{out:?}"
        );
        assert!(matches!(cond(2), SorobanExpr::Lt(..)), "{out:?}");
        assert!(matches!(cond(3), SorobanExpr::Eq(..)), "{out:?}");
    }

    fn tuple_of(types: Vec<ScSpecTypeDef>) -> ScSpecTypeDef {
        ScSpecTypeDef::Tuple(Box::new(stellar_xdr::ScSpecTypeTuple {
            value_types: types.try_into().unwrap(),
        }))
    }

    fn read(object: SorobanExpr, method: &str, i: SorobanExpr) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(object),
            method: method.into(),
            args: vec![i],
        }
    }

    fn tfield(object: SorobanExpr, f: &str) -> SorobanExpr {
        SorobanExpr::FieldAccess {
            object: Box::new(object),
            field: f.into(),
        }
    }

    /// A constant element read of a tuple is its field: of a tuple
    /// parameter, of a `Vec`-of-tuples element, and through a `let`
    /// (issue #73).
    /// A `match` on a hole over some of an enum's variants gets a `_ =>
    /// todo!()` arm; one over all of them, or on a known value, is kept as
    /// it is (issue #149).
    #[test]
    fn a_hole_match_over_some_variants_gets_a_hole_arm() {
        use stellar_xdr::{
            ScSpecUdtUnionCaseTupleV0, ScSpecUdtUnionCaseV0, ScSpecUdtUnionV0, StringM, VecM,
        };
        let case = |n: &str| {
            ScSpecUdtUnionCaseV0::TupleV0(ScSpecUdtUnionCaseTupleV0 {
                doc: StringM::default(),
                name: n.try_into().unwrap(),
                type_: VecM::try_from(vec![ScSpecTypeDef::Address]).unwrap(),
            })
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
        registry.unions.insert(
            "Asset".into(),
            ScSpecUdtUnionV0 {
                doc: StringM::default(),
                lib: StringM::default(),
                name: "Asset".try_into().unwrap(),
                cases: VecM::try_from(vec![case("Stellar"), case("Other")]).unwrap(),
            },
        );
        let arm = |v: &str| MatchArm {
            pattern: MatchPattern::EnumVariant {
                type_name: "Asset".into(),
                variant: v.into(),
                bindings: vec![],
            },
            body: vec![SorobanStmt::Return(Some(SorobanExpr::UnknownVal))],
        };
        let arms_after = |scrutinee: SorobanExpr, arms: Vec<MatchArm>| {
            let out = complete_hole_scrutinee_matches(
                vec![SorobanStmt::Loop {
                    body: vec![SorobanStmt::Match { scrutinee, arms }],
                }],
                &registry,
            );
            let [SorobanStmt::Loop { body }] = out.as_slice() else {
                panic!("{out:?}")
            };
            let [SorobanStmt::Match { arms, .. }] = body.as_slice() else {
                panic!("{body:?}")
            };
            arms.clone()
        };
        let arms = arms_after(SorobanExpr::UnknownVal, vec![arm("Stellar")]);
        assert_eq!(arms.len(), 2);
        assert!(matches!(arms[1].pattern, MatchPattern::Wildcard));
        assert!(matches!(
            arms[1].body.as_slice(),
            [SorobanStmt::Expr(SorobanExpr::UnknownVal)]
        ));
        assert_eq!(
            arms_after(SorobanExpr::UnknownVal, vec![arm("Stellar"), arm("Other")]).len(),
            2
        );
        // A match on a known value the walk followed into only some arms of
        // gets the same hole arm (issue #66, fxdao-vault's `evict`).
        assert_eq!(
            arms_after(SorobanExpr::Param("a".into()), vec![arm("Stellar")]).len(),
            2
        );
    }

    #[test]
    fn reads_a_tuple_field_by_constant_index() {
        let pair = tuple_of(vec![ScSpecTypeDef::Address, ScSpecTypeDef::I128]);
        let params = vec![
            FnParam {
                name: "cfg".into(),
                type_def: pair.clone(),
            },
            FnParam {
                name: "list".into(),
                type_def: ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                    element_type: Box::new(pair),
                })),
            },
        ];
        let cfg = || SorobanExpr::Param("cfg".into());
        let elem = || {
            read(
                SorobanExpr::Param("list".into()),
                "get_unchecked",
                SorobanExpr::UnknownVal,
            )
        };
        let body = vec![
            SorobanStmt::Expr(read(cfg(), "get_unchecked", SorobanExpr::U32Literal(1))),
            SorobanStmt::Expr(read(elem(), "get_unchecked", SorobanExpr::U32Literal(0))),
            SorobanStmt::Let {
                name: "e".into(),
                mutable: false,
                value: elem(),
            },
            SorobanStmt::Expr(read(
                SorobanExpr::NamedLocal("e".into()),
                "get_unchecked",
                SorobanExpr::U32Literal(1),
            )),
        ];
        let out = tuple_field_reads(body, &params);
        let dbg = |s: &SorobanStmt| format!("{s:?}");
        assert_eq!(dbg(&out[0]), dbg(&SorobanStmt::Expr(tfield(cfg(), "1"))));
        assert_eq!(dbg(&out[1]), dbg(&SorobanStmt::Expr(tfield(elem(), "0"))));
        assert_eq!(
            dbg(&out[3]),
            dbg(&SorobanStmt::Expr(tfield(
                SorobanExpr::NamedLocal("e".into()),
                "1"
            )))
        );
    }

    /// A non-`Copy` field of a named tuple is cloned, so a second read does
    /// not move it twice; one of an element just read is not. A returned
    /// read's `get(N).unwrap()` is the field too.
    #[test]
    fn clones_a_moved_field_and_reads_a_returned_one() {
        let pair = tuple_of(vec![ScSpecTypeDef::Address, ScSpecTypeDef::I128]);
        let params = vec![
            FnParam {
                name: "cfg".into(),
                type_def: pair.clone(),
            },
            FnParam {
                name: "list".into(),
                type_def: ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                    element_type: Box::new(pair),
                })),
            },
        ];
        let cfg = || SorobanExpr::Param("cfg".into());
        let elem = || {
            read(
                SorobanExpr::Param("list".into()),
                "get_unchecked",
                SorobanExpr::UnknownVal,
            )
        };
        let cloned = |e| SorobanExpr::MethodCall {
            object: Box::new(e),
            method: "clone".into(),
            args: vec![],
        };
        let unwrap = |e| SorobanExpr::MethodCall {
            object: Box::new(e),
            method: "unwrap".into(),
            args: vec![],
        };
        let body = vec![
            SorobanStmt::Expr(read(cfg(), "get_unchecked", SorobanExpr::U32Literal(0))),
            SorobanStmt::Expr(read(elem(), "get_unchecked", SorobanExpr::U32Literal(0))),
            SorobanStmt::Return(Some(unwrap(read(cfg(), "get", SorobanExpr::U32Literal(1))))),
        ];
        let out = tuple_field_reads(body, &params);
        let dbg = |s: &SorobanStmt| format!("{s:?}");
        assert_eq!(
            dbg(&out[0]),
            dbg(&SorobanStmt::Expr(cloned(tfield(cfg(), "0"))))
        );
        assert_eq!(dbg(&out[1]), dbg(&SorobanStmt::Expr(tfield(elem(), "0"))));
        assert_eq!(
            dbg(&out[2]),
            dbg(&SorobanStmt::Return(Some(tfield(cfg(), "1"))))
        );
    }

    /// Not a tuple, an index past it or not a constant, or a name bound to
    /// two types: the read is left alone.
    #[test]
    fn leaves_reads_it_cannot_type_as_a_tuple_field() {
        let pair = tuple_of(vec![ScSpecTypeDef::Address, ScSpecTypeDef::I128]);
        let params = vec![
            FnParam {
                name: "cfg".into(),
                type_def: pair,
            },
            FnParam {
                name: "v".into(),
                type_def: ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                    element_type: Box::new(ScSpecTypeDef::Address),
                })),
            },
        ];
        let cfg = || SorobanExpr::Param("cfg".into());
        let x = || SorobanExpr::NamedLocal("x".into());
        let body = vec![
            SorobanStmt::Expr(read(
                SorobanExpr::Param("v".into()),
                "get_unchecked",
                SorobanExpr::U32Literal(0),
            )),
            SorobanStmt::Expr(read(cfg(), "get_unchecked", SorobanExpr::U32Literal(2))),
            SorobanStmt::Expr(read(cfg(), "get_unchecked", SorobanExpr::UnknownVal)),
            SorobanStmt::Expr(read(cfg(), "get", SorobanExpr::U32Literal(0))),
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: cfg(),
            },
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::Param("v".into()),
            },
            SorobanStmt::Expr(read(x(), "get_unchecked", SorobanExpr::U32Literal(0))),
        ];
        let out = tuple_field_reads(body.clone(), &params);
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    /// An `if` on integer literals is a lost condition: a hole, never a
    /// constant (issue #73).
    #[test]
    fn integer_constant_condition_is_a_hole() {
        let panic_if = |condition| SorobanStmt::If {
            condition,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: Vec::new(),
        };
        let not0 = SorobanExpr::Not(Box::new(SorobanExpr::I32Literal(0)));
        let raw = SorobanExpr::Sub(
            Box::new(SorobanExpr::I64Literal(4294967296)),
            Box::new(SorobanExpr::I64Literal(1)),
        );
        let out = guard_broken_constructs(vec![
            panic_if(not0),
            SorobanStmt::Loop {
                body: vec![SorobanStmt::If {
                    condition: raw,
                    then_body: vec![SorobanStmt::Break],
                    else_body: Vec::new(),
                }],
            },
        ]);
        assert!(matches!(
            &out[0],
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                ..
            }
        ));
        let SorobanStmt::Loop { body } = &out[1] else {
            panic!("{out:?}")
        };
        assert!(matches!(
            &body[0],
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                ..
            }
        ));
        // A real condition, and a bool literal, are left alone.
        let x = SorobanExpr::Lt(
            Box::new(SorobanExpr::Param("x".into())),
            Box::new(SorobanExpr::I32Literal(0)),
        );
        let out = guard_broken_constructs(vec![
            panic_if(x.clone()),
            panic_if(SorobanExpr::BoolLiteral(true)),
        ]);
        assert!(matches!(&out[0], SorobanStmt::If { condition, .. } if *condition == x));
        // A comparison with a hole is the hole.
        let lost = SorobanExpr::Lt(
            Box::new(SorobanExpr::UnknownVal),
            Box::new(SorobanExpr::I64Literal(4294967296)),
        );
        let out2 = guard_broken_constructs(vec![panic_if(lost)]);
        assert!(matches!(
            &out2[0],
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                ..
            }
        ));
        assert!(matches!(
            &out[1],
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                ..
            }
        ));
    }

    #[test]
    fn lifetime_extensions_are_found_under_the_matching_has_only() {
        let key = SorobanExpr::Param("k".into());
        let other = SorobanExpr::Param("other".into());
        let has = |k: &SorobanExpr| SorobanExpr::StorageHas {
            storage_type: StorageType::Temporary,
            key: Box::new(k.clone()),
        };
        let extend = |k: &SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::StorageExtendTtl {
                storage_type: StorageType::Temporary,
                key: Box::new(k.clone()),
                threshold: Box::new(SorobanExpr::U32Literal(10)),
                extend_to: Box::new(SorobanExpr::U32Literal(20)),
            })
        };
        // Raw shape: nested under an argument check, `has == 1`, the
        // extension below other statements, plus one for a different key.
        let body = vec![SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::If {
                condition: SorobanExpr::Eq(
                    Box::new(has(&key)),
                    Box::new(SorobanExpr::I64Literal(1)),
                ),
                then_body: vec![SorobanStmt::Block(vec![extend(&key)]), extend(&other)],
                else_body: vec![],
            }],
            else_body: vec![],
        }];
        assert_eq!(count_lifetime_extensions(&body), 2);
        let (guarded, n) =
            lifetime_extensions_under_has(&body, &StorageType::Temporary, &key).expect("found");
        assert_eq!(n, 1, "the other key's extension is not this getter's");
        let SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } = guarded
        else {
            panic!("guarded statement is an if");
        };
        assert_eq!(condition, has(&key));
        assert_eq!(then_body.len(), 1);
        assert!(else_body.is_empty());
        // An extension behind a further condition, or after an early exit,
        // does not run whenever the key exists: it is not collected.
        let wrap = |inner: Vec<SorobanStmt>| {
            vec![SorobanStmt::If {
                condition: has(&key),
                then_body: inner,
                else_body: vec![],
            }]
        };
        let conditional = wrap(vec![SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![extend(&key)],
            else_body: vec![],
        }]);
        assert_eq!(count_lifetime_extensions(&conditional), 1);
        assert!(
            lifetime_extensions_under_has(&conditional, &StorageType::Temporary, &key).is_none()
        );
        let after_exit = wrap(vec![
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                then_body: vec![SorobanStmt::Return(None)],
                else_body: vec![],
            },
            extend(&key),
        ]);
        assert!(
            lifetime_extensions_under_has(&after_exit, &StorageType::Temporary, &key).is_none()
        );
        // A loop that only breaks out of itself falls through to the
        // extension.
        let after_loop = wrap(vec![
            SorobanStmt::Loop {
                body: vec![SorobanStmt::Break],
            },
            extend(&key),
        ]);
        assert!(
            lifetime_extensions_under_has(&after_loop, &StorageType::Temporary, &key).is_some()
        );
        // No `has` for the key: nothing to place.
        assert!(lifetime_extensions_under_has(&body, &StorageType::Persistent, &key).is_none());
    }
    use crate::ir::soroban_ir::StorageType;

    fn remove(key: &str) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::StorageRemove {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::Param(key.into())),
        })
    }

    // ----- Detector 4: unbound / `!`-bound local uses -----

    fn named(n: &str) -> SorobanExpr {
        SorobanExpr::NamedLocal(n.into())
    }

    #[test]
    fn self_referential_let_and_downstream_uses_husk() {
        // `let var_2 = var_2.append(x);` — the init's self-reference is an
        // undeclared use → UnknownVal; the binding becomes `!`-rooted, so the
        // later `sha256(&var_2)` use husks too.
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::MethodCall {
                    object: Box::new(named("var_2")),
                    method: "append".into(),
                    args: vec![SorobanExpr::Param("x".into())],
                },
            },
            SorobanStmt::Expr(SorobanExpr::CryptoSha256(Box::new(named("var_2")))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Let { value, .. } = &out[0] else {
            panic!("let expected");
        };
        let SorobanExpr::MethodCall { object, .. } = value else {
            panic!("method call expected");
        };
        assert!(matches!(**object, SorobanExpr::UnknownVal));
        let SorobanStmt::Expr(SorobanExpr::CryptoSha256(arg)) = &out[1] else {
            panic!("sha256 expected");
        };
        assert!(matches!(**arg, SorobanExpr::UnknownVal));
    }

    #[test]
    fn never_bound_local_uses_husk_but_mixed_bindings_stay() {
        // All-`!` bindings → uses husk.
        let stmts = vec![
            SorobanStmt::Let {
                name: "a".into(),
                mutable: false,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Expr(SorobanExpr::CryptoSha256(Box::new(named("a")))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Expr(SorobanExpr::CryptoSha256(arg)) = &out[1] else {
            panic!("sha256 expected");
        };
        assert!(matches!(**arg, SorobanExpr::UnknownVal));

        // A later REAL assignment: the `let` unifies to the real type (the
        // `todo!()` init coerces), so uses must stay untouched.
        let stmts = vec![
            SorobanStmt::Let {
                name: "a".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Assign {
                target: "a".into(),
                value: SorobanExpr::U32Literal(5),
            },
            SorobanStmt::Expr(SorobanExpr::CryptoSha256(Box::new(named("a")))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Expr(SorobanExpr::CryptoSha256(arg)) = &out[2] else {
            panic!("sha256 expected");
        };
        assert!(matches!(**arg, SorobanExpr::NamedLocal(_)));
    }

    #[test]
    fn never_ness_flows_through_bindings() {
        // `let a = todo!(); let b = a.len(); use(b)` — b is `!`-rooted only
        // once `a` is known never-bound (the fixpoint), so use(b) husks.
        let stmts = vec![
            SorobanStmt::Let {
                name: "a".into(),
                mutable: false,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Let {
                name: "b".into(),
                mutable: false,
                value: SorobanExpr::MethodCall {
                    object: Box::new(named("a")),
                    method: "len".into(),
                    args: vec![],
                },
            },
            SorobanStmt::Return(Some(named("b"))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Return(Some(e)) = &out[2] else {
            panic!("return expected");
        };
        assert!(matches!(e, SorobanExpr::UnknownVal));
    }

    #[test]
    fn branch_scoped_binding_use_after_join_husks() {
        // `if c { let x = 5; } use(x)` — x is not visible after the join; the
        // use is E0425 and the value at that point is genuinely unknown.
        let stmts = vec![
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![SorobanStmt::Let {
                    name: "x".into(),
                    mutable: false,
                    value: SorobanExpr::U32Literal(5),
                }],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(named("x"))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Return(Some(e)) = &out[1] else {
            panic!("return expected");
        };
        assert!(matches!(e, SorobanExpr::UnknownVal));
    }

    #[test]
    fn declared_locals_params_and_loop_vars_untouched() {
        let params = vec![FnParam {
            name: "p".into(),
            type_def: ScSpecTypeDef::U32,
        }];
        let stmts = vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::Param("p".into()),
            },
            SorobanStmt::For {
                var: "i".into(),
                start: SorobanExpr::U32Literal(0),
                end: SorobanExpr::U32Literal(3),
                step: 1,
                body: vec![SorobanStmt::Expr(SorobanExpr::Add(
                    Box::new(named("x")),
                    Box::new(named("i")),
                ))],
            },
            SorobanStmt::Return(Some(named("x"))),
        ];
        let out = husk_unbound_local_uses(stmts.clone(), &params);
        // Nothing husked: x is let-bound to a real value, i is a for-var.
        let SorobanStmt::For { body, .. } = &out[1] else {
            panic!("for expected");
        };
        let SorobanStmt::Expr(SorobanExpr::Add(a, b)) = &body[0] else {
            panic!("add expected");
        };
        assert!(matches!(**a, SorobanExpr::NamedLocal(_)));
        assert!(matches!(**b, SorobanExpr::NamedLocal(_)));
        let SorobanStmt::Return(Some(e)) = &out[2] else {
            panic!("return expected");
        };
        assert!(matches!(e, SorobanExpr::NamedLocal(_)));
    }

    #[test]
    fn shadowed_mixed_bindings_conservatively_untouched() {
        // Outer `let x = 5;` + inner shadowing `let x = todo!();` share the
        // name, so the real outer RHS disqualifies `x` from the never set —
        // the inner use stays as-is (a withheld husk, never a wrong one).
        let stmts = vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: SorobanExpr::U32Literal(5),
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![
                    SorobanStmt::Let {
                        name: "x".into(),
                        mutable: false,
                        value: SorobanExpr::UnknownVal,
                    },
                    SorobanStmt::Expr(SorobanExpr::CryptoSha256(Box::new(named("x")))),
                ],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(named("x"))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("if expected");
        };
        let SorobanStmt::Expr(SorobanExpr::CryptoSha256(arg)) = &then_body[1] else {
            panic!("sha256 expected");
        };
        assert!(matches!(**arg, SorobanExpr::NamedLocal(_)));
        let SorobanStmt::Return(Some(e)) = &out[2] else {
            panic!("return expected");
        };
        assert!(matches!(e, SorobanExpr::NamedLocal(_)));
    }

    #[test]
    fn local_index_form_matches_let_name() {
        // `Local(2)` renders as `var_2` — it must count as a use of the
        // let-bound name `var_2`, in both directions.
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(2))),
        ];
        let out = husk_unbound_local_uses(stmts, &[]);
        let SorobanStmt::Return(Some(e)) = &out[1] else {
            panic!("return expected");
        };
        assert!(matches!(e, SorobanExpr::UnknownVal));
    }

    #[test]
    fn drops_break_outside_loop() {
        let out = guard_broken_constructs(vec![remove("a"), SorobanStmt::Break]);
        assert_eq!(out.len(), 1, "stray break should be dropped: {out:?}");
        assert!(matches!(out[0], SorobanStmt::Expr(_)));
    }

    #[test]
    fn keeps_break_inside_loop() {
        let out = guard_broken_constructs(vec![SorobanStmt::Loop {
            body: vec![remove("a"), SorobanStmt::Break],
        }]);
        let SorobanStmt::Loop { body } = &out[0] else {
            panic!("expected loop, got {out:?}");
        };
        assert!(
            matches!(body.last(), Some(SorobanStmt::Break)),
            "in-loop break must be preserved: {body:?}"
        );
    }

    #[test]
    fn drops_break_outside_loop_but_keeps_nested_in_loop() {
        // A break inside `if` inside a loop is in-loop; a break inside `if` at
        // top level is not.
        let in_loop = SorobanStmt::Loop {
            body: vec![SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Break],
                else_body: vec![],
            }],
        };
        let top_if = SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![SorobanStmt::Continue],
            else_body: vec![],
        };
        let out = guard_broken_constructs(vec![in_loop, top_if]);
        let SorobanStmt::Loop { body } = &out[0] else {
            panic!("expected loop");
        };
        let SorobanStmt::If { then_body, .. } = &body[0] else {
            panic!("expected if-in-loop");
        };
        assert!(matches!(then_body.as_slice(), [SorobanStmt::Break]));
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("expected top-level if");
        };
        assert!(then_body.is_empty(), "top-level continue should be dropped");
    }

    #[test]
    fn husks_field_access_on_error() {
        // `from_contract_error(8).request_id < resolve_time` → `todo!() < ...`
        let cond = SorobanExpr::Lt(
            Box::new(SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::ContractError {
                    error_code: 8,
                    error_type: None,
                    variant_name: None,
                }),
                field: "request_id".into(),
            }),
            Box::new(SorobanExpr::Param("resolve_time".into())),
        );
        let out = guard_broken_constructs(vec![SorobanStmt::If {
            condition: cond,
            then_body: vec![],
            else_body: vec![],
        }]);
        let SorobanStmt::If { condition, .. } = &out[0] else {
            panic!("expected if");
        };
        let SorobanExpr::Lt(lhs, _) = condition else {
            panic!("expected Lt");
        };
        assert!(
            matches!(**lhs, SorobanExpr::UnknownVal),
            "field access on Error should husk to UnknownVal: {lhs:?}"
        );
    }

    #[test]
    fn leaves_normal_field_access() {
        let access = SorobanExpr::FieldAccess {
            object: Box::new(SorobanExpr::Param("cfg".into())),
            field: "threshold".into(),
        };
        let out = guard_broken_constructs(vec![SorobanStmt::Expr(access.clone())]);
        assert!(matches!(
            &out[0],
            SorobanStmt::Expr(SorobanExpr::FieldAccess { .. })
        ));
    }

    /// `match todo!() { p => a, _ => b }` panics before testing `p`: it is
    /// `if todo!() { a } else { b }`, and the guessed `p` is gone (#66).
    #[test]
    fn a_match_on_a_hole_is_an_if_on_it() {
        cov_mark::check!(never_rooted_match_is_a_hole_condition);
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::UnknownVal,
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "DataKey".into(),
                        variant: "TokenA".into(),
                        bindings: vec![],
                    },
                    body: vec![],
                },
                MatchArm {
                    pattern: MatchPattern::Wildcard,
                    body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                },
            ],
        }];
        let out = husk_integer_conditions(stmts);
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::If { condition: SorobanExpr::UnknownVal, then_body, else_body }]
                    if then_body.is_empty()
                        && matches!(else_body.as_slice(), [SorobanStmt::Expr(SorobanExpr::Panic)])
            ),
            "{out:?}"
        );
    }

    #[test]
    fn promotes_first_undeclared_assignment() {
        // var_11 = 1; var_11 = 2;  →  let mut var_11 = 1; var_11 = 2;
        let out = guard_broken_constructs(vec![
            SorobanStmt::Assign {
                target: "var_11".into(),
                value: SorobanExpr::I64Literal(1),
            },
            SorobanStmt::Assign {
                target: "var_11".into(),
                value: SorobanExpr::I64Literal(2),
            },
        ]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { name, mutable: true, .. } if name == "var_11"),
            "first assignment should become a `let mut`: {out:?}"
        );
        assert!(
            matches!(&out[1], SorobanStmt::Assign { target, .. } if target == "var_11"),
            "later assignment should stay an assignment: {out:?}"
        );
    }

    #[test]
    fn promotes_undeclared_assignment_in_both_branches() {
        // if c { var_9 = 1 } else { var_9 = 2 }  →  each branch declares its own
        // `let mut var_9` (independent paths; the `seen` set must not carry the
        // then-branch promotion into the else branch).
        let assign = |v: i64| SorobanStmt::Assign {
            target: "var_9".into(),
            value: SorobanExpr::I64Literal(v),
        };
        let out = guard_broken_constructs(vec![SorobanStmt::If {
            condition: SorobanExpr::BoolLiteral(true),
            then_body: vec![assign(1)],
            else_body: vec![assign(2)],
        }]);
        let SorobanStmt::If {
            then_body,
            else_body,
            ..
        } = &out[0]
        else {
            panic!("expected if");
        };
        assert!(
            matches!(&then_body[0], SorobanStmt::Let { name, .. } if name == "var_9"),
            "then branch should promote: {then_body:?}"
        );
        assert!(
            matches!(&else_body[0], SorobanStmt::Let { name, .. } if name == "var_9"),
            "else branch should promote independently: {else_body:?}"
        );
    }

    #[test]
    fn leaves_assignment_to_declared_var() {
        // let mut x = 0; x = 1;  →  unchanged (x is declared)
        let out = guard_broken_constructs(vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: true,
                value: SorobanExpr::I64Literal(0),
            },
            SorobanStmt::Assign {
                target: "x".into(),
                value: SorobanExpr::I64Literal(1),
            },
        ]);
        assert!(matches!(&out[1], SorobanStmt::Assign { target, .. } if target == "x"));
    }

    #[test]
    fn leaves_assignment_to_for_loop_var() {
        // for i in 0..n { i = expr; }  →  the inner `i = …` must stay an Assign
        // (promoting it would shadow the loop variable).
        let out = guard_broken_constructs(vec![SorobanStmt::For {
            var: "i".into(),
            start: SorobanExpr::I64Literal(0),
            end: SorobanExpr::Param("n".into()),
            step: 1,
            body: vec![SorobanStmt::Assign {
                target: "i".into(),
                value: SorobanExpr::I64Literal(5),
            }],
        }]);
        let SorobanStmt::For { body, .. } = &out[0] else {
            panic!("expected for");
        };
        assert!(
            matches!(&body[0], SorobanStmt::Assign { .. }),
            "assignment to the loop variable must not be promoted: {body:?}"
        );
    }

    #[test]
    fn husks_method_call_on_panic_with_error() {
        let expr = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Panic),
            method: "foo".into(),
            args: vec![],
        };
        let out = guard_broken_constructs(vec![SorobanStmt::Expr(expr)]);
        assert!(matches!(
            &out[0],
            SorobanStmt::Expr(SorobanExpr::UnknownVal)
        ));
    }

    // --- annotate_uninferable_gets ---------------------------------------

    fn get(key: &str) -> SorobanExpr {
        SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::Param(key.into())),
            unwrap: true,
            on_missing: None,
        }
    }

    fn is_val_annotated(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::CastAs { value, target_type }
                if target_type == "Val" && matches!(**value, SorobanExpr::StorageGet { .. })
        )
    }

    #[test]
    fn annotates_discarded_get_in_void_fn() {
        // void fn (returns_value=false): `get(&k);` is discarded → annotate `Val`.
        let out = annotate_uninferable_gets(vec![SorobanStmt::Expr(get("k"))], false);
        assert!(
            matches!(&out[0], SorobanStmt::Expr(e) if is_val_annotated(e)),
            "discarded get in void fn should be Val-annotated: {out:?}"
        );
    }

    #[test]
    fn leaves_tail_get_in_value_fn() {
        // value-returning fn: a trailing `get(&k)` is the inferable return value.
        let out = annotate_uninferable_gets(vec![SorobanStmt::Expr(get("k"))], true);
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::StorageGet { .. })),
            "tail get in a value fn must stay un-annotated (inferable): {out:?}"
        );
    }

    #[test]
    fn annotates_unused_let_get() {
        // `let x = get(&k);` with `x` never referenced → annotate (any fn).
        let out = annotate_uninferable_gets(
            vec![SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: get("k"),
            }],
            true,
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if is_val_annotated(value)),
            "unused let-bound get should be Val-annotated: {out:?}"
        );
    }

    #[test]
    fn leaves_used_let_get() {
        // `let x = get(&k); require_auth(x);` — `x` is used, so `V` is constrained.
        let out = annotate_uninferable_gets(
            vec![
                SorobanStmt::Let {
                    name: "x".into(),
                    mutable: false,
                    value: get("k"),
                },
                SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Param(
                    "x".into(),
                )))),
            ],
            false,
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "used let-bound get must stay un-annotated: {out:?}"
        );
    }

    /// `let x = get(&k).unwrap_or(Vec::new(&env)); x.push_back(todo!());
    /// set(&k, &x);` fixes no element type: read as `Vec<Val>`. Not when
    /// `x` is pushed a known value.
    #[test]
    fn annotates_defaulting_vec_get_only_pushed_holes() {
        let body = |pushed: SorobanExpr| {
            vec![
                SorobanStmt::Let {
                    name: "x".into(),
                    mutable: false,
                    value: SorobanExpr::StorageGet {
                        storage_type: StorageType::Instance,
                        key: Box::new(SorobanExpr::Param("k".into())),
                        unwrap: false,
                        on_missing: Some(Box::new(SorobanExpr::CollectionNew("Vec".into()))),
                    },
                },
                SorobanStmt::Expr(SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::NamedLocal("x".into())),
                    method: "push_back".into(),
                    args: vec![pushed],
                }),
                SorobanStmt::Expr(SorobanExpr::StorageSet {
                    storage_type: StorageType::Instance,
                    key: Box::new(SorobanExpr::Param("k".into())),
                    value: Box::new(SorobanExpr::NamedLocal("x".into())),
                }),
            ]
        };
        cov_mark::check!(hole_filled_collection_get_annotated);
        let out = annotate_uninferable_gets(body(SorobanExpr::UnknownVal), false);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                if target_type == "Vec<soroban_sdk::Val>"),
            "{out:?}"
        );
        let out = annotate_uninferable_gets(body(SorobanExpr::U64Literal(7)), false);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// `let mut x = todo!(); .. x = get(&k);` with `x` never read: nothing
    /// fixes the get's type, so it takes `Val`. Not when `x` is read, nor
    /// when `x` also holds something other than a get.
    #[test]
    fn annotates_get_assigned_to_an_unread_hole() {
        let hole_let = || SorobanStmt::Let {
            name: "x".into(),
            mutable: true,
            value: SorobanExpr::UnknownVal,
        };
        let assign = |value: SorobanExpr| SorobanStmt::Assign {
            target: "x".into(),
            value,
        };
        cov_mark::check!(unused_assigned_get_annotated);
        let out = annotate_uninferable_gets(vec![hole_let(), assign(get("k"))], false);
        assert!(
            matches!(&out[1], SorobanStmt::Assign { value, .. } if is_val_annotated(value)),
            "{out:?}"
        );
        let read = SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Param(
            "x".into(),
        ))));
        let out = annotate_uninferable_gets(vec![hole_let(), assign(get("k")), read], false);
        assert!(
            matches!(&out[1], SorobanStmt::Assign { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "{out:?}"
        );
        let out = annotate_uninferable_gets(
            vec![
                hole_let(),
                assign(get("k")),
                assign(SorobanExpr::I128Literal(0)),
            ],
            false,
        );
        assert!(
            matches!(&out[1], SorobanStmt::Assign { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "{out:?}"
        );
    }

    /// ybx's payout: a read decoded as an `i128` where it is passed on is an
    /// `i128`; passed on as it is, a `Val`; used any other way, left alone.
    #[test]
    fn a_read_only_passed_along_takes_the_type_it_is_decoded_to() {
        let x = || SorobanExpr::NamedLocal("x".into());
        let body = |used: SorobanExpr| {
            vec![
                SorobanStmt::Let {
                    name: "x".into(),
                    mutable: true,
                    value: SorobanExpr::UnknownVal,
                },
                SorobanStmt::Assign {
                    target: "x".into(),
                    value: get("k"),
                },
                SorobanStmt::Expr(SorobanExpr::InvokeContract {
                    address: Box::new(SorobanExpr::Param("t".into())),
                    function: Box::new(SorobanExpr::SymbolLiteral("transfer".into())),
                    args: vec![used],
                    return_type: None,
                    site: crate::ir::CallSite::NONE,
                }),
            ]
        };
        let as_i128 = SorobanExpr::ValConvert {
            value: Box::new(x()),
            target_type: "i128".into(),
        };
        let len = SorobanExpr::MethodCall {
            object: Box::new(x()),
            method: "len".into(),
            args: vec![],
        };
        for (used, want) in [(as_i128, Some("i128")), (x(), Some("Val")), (len, None)] {
            let out = annotate_passed_along_gets(body(used));
            let got = match &out[1] {
                SorobanStmt::Assign {
                    value: SorobanExpr::CastAs { target_type, .. },
                    ..
                } => Some(target_type.as_str()),
                _ => None,
            };
            assert_eq!(got, want, "{out:?}");
        }
    }

    /// comet rebuilds its records through a copy of the stored map: a map of
    /// the struct it is given.
    #[test]
    fn a_map_given_a_struct_through_a_copy_is_a_map_of_it() {
        let bind = |name: &str, value| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value,
        };
        let out = annotate_passed_along_gets(vec![
            bind("m", get("k")),
            bind("c", SorobanExpr::NamedLocal("m".into())),
            SorobanStmt::Expr(m_set(
                "c",
                SorobanExpr::Param("t".into()),
                SorobanExpr::StructConstruct {
                    type_name: "Record".into(),
                    fields: vec![],
                },
            )),
        ]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                if target_type == "Map<_, Record>"),
            "{out:?}"
        );
    }

    /// aqua's `apply_upgrade`: a stored hash it installs is a `BytesN<32>`,
    /// one it publishes a `Val`.
    #[test]
    fn a_read_is_typed_by_the_place_it_is_written_in() {
        let ty = |e: &SorobanExpr| match e {
            SorobanExpr::CastAs { target_type, .. } => target_type.clone(),
            e => panic!("{e:?}"),
        };
        let install = annotate_gets_in_place(SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Env),
            method: "update_current_contract_wasm".into(),
            args: vec![get("k")],
        });
        assert!(
            matches!(&install, SorobanExpr::MethodCall { args, .. } if ty(&args[0]) == "BytesN<32>")
        );
        let event = annotate_gets_in_place(SorobanExpr::PublishEvent {
            event_name: None,
            topics: vec![],
            data: Box::new(SorobanExpr::VecConstruct(vec![get("k")])),
        });
        assert!(
            matches!(&event, SorobanExpr::PublishEvent { data, .. }
                if matches!(data.as_ref(), SorobanExpr::VecConstruct(v) if ty(&v[0]) == "Val")),
            "{event:?}"
        );
    }

    /// aqua's lost page keys: a slot of holes and untyped reads, used only as
    /// a storage key, holds `Val`s. Any other use may give the type.
    #[test]
    fn a_lost_storage_key_is_a_val() {
        let m = || SorobanExpr::NamedLocal("m".into());
        let bind = || SorobanStmt::Let {
            name: "m".into(),
            mutable: true,
            value: SorobanExpr::UnknownVal,
        };
        let read = || SorobanExpr::StorageGet {
            storage_type: StorageType::Persistent,
            key: Box::new(m()),
            unwrap: true,
            on_missing: None,
        };
        let reload = || SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![SorobanStmt::Assign {
                target: "m".into(),
                value: read(),
            }],
            else_body: vec![],
        };
        let out = type_scoped_collections(vec![bind(), reload()]);
        assert!(
            matches!(&out[1], SorobanStmt::If { then_body, .. } if matches!(&then_body[..],
                [SorobanStmt::Assign { value: SorobanExpr::CastAs { target_type, .. }, .. }]
                    if target_type == "Val")),
            "{out:?}"
        );
        let out = type_scoped_collections(vec![bind(), SorobanStmt::Expr(read())]);
        assert_eq!(type_of(&out[0]), Some("Val"), "{out:?}");
        let kept = vec![bind(), reload(), SorobanStmt::Return(Some(m()))];
        assert_eq!(
            format!("{:?}", type_scoped_collections(kept.clone())),
            format!("{kept:?}")
        );
    }

    fn invoke(ty: &str) -> SorobanExpr {
        SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pool".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("get_reserves".into())),
            args: vec![],
            return_type: Some(ty.into()),
            site: crate::ir::CallSite::NONE,
        }
    }

    /// aqua's `swap_chained_strict_receive`: amounts compared to `max_in`, and
    /// once used as a token list, which another vector holds.
    #[test]
    fn a_vector_compared_to_a_number_holds_numbers() {
        let first = || call("get_unchecked", vec![SorobanExpr::U32Literal(0)]);
        let max = FnParam {
            name: "max".into(),
            type_def: ScSpecTypeDef::U128,
        };
        let out = type_vectors_compared_to_params(
            vec![
                new_of("Vec"),
                SorobanStmt::Expr(SorobanExpr::Ge(
                    Box::new(SorobanExpr::Param("max".into())),
                    Box::new(first()),
                )),
                SorobanStmt::Expr(SorobanExpr::MethodCall {
                    object: Box::new(first()),
                    method: "first_index_of".into(),
                    args: vec![SorobanExpr::Param("token".into())],
                }),
            ],
            &[max],
        );
        assert_eq!(type_of(&out[0]), Some("Vec<u128>"), "{out:?}");
        assert!(matches!(out[1], SorobanStmt::Expr(SorobanExpr::Ge(..))));
        assert!(
            matches!(out[2], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        // A number has some methods of its own (PR #270 review).
        let bytes = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(first()),
            method: "to_xdr".into(),
            args: vec![SorobanExpr::Env],
        });
        let max = FnParam {
            name: "max".into(),
            type_def: ScSpecTypeDef::U128,
        };
        let out = type_vectors_compared_to_params(
            vec![
                new_of("Vec"),
                SorobanStmt::Expr(SorobanExpr::Ge(
                    Box::new(SorobanExpr::Param("max".into())),
                    Box::new(first()),
                )),
                bytes.clone(),
            ],
            &[max],
        );
        assert_eq!(format!("{:?}", out[2]), format!("{bytes:?}"));
    }

    /// aqua's `RewardTokensPoolsLiquidity`: a stored map of lists, read where
    /// it is used. A read already typed keeps its type.
    #[test]
    fn a_map_read_in_place_is_typed_by_its_uses() {
        let has = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(get("k")),
            method: "contains_key".into(),
            args: vec![SorobanExpr::Param("t".into())],
        });
        let value = SorobanExpr::MethodCall {
            object: Box::new(get("k")),
            method: "get_unchecked".into(),
            args: vec![SorobanExpr::Param("t".into())],
        };
        let element = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(value),
            method: "get_unchecked".into(),
            args: vec![SorobanExpr::U32Literal(0)],
        });
        let thrown = SorobanStmt::Expr(annotate_with(get("k"), "Val"));
        let one = format!("{:?}", type_maps_read_in_place(vec![has.clone()]));
        assert!(one.contains("Map<_, Val>"), "{one}");
        let out = type_maps_read_in_place(vec![has, element, thrown.clone()]);
        let both = format!("{:?}", &out[..2]);
        assert_eq!(both.matches("Map<_, Vec<Val>>").count(), 2, "{both}");
        assert_eq!(format!("{:?}", out[2]), format!("{thrown:?}"));
    }

    /// aqua's `init_standard_pool`: a `u128` local for the pool's hash.
    #[test]
    fn a_returned_tuple_holds_what_the_signature_says() {
        let ret = ScSpecTypeDef::Tuple(Box::new(stellar_xdr::ScSpecTypeTuple {
            value_types: vec![ScSpecTypeDef::Address, ScSpecTypeDef::U128]
                .try_into()
                .unwrap(),
        }));
        let amount = SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value: annotate_with(get("k"), "u128"),
        };
        let m = || SorobanExpr::NamedLocal("m".into());
        let out = hole_mistyped_tuple_elements(
            vec![
                amount,
                SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![m(), m()])),
            ],
            &ret,
        );
        let want = SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![
            SorobanExpr::UnknownVal,
            m(),
        ]));
        assert_eq!(format!("{:?}", out[1]), format!("{want:?}"));
    }

    /// aqua's `get_reserves`: one call, bound where it is made. With no call
    /// made before, the value is the call.
    #[test]
    fn a_returned_call_is_made_once() {
        let out = bind_returned_calls(vec![
            SorobanStmt::Expr(invoke("Vec<Val>")),
            SorobanStmt::Expr(invoke("Vec<Val>")),
        ]);
        let want = vec![
            SorobanStmt::Let {
                name: "result".into(),
                mutable: false,
                value: invoke("Vec<_>"),
            },
            SorobanStmt::Expr(SorobanExpr::NamedLocal("result".into())),
        ];
        assert_eq!(format!("{out:?}"), format!("{want:?}"));
        let alone = vec![SorobanStmt::Expr(invoke("i128"))];
        assert_eq!(
            format!("{:?}", bind_returned_calls(alone.clone())),
            format!("{alone:?}")
        );
        // The value may be a second call's, made after another contract ran
        // (PR #270 review).
        let poke = SorobanStmt::Expr(SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pool".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("poke".into())),
            args: vec![],
            return_type: Some("()".into()),
            site: crate::ir::CallSite::NONE,
        });
        let twice = vec![
            SorobanStmt::Expr(invoke("u32")),
            poke,
            SorobanStmt::Expr(invoke("u32")),
        ];
        assert_eq!(
            format!("{:?}", bind_returned_calls(twice.clone())),
            format!("{twice:?}")
        );
        // Bound already, the signature types it.
        let bound = |ty| {
            vec![
                SorobanStmt::Let {
                    name: "r".into(),
                    mutable: false,
                    value: invoke(ty),
                },
                SorobanStmt::Expr(SorobanExpr::NamedLocal("r".into())),
            ]
        };
        assert_eq!(
            format!("{:?}", bind_returned_calls(bound("Vec<Val>"))),
            format!("{:?}", bound("Vec<_>"))
        );
    }

    /// aqua's `swap_chained` pays out through a length.
    #[test]
    fn a_length_is_no_call_target() {
        let bind = |value| SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value,
        };
        let pay = || {
            SorobanStmt::Expr(SorobanExpr::InvokeContract {
                address: Box::new(SorobanExpr::NamedLocal("m".into())),
                function: Box::new(SorobanExpr::SymbolLiteral("transfer".into())),
                args: vec![],
                return_type: None,
                site: crate::ir::CallSite::NONE,
            })
        };
        let registry = field_registry();
        let out = hole_numeric_call_targets(vec![bind(call("len", vec![])), pay()], &registry);
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::InvokeContract { address, .. })
                if matches!(address.as_ref(), SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        let kept = vec![bind(SorobanExpr::Param("token".into())), pay()];
        assert_eq!(
            format!("{:?}", hole_numeric_call_targets(kept.clone(), &registry)),
            format!("{kept:?}")
        );
        // A parameter of the name is not the length bound in an arm (PR #270
        // review).
        let to_param = SorobanStmt::Expr(SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("m".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("poke".into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        });
        let arm = SorobanStmt::If {
            condition: SorobanExpr::Param("c".into()),
            then_body: vec![bind(call("len", vec![])), SorobanStmt::Return(None)],
            else_body: vec![],
        };
        let kept = vec![arm, to_param];
        assert_eq!(
            format!("{:?}", hole_numeric_call_targets(kept.clone(), &registry)),
            format!("{kept:?}")
        );
    }

    /// blend's reserve loops: the exit test first, then an element of an
    /// unknown index. A queue the loop pops keeps its head.
    #[test]
    fn a_loop_reads_its_element_after_the_exit_test() {
        let x = || SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value: call("get_unchecked", vec![SorobanExpr::U32Literal(0)]),
        };
        let exit = || SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![SorobanStmt::Break],
            else_body: vec![],
        };
        let run = |rest: Vec<SorobanStmt>| {
            let mut body = vec![x(), exit()];
            body.extend(rest);
            let out = read_loop_elements_after_the_exit_test(vec![SorobanStmt::Loop { body }]);
            let [SorobanStmt::Loop { body }] = out.as_slice() else {
                panic!("{out:?}")
            };
            body.clone()
        };
        let out = run(vec![]);
        assert_eq!(format!("{:?}", out[0]), format!("{:?}", exit()));
        let hole = SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value: call("get_unchecked", vec![SorobanExpr::UnknownVal]),
        };
        assert_eq!(format!("{:?}", out[1]), format!("{hole:?}"));
        let out = run(vec![SorobanStmt::Expr(call("pop_front", vec![]))]);
        assert_eq!(format!("{:?}", out[1]), format!("{:?}", x()));
    }

    /// blend's `gulp_emissions`: a slot given a stored map or a new one, and
    /// not read. Read, its use may give the type.
    #[test]
    fn an_unread_collection_slot_is_typed() {
        let give = |value| SorobanStmt::Assign {
            target: "m".into(),
            value,
        };
        let slot = || {
            vec![
                SorobanStmt::Let {
                    name: "m".into(),
                    mutable: true,
                    value: SorobanExpr::UnknownVal,
                },
                give(get("k")),
                give(SorobanExpr::CollectionNew("Map".into())),
            ]
        };
        let out = type_scoped_collections(slot());
        for s in &out[1..] {
            assert!(
                matches!(s, SorobanStmt::Assign { value: SorobanExpr::CastAs { target_type, .. }, .. }
                    if target_type == "Map<Val, Val>"),
                "{out:?}"
            );
        }
        let mut kept = slot();
        kept.push(SorobanStmt::Return(Some(SorobanExpr::NamedLocal(
            "m".into(),
        ))));
        assert_eq!(
            format!("{:?}", type_scoped_collections(kept.clone())),
            format!("{kept:?}")
        );
    }

    /// blend's `gulp_emissions`: a map's slot compared to a length. A name
    /// that also holds a number keeps its test.
    #[test]
    fn a_map_compared_to_a_length_is_a_hole() {
        let test = || {
            SorobanStmt::Return(Some(SorobanExpr::Ne(
                Box::new(SorobanExpr::NamedLocal("m".into())),
                Box::new(SorobanExpr::U32Literal(3)),
            )))
        };
        let out = hole_collections_compared_to_numbers(vec![new_of("Map"), test()]);
        assert!(
            matches!(&out[1], SorobanStmt::Return(Some(SorobanExpr::UnknownVal))),
            "{out:?}"
        );
        let number = SorobanStmt::Assign {
            target: "m".into(),
            value: SorobanExpr::U32Literal(1),
        };
        let kept = vec![new_of("Map"), number, test()];
        assert_eq!(
            format!("{:?}", hole_collections_compared_to_numbers(kept.clone())),
            format!("{kept:?}")
        );
    }

    /// blend's `new_auction`: one arm lost its value, the other has one. An
    /// `if` with no value in either arm is left to codegen.
    #[test]
    fn an_arm_without_its_value_gets_a_hole() {
        let unit = || SorobanStmt::If {
            condition: SorobanExpr::Param("c".into()),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let tail = |then_body, else_body| {
            vec![SorobanStmt::If {
                condition: SorobanExpr::Param("d".into()),
                then_body,
                else_body,
            }]
        };
        let value = || vec![SorobanStmt::Expr(SorobanExpr::U32Literal(1))];
        let out = hole_unit_arms_of_a_value_tail(tail(vec![unit()], value()));
        let want = tail(
            vec![unit(), SorobanStmt::Expr(SorobanExpr::UnknownVal)],
            value(),
        );
        assert_eq!(format!("{out:?}"), format!("{want:?}"));
        let kept = tail(vec![unit()], vec![unit()]);
        assert_eq!(
            format!("{:?}", hole_unit_arms_of_a_value_tail(kept.clone())),
            format!("{kept:?}")
        );
    }

    /// A length's local holds no map; a map's own does.
    #[test]
    fn a_length_is_not_assigned_a_map() {
        let bind = |value| SorobanStmt::Let {
            name: "n".into(),
            mutable: true,
            value,
        };
        let give = || SorobanStmt::Assign {
            target: "n".into(),
            value: call(
                "set",
                vec![SorobanExpr::Param("k".into()), SorobanExpr::Void],
            ),
        };
        let out = husk_type_mismatched_assignments(vec![bind(call("len", vec![])), give()]);
        assert!(
            matches!(
                &out[1],
                SorobanStmt::Assign {
                    value: SorobanExpr::UnknownVal,
                    ..
                }
            ),
            "{out:?}"
        );
        let kept = vec![bind(SorobanExpr::CollectionNew("Map".into())), give()];
        assert_eq!(
            format!("{:?}", husk_type_mismatched_assignments(kept.clone())),
            format!("{kept:?}")
        );
    }

    /// blend-backstop's emission data: a read compared to `Void` whose field
    /// is read is an `Option` of the struct with that field. With no field
    /// read, the `2` may be a number.
    #[test]
    fn a_read_compared_to_void_is_a_stored_option() {
        let registry = field_registry();
        let test = || SorobanExpr::Ne(Box::new(get("k")), Box::new(SorobanExpr::I64Literal(2)));
        let body = |read: Vec<SorobanStmt>| {
            vec![SorobanStmt::If {
                condition: test(),
                then_body: read,
                else_body: vec![],
            }]
        };
        let read = SorobanStmt::Expr(SorobanExpr::FieldAccess {
            object: Box::new(get("k")),
            field: "total".into(),
        });
        let out = format!("{:?}", type_stored_options(body(vec![read]), &registry));
        assert!(
            out.contains("is_some") && out.contains("Option<Pool>"),
            "{out}"
        );
        assert!(!out.contains("I64Literal(2)"), "{out}");
        let kept = body(vec![]);
        assert_eq!(
            format!("{:?}", type_stored_options(kept.clone(), &registry)),
            format!("{kept:?}")
        );
    }

    fn new_of(kind: &str) -> SorobanStmt {
        SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value: SorobanExpr::CollectionNew(kind.into()),
        }
    }

    fn call(method: &str, args: Vec<SorobanExpr>) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("m".into())),
            method: method.into(),
            args,
        }
    }

    fn type_of(s: &SorobanStmt) -> Option<&str> {
        match s {
            SorobanStmt::Let {
                value: SorobanExpr::CastAs { target_type, .. },
                ..
            } => Some(target_type),
            _ => None,
        }
    }

    /// aqua asks a new map for keys the lift lost only: its keys are `Val`s.
    /// One real key gives the type, here or in a map made from it. Asked
    /// for nothing else, its values are `Val`s too: nothing reads one.
    #[test]
    fn a_map_asked_only_for_lost_keys_has_val_keys() {
        let hole = || SorobanExpr::UnknownVal;
        let sym = || SorobanExpr::SymbolLiteral("acc".into());
        let has = |k| SorobanStmt::Expr(call("contains_key", vec![k]));
        let made = |k| SorobanStmt::Let {
            name: "n".into(),
            mutable: false,
            value: call("set", vec![k, hole()]),
        };
        let returned = SorobanStmt::Return(Some(SorobanExpr::NamedLocal("n".into())));
        for (rest, want) in [
            (vec![has(hole())], Some("Map<Val, Val>")),
            (vec![has(hole()), has(sym())], None),
            (vec![has(hole()), made(hole())], Some("Map<Val, _>")),
            (vec![has(hole()), made(sym())], None),
            (vec![has(hole()), made(hole()), returned], None),
        ] {
            let mut body = vec![new_of("Map")];
            body.extend(rest);
            let out = type_scoped_collections(body);
            assert_eq!(type_of(&out[0]), want, "{out:?}");
        }
    }

    /// An element of a new vector nothing fills is a hole; of one a push
    /// fills, it stands.
    #[test]
    fn an_element_of_an_unfilled_vector_is_a_hole() {
        let read = || {
            SorobanStmt::Return(Some(call(
                "get_unchecked",
                vec![SorobanExpr::U32Literal(0)],
            )))
        };
        let out = hole_reads_of_unfilled_vectors(vec![new_of("Vec"), read()]);
        assert!(
            matches!(&out[1], SorobanStmt::Return(Some(SorobanExpr::UnknownVal))),
            "{out:?}"
        );
        let push = SorobanStmt::Expr(call("push_back", vec![SorobanExpr::Param("p".into())]));
        let kept = vec![new_of("Vec"), push, read()];
        assert_eq!(
            format!("{:?}", hole_reads_of_unfilled_vectors(kept.clone())),
            format!("{kept:?}")
        );
    }

    /// aqua's reward pages: a vector filled with holes and stored as it is
    /// has `Val` elements, and so has the unused one that takes its name.
    /// One whose elements are read keeps its type to inference.
    #[test]
    fn a_vector_of_holes_is_typed_in_its_scope() {
        let hole = || SorobanExpr::UnknownVal;
        let push = || SorobanStmt::Expr(call("push_back", vec![hole()]));
        let store = || {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Persistent,
                key: Box::new(hole()),
                value: Box::new(SorobanExpr::NamedLocal("m".into())),
            })
        };
        let out = type_scoped_collections(vec![new_of("Vec"), push(), store(), new_of("Vec")]);
        assert_eq!(type_of(&out[0]), Some("Vec<Val>"), "{out:?}");
        assert_eq!(type_of(&out[3]), Some("Vec<Val>"), "{out:?}");
        let read = SorobanStmt::Return(Some(call("get_unchecked", vec![hole()])));
        let out = type_scoped_collections(vec![new_of("Vec"), push(), read]);
        assert_eq!(type_of(&out[0]), None, "{out:?}");
    }

    /// `m.set(a, x).set(b, y);` is two calls. A push that also ran as a
    /// statement of its own would run twice, so its chain stays.
    #[test]
    fn a_mutation_statement_runs_call_by_call() {
        let n = |i| SorobanExpr::U32Literal(i);
        let on = |object, method: &str, args| SorobanExpr::MethodCall {
            object: Box::new(object),
            method: method.into(),
            args,
        };
        let (a, b) = (vec![n(1), n(2)], vec![n(3), n(4)]);
        let chain = SorobanStmt::Expr(on(call("set", a.clone()), "set", b.clone()));
        let out = unfold_mutation_statements(vec![chain]);
        let want = vec![
            SorobanStmt::Expr(call("set", a)),
            SorobanStmt::Expr(call("set", b)),
        ];
        assert_eq!(format!("{out:?}"), format!("{want:?}"));
        let first = call("push_back", vec![n(1)]);
        let pushes = SorobanStmt::Expr(on(first.clone(), "push_back", vec![n(2)]));
        assert_eq!(unfold_mutation_statements(vec![pushes.clone()]).len(), 2);
        let ran = vec![SorobanStmt::Expr(first), pushes];
        assert_eq!(
            format!("{:?}", unfold_mutation_statements(ran.clone())),
            format!("{ran:?}")
        );
    }

    /// ybx's `dist_claim` event: a symbol its topics name is written there.
    #[test]
    fn a_topic_symbol_is_written_in_place() {
        let symbol = || SorobanExpr::SymbolLiteral("dist_claim".into());
        let event = |first| {
            SorobanStmt::Expr(SorobanExpr::PublishEvent {
                event_name: None,
                topics: vec![SorobanExpr::VecConstruct(vec![
                    first,
                    SorobanExpr::Param("user".into()),
                ])],
                data: Box::new(SorobanExpr::Void),
            })
        };
        let bind = |value| SorobanStmt::Let {
            name: "s".into(),
            mutable: false,
            value,
        };
        let s = || SorobanExpr::NamedLocal("s".into());
        let out = topic_symbols_in_place(vec![bind(symbol()), event(s())]);
        assert_eq!(format!("{:?}", out[1]), format!("{:?}", event(symbol())));
        let kept = vec![bind(SorobanExpr::Param("p".into())), event(s())];
        assert_eq!(
            format!("{:?}", topic_symbols_in_place(kept.clone())),
            format!("{kept:?}")
        );
    }

    // --- annotate_gets_by_field_reads -----------------------------------

    fn field_registry() -> crate::spec::registry::TypeRegistry {
        use stellar_xdr::{ScSpecUdtStructFieldV0, ScSpecUdtStructV0, StringM, VecM};
        let mut registry = crate::spec::registry::TypeRegistry {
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
        // `Pool { asset, total }`, `Lock { asset, until }`: `asset` is in both.
        for (name, fields) in [("Pool", ["asset", "total"]), ("Lock", ["asset", "until"])] {
            let fields: Vec<ScSpecUdtStructFieldV0> = fields
                .iter()
                .map(|f| ScSpecUdtStructFieldV0 {
                    doc: StringM::default(),
                    name: (*f).try_into().unwrap(),
                    type_: ScSpecTypeDef::U32,
                })
                .collect();
            registry.structs.insert(
                name.into(),
                ScSpecUdtStructV0 {
                    doc: StringM::default(),
                    lib: StringM::default(),
                    name: name.try_into().unwrap(),
                    fields: VecM::try_from(fields).unwrap(),
                },
            );
        }
        registry
    }

    /// `x.total.require_auth()`, `total` a `u32` everywhere: that read and
    /// every other `.total` read off `x` are holes; another field is kept.
    #[test]
    fn a_non_address_field_authorized_is_a_hole_everywhere() {
        let body = vec![
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(field(get("k"), "total")))),
            SorobanStmt::Expr(field(get("k"), "total")),
            SorobanStmt::Expr(field(get("k"), "asset")),
        ];
        let out = {
            cov_mark::check!(non_address_auth_field_holed);
            hole_non_address_auth_fields(body, &field_registry())
        };
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::RequireAuth(a)) if a.is_never_rooted()),
            "{out:?}"
        );
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        assert!(
            matches!(&out[2], SorobanStmt::Expr(SorobanExpr::FieldAccess { .. })),
            "{out:?}"
        );
    }

    /// A parameter of another spec type given as a variant's payload is a
    /// hole; one of the payload's type, or its `Option`, is kept.
    #[test]
    fn a_param_of_another_type_as_a_payload_is_a_hole() {
        use stellar_xdr::{
            ScSpecTypeOption, ScSpecUdtUnionCaseTupleV0, ScSpecUdtUnionCaseV0, ScSpecUdtUnionV0,
            StringM, VecM,
        };
        let mut registry = field_registry();
        registry.unions.insert(
            "Key".into(),
            ScSpecUdtUnionV0 {
                doc: StringM::default(),
                lib: StringM::default(),
                name: "Key".try_into().unwrap(),
                cases: VecM::try_from(vec![ScSpecUdtUnionCaseV0::TupleV0(
                    ScSpecUdtUnionCaseTupleV0 {
                        doc: StringM::default(),
                        name: "Node".try_into().unwrap(),
                        type_: VecM::try_from(vec![ScSpecTypeDef::BytesN(
                            stellar_xdr::ScSpecTypeBytesN { n: 32 },
                        )])
                        .unwrap(),
                    },
                )])
                .unwrap(),
            },
        );
        let params = vec![
            FnParam {
                name: "caller".into(),
                type_def: ScSpecTypeDef::Address,
            },
            FnParam {
                name: "node".into(),
                type_def: ScSpecTypeDef::BytesN(stellar_xdr::ScSpecTypeBytesN { n: 32 }),
            },
            FnParam {
                name: "maybe".into(),
                type_def: ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
                    value_type: Box::new(ScSpecTypeDef::BytesN(stellar_xdr::ScSpecTypeBytesN {
                        n: 32,
                    })),
                })),
            },
        ];
        let key = |p: &str| {
            SorobanStmt::Expr(SorobanExpr::EnumConstruct {
                type_name: "Key".into(),
                variant: "Node".into(),
                fields: vec![SorobanExpr::Param(p.into())],
            })
        };
        let out = {
            cov_mark::check!(mistyped_param_payload_holed);
            hole_mistyped_param_payloads(
                vec![key("caller"), key("node"), key("maybe")],
                &params,
                &registry,
            )
        };
        let payload = |i: usize| match &out[i] {
            SorobanStmt::Expr(SorobanExpr::EnumConstruct { fields, .. }) => fields[0].clone(),
            other => panic!("{other:?}"),
        };
        assert!(matches!(payload(0), SorobanExpr::UnknownVal));
        assert!(matches!(payload(1), SorobanExpr::Param(_)));
        assert!(matches!(payload(2), SorobanExpr::Param(_)));
    }

    /// A field of a declared struct given a parameter of another type is a
    /// hole; one of the field's type, its `Option`, a value that is no
    /// parameter, and a field of a struct not declared are kept.
    #[test]
    fn a_param_of_another_type_as_a_struct_field_is_a_hole() {
        use stellar_xdr::ScSpecTypeOption;
        let registry = field_registry();
        let params = vec![
            FnParam {
                name: "caller".into(),
                type_def: ScSpecTypeDef::Address,
            },
            FnParam {
                name: "id".into(),
                type_def: ScSpecTypeDef::U32,
            },
            FnParam {
                name: "maybe".into(),
                type_def: ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
                    value_type: Box::new(ScSpecTypeDef::U32),
                })),
            },
            FnParam {
                name: "any".into(),
                type_def: ScSpecTypeDef::Val,
            },
        ];
        let p = |n: &str| SorobanExpr::Param(n.into());
        let made = |ty: &str, asset: SorobanExpr, total: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::StructConstruct {
                type_name: ty.into(),
                fields: vec![("asset".into(), asset), ("total".into(), total)],
            })
        };
        let cloned = SorobanExpr::MethodCall {
            object: Box::new(p("caller")),
            method: "clone".into(),
            args: vec![],
        };
        let converted = SorobanExpr::ValConvert {
            value: Box::new(p("caller")),
            target_type: "u32".into(),
        };
        let cast = SorobanExpr::CastAs {
            value: Box::new(p("caller")),
            target_type: "u32".into(),
        };
        let body = vec![
            made("Pool", p("caller"), p("id")),
            made("Pool", cloned, p("maybe")),
            made("Pool", converted, p("any")),
            made("Pool", cast, SorobanExpr::I32Literal(1)),
            made("Undeclared", p("caller"), p("caller")),
        ];
        let out = {
            cov_mark::check_count!(mistyped_param_struct_field_holed, 3);
            hole_mistyped_param_payloads(body, &params, &registry)
        };
        let field = |i: usize, f: usize| match &out[i] {
            SorobanStmt::Expr(SorobanExpr::StructConstruct { fields, .. }) => fields[f].1.clone(),
            other => panic!("{other:?}"),
        };
        // An `Address` for a `u32`, as it is, cloned, or under a conversion.
        assert!(matches!(field(0, 0), SorobanExpr::UnknownVal));
        assert!(matches!(field(1, 0), SorobanExpr::UnknownVal));
        assert!(matches!(field(2, 0), SorobanExpr::UnknownVal));
        // A `u32`, its `Option`, a `Val`.
        assert!(matches!(field(0, 1), SorobanExpr::Param(_)));
        assert!(matches!(field(1, 1), SorobanExpr::Param(_)));
        assert!(matches!(field(2, 1), SorobanExpr::Param(_)));
        // A cast makes the field's type of it: kept. So is a literal.
        assert!(matches!(field(3, 0), SorobanExpr::CastAs { .. }));
        assert!(matches!(field(3, 1), SorobanExpr::I32Literal(1)));
        // No declaration to check against.
        assert!(matches!(field(4, 0), SorobanExpr::Param(_)));
        assert!(matches!(field(4, 1), SorobanExpr::Param(_)));
    }

    /// A hole matched against integer literals gets a `_ => todo!()` arm.
    #[test]
    fn a_hole_literal_match_gets_a_default() {
        let m = |scrutinee: SorobanExpr| {
            vec![SorobanStmt::Match {
                scrutinee,
                arms: vec![MatchArm {
                    pattern: MatchPattern::Literal(SorobanExpr::I32Literal(1)),
                    body: vec![],
                }],
            }]
        };
        let out = {
            cov_mark::check!(hole_literal_match_completed);
            complete_hole_scrutinee_matches(m(SorobanExpr::UnknownVal), &field_registry())
        };
        assert!(matches!(&out[0], SorobanStmt::Match { arms, .. } if arms.len() == 2));
        let known =
            complete_hole_scrutinee_matches(m(SorobanExpr::Param("x".into())), &field_registry());
        assert!(matches!(&known[0], SorobanStmt::Match { arms, .. } if arms.len() == 2));
    }

    fn field(object: SorobanExpr, name: &str) -> SorobanExpr {
        SorobanExpr::FieldAccess {
            object: Box::new(object),
            field: name.into(),
        }
    }

    fn annotated_as(e: &SorobanExpr, ty: &str) -> bool {
        matches!(e, SorobanExpr::CastAs { value, target_type }
            if target_type == ty && matches!(**value, SorobanExpr::StorageGet { .. }))
    }

    #[test]
    fn a_field_read_on_a_get_names_the_one_struct_with_it() {
        // `get(&k).unwrap().total`: only `Pool` has `total`.
        let out = annotate_gets_by_field_reads(
            vec![SorobanStmt::Expr(field(get("k"), "total"))],
            &field_registry(),
            &Default::default(),
        );
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[0] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(annotated_as(object, "Pool"), "{out:?}");
    }

    /// `let m = get(&k).unwrap(); m.contains_key(t); m.get(t).total`: a
    /// map (only a `Map` has `contains_key`) of the one struct with `total`
    /// (issue #66). Without the `contains_key`, or with another use of `m`,
    /// it is left alone.
    #[test]
    fn a_map_read_takes_the_struct_its_elements_fields_name() {
        let m = || SorobanExpr::NamedLocal("m".into());
        let t = || SorobanExpr::Param("t".into());
        let bind = SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value: get("k"),
        };
        let has = SorobanStmt::Expr(method(m(), "contains_key", vec![t()]));
        let read = SorobanStmt::Expr(field(method(m(), "get", vec![t()]), "total"));
        let run = |stmts: Vec<SorobanStmt>| {
            annotate_gets_by_field_reads(stmts, &field_registry(), &Default::default())
        };
        let out = run(vec![bind.clone(), has.clone(), read.clone()]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if annotated_as(value, "Map<_, Pool>")),
            "{out:?}"
        );
        // No `contains_key`: a `Vec` also has `get`.
        let out = run(vec![bind.clone(), read.clone()]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
        // `m` passed on elsewhere: that use may type it.
        let other = SorobanStmt::Expr(method(
            SorobanExpr::Param("x".into()),
            "push_back",
            vec![m()],
        ));
        let out = run(vec![bind.clone(), has.clone(), read.clone(), other]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
        // A field two structs share names neither.
        let shared = SorobanStmt::Expr(field(method(m(), "get", vec![t()]), "asset"));
        let out = run(vec![bind, has, shared]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
    }

    #[test]
    fn a_field_two_structs_share_names_neither() {
        // `get(&k).unwrap().asset`: `Pool` and `Lock` both have it.
        let out = annotate_gets_by_field_reads(
            vec![SorobanStmt::Expr(field(get("k"), "asset"))],
            &field_registry(),
            &Default::default(),
        );
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[0] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(
            matches!(**object, SorobanExpr::StorageGet { .. }),
            "{out:?}"
        );
    }

    #[test]
    fn a_binding_takes_the_struct_with_every_field_read() {
        // `let r = get(&k).unwrap(); r.asset; r.until` — only `Lock` has both.
        let r = || SorobanExpr::NamedLocal("r".into());
        let out = annotate_gets_by_field_reads(
            vec![
                SorobanStmt::Let {
                    name: "r".into(),
                    mutable: false,
                    value: get("k"),
                },
                SorobanStmt::Expr(field(r(), "asset")),
                SorobanStmt::Expr(field(r(), "until")),
            ],
            &field_registry(),
            &Default::default(),
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if annotated_as(value, "Lock")),
            "{out:?}"
        );
    }

    #[test]
    fn a_name_a_match_pattern_also_binds_is_left_alone() {
        // `let v0 = get(&k).unwrap(); match a { E::V(v0) => { v0.total; } }`:
        // the payload's `.total` is another variable's field.
        let out = annotate_gets_by_field_reads(
            vec![
                SorobanStmt::Let {
                    name: "v0".into(),
                    mutable: false,
                    value: get("k"),
                },
                SorobanStmt::Match {
                    scrutinee: SorobanExpr::Param("a".into()),
                    arms: vec![MatchArm {
                        pattern: super::super::soroban_ir::MatchPattern::EnumVariant {
                            type_name: "E".into(),
                            variant: "V".into(),
                            bindings: vec!["v0".into()],
                        },
                        body: vec![SorobanStmt::Expr(field(
                            SorobanExpr::NamedLocal("v0".into()),
                            "total",
                        ))],
                    }],
                },
            ],
            &field_registry(),
            &Default::default(),
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "{out:?}"
        );
    }

    #[test]
    fn a_rebound_name_is_left_alone() {
        // `r` is bound twice: its field reads may belong to either value.
        let r = || SorobanExpr::NamedLocal("r".into());
        let bind = || SorobanStmt::Let {
            name: "r".into(),
            mutable: false,
            value: get("k"),
        };
        let out = annotate_gets_by_field_reads(
            vec![bind(), SorobanStmt::Expr(field(r(), "total")), bind()],
            &field_registry(),
            &Default::default(),
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "{out:?}"
        );
    }

    fn symbol_get(key: SorobanExpr) -> SorobanExpr {
        SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key),
            unwrap: true,
            on_missing: None,
        }
    }

    #[test]
    fn a_get_keyed_by_a_hole_is_left_alone() {
        // `get(&Key(todo!())).unwrap().total`: the read may be keyed wrongly.
        let key = SorobanExpr::VecConstruct(vec![
            SorobanExpr::SymbolLiteral("Key".into()),
            SorobanExpr::UnknownVal,
        ]);
        let out = annotate_gets_by_field_reads(
            vec![SorobanStmt::Expr(field(symbol_get(key), "total"))],
            &field_registry(),
            &Default::default(),
        );
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[0] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(
            matches!(**object, SorobanExpr::StorageGet { .. }),
            "{out:?}"
        );
    }

    #[test]
    fn a_get_keyed_by_a_bound_hole_is_left_alone() {
        // `let k = Key(todo!()); get(&k).unwrap().total`: the hole is in the
        // key's binding, not the read.
        let key = SorobanExpr::VecConstruct(vec![
            SorobanExpr::SymbolLiteral("Key".into()),
            SorobanExpr::UnknownVal,
        ]);
        let out = annotate_gets_by_field_reads(
            vec![
                SorobanStmt::Let {
                    name: "k".into(),
                    mutable: false,
                    value: key,
                },
                SorobanStmt::Expr(field(
                    symbol_get(SorobanExpr::NamedLocal("k".into())),
                    "total",
                )),
            ],
            &field_registry(),
            &Default::default(),
        );
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[1] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(
            matches!(**object, SorobanExpr::StorageGet { .. }),
            "{out:?}"
        );
    }

    #[test]
    fn a_key_proven_to_hold_another_type_is_left_alone() {
        // The contract decodes `k` as `Lock`; a `total` read says `Pool`.
        use crate::ir::stored_types::{KeyShape, StoredTypeEvidence, StoredTypes};
        let stored = StoredTypes::collect(
            &[StoredTypeEvidence {
                storage_type: StorageType::Instance,
                key: KeyShape::Symbol("k".into()),
                type_name: "Lock".into(),
            }],
            std::iter::empty(),
            &field_registry(),
        );
        let read = || {
            vec![SorobanStmt::Expr(field(
                symbol_get(SorobanExpr::SymbolLiteral("k".into())),
                "total",
            ))]
        };
        let out = annotate_gets_by_field_reads(read(), &field_registry(), &stored);
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[0] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(
            matches!(**object, SorobanExpr::StorageGet { .. }),
            "{out:?}"
        );
        // With no contrary evidence the same read is typed.
        let out = annotate_gets_by_field_reads(read(), &field_registry(), &Default::default());
        let SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. }) = &out[0] else {
            panic!("expected a field read, got {out:?}");
        };
        assert!(annotated_as(object, "Pool"), "{out:?}");
    }

    #[test]
    fn annotates_let_get_read_only_by_a_discarded_statement() {
        // `if has(k) { let value = get(&k); value; } else { 0; }` — the
        // binding's only use throws its value away, so `V` is unconstrained.
        let body = vec![SorobanStmt::If {
            condition: SorobanExpr::Param("has".into()),
            then_body: vec![
                SorobanStmt::Let {
                    name: "value".into(),
                    mutable: false,
                    value: get("k"),
                },
                SorobanStmt::Expr(SorobanExpr::NamedLocal("value".into())),
            ],
            else_body: vec![SorobanStmt::Expr(SorobanExpr::I32Literal(0))],
        }];
        let out = annotate_uninferable_gets(body, false);
        let SorobanStmt::If { then_body, .. } = &out[0] else {
            panic!("expected If, got {out:?}");
        };
        assert!(
            matches!(&then_body[0], SorobanStmt::Let { value, .. } if is_val_annotated(value)),
            "a get read only by a discarded statement should be Val-annotated: {out:?}"
        );
    }

    #[test]
    fn leaves_let_get_read_by_the_tail_return() {
        // `let value = get(&k); value` in a value fn: the tail is the return,
        // whose type fixes `V`.
        let out = annotate_uninferable_gets(
            vec![
                SorobanStmt::Let {
                    name: "value".into(),
                    mutable: false,
                    value: get("k"),
                },
                SorobanStmt::Expr(SorobanExpr::NamedLocal("value".into())),
            ],
            true,
        );
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if matches!(value, SorobanExpr::StorageGet { .. })),
            "a get returned by the tail must stay un-annotated: {out:?}"
        );
    }

    #[test]
    fn annotates_auth_target_get_as_address() {
        // `get(&admin).unwrap().require_auth();` → `get::<_, Address>` (the value
        // has require_auth called on it, so it can only be an Address).
        let stmt = SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(get("admin"))));
        let out = annotate_uninferable_gets(vec![stmt], false);
        let SorobanStmt::Expr(SorobanExpr::RequireAuth(inner)) = &out[0] else {
            panic!("expected RequireAuth, got {out:?}");
        };
        assert!(
            matches!(&**inner, SorobanExpr::CastAs { value, target_type }
                if target_type == "Address" && matches!(**value, SorobanExpr::StorageGet { .. })),
            "auth-target get should be Address-annotated: {inner:?}"
        );
    }

    #[test]
    fn annotates_nontail_discarded_get_in_value_fn() {
        // value fn: `get(&k);  ret` — the first (non-tail) get is discarded → Val,
        // the trailing `ret` return value is left to inference.
        let out = annotate_uninferable_gets(
            vec![
                SorobanStmt::Expr(get("k")),
                SorobanStmt::Expr(SorobanExpr::Param("ret".into())),
            ],
            true,
        );
        assert!(
            matches!(&out[0], SorobanStmt::Expr(e) if is_val_annotated(e)),
            "non-tail discarded get in a value fn should be Val-annotated: {out:?}"
        );
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::Param(_))),
            "tail return value must be untouched: {out:?}"
        );
    }

    // --- annotate_uninferable_collections --------------------------------

    fn map_new() -> SorobanExpr {
        SorobanExpr::CollectionNew("Map".into())
    }

    fn method(obj: SorobanExpr, m: &str, args: Vec<SorobanExpr>) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(obj),
            method: m.into(),
            args,
        }
    }

    fn is_val_collection(e: &SorobanExpr) -> bool {
        matches!(
            e,
            SorobanExpr::CastAs { value, target_type }
                if target_type == "Val" && matches!(**value, SorobanExpr::CollectionNew(_))
        )
    }

    #[test]
    fn annotates_inline_map_keys() {
        // `Map::new(&env).keys()` — `.keys()` is value-agnostic, so `V` is lost →
        // annotate the receiver `Map::<_, Val>`.
        let out = annotate_uninferable_collections(vec![SorobanStmt::Expr(method(
            map_new(),
            "keys",
            vec![],
        ))]);
        let SorobanStmt::Expr(SorobanExpr::MethodCall { object, .. }) = &out[0] else {
            panic!("expected method call, got {out:?}");
        };
        assert!(
            is_val_collection(object),
            "inline agnostic-method receiver should be Val-annotated: {object:?}"
        );
    }

    #[test]
    fn annotates_let_map_used_via_contains_key() {
        // `let m = Map::new(&env); m.contains_key(k)` — contains_key pins the key
        // but not the value → annotate `Map::<_, Val>`.
        let out = annotate_uninferable_collections(vec![
            SorobanStmt::Let {
                name: "m".into(),
                mutable: false,
                value: map_new(),
            },
            SorobanStmt::Expr(method(
                SorobanExpr::Param("m".into()),
                "contains_key",
                vec![SorobanExpr::Param("k".into())],
            )),
        ]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if is_val_collection(value)),
            "let-bound map used only value-agnostically should be Val-annotated: {out:?}"
        );
    }

    #[test]
    fn leaves_let_map_fed_typed_value() {
        // config()-shape: contains_key is agnostic, but `set(k, v)` pins the value
        // type → leave honest (annotating `Val` would mismatch the set arg).
        let out = annotate_uninferable_collections(vec![
            SorobanStmt::Let {
                name: "m".into(),
                mutable: false,
                value: map_new(),
            },
            SorobanStmt::Expr(method(
                SorobanExpr::Param("m".into()),
                "contains_key",
                vec![SorobanExpr::Param("k".into())],
            )),
            SorobanStmt::Expr(method(
                SorobanExpr::Param("m".into()),
                "set",
                vec![SorobanExpr::Param("k".into()), map_new()],
            )),
        ]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::CollectionNew(_),
                    ..
                }
            ),
            "map fed a value via set must stay un-annotated: {out:?}"
        );
    }

    fn is_full_val_type(e: &SorobanExpr, ty: &str) -> bool {
        matches!(e, SorobanExpr::CastAs { target_type, .. } if target_type == ty)
    }

    #[test]
    fn a_vec_given_only_pushed_holes_is_a_vec_of_val() {
        let push = |n: &str, arg: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal(n.into())),
                method: "push_back".into(),
                args: vec![arg],
            })
        };
        let new = |n: &str| SorobanStmt::Let {
            name: n.into(),
            mutable: false,
            value: SorobanExpr::CollectionNew("Vec".into()),
        };
        let out = {
            cov_mark::check!(pushed_hole_fixes_no_type);
            annotate_uninferable_collections(vec![
                new("holes"),
                push("holes", SorobanExpr::UnknownVal),
                // A pushed parameter fixes the element type: left alone.
                new("params"),
                push("params", SorobanExpr::Param("p".into())),
            ])
        };
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if is_full_val_type(value, "Vec<Val>")),
            "{out:?}"
        );
        assert!(
            matches!(
                &out[2],
                SorobanStmt::Let {
                    value: SorobanExpr::CollectionNew(_),
                    ..
                }
            ),
            "{out:?}"
        );
    }

    #[test]
    fn annotates_unused_let_map_fully() {
        // A never-referenced `let m = Map::new()` has both params unconstrained
        // (E0283): both are pinned, `Map::<Val, Val>` (issue #66).
        let out = annotate_uninferable_collections(vec![SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value: map_new(),
        }]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if is_full_val_type(value, "Map<Val, Val>")),
            "unused let map must be fully Val-annotated: {out:?}"
        );
    }

    #[test]
    fn annotates_defaulting_map_read_used_only_by_discarded_values() {
        // aqua's `let r = get(&k).unwrap_or(Map::new(&env)); r.values();`.
        let read = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::Param("k".into())),
            unwrap: false,
            on_missing: Some(Box::new(map_new())),
        };
        let let_r = SorobanStmt::Let {
            name: "r".into(),
            mutable: false,
            value: read,
        };
        let values = SorobanStmt::Expr(method(SorobanExpr::Param("r".into()), "values", vec![]));
        let out = annotate_uninferable_collections(vec![let_r.clone(), values.clone()]);
        assert!(
            matches!(&out[0], SorobanStmt::Let { value, .. } if is_full_val_type(value, "Map<Val, Val>")),
            "{out:?}"
        );
        // Its `values()` read, or an assignment, can fix the types: left alone.
        let bound = SorobanStmt::Let {
            name: "vs".into(),
            mutable: false,
            value: method(SorobanExpr::Param("r".into()), "values", vec![]),
        };
        let out = annotate_uninferable_collections(vec![let_r.clone(), bound]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
        let assigned = SorobanStmt::Assign {
            target: "r".into(),
            value: SorobanExpr::Param("other".into()),
        };
        let out = annotate_uninferable_collections(vec![let_r, values, assigned]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
    }

    #[test]
    fn leaves_bare_map_new() {
        // `Map::new(&env)` as a bare expr (e.g. a typed tail return) — not a
        // value-agnostic receiver, so inference handles it; leave it alone.
        let out = annotate_uninferable_collections(vec![SorobanStmt::Expr(map_new())]);
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::CollectionNew(_))),
            "bare Map::new in a typed context must stay un-annotated: {out:?}"
        );
    }

    // --- husk_fabricated_empty_collection_tail ----------------------------

    fn discarded_get(key: &str) -> SorobanStmt {
        SorobanStmt::Expr(get(key))
    }

    #[test]
    fn husks_empty_collection_tail_after_discarded_load() {
        // `get(&k).unwrap();  Map::new(&env)` — the loaded value was lost, so
        // the "always empty" tail is the collapsed default arm → honest hole.
        let out = husk_fabricated_empty_collection_tail(vec![
            discarded_get("k"),
            SorobanStmt::Expr(map_new()),
        ]);
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "fabricated empty tail must husk to todo!(): {out:?}"
        );
    }

    #[test]
    fn keeps_empty_collection_tail_when_load_escapes_via_return() {
        // `if has { return get(&k).unwrap(); }  Vec::new(&env)` — the load
        // escapes through the early return; the empty vec is a genuine
        // per-path default arm (blend reward_zone shape).
        let out = husk_fabricated_empty_collection_tail(vec![
            SorobanStmt::If {
                condition: SorobanExpr::Param("has".into()),
                then_body: vec![discarded_get("k"), SorobanStmt::Return(Some(get("k")))],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::CollectionNew("Vec".into())),
        ]);
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::CollectionNew(_))),
            "faithful default arm must be kept: {out:?}"
        );
    }

    #[test]
    fn keeps_empty_collection_tail_without_storage_load() {
        // A storage-free constructor tail is a genuine empty collection.
        let out = husk_fabricated_empty_collection_tail(vec![SorobanStmt::Expr(map_new())]);
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::CollectionNew(_))),
            "genuine empty construction must be kept: {out:?}"
        );
    }

    #[test]
    fn keeps_empty_collection_tail_when_load_is_bound() {
        // `let x = get(&k);  Map::new(&env)` — the load is bound, its value
        // may reach the tail through the binding; not provably discarded.
        let out = husk_fabricated_empty_collection_tail(vec![
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: get("k"),
            },
            SorobanStmt::Expr(map_new()),
        ]);
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::CollectionNew(_))),
            "bound load must not trigger the husk: {out:?}"
        );
    }

    // --- clone_reused_move_params ----------------------------------------

    fn addr_param(name: &str) -> FnParam {
        FnParam {
            name: name.into(),
            type_def: ScSpecTypeDef::Address,
        }
    }

    fn datakey(field: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::EnumConstruct {
            type_name: "DataKey".into(),
            variant: "Balance".into(),
            fields: vec![field],
        })
    }

    fn enum_field_is_clone(stmt: &SorobanStmt) -> bool {
        let SorobanStmt::Expr(SorobanExpr::EnumConstruct { fields, .. }) = stmt else {
            return false;
        };
        matches!(&fields[0], SorobanExpr::MethodCall { method, .. } if method == "clone")
    }

    #[test]
    fn clones_addr_param_reused_in_enum_fields() {
        // `DataKey::Balance(addr)` twice → both moves become `addr.clone()`.
        let out = clone_reused_move_params(
            vec![
                datakey(SorobanExpr::Param("addr".into())),
                datakey(SorobanExpr::Param("addr".into())),
            ],
            &[addr_param("addr")],
        );
        assert!(
            enum_field_is_clone(&out[0]) && enum_field_is_clone(&out[1]),
            "both reused Address moves should be cloned: {out:?}"
        );
    }

    #[test]
    fn husks_handle_vs_int_comparison() {
        // `if from != 0 { panic!() }` for an Address param is type-impossible
        // (Address vs integer) → husk the condition to an honest hole.
        let cond = SorobanExpr::Ne(
            Box::new(SorobanExpr::Param("from".into())),
            Box::new(SorobanExpr::I32Literal(0)),
        );
        let out = husk_handle_int_comparisons(
            vec![SorobanStmt::If {
                condition: cond,
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            }],
            &[addr_param("from")],
        );
        let SorobanStmt::If { condition, .. } = &out[0] else {
            panic!("expected If, got {out:?}");
        };
        assert!(
            matches!(condition, SorobanExpr::UnknownVal),
            "handle-vs-int condition should husk to a hole, got {condition:?}"
        );
    }

    #[test]
    fn husks_contract_address_vs_int_comparison() {
        // `env.current_contract_address() != 0` is an `Address` compared with
        // an integer: a collapsed tag check on a lost operand.
        cov_mark::check!(contract_address_int_comparison_holed);
        let cond = SorobanExpr::Ne(
            Box::new(SorobanExpr::CurrentContractAddress),
            Box::new(SorobanExpr::I64Literal(0)),
        );
        let out = husk_handle_int_comparisons(
            vec![SorobanStmt::If {
                condition: cond,
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            }],
            &[],
        );
        let SorobanStmt::If {
            condition,
            then_body,
            ..
        } = &out[0]
        else {
            panic!("expected If, got {out:?}");
        };
        assert!(
            matches!(condition, SorobanExpr::UnknownVal),
            "{condition:?}"
        );
        assert_eq!(then_body.len(), 1, "the guarded panic is kept");
    }

    #[test]
    fn leaves_scalar_vs_int_comparison() {
        // A scalar param `n != 0` is genuine logic — must NOT be husked.
        let cond = SorobanExpr::Ne(
            Box::new(SorobanExpr::Param("n".into())),
            Box::new(SorobanExpr::I32Literal(0)),
        );
        let out = husk_handle_int_comparisons(
            vec![SorobanStmt::Expr(cond)],
            &[FnParam {
                name: "n".into(),
                type_def: ScSpecTypeDef::U32,
            }],
        );
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Ne(..))),
            "a scalar comparison must survive: {out:?}"
        );
    }

    /// A stored value compared with a number has the type its own tag check
    /// proves, until something may store it again (issue #66).
    #[test]
    fn a_compared_get_is_typed_by_its_tag_check() {
        let read = || {
            Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::SymbolLiteral("z".into())),
                unwrap: true,
                on_missing: None,
            })
        };
        let tag_check = |tag: &str| SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::ValTag(read())),
                Box::new(SorobanExpr::ValTagName(tag.into())),
            ),
            then_body: vec![],
            else_body: vec![],
        };
        let compare = || SorobanStmt::If {
            condition: SorobanExpr::Gt(read(), Box::new(SorobanExpr::I64Literal(2))),
            then_body: vec![SorobanStmt::Return(None)],
            else_body: vec![],
        };
        let typed = |stmts: Vec<SorobanStmt>| {
            type_compared_gets_by_their_tag(stmts)
                .iter()
                .filter_map(|s| match s {
                    SorobanStmt::If {
                        condition: SorobanExpr::Gt(a, _),
                        ..
                    } => Some(match &**a {
                        SorobanExpr::CastAs { target_type, .. } => target_type.clone(),
                        _ => String::new(),
                    }),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        {
            cov_mark::check!(compared_get_typed_by_its_tag);
            assert_eq!(typed(vec![tag_check("U32Val"), compare()]), ["u32"]);
        }
        assert_eq!(typed(vec![tag_check("I32Val"), compare()]), ["i32"]);
        assert_eq!(typed(vec![compare()]), [""]);
        assert_eq!(typed(vec![tag_check("U64Object"), compare()]), [""]);
        // An arm may have stored the key: not known after the `if`.
        assert_eq!(
            typed(vec![tag_check("U32Val"), compare(), compare()]),
            ["u32", ""]
        );
        let store = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::SymbolLiteral("z".into())),
            value: Box::new(SorobanExpr::U32Literal(1)),
        });
        assert_eq!(typed(vec![tag_check("U32Val"), store, compare()]), [""]);
    }

    /// PR #311 review: `==` tests the whole word, whose constant goes back to
    /// the number, and a bare read as a test is one against `0`. A word that
    /// is no number, or a read whose type is not proven, is a hole.
    #[test]
    fn a_get_tested_for_equality_is_a_number() {
        let read = || {
            Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::SymbolLiteral("z".into())),
                unwrap: true,
                on_missing: None,
            })
        };
        let iff = |condition: SorobanExpr| SorobanStmt::If {
            condition,
            then_body: vec![],
            else_body: vec![],
        };
        let after = |tag: Option<&str>, condition: SorobanExpr| {
            let mut stmts = Vec::new();
            if let Some(tag) = tag {
                stmts.push(iff(SorobanExpr::Ne(
                    Box::new(SorobanExpr::ValTag(read())),
                    Box::new(SorobanExpr::ValTagName(tag.into())),
                )));
            }
            stmts.push(iff(condition));
            match type_compared_gets_by_their_tag(stmts).pop() {
                Some(SorobanStmt::If { condition, .. }) => condition,
                other => panic!("{other:?}"),
            }
        };
        let word = |v: i64| SorobanExpr::Ne(read(), Box::new(SorobanExpr::I64Literal(v)));
        {
            cov_mark::check!(compared_get_word_decoded);
            assert!(matches!(
                after(Some("U32Val"), word(2 << 32)),
                SorobanExpr::Ne(a, b)
                    if matches!(*a, SorobanExpr::CastAs { ref target_type, .. } if target_type == "u32")
                        && *b == SorobanExpr::U32Literal(2)
            ));
        }
        assert!(matches!(
            after(Some("I32Val"), word(-2i64 << 32)),
            SorobanExpr::Ne(_, b) if *b == SorobanExpr::I32Literal(-2)
        ));
        assert_eq!(
            after(Some("U32Val"), word((2 << 32) + 9)),
            SorobanExpr::UnknownVal
        );
        assert_eq!(after(None, word(2 << 32)), SorobanExpr::UnknownVal);
        cov_mark::check!(get_tested_as_a_number);
        assert!(matches!(
            after(Some("U32Val"), *read()),
            SorobanExpr::Ne(_, b) if *b == SorobanExpr::I32Literal(0)
        ));
    }

    /// Each pick of an ordered pair moves one of two handles the other pick
    /// reads (issue #68): both arms are clones. A number is copied, and a
    /// handle only the test reads is not moved.
    #[test]
    fn a_handle_picked_by_an_if_is_cloned() {
        let p = |n: &str| Box::new(SorobanExpr::Param(n.into()));
        let pick = SorobanStmt::Expr(SorobanExpr::Select {
            cond: Box::new(SorobanExpr::Ge(p("a"), p("b"))),
            then_val: p("b"),
            else_val: p("n"),
        });
        cov_mark::check_count!(picked_handle_cloned, 1);
        let out = clone_reused_move_params(
            vec![pick],
            &[
                addr_param("a"),
                addr_param("b"),
                FnParam {
                    name: "n".into(),
                    type_def: ScSpecTypeDef::U32,
                },
            ],
        );
        let [
            SorobanStmt::Expr(SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            }),
        ] = out.as_slice()
        else {
            panic!("{out:?}");
        };
        assert!(matches!(&**cond, SorobanExpr::Ge(a, b)
            if matches!(**a, SorobanExpr::Param(_)) && matches!(**b, SorobanExpr::Param(_))));
        assert!(matches!(&**then_val, SorobanExpr::MethodCall { method, .. } if method == "clone"));
        assert!(matches!(&**else_val, SorobanExpr::Param(n) if n == "n"));
    }

    #[test]
    fn leaves_single_use_enum_param() {
        // One use → no move-after-move, so no clone.
        let out = clone_reused_move_params(
            vec![datakey(SorobanExpr::Param("addr".into()))],
            &[addr_param("addr")],
        );
        assert!(
            !enum_field_is_clone(&out[0]),
            "single-use param must not be cloned: {out:?}"
        );
    }

    #[test]
    fn leaves_single_use_param_in_a_nested_construct() {
        // `DataKey::Allowance(AllowanceKey { from })`: one move, counted once.
        let nested = datakey(SorobanExpr::StructConstruct {
            type_name: "AllowanceKey".into(),
            fields: vec![("from".into(), SorobanExpr::Param("from".into()))],
        });
        let out = clone_reused_move_params(vec![nested], &[addr_param("from")]);
        let SorobanStmt::Expr(SorobanExpr::EnumConstruct { fields, .. }) = &out[0] else {
            panic!("{out:?}");
        };
        assert!(
            matches!(&fields[0], SorobanExpr::StructConstruct { fields, .. }
                if matches!(fields[0].1, SorobanExpr::Param(_))),
            "a single nested use must not be cloned: {out:?}"
        );
    }

    /// A local bound once to a typed read of an `Address` is moved into
    /// each key the same way as a parameter (issue #66, blend-emitter's
    /// `backstop`). A local read as `u32`, or bound twice, is left alone.
    #[test]
    fn clones_handle_local_reused_in_enum_fields() {
        let bind = |name: &str, ty: &str| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value: SorobanExpr::CastAs {
                value: Box::new(get("k")),
                target_type: ty.into(),
            },
        };
        let local = |name: &str| SorobanExpr::NamedLocal(name.into());
        let out = clone_reused_move_params(
            vec![
                bind("backstop", "Address"),
                datakey(local("backstop")),
                datakey(local("backstop")),
            ],
            &[],
        );
        assert!(
            enum_field_is_clone(&out[1]) && enum_field_is_clone(&out[2]),
            "{out:?}"
        );
        let out = clone_reused_move_params(
            vec![bind("n", "u32"), datakey(local("n")), datakey(local("n"))],
            &[],
        );
        assert!(!enum_field_is_clone(&out[1]), "{out:?}");
        let out = clone_reused_move_params(
            vec![
                bind("a", "Address"),
                bind("a", "Address"),
                datakey(local("a")),
                datakey(local("a")),
            ],
            &[],
        );
        assert!(!enum_field_is_clone(&out[2]), "{out:?}");
    }

    #[test]
    fn leaves_copy_param_reused_in_enum_fields() {
        // A Copy scalar never triggers E0382, so cloning it would be churn.
        let out = clone_reused_move_params(
            vec![
                datakey(SorobanExpr::Param("idx".into())),
                datakey(SorobanExpr::Param("idx".into())),
            ],
            &[FnParam {
                name: "idx".into(),
                type_def: ScSpecTypeDef::U32,
            }],
        );
        assert!(
            !enum_field_is_clone(&out[0]),
            "Copy param must not be cloned: {out:?}"
        );
    }

    // --- Lever 2: type-mismatched Ok-literal husking ---

    fn result_of(ok: ScSpecTypeDef) -> ScSpecTypeDef {
        use stellar_xdr::ScSpecTypeResult;
        ScSpecTypeDef::Result(Box::new(ScSpecTypeResult {
            ok_type: Box::new(ok),
            error_type: Box::new(ScSpecTypeDef::Error),
        }))
    }

    #[test]
    fn husks_bool_literal_in_u128_result() {
        // `Ok(false)` in `-> Result<u128, E>` — bool can never be u128 → husk to todo!().
        let rt = result_of(ScSpecTypeDef::U128);
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Expr(SorobanExpr::BoolLiteral(false))],
            Some(&rt),
        );
        assert!(
            matches!(out.as_slice(), [SorobanStmt::Expr(SorobanExpr::UnknownVal)]),
            "expected the bool tail husked to UnknownVal: {out:?}"
        );
    }

    #[test]
    fn husks_valconvert_bool_in_u128_result() {
        // The real corpus shape: a lost value wrapped as `ValConvert { false, "u128" }`
        // in a `return` — renders as bare `false` (E0308). Look through the wrapper.
        let rt = result_of(ScSpecTypeDef::U128);
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Return(Some(SorobanExpr::ValConvert {
                value: Box::new(SorobanExpr::BoolLiteral(false)),
                target_type: "u128".to_string(),
            }))],
            Some(&rt),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Return(Some(SorobanExpr::UnknownVal))]
            ),
            "expected the ValConvert-wrapped bool husked to UnknownVal: {out:?}"
        );
    }

    #[test]
    fn keeps_matching_numeric_literal() {
        // A numeric literal in a numeric ok-type coerces (unsuffixed) → never husked,
        // even across integer widths (`u64` literal in `Result<i128, E>`).
        let rt = result_of(ScSpecTypeDef::I128);
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Return(Some(SorobanExpr::U64Literal(5)))],
            Some(&rt),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Return(Some(SorobanExpr::U64Literal(5)))]
            ),
            "matching numeric literal must be left untouched: {out:?}"
        );
    }

    #[test]
    fn husks_literal_returned_as_a_handle() {
        // No literal is ever an `Address`: `return 0` in `-> Address` and
        // `Ok(false)` in `-> Result<Address, E>` are both fabrications.
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Return(Some(SorobanExpr::I32Literal(0)))],
            Some(&ScSpecTypeDef::Address),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Return(Some(SorobanExpr::UnknownVal))]
            ),
            "{out:?}"
        );
        let rt = result_of(ScSpecTypeDef::Address);
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Expr(SorobanExpr::BoolLiteral(false))],
            Some(&rt),
        );
        assert!(
            matches!(out.as_slice(), [SorobanStmt::Expr(SorobanExpr::UnknownVal)]),
            "{out:?}"
        );
    }

    #[test]
    fn keeps_a_literal_of_the_returned_kind() {
        // A symbol literal is a `Symbol`; an `Option` or `Val` return is out of
        // scope (a literal can plausibly convert there).
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Return(Some(SorobanExpr::SymbolLiteral(
                "Admin".into(),
            )))],
            Some(&ScSpecTypeDef::Symbol),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Return(Some(SorobanExpr::SymbolLiteral(_)))]
            ),
            "{out:?}"
        );
        let option = ScSpecTypeDef::Option(Box::new(stellar_xdr::ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::Address),
        }));
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Return(Some(SorobanExpr::I32Literal(0)))],
            Some(&option),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Return(Some(SorobanExpr::I32Literal(0)))]
            ),
            "{out:?}"
        );
    }

    #[test]
    fn keeps_bool_literal_in_bool_result() {
        // Classes match → no mismatch → no husk.
        let rt = result_of(ScSpecTypeDef::Bool);
        let out = husk_type_mismatched_ok_literal(
            vec![SorobanStmt::Expr(SorobanExpr::BoolLiteral(false))],
            Some(&rt),
        );
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Expr(SorobanExpr::BoolLiteral(false))]
            ),
            "matching bool literal must be left untouched: {out:?}"
        );
    }

    /// `vp = get(&vp).unwrap()` overwritten before anything but a tag test
    /// reads it: the read is typed `Val`. A read whose value is used is left
    /// to inference.
    #[test]
    fn a_dead_stored_get_is_read_as_val() {
        let get = || SorobanExpr::StorageGet {
            storage_type: crate::ir::soroban_ir::StorageType::Persistent,
            key: Box::new(SorobanExpr::NamedLocal("vp".into())),
            unwrap: true,
            on_missing: None,
        };
        let store = |v: SorobanExpr| SorobanStmt::Assign {
            target: "vp".into(),
            value: v,
        };
        let tag_test = SorobanStmt::If {
            condition: SorobanExpr::ValTag(Box::new(SorobanExpr::NamedLocal("vp".into()))),
            then_body: vec![store(SorobanExpr::UnknownVal)],
            else_body: vec![],
        };
        let out = {
            cov_mark::check!(dead_stored_get_annotated);
            annotate_shadowed_dead_gets(vec![
                store(get()),
                tag_test.clone(),
                store(SorobanExpr::Param("salt".into())),
            ])
        };
        assert!(
            matches!(&out[0], SorobanStmt::Assign { value: SorobanExpr::CastAs { target_type, .. }, .. } if target_type == "Val"),
            "{out:?}"
        );
        // Read before the overwrite: its value is used.
        let out = annotate_shadowed_dead_gets(vec![
            store(get()),
            SorobanStmt::Expr(SorobanExpr::NamedLocal("vp".into())),
            store(SorobanExpr::Param("salt".into())),
        ]);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Assign {
                    value: SorobanExpr::StorageGet { .. },
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// A store of a call's result to a variable nothing reads is the call
    /// as a statement. A plain value, a hole, a new collection or a storage
    /// read with no type written on it stays a store, and so does a store in
    /// the function's tail position. A
    /// variable that is read, bound twice, or bound with no type is left
    /// alone.
    #[test]
    fn a_store_to_an_unread_variable_is_a_statement() {
        let get = || SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("m".into())),
            method: "get".into(),
            args: vec![SorobanExpr::U32Literal(0)],
        };
        let storage_get = || SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
            unwrap: false,
            on_missing: None,
        };
        let unwrap = |e: SorobanExpr| SorobanExpr::MethodCall {
            object: Box::new(e),
            method: "unwrap".into(),
            args: vec![],
        };
        let let_as = |name: &str, value: SorobanExpr| SorobanStmt::Let {
            name: name.into(),
            mutable: true,
            value,
        };
        let let_ = |name: &str| let_as(name, SorobanExpr::Param("a".into()));
        let store = |name: &str, value: SorobanExpr| SorobanStmt::Assign {
            target: name.into(),
            value,
        };
        let body = vec![
            let_("unread"),
            let_("read"),
            let_("twice"),
            let_("twice"),
            let_as("deferred", SorobanExpr::Deferred),
            let_as("hole", SorobanExpr::UnknownVal),
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![
                    store("unread", get()),
                    store("unread", SorobanExpr::U32Literal(7)),
                    store("unread", SorobanExpr::UnknownVal),
                    store("unread", SorobanExpr::CollectionNew("Map".into())),
                    store("unread", unwrap(storage_get())),
                    store(
                        "unread",
                        unwrap(SorobanExpr::CastAs {
                            value: Box::new(storage_get()),
                            target_type: "u32".into(),
                        }),
                    ),
                    store("read", get()),
                    store("twice", get()),
                    store("deferred", get()),
                    store("hole", get()),
                ],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::NamedLocal("read".into())),
            // The last statement of the function: an expression here is
            // printed as the value returned.
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![],
                else_body: vec![store("unread", get())],
            },
        ];
        let out = {
            cov_mark::check_count!(store_to_an_unread_variable_is_a_statement, 2);
            cov_mark::check_count!(store_to_an_unread_variable_in_tail_position_kept, 1);
            unread_variable_stores_are_statements(body)
        };
        let SorobanStmt::If { then_body, .. } = &out[6] else {
            panic!("{out:?}")
        };
        // The call, and the read written with its type, are statements.
        let kept: Vec<Option<&str>> = then_body
            .iter()
            .map(|s| match s {
                SorobanStmt::Assign { target, .. } => Some(target.as_str()),
                SorobanStmt::Expr(SorobanExpr::MethodCall { .. }) => None,
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(
            kept,
            [
                None,
                Some("unread"),
                Some("unread"),
                Some("unread"),
                Some("unread"),
                None,
                Some("read"),
                Some("twice"),
                Some("deferred"),
                Some("hole")
            ]
        );
        let SorobanStmt::If { else_body, .. } = &out[8] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(else_body.as_slice(), [SorobanStmt::Assign { .. }]),
            "{else_body:?}"
        );
    }

    /// `strkey = admin.to_string()` and, on a branch, `strkey =
    /// current_contract_address()`: the stores clash, so both are holes. A
    /// name bound by two `let`s (two variables) is left alone, and so is a
    /// conditional value whose arms agree.
    #[test]
    fn stores_of_two_certain_types_are_holes() {
        let strkey = || SorobanExpr::AddressToStrkey(Box::new(SorobanExpr::Param("admin".into())));
        let body = |second_let: bool| {
            let mut v = vec![SorobanStmt::Let {
                name: "k".into(),
                mutable: true,
                value: strkey(),
            }];
            let other = SorobanExpr::CurrentContractAddress;
            v.push(SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![if second_let {
                    SorobanStmt::Let {
                        name: "k".into(),
                        mutable: false,
                        value: other,
                    }
                } else {
                    SorobanStmt::Assign {
                        target: "k".into(),
                        value: other,
                    }
                }],
                else_body: vec![],
            });
            v
        };
        let out = {
            cov_mark::check!(clashing_stores_holed);
            hole_clashing_stores(body(false))
        };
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
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(
                then_body.as_slice(),
                [SorobanStmt::Assign {
                    value: SorobanExpr::UnknownVal,
                    ..
                }]
            ),
            "{out:?}"
        );
        let out = hole_clashing_stores(body(true));
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::AddressToStrkey(_),
                    ..
                }
            ),
            "{out:?}"
        );
        let select = |b: SorobanExpr| {
            vec![SorobanStmt::Expr(SorobanExpr::Select {
                cond: Box::new(SorobanExpr::Param("c".into())),
                then_val: Box::new(SorobanExpr::CurrentContractAddress),
                else_val: Box::new(b),
            })]
        };
        let out = {
            cov_mark::check!(clashing_select_arms_holed);
            hole_clashing_stores(select(strkey()))
        };
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Select { then_val, .. }) if matches!(**then_val, SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        let out = hole_clashing_stores(select(SorobanExpr::CurrentContractAddress));
        assert!(
            matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Select { then_val, .. }) if matches!(**then_val, SorobanExpr::CurrentContractAddress)),
            "{out:?}"
        );
    }

    /// `if c { () } else { vec }` returned as an `Option<Vec<_>>`, with `vec`
    /// a new collection, is `if c { None } else { Some(vec) }`; a value that
    /// may be `Void` is left alone, and so is a function not returning an
    /// `Option`.
    #[test]
    fn a_void_select_returned_as_an_option_is_none_or_some() {
        let opt = ScSpecTypeDef::Option(Box::new(stellar_xdr::ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::U32),
        }));
        let body = |x: SorobanExpr| {
            vec![
                SorobanStmt::Let {
                    name: "vec".into(),
                    mutable: false,
                    value: SorobanExpr::CollectionNew("Vec".into()),
                },
                SorobanStmt::Expr(SorobanExpr::Select {
                    cond: Box::new(SorobanExpr::Param("c".into())),
                    then_val: Box::new(SorobanExpr::Void),
                    else_val: Box::new(x),
                }),
            ]
        };
        let out = {
            cov_mark::check!(option_result_from_void_select);
            option_results_from_void_selects(
                body(SorobanExpr::NamedLocal("vec".into())),
                Some(&opt),
            )
        };
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::Select { then_val, else_val, .. })
                if matches!(**then_val, SorobanExpr::None) && matches!(**else_val, SorobanExpr::Some(_))),
            "{out:?}"
        );
        let out =
            option_results_from_void_selects(body(SorobanExpr::Param("p".into())), Some(&opt));
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::Select { then_val, .. }) if matches!(**then_val, SorobanExpr::Void)),
            "{out:?}"
        );
        let out = option_results_from_void_selects(
            body(SorobanExpr::NamedLocal("vec".into())),
            Some(&ScSpecTypeDef::U32),
        );
        assert!(
            matches!(&out[1], SorobanStmt::Expr(SorobanExpr::Select { then_val, .. }) if matches!(**then_val, SorobanExpr::Void)),
            "{out:?}"
        );
    }

    fn param_of(name: &str, ty: ScSpecTypeDef) -> FnParam {
        FnParam {
            name: name.into(),
            type_def: ty,
        }
    }

    /// A hole given to a parameter's `Vec<T>` method is typed `T`; a vec of
    /// holes given there is its first hole.
    #[test]
    fn a_hole_given_to_a_param_vec_is_its_element_type() {
        let params = vec![param_of(
            "assets",
            ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                element_type: Box::new(ScSpecTypeDef::Address),
            })),
        )];
        let call = |arg: SorobanExpr| {
            vec![SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::Param("assets".into())),
                method: "first_index_of".into(),
                args: vec![arg],
            })]
        };
        let out = {
            cov_mark::check!(hole_arg_typed_from_param_collection);
            type_holes_from_param_collections(
                call(SorobanExpr::VecConstruct(vec![
                    SorobanExpr::UnknownVal,
                    SorobanExpr::UnknownVal,
                ])),
                &params,
            )
        };
        let SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) = &out[0] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(&args[0], SorobanExpr::CastAs { value, target_type }
                if matches!(value.as_ref(), SorobanExpr::UnknownVal) && target_type == "Address"),
            "{out:?}"
        );
        // A real value is left alone.
        let kept = type_holes_from_param_collections(call(SorobanExpr::Param("a".into())), &params);
        assert_eq!(
            format!("{kept:?}"),
            format!("{:?}", call(SorobanExpr::Param("a".into())))
        );
    }

    /// A read used only with `Vec` methods given holes, and written back, is
    /// a `Vec<Val>`; the vec-of-holes arguments become `Val` holes.
    #[test]
    fn a_read_given_only_holes_by_vec_methods_is_a_vec_of_val() {
        let key = || Box::new(SorobanExpr::StringLiteral("assets".into()));
        let body = vec![
            SorobanStmt::Let {
                name: "d".into(),
                mutable: false,
                value: SorobanExpr::StorageGet {
                    storage_type: StorageType::Instance,
                    key: key(),
                    unwrap: true,
                    on_missing: None,
                },
            },
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal("d".into())),
                method: "push_back".into(),
                args: vec![SorobanExpr::VecConstruct(vec![SorobanExpr::UnknownVal])],
            }),
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Instance,
                key: key(),
                value: Box::new(SorobanExpr::NamedLocal("d".into())),
            }),
        ];
        let out = {
            cov_mark::check!(vec_given_only_holes_is_vec_of_val);
            annotate_round_trip_and_membership_gets(body, &[])
        };
        assert!(
            matches!(&out[0], SorobanStmt::Let { value: SorobanExpr::CastAs { target_type, .. }, .. }
                if target_type == "Vec<Val>"),
            "{out:?}"
        );
        let SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) = &out[1] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(&args[0], SorobanExpr::CastAs { value, .. }
                if matches!(value.as_ref(), SorobanExpr::UnknownVal)),
            "{out:?}"
        );
    }

    /// A read keyed by a hole and used as another read's key is a `Val`.
    #[test]
    fn a_hole_keyed_read_used_as_a_key_is_a_val() {
        let inner = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::UnknownVal),
            unwrap: true,
            on_missing: None,
        };
        let body = vec![SorobanStmt::Expr(SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(inner),
            unwrap: true,
            on_missing: None,
        })];
        let out = {
            cov_mark::check!(hole_keyed_read_used_as_key_is_val);
            type_hole_keyed_reads_used_as_keys(body)
        };
        let SorobanStmt::Expr(SorobanExpr::StorageGet { key, .. }) = &out[0] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(key.as_ref(), SorobanExpr::CastAs { .. }),
            "{out:?}"
        );
    }

    /// A map filled only with holes and written to storage has no value type
    /// fixed: it is a `Map<_, Val>`. A typed value set into it pins it.
    #[test]
    fn a_map_given_only_hole_values_and_stored_is_a_map_of_val() {
        let body = |v: SorobanExpr| {
            vec![
                SorobanStmt::Let {
                    name: "m".into(),
                    mutable: false,
                    value: SorobanExpr::CollectionNew("Map".into()),
                },
                SorobanStmt::Expr(SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::NamedLocal("m".into())),
                    method: "set".into(),
                    args: vec![SorobanExpr::Param("k".into()), v],
                }),
                SorobanStmt::Expr(SorobanExpr::StorageSet {
                    storage_type: crate::ir::soroban_ir::StorageType::Persistent,
                    key: Box::new(SorobanExpr::SymbolLiteral("K".into())),
                    value: Box::new(SorobanExpr::NamedLocal("m".into())),
                }),
            ]
        };
        let out = {
            cov_mark::check!(hole_value_pins_nothing);
            cov_mark::check!(stored_collection_pins_nothing);
            annotate_uninferable_collections(body(SorobanExpr::UnknownVal))
        };
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::CastAs { .. },
                    ..
                }
            ),
            "{out:?}"
        );
        let out = annotate_uninferable_collections(body(SorobanExpr::Param("v".into())));
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Let {
                    value: SorobanExpr::CollectionNew(_),
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// `key = 201` where the local was bound to a `DataKey` variant: the
    /// literal (a lost error code) cannot type, so it holes.
    #[test]
    fn a_literal_into_a_constructed_local_is_a_hole() {
        cov_mark::check!(constructed_local_holds_no_literal);
        let stmts = vec![
            SorobanStmt::Let {
                name: "key".into(),
                mutable: true,
                value: SorobanExpr::EnumConstruct {
                    type_name: "DataKey".into(),
                    variant: "PairWasmHash".into(),
                    fields: vec![],
                },
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![SorobanStmt::Assign {
                    target: "key".into(),
                    value: SorobanExpr::I32Literal(201),
                }],
                else_body: vec![],
            },
        ];
        let out = husk_type_mismatched_assignments(stmts);
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(
                then_body.as_slice(),
                [SorobanStmt::Assign {
                    value: SorobanExpr::UnknownVal,
                    ..
                }]
            ),
            "{out:?}"
        );
    }

    /// `oracle = 10` where the local is a typed `Address` read: the literal is
    /// fabricated and cannot type, so it holes. A numeric local keeps a numeric
    /// literal, and a local whose read is untyped is left alone.
    #[test]
    fn type_mismatched_assignment_holes_the_literal() {
        cov_mark::check!(type_mismatched_assignment_holed);
        let read = |ty: &str| SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::StorageGet {
                    storage_type: crate::ir::soroban_ir::StorageType::Instance,
                    key: Box::new(SorobanExpr::SymbolLiteral("K".into())),
                    unwrap: false,
                    on_missing: None,
                }),
                method: "unwrap".into(),
                args: vec![],
            }),
            target_type: ty.into(),
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "oracle".into(),
                mutable: true,
                value: read("Address"),
            },
            SorobanStmt::Let {
                name: "cache".into(),
                mutable: true,
                value: read("u32"),
            },
            SorobanStmt::Let {
                name: "raw".into(),
                mutable: true,
                value: read("Val"),
            },
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                then_body: vec![
                    SorobanStmt::Assign {
                        target: "oracle".into(),
                        value: SorobanExpr::I32Literal(10),
                    },
                    SorobanStmt::Assign {
                        target: "cache".into(),
                        value: SorobanExpr::I32Literal(2),
                    },
                    SorobanStmt::Assign {
                        target: "raw".into(),
                        value: SorobanExpr::I32Literal(3),
                    },
                ],
                else_body: vec![],
            },
        ];
        let out = husk_type_mismatched_assignments(stmts);
        let SorobanStmt::If { then_body, .. } = &out[3] else {
            panic!("{out:?}");
        };
        let value = |i: usize| {
            let SorobanStmt::Assign { value, .. } = &then_body[i] else {
                panic!("{then_body:?}");
            };
            value
        };
        assert_eq!(value(0), &SorobanExpr::UnknownVal, "an Address holds no 10");
        assert_eq!(
            value(1),
            &SorobanExpr::I32Literal(2),
            "numeric into numeric coerces"
        );
        assert_eq!(
            value(2),
            &SorobanExpr::I32Literal(3),
            "a `Val` holds any literal"
        );
    }

    #[test]
    fn a_presence_only_get_is_read_as_val() {
        let get = |unwrap| SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::Param("k".into())),
            unwrap,
            on_missing: None,
        };
        let test = |object| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(object),
                method: "is_none".into(),
                args: vec![],
            })
        };
        let out = {
            cov_mark::check!(presence_only_get_is_val);
            annotate_uninferable_gets(vec![test(get(false)), test(get(true))], false)
        };
        let object = |i: usize| match &out[i] {
            SorobanStmt::Expr(SorobanExpr::MethodCall { object, .. }) => object.as_ref().clone(),
            other => panic!("{other:?}"),
        };
        assert!(
            matches!(&object(0), SorobanExpr::CastAs { target_type, .. } if target_type == "Val"),
            "{out:?}"
        );
        assert!(
            matches!(object(1), SorobanExpr::StorageGet { .. }),
            "an unwrapped get is a value, not a presence test: {out:?}"
        );
    }

    #[test]
    fn element_read_of_a_never_filled_local_is_a_hole() {
        let new = |n: &str| SorobanStmt::Let {
            name: n.into(),
            mutable: false,
            value: SorobanExpr::CollectionNew("Vec".into()),
        };
        let call = |n: &str, method: &str, args: Vec<SorobanExpr>| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal(n.into())),
                method: method.into(),
                args,
            })
        };
        let body = vec![
            new("read_only"),
            call("read_only", "get", vec![SorobanExpr::U32Literal(0)]),
            // Filled before it is read: a genuine collection, left alone.
            new("filled"),
            call("filled", "push_back", vec![SorobanExpr::U32Literal(7)]),
            call("filled", "get", vec![SorobanExpr::U32Literal(0)]),
        ];
        let out = {
            cov_mark::check!(empty_collection_element_read_holed);
            hole_field_reads_of_empty_collections(body)
        };
        assert!(
            matches!(out[1], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        assert!(
            matches!(out[4], SorobanStmt::Expr(SorobanExpr::MethodCall { .. })),
            "{out:?}"
        );
    }

    #[test]
    fn field_read_of_an_empty_collection_is_a_hole() {
        cov_mark::check!(empty_collection_field_read_holed);
        let field = |object: SorobanExpr| SorobanExpr::FieldAccess {
            object: Box::new(object),
            field: "status".into(),
        };
        let out = hole_field_reads_of_empty_collections(vec![
            SorobanStmt::Let {
                name: "map".into(),
                mutable: false,
                value: SorobanExpr::CollectionNew("Map".into()),
            },
            SorobanStmt::Expr(field(SorobanExpr::NamedLocal("map".into()))),
            SorobanStmt::Expr(field(SorobanExpr::CollectionNew("Vec".into()))),
        ]);
        for s in &out[1..] {
            assert!(
                matches!(s, SorobanStmt::Expr(SorobanExpr::UnknownVal)),
                "{out:?}"
            );
        }
    }

    #[test]
    fn field_read_of_a_name_also_bound_to_a_value_is_kept() {
        let read = SorobanStmt::Expr(SorobanExpr::FieldAccess {
            object: Box::new(SorobanExpr::Local(3)),
            field: "status".into(),
        });
        let kept = |s: &SorobanStmt| {
            matches!(s, SorobanStmt::Expr(SorobanExpr::FieldAccess { object, .. })
                if **object == SorobanExpr::Local(3))
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::CollectionNew("Map".into()),
            },
            SorobanStmt::Assign {
                target: "var_3".into(),
                value: SorobanExpr::Param("config".into()),
            },
            read,
        ];
        assert!(kept(&hole_field_reads_of_empty_collections(stmts)[2]));
    }

    /// Stage 3d: reflector's `base()` fills one slot with the storage KEY and
    /// then a `1`, and returns it as an `Asset` — which holds neither, so every
    /// value the slot can carry is fabricated and each one is a hole.
    #[test]
    fn wholly_fabricated_returned_local_holes_every_value() {
        cov_mark::check!(wholly_fabricated_returned_local_holed);
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::StringLiteral("base_asset".into()),
            },
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                then_body: vec![SorobanStmt::Assign {
                    target: "var_2".into(),
                    value: SorobanExpr::I64Literal(1),
                }],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(2))),
        ];
        let out = husk_wholly_fabricated_returned_locals(
            stmts,
            Some(&ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
                name: "Asset".try_into().unwrap(),
            })),
        );
        assert_eq!(
            match &out[0] {
                SorobanStmt::Let { value, .. } => value,
                other => panic!("{other:?}"),
            },
            &SorobanExpr::UnknownVal,
            "an Asset holds no string: {out:?}"
        );
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}")
        };
        assert_eq!(
            match &then_body[0] {
                SorobanStmt::Assign { value, .. } => value,
                other => panic!("{other:?}"),
            },
            &SorobanExpr::UnknownVal,
            "an Asset holds no 1: {out:?}"
        );
    }

    /// Every nested body the IR has carries the walk: a `return` inside a match
    /// arm inside a loop names the local, and a write inside a block is one of
    /// its values. A walker that stopped at any of those would silently miss
    /// both the name and the value — the fault the stage 3c review found in
    /// `rename_in_expr`.
    #[test]
    fn wholly_fabricated_returned_local_reaches_every_nested_body() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Block(vec![SorobanStmt::For {
                var: "i".into(),
                start: SorobanExpr::U32Literal(0),
                end: SorobanExpr::U32Literal(3),
                step: 1,
                body: vec![SorobanStmt::Assign {
                    target: "var_2".into(),
                    value: SorobanExpr::SymbolLiteral("transfer".into()),
                }],
            }]),
            SorobanStmt::Loop {
                body: vec![SorobanStmt::Match {
                    scrutinee: SorobanExpr::UnknownVal,
                    arms: vec![crate::ir::soroban_ir::MatchArm {
                        pattern: crate::ir::soroban_ir::MatchPattern::Wildcard,
                        body: vec![SorobanStmt::Return(Some(SorobanExpr::NamedLocal(
                            "var_2".into(),
                        )))],
                    }],
                }],
            },
        ];
        let out = husk_wholly_fabricated_returned_locals(stmts, Some(&ScSpecTypeDef::Address));
        let SorobanStmt::Block(block) = &out[1] else {
            panic!("{out:?}")
        };
        let SorobanStmt::For { body, .. } = &block[0] else {
            panic!("{block:?}")
        };
        assert_eq!(
            match &body[0] {
                SorobanStmt::Assign { value, .. } => value,
                other => panic!("{other:?}"),
            },
            &SorobanExpr::UnknownVal,
            "an Address holds no symbol, and the walk must reach a for inside a block: {out:?}"
        );
    }

    /// The refusal: ONE real value anywhere in the slot and the pass does
    /// nothing. Holing the other value would claim a live range this pass does
    /// not analyse — the slot may genuinely carry the real value at the return.
    #[test]
    fn wholly_fabricated_returned_local_refused_when_one_value_is_real() {
        let real = SorobanExpr::StorageGet {
            storage_type: crate::ir::soroban_ir::StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("base".into())),
            unwrap: true,
            on_missing: None,
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::StringLiteral("base_asset".into()),
            },
            SorobanStmt::If {
                condition: SorobanExpr::UnknownVal,
                then_body: vec![SorobanStmt::Assign {
                    target: "var_2".into(),
                    value: real.clone(),
                }],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(SorobanExpr::NamedLocal("var_2".into()))),
        ];
        let out = husk_wholly_fabricated_returned_locals(
            stmts.clone(),
            Some(&ScSpecTypeDef::Udt(stellar_xdr::ScSpecTypeUdt {
                name: "Asset".try_into().unwrap(),
            })),
        );
        assert_eq!(
            format!("{out:?}"),
            format!("{stmts:?}"),
            "one real value disqualifies the whole slot"
        );
    }

    /// A numeric literal in a numeric-returning function is a recovered
    /// constant, never a fabrication: unsuffixed integer literals coerce
    /// between widths, so the classes unify and the pass is a no-op.
    #[test]
    fn wholly_fabricated_returned_local_leaves_a_matching_literal() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(2))),
        ];
        let out = husk_wholly_fabricated_returned_locals(stmts.clone(), Some(&ScSpecTypeDef::U64));
        assert_eq!(
            format!("{out:?}"),
            format!("{stmts:?}"),
            "numeric into numeric coerces"
        );
    }

    /// A return type that holds more than one literal class (`Option`, `Val`,
    /// a tuple) decides nothing, so the pass never fires on one.
    #[test]
    fn wholly_fabricated_returned_local_refused_for_an_undecidable_return_type() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::StringLiteral("base_asset".into()),
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(2))),
        ];
        let out = husk_wholly_fabricated_returned_locals(
            stmts.clone(),
            Some(&ScSpecTypeDef::Option(Box::new(
                stellar_xdr::ScSpecTypeOption {
                    value_type: Box::new(ScSpecTypeDef::Address),
                },
            ))),
        );
        assert_eq!(
            format!("{out:?}"),
            format!("{stmts:?}"),
            "an Option holds a literal of any class"
        );
    }

    // --- unchecked_element_reads -------------------------------------------

    fn elem_get(recv: &str, i: u32) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param(recv.into())),
            method: "get".into(),
            args: vec![SorobanExpr::U32Literal(i)],
        }
    }

    fn method_of(e: &SorobanExpr) -> &str {
        match e {
            SorobanExpr::MethodCall { method, .. } => method,
            other => panic!("{other:?}"),
        }
    }

    /// A read used as the element (a key payload) is `get_unchecked`; one
    /// whose binding is `.unwrap()`ed, compared with `None`, or discarded
    /// stays the SDK's `Option` `get`.
    #[test]
    fn element_reads_are_unchecked_unless_used_as_options() {
        let key = |e| SorobanExpr::EnumConstruct {
            type_name: "DataKey".into(),
            variant: "Relayer".into(),
            fields: vec![e],
        };
        let body = vec![
            SorobanStmt::Let {
                name: "a".into(),
                mutable: false,
                value: elem_get("v", 0),
            },
            SorobanStmt::Expr(key(SorobanExpr::NamedLocal("a".into()))),
            SorobanStmt::Let {
                name: "b".into(),
                mutable: false,
                value: elem_get("v", 1),
            },
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal("b".into())),
                method: "unwrap".into(),
                args: vec![],
            }),
            SorobanStmt::Let {
                name: "c".into(),
                mutable: false,
                value: elem_get("v", 2),
            },
            SorobanStmt::If {
                condition: SorobanExpr::Eq(
                    Box::new(SorobanExpr::NamedLocal("c".into())),
                    Box::new(SorobanExpr::None),
                ),
                then_body: vec![],
                else_body: vec![],
            },
            SorobanStmt::Expr(key(elem_get("w", 0))),
            SorobanStmt::Expr(elem_get("w", 1)),
            SorobanStmt::Expr(SorobanExpr::Void),
        ];
        let out = unchecked_element_reads(body);
        let let_value = |i: usize| match &out[i] {
            SorobanStmt::Let { value, .. } => method_of(value).to_string(),
            other => panic!("{other:?}"),
        };
        assert_eq!(let_value(0), "get_unchecked");
        assert_eq!(let_value(2), "get");
        assert_eq!(let_value(4), "get");
        let SorobanStmt::Expr(SorobanExpr::EnumConstruct { fields, .. }) = &out[6] else {
            panic!("{:?}", out[6]);
        };
        assert_eq!(method_of(&fields[0]), "get_unchecked");
        // `ValConvert { v.get(i) }.unwrap()` (the tail unwrap codegen's
        // passes add): the wrapper is transparent, the read stays `get`.
        let wrapped =
            unchecked_element_reads(vec![SorobanStmt::Return(Some(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::ValConvert {
                    value: Box::new(elem_get("v", 0)),
                    target_type: "Fr".into(),
                }),
                method: "unwrap".into(),
                args: vec![],
            }))]);
        assert!(format!("{wrapped:?}").contains("\"get\""), "{wrapped:?}");
        let SorobanStmt::Expr(discarded) = &out[7] else {
            panic!("{:?}", out[7]);
        };
        assert_eq!(method_of(discarded), "get");
    }

    fn m_set(recv: &str, k: SorobanExpr, v: SorobanExpr) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal(recv.into())),
            method: "set".into(),
            args: vec![k, v],
        }
    }

    fn store(value: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::SymbolLiteral("Records".into())),
            value: Box::new(value),
        })
    }

    fn let_map(name: &str) -> SorobanStmt {
        SorobanStmt::Let {
            name: name.into(),
            mutable: true,
            value: SorobanExpr::UnknownVal,
        }
    }

    /// comet `gulp`: `set(&K, &records.set(t, rec))` stores `()`. The set
    /// runs first and the map itself is stored.
    #[test]
    fn a_stored_in_place_mutation_stores_the_collection() {
        cov_mark::check!(in_place_mutation_value_hoisted);
        let call = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::UnknownVal,
        );
        let out = materialize_in_place_mutation_values(vec![let_map("vp"), store(call.clone())]);
        assert_eq!(out.len(), 3, "{out:?}");
        assert!(
            matches!(&out[1], SorobanStmt::Expr(e) if *e == call),
            "{out:?}"
        );
        assert!(
            matches!(&out[2], SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. })
                if **value == SorobanExpr::NamedLocal("vp".into())),
            "{out:?}"
        );
    }

    /// comet `swap_exact_amount_in`: `set(&K, &m.set(a, x).set(b, y))`. Each
    /// link runs in order, then the map itself is stored.
    #[test]
    fn a_stored_mutation_chain_runs_link_by_link() {
        let inner = m_set(
            "m",
            SorobanExpr::Param("a".into()),
            SorobanExpr::Param("x".into()),
        );
        let outer = SorobanExpr::MethodCall {
            object: Box::new(inner.clone()),
            method: "set".into(),
            args: vec![SorobanExpr::Param("b".into()), SorobanExpr::UnknownVal],
        };
        let out = materialize_in_place_mutation_values(vec![let_map("m"), store(outer)]);
        assert_eq!(out.len(), 4, "{out:?}");
        assert!(
            matches!(&out[1], SorobanStmt::Expr(e) if *e == inner),
            "{out:?}"
        );
        assert!(
            matches!(&out[2], SorobanStmt::Expr(e)
                if *e == m_set("m", SorobanExpr::Param("b".into()), SorobanExpr::UnknownVal)),
            "{out:?}"
        );
        assert!(
            matches!(&out[3], SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. })
                if **value == SorobanExpr::NamedLocal("m".into())),
            "{out:?}"
        );
    }

    /// A contract call on an integer lost its address: a hole.
    #[test]
    fn an_integer_call_address_is_a_hole() {
        let call = |address| {
            SorobanStmt::Expr(SorobanExpr::InvokeContract {
                address: Box::new(address),
                function: Box::new(SorobanExpr::SymbolLiteral("swap".into())),
                args: vec![],
                return_type: None,
                site: crate::ir::CallSite::NONE,
            })
        };
        let len = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("ops".into())),
            method: "len".into(),
            args: vec![],
        };
        let out = {
            cov_mark::check!(integer_call_address_holed);
            hole_integer_call_addresses(vec![call(len)], &field_registry())
        };
        assert_eq!(
            format!("{out:?}"),
            format!("{:?}", vec![call(SorobanExpr::UnknownVal)])
        );
        let kept = vec![call(SorobanExpr::Param("pool".into()))];
        assert_eq!(
            format!(
                "{:?}",
                hole_integer_call_addresses(kept.clone(), &field_registry())
            ),
            format!("{kept:?}")
        );
        // `Pool`'s `u32` `total`, read into the name in two branches; one
        // binding of another value and it is kept.
        let bind = |value| SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value,
        };
        let total = || field(annotate_with(get("k"), "Pool"), "total");
        let body = |second| {
            let arm = |value| vec![bind(value), call(SorobanExpr::NamedLocal("x".into()))];
            vec![SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: arm(total()),
                else_body: arm(second),
            }]
        };
        let run = |b| format!("{:?}", hole_integer_call_addresses(b, &field_registry()));
        let out = run(body(total()));
        assert!(!out.contains("address: NamedLocal"), "{out}");
        let mixed = body(SorobanExpr::Param("pool".into()));
        assert_eq!(run(mixed.clone()), format!("{mixed:?}"));
    }

    /// `let x = has(k); if x == 0 {..}`: a test of a `bool`. A name also
    /// bound to a number, or assigned, is left alone.
    #[test]
    fn a_bool_name_is_compared_as_a_bool() {
        let has = || SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::Param("k".into())),
        };
        let bind = |value| SorobanStmt::Let {
            name: "x".into(),
            mutable: false,
            value,
        };
        let x = || Box::new(SorobanExpr::NamedLocal("x".into()));
        let lit = |v| Box::new(SorobanExpr::I32Literal(v));
        let run = |b: Vec<SorobanStmt>| format!("{:?}", compare_bool_names_as_bools(b));
        for (test, want) in [
            (SorobanExpr::Eq(x(), lit(0)), SorobanExpr::Not(x())),
            (SorobanExpr::Eq(x(), lit(1)), *x()),
            (SorobanExpr::Ne(x(), lit(0)), *x()),
            (SorobanExpr::Ne(x(), lit(1)), SorobanExpr::Not(x())),
        ] {
            assert_eq!(
                run(vec![bind(has()), SorobanStmt::Expr(test)]),
                format!("{:?}", vec![bind(has()), SorobanStmt::Expr(want)])
            );
        }
        let test = || SorobanStmt::Expr(SorobanExpr::Eq(x(), lit(0)));
        for other in [
            bind(SorobanExpr::U32Literal(3)),
            SorobanStmt::Assign {
                target: "x".into(),
                value: has(),
            },
        ] {
            let kept = vec![bind(has()), other, test()];
            assert_eq!(run(kept.clone()), format!("{kept:?}"));
        }
    }

    /// A `panic!()` the list goes on past to a contract error lost its
    /// condition too, and so did a contract error the list goes on past to a
    /// write. The last failure of a list keeps none.
    #[test]
    fn a_trap_followed_by_a_contract_error_is_conditional() {
        let error = || {
            SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
                SorobanExpr::U32Literal(4),
            )))
        };
        let panic = || SorobanStmt::Expr(SorobanExpr::Panic);
        let perhaps = |s| SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![s],
            else_body: vec![],
        };
        let write = || store(SorobanExpr::Param("v".into()));
        let checked = |s| SorobanStmt::If {
            condition: SorobanExpr::Param("c".into()),
            then_body: vec![s],
            else_body: vec![],
        };
        for (body, want) in [
            (vec![panic(), error()], vec![perhaps(panic()), error()]),
            (vec![error(), panic()], vec![error(), panic()]),
            (vec![write(), error()], vec![write(), error()]),
            (vec![error(), write()], vec![perhaps(error()), write()]),
            (
                vec![panic(), checked(error())],
                vec![perhaps(panic()), checked(error())],
            ),
        ] {
            assert_eq!(
                format!("{:?}", hole_conditions_of_mid_block_traps(body)),
                format!("{want:?}")
            );
        }
    }

    /// A `panic!()` followed by a write lost its condition: a hole, with the
    /// write kept. A final `panic!()`, or one followed by no effect, stays.
    #[test]
    fn a_trap_followed_by_a_write_is_conditional() {
        let write = store(SorobanExpr::Param("v".into()));
        let out = {
            cov_mark::check!(mid_block_trap_condition_holed);
            hole_conditions_of_mid_block_traps(vec![
                SorobanStmt::Expr(SorobanExpr::Panic),
                write.clone(),
            ])
        };
        assert!(
            matches!(&out[0], SorobanStmt::If { condition: SorobanExpr::UnknownVal, then_body, else_body }
                if matches!(then_body.as_slice(), [SorobanStmt::Expr(SorobanExpr::Panic)])
                    && else_body.is_empty()),
            "{out:?}"
        );
        assert_eq!(out.len(), 2, "{out:?}");
        for kept in [
            vec![write.clone(), SorobanStmt::Expr(SorobanExpr::Panic)],
            vec![
                SorobanStmt::Expr(SorobanExpr::Panic),
                SorobanStmt::Expr(SorobanExpr::Param("x".into())),
            ],
        ] {
            assert_eq!(
                format!("{:?}", hole_conditions_of_mid_block_traps(kept.clone())),
                format!("{kept:?}")
            );
        }
    }

    /// The same call already ran as a statement: the value is the receiver,
    /// with nothing run twice.
    #[test]
    fn a_mutation_that_already_ran_is_its_receiver() {
        cov_mark::check!(in_place_mutation_value_is_receiver);
        let call = m_set(
            "gauges",
            SorobanExpr::Param("token".into()),
            SorobanExpr::Param("gauge".into()),
        );
        let len = SorobanExpr::MethodCall {
            object: Box::new(call.clone()),
            method: "len".into(),
            args: vec![],
        };
        let out = materialize_in_place_mutation_values(vec![
            let_map("gauges"),
            SorobanStmt::Expr(call.clone()),
            SorobanStmt::Expr(len),
            store(call),
        ]);
        assert_eq!(out.len(), 4, "{out:?}");
        let gauges = SorobanExpr::NamedLocal("gauges".into());
        assert!(
            matches!(&out[2], SorobanStmt::Expr(SorobanExpr::MethodCall { object, .. }) if **object == gauges),
            "{out:?}"
        );
        assert!(
            matches!(&out[3], SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. }) if **value == gauges),
            "{out:?}"
        );
    }

    /// A later read of the receiver could mean the collection before the
    /// call, and a write in between makes the earlier statement another
    /// value: neither is rewritten.
    #[test]
    fn a_mutation_value_is_left_when_the_receiver_is_read_or_written() {
        let call = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::UnknownVal,
        );
        let read_after = vec![
            let_map("vp"),
            store(call.clone()),
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal("vp".into())),
                method: "len".into(),
                args: vec![],
            }),
        ];
        let out = materialize_in_place_mutation_values(read_after.clone());
        assert_eq!(format!("{out:?}"), format!("{read_after:?}"));

        let exact = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::Param("r".into()),
        );
        let written_between = vec![
            let_map("vp"),
            SorobanStmt::Expr(exact.clone()),
            SorobanStmt::Assign {
                target: "vp".into(),
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(exact),
                method: "len".into(),
                args: vec![],
            }),
            SorobanStmt::Expr(SorobanExpr::NamedLocal("vp".into())),
        ];
        let out = materialize_in_place_mutation_values(written_between.clone());
        assert_eq!(format!("{out:?}"), format!("{written_between:?}"));
    }

    /// Only a value that is stored or returned is hoisted: elsewhere the
    /// `()` does not compile, and a conditional operand may not run.
    #[test]
    fn a_mutation_value_that_is_not_stored_is_left() {
        let call = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::UnknownVal,
        );
        let body = vec![
            let_map("vp"),
            SorobanStmt::Let {
                name: "x".into(),
                mutable: false,
                value: call,
            },
        ];
        let out = materialize_in_place_mutation_values(body.clone());
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
    }

    /// A `pop_back` between the earlier call and the store changes the
    /// collection: the store is not proven to be the earlier statement's
    /// result, nor a second run, so it is a hole.
    #[test]
    fn a_pop_between_is_a_write() {
        cov_mark::check!(in_place_mutation_value_ambiguous);
        let call = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("v".into())),
            method: "push_back".into(),
            args: vec![SorobanExpr::Param("x".into())],
        };
        let pop = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("v".into())),
            method: "pop_back".into(),
            args: vec![],
        });
        let out = materialize_in_place_mutation_values(vec![
            let_map("v"),
            SorobanStmt::Expr(call.clone()),
            pop,
            store(call.clone()),
        ]);
        assert_eq!(out.len(), 4, "{out:?}");
        assert!(
            matches!(&out[3], SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. })
                if **value == SorobanExpr::UnknownVal),
            "{out:?}"
        );
    }

    /// A read-only method on an argument of the call (`x.checked_add(y)`)
    /// is no write: the store is the earlier push's result, not a second
    /// push (PR #158 review).
    #[test]
    fn a_checked_add_between_is_no_write() {
        let call = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("v".into())),
            method: "push_back".into(),
            args: vec![SorobanExpr::NamedLocal("x".into())],
        };
        let check = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("x".into())),
            method: "checked_add".into(),
            args: vec![SorobanExpr::Param("y".into())],
        });
        let out = materialize_in_place_mutation_values(vec![
            let_map("v"),
            let_map("x"),
            SorobanStmt::Expr(call.clone()),
            check,
            store(call),
        ]);
        assert_eq!(out.len(), 5, "{out:?}");
        assert!(
            matches!(&out[4], SorobanStmt::Expr(SorobanExpr::StorageSet { value, .. })
                if **value == SorobanExpr::NamedLocal("v".into())),
            "{out:?}"
        );
    }

    /// A store nested in an `if` whose collection is read after the `if`,
    /// or nested in a loop whose next iteration reads it, is not hoisted: the
    /// read could mean the collection before the call. A `return` leaves
    /// both behind, so it still is.
    #[test]
    fn a_nested_store_read_outside_is_left() {
        let call = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::UnknownVal,
        );
        let len = SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::NamedLocal("vp".into())),
            method: "len".into(),
            args: vec![],
        });
        let read_after_if = vec![
            let_map("vp"),
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![store(call.clone())],
                else_body: vec![],
            },
            len.clone(),
        ];
        let out = materialize_in_place_mutation_values(read_after_if.clone());
        assert_eq!(format!("{out:?}"), format!("{read_after_if:?}"));

        let in_loop = vec![
            let_map("vp"),
            SorobanStmt::Loop {
                body: vec![len.clone(), store(call.clone())],
            },
        ];
        let out = materialize_in_place_mutation_values(in_loop.clone());
        assert_eq!(format!("{out:?}"), format!("{in_loop:?}"));

        let returned = vec![
            let_map("vp"),
            SorobanStmt::Loop {
                body: vec![len.clone(), SorobanStmt::Return(Some(call.clone()))],
            },
            len,
        ];
        let out = materialize_in_place_mutation_values(returned);
        let SorobanStmt::Loop { body } = &out[1] else {
            panic!("{out:?}")
        };
        assert!(
            matches!(&body[1], SorobanStmt::Expr(e) if *e == call),
            "{out:?}"
        );
        assert!(
            matches!(&body[2], SorobanStmt::Return(Some(SorobanExpr::NamedLocal(n))) if n == "vp"),
            "{out:?}"
        );
    }

    /// The lift runs a host call as a statement and carries its result into
    /// the arms after it: `v.set(t, x); if c { store(v.set(t, x)) }` may be
    /// one call. Running it again in the arm would set twice; the stored
    /// value is a hole (PR #157 review).
    #[test]
    fn a_call_run_in_an_enclosing_body_is_not_run_again() {
        cov_mark::check!(in_place_mutation_ran_in_enclosing_body);
        let call = m_set(
            "vp",
            SorobanExpr::Param("t".into()),
            SorobanExpr::Param("x".into()),
        );
        let nested = |outer: Vec<SorobanStmt>| {
            let mut body = vec![let_map("vp"), SorobanStmt::Expr(call.clone())];
            body.extend(outer);
            body
        };
        let arm = SorobanStmt::If {
            condition: SorobanExpr::Param("c".into()),
            then_body: vec![store(call.clone())],
            else_body: vec![],
        };
        let out = materialize_in_place_mutation_values(nested(vec![arm]));
        let SorobanStmt::If { then_body, .. } = &out[2] else {
            panic!("{out:?}")
        };
        assert_eq!(
            format!("{then_body:?}"),
            format!("{:?}", vec![store(SorobanExpr::UnknownVal)]),
        );
    }

    /// A copy of a read is an `Option` only where the copy is used as one:
    /// `let b = a;` with `b` only passed on as a value leaves `a` the
    /// element, and with `b` unwrapped leaves `a` the `Option` (issue #73).
    #[test]
    fn a_read_copied_into_an_element_is_the_element() {
        let copy = |from: &str, to: &str| SorobanStmt::Let {
            name: to.into(),
            mutable: false,
            value: SorobanExpr::NamedLocal(from.into()),
        };
        let bind = |name: &str, i| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value: elem_get("v", i),
        };
        let used_as = |name: &str, method: &str| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal(name.into())),
                method: method.into(),
                args: vec![],
            })
        };
        let out = unchecked_element_reads(vec![
            bind("a", 0),
            copy("a", "b"),
            used_as("b", "require_auth"),
            bind("c", 1),
            copy("c", "d"),
            copy("d", "e"),
            used_as("e", "unwrap"),
        ]);
        let let_value = |i: usize| match &out[i] {
            SorobanStmt::Let { value, .. } => method_of(value).to_string(),
            other => panic!("{other:?}"),
        };
        assert_eq!(let_value(0), "get_unchecked");
        assert_eq!(let_value(3), "get");
    }

    /// `if 0 != 5 { .. }`: a compare of two constants is where the lift lost
    /// an operand (a decode status read before it is written). It is a hole;
    /// a compare with a variable side stays, and so does the rest of an `&&`.
    #[test]
    fn a_compare_of_two_constants_is_a_hole() {
        cov_mark::check!(constant_compare_condition_holed);
        let lit = |n| Box::new(SorobanExpr::I64Literal(n));
        let x = || Box::new(SorobanExpr::Param("x".into()));
        let if_ = |condition| SorobanStmt::If {
            condition,
            then_body: vec![SorobanStmt::Break],
            else_body: vec![],
        };
        let body = vec![
            if_(SorobanExpr::Ne(lit(0), lit(5))),
            if_(SorobanExpr::Ne(x(), lit(5))),
            if_(SorobanExpr::And(
                x(),
                Box::new(SorobanExpr::Le(lit(0), lit(10_000_000))),
            )),
        ];
        let out = husk_integer_conditions(body);
        let dbg = |s: &SorobanStmt| format!("{s:?}");
        assert_eq!(dbg(&out[0]), dbg(&if_(SorobanExpr::UnknownVal)));
        assert_eq!(dbg(&out[1]), dbg(&if_(SorobanExpr::Ne(x(), lit(5)))));
        assert_eq!(
            dbg(&out[2]),
            dbg(&if_(SorobanExpr::And(
                x(),
                Box::new(SorobanExpr::UnknownVal)
            )))
        );
    }

    /// `let a = v.get(0); let b = a; if c { b } else { None }`: `b` is the
    /// function's value through the tail `if`, so it may be the `Option`
    /// itself and `a` stays `get` (PR #160 review).
    #[test]
    fn a_copy_returned_through_a_tail_if_stays_an_option() {
        let out = unchecked_element_reads(vec![
            SorobanStmt::Let {
                name: "a".into(),
                mutable: false,
                value: elem_get("v", 0),
            },
            SorobanStmt::Let {
                name: "b".into(),
                mutable: false,
                value: SorobanExpr::NamedLocal("a".into()),
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::NamedLocal("b".into()))],
                else_body: vec![SorobanStmt::Expr(SorobanExpr::UnknownVal)],
            },
        ]);
        match &out[0] {
            SorobanStmt::Let { value, .. } => assert_eq!(method_of(value), "get"),
            other => panic!("{other:?}"),
        }
    }

    /// `let mut len = calls.len();` then `len = <a Val field of a call
    /// tuple>`: one wasm local's two uses under one name. The write is a
    /// hole; a write of an integer, or one whose type is not known, stays.
    #[test]
    fn a_length_assigned_a_non_integer_is_a_hole() {
        cov_mark::check!(non_integer_length_write_holed);
        let call = tuple_of(vec![ScSpecTypeDef::Val, ScSpecTypeDef::U32]);
        let params = vec![FnParam {
            name: "call".into(),
            type_def: call,
        }];
        let call = || SorobanExpr::Param("call".into());
        let assign = |value| SorobanStmt::Assign {
            target: "len".into(),
            value,
        };
        let body = vec![
            SorobanStmt::Let {
                name: "len".into(),
                mutable: true,
                value: SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::Param("calls".into())),
                    method: "len".into(),
                    args: vec![],
                },
            },
            assign(tfield(call(), "0")),
            assign(tfield(call(), "1")),
            assign(SorobanExpr::Param("n".into())),
        ];
        let out = hole_non_integer_length_writes(body, &params);
        let dbg = |s: &SorobanStmt| format!("{s:?}");
        assert_eq!(dbg(&out[1]), dbg(&assign(SorobanExpr::UnknownVal)));
        assert_eq!(dbg(&out[2]), dbg(&assign(tfield(call(), "1"))));
        assert_eq!(dbg(&out[3]), dbg(&assign(SorobanExpr::Param("n".into()))));
    }

    #[test]
    fn integer_flag_tested_bare_reads_against_zero() {
        let flag = || SorobanExpr::NamedLocal("f".into());
        let body = vec![
            SorobanStmt::Let {
                name: "f".into(),
                mutable: true,
                value: SorobanExpr::Deferred,
            },
            SorobanStmt::Assign {
                target: "f".into(),
                value: SorobanExpr::I32Literal(1),
            },
            SorobanStmt::If {
                condition: flag(),
                then_body: vec![],
                else_body: vec![],
            },
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(flag())),
                then_body: vec![],
                else_body: vec![],
            },
        ];
        let out = integer_flag_conditions(body.clone());
        assert!(matches!(
            &out[2],
            SorobanStmt::If {
                condition: SorobanExpr::Ne(..),
                ..
            }
        ));
        assert!(matches!(
            &out[3],
            SorobanStmt::If {
                condition: SorobanExpr::Eq(..),
                ..
            }
        ));
        // A flag also written a non-literal keeps its bare condition.
        let mut mixed = body;
        mixed.insert(
            2,
            SorobanStmt::Assign {
                target: "f".into(),
                value: SorobanExpr::BoolLiteral(true),
            },
        );
        let out = integer_flag_conditions(mixed);
        assert!(matches!(
            &out[3],
            SorobanStmt::If {
                condition: SorobanExpr::NamedLocal(_),
                ..
            }
        ));
    }

    /// A flag set `1` and maybe a hole (`todo!()` is the same `i32`) is still
    /// an integer flag; one only ever written holes is left bare (#66).
    #[test]
    fn integer_flag_written_a_hole_reads_against_zero() {
        let test = |c: SorobanExpr| SorobanStmt::If {
            condition: c,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let flag = || SorobanExpr::NamedLocal("f".into());
        let body = |first: SorobanExpr| {
            vec![
                SorobanStmt::Let {
                    name: "f".into(),
                    mutable: true,
                    value: first,
                },
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: vec![SorobanStmt::Assign {
                        target: "f".into(),
                        value: SorobanExpr::UnknownVal,
                    }],
                    else_body: vec![],
                },
                test(flag()),
            ]
        };
        let out = integer_flag_conditions(body(SorobanExpr::I64Literal(1)));
        assert!(
            matches!(
                &out[2],
                SorobanStmt::If {
                    condition: SorobanExpr::Ne(..),
                    ..
                }
            ),
            "{out:?}"
        );
        // `let f = if h { todo!() } else { 1 }`.
        let select = SorobanExpr::Select {
            cond: Box::new(SorobanExpr::UnknownVal),
            then_val: Box::new(SorobanExpr::UnknownVal),
            else_val: Box::new(SorobanExpr::I64Literal(1)),
        };
        let out = integer_flag_conditions(vec![
            SorobanStmt::Let {
                name: "f".into(),
                mutable: false,
                value: select,
            },
            test(flag()),
        ]);
        assert!(
            matches!(
                &out[1],
                SorobanStmt::If {
                    condition: SorobanExpr::Ne(..),
                    ..
                }
            ),
            "{out:?}"
        );
        let out = integer_flag_conditions(body(SorobanExpr::UnknownVal));
        assert!(
            matches!(
                &out[2],
                SorobanStmt::If {
                    condition: SorobanExpr::NamedLocal(_),
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// Parameters of different types as event data become a tuple; of one
    /// type, or beside anything but a parameter, they stay a vector.
    #[test]
    fn event_data_of_mixed_parameters_is_a_tuple() {
        cov_mark::check!(mixed_param_event_data_tupled);
        let params = vec![
            FnParam {
                name: "admin".into(),
                type_def: ScSpecTypeDef::Address,
            },
            FnParam {
                name: "other".into(),
                type_def: ScSpecTypeDef::Address,
            },
            FnParam {
                name: "admins".into(),
                type_def: ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
                    element_type: Box::new(ScSpecTypeDef::Address),
                })),
            },
        ];
        let p = |n: &str| SorobanExpr::Param(n.into());
        let event = |elems: Vec<SorobanExpr>| {
            vec![SorobanStmt::Expr(SorobanExpr::PublishEvent {
                event_name: None,
                topics: vec![],
                data: Box::new(SorobanExpr::VecConstruct(elems)),
            })]
        };
        let data = |stmts: Vec<SorobanStmt>| match stmts.into_iter().next() {
            Some(SorobanStmt::Expr(SorobanExpr::PublishEvent { data, .. })) => *data,
            other => panic!("{other:?}"),
        };
        assert!(matches!(
            data(tuple_mixed_param_event_data(
                event(vec![p("admin"), p("admins")]),
                &params
            )),
            SorobanExpr::TupleConstruct(_)
        ));
        // Through the `Val` conversion that renders as the parameter.
        let converted = SorobanExpr::ValConvert {
            value: Box::new(p("admins")),
            target_type: "Val".into(),
        };
        assert!(matches!(
            data(tuple_mixed_param_event_data(
                event(vec![p("admin"), converted]),
                &params
            )),
            SorobanExpr::TupleConstruct(_)
        ));
        for keep in [
            vec![p("admin"), p("other")],
            vec![p("admin"), SorobanExpr::U32Literal(1)],
            vec![p("admin"), p("unknown")],
        ] {
            assert!(matches!(
                data(tuple_mixed_param_event_data(event(keep), &params)),
                SorobanExpr::VecConstruct(_)
            ));
        }
    }

    fn param(name: &str, type_def: ScSpecTypeDef) -> FnParam {
        FnParam {
            name: name.into(),
            type_def,
        }
    }

    fn addresses() -> ScSpecTypeDef {
        ScSpecTypeDef::Vec(Box::new(stellar_xdr::ScSpecTypeVec {
            element_type: Box::new(ScSpecTypeDef::Address),
        }))
    }

    fn optional(t: ScSpecTypeDef) -> ScSpecTypeDef {
        ScSpecTypeDef::Option(Box::new(stellar_xdr::ScSpecTypeOption {
            value_type: Box::new(t),
        }))
    }

    /// A stored vector is marked beside an address, not beside another vector:
    /// that list is one type (PR #271 review).
    #[test]
    fn a_list_of_vectors_is_one_type() {
        let list = |other: &str| {
            vec![
                SorobanStmt::Let {
                    name: "stored".into(),
                    mutable: false,
                    value: annotate_with(get("k"), "Vec<Address>"),
                },
                SorobanStmt::Expr(SorobanExpr::VecConstruct(vec![
                    SorobanExpr::NamedLocal("stored".into()),
                    SorobanExpr::Param(other.into()),
                ])),
            ]
        };
        let params = [
            param("more", addresses()),
            param("admin", ScSpecTypeDef::Address),
            param("extra", optional(addresses())),
            param("owner", optional(ScSpecTypeDef::Address)),
        ];
        let registry = field_registry();
        let marked = |other: &str| {
            format!(
                "{:?}",
                mark_vector_elements(list(other), &params, &registry)[1]
            )
            .contains("ValConvert")
        };
        assert!(marked("admin"));
        assert!(!marked("more"));
        assert!(!marked("unknown"));
        // Nor beside an optional vector, unwrapped.
        let unwrapped = |p: &str| {
            let mut body = list(p);
            body[1] = SorobanStmt::Expr(SorobanExpr::VecConstruct(vec![
                SorobanExpr::NamedLocal("stored".into()),
                SorobanExpr::MethodCall {
                    object: Box::new(SorobanExpr::Param(p.into())),
                    method: "unwrap".into(),
                    args: vec![],
                },
            ]));
            format!("{:?}", mark_vector_elements(body, &params, &registry)[1])
                .contains("ValConvert")
        };
        assert!(!unwrapped("extra"));
        assert!(unwrapped("owner"));
    }

    /// `let mut h = sha256(a); if c { h = sha256(b); }` is one `BytesN<32>` (PR
    /// #271 review).
    #[test]
    fn a_reassigned_digest_is_bytes_from_the_start() {
        let sha = |p: &str| SorobanExpr::CryptoSha256(Box::new(SorobanExpr::Param(p.into())));
        let bind = |mutable| SorobanStmt::Let {
            name: "h".into(),
            mutable,
            value: sha("a"),
        };
        let out = digests_as_bytes(vec![
            bind(true),
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![SorobanStmt::Assign {
                    target: "h".into(),
                    value: sha("b"),
                }],
                else_body: vec![],
            },
        ]);
        assert_eq!(format!("{out:?}").matches("to_bytes").count(), 2, "{out:?}");
        let alone = format!("{:?}", digests_as_bytes(vec![bind(false)]));
        assert!(!alone.contains("to_bytes"), "{alone}");
    }

    /// `let mut v = amount; use(v); let v = other; (v, 1)`: the first `v` is
    /// its own value (PR #271 review).
    #[test]
    fn only_the_binding_a_tuple_reads_is_stale() {
        let ret = ScSpecTypeDef::Tuple(Box::new(stellar_xdr::ScSpecTypeTuple {
            value_types: vec![ScSpecTypeDef::Address, ScSpecTypeDef::U128]
                .try_into()
                .unwrap(),
        }));
        let bind = |name: &str, mutable, value| SorobanStmt::Let {
            name: name.into(),
            mutable,
            value,
        };
        let v = || SorobanExpr::NamedLocal("v".into());
        let amount = bind("amount", false, annotate_with(get("k"), "u128"));
        let first = bind("v", true, SorobanExpr::NamedLocal("amount".into()));
        let tuple = SorobanStmt::Expr(SorobanExpr::TupleConstruct(vec![
            v(),
            SorobanExpr::U128Literal(1),
        ]));
        let again = bind("v", false, SorobanExpr::Param("addr".into()));
        let body = vec![amount.clone(), first.clone(), again, tuple.clone()];
        let out = hole_mistyped_tuple_elements(body.clone(), &ret);
        assert_eq!(format!("{out:?}"), format!("{body:?}"));
        let assigned = SorobanStmt::Assign {
            target: "v".into(),
            value: SorobanExpr::Param("addr".into()),
        };
        let out = hole_mistyped_tuple_elements(vec![amount, first, assigned, tuple], &ret);
        assert!(
            matches!(
                &out[1],
                SorobanStmt::Let {
                    value: SorobanExpr::UnknownVal,
                    ..
                }
            ),
            "{out:?}"
        );
    }

    /// A call result tested for `Void` stays a `Val`, and what is read off it
    /// is a hole; one asked only for a lost key has any key type (PR #271
    /// review).
    #[test]
    fn a_call_result_is_typed_by_all_its_uses() {
        let bind = || SorobanStmt::Let {
            name: "m".into(),
            mutable: false,
            value: SorobanExpr::InvokeContract {
                address: Box::new(SorobanExpr::Param("pool".into())),
                function: Box::new(SorobanExpr::SymbolLiteral("get".into())),
                args: vec![],
                return_type: None,
                site: crate::ir::CallSite::NONE,
            },
        };
        let has = |key| SorobanStmt::Expr(call("contains_key", vec![key]));
        let ty = |out: &[SorobanStmt]| match &out[0] {
            SorobanStmt::Let {
                value: SorobanExpr::InvokeContract { return_type, .. },
                ..
            } => return_type.clone(),
            s => panic!("{s:?}"),
        };
        let key = || SorobanExpr::Param("k".into());
        let out = type_call_results(vec![bind(), has(key())], None);
        assert_eq!(ty(&out).as_deref(), Some("Map<_, Val>"));
        let out = type_call_results(vec![bind(), has(SorobanExpr::UnknownVal)], None);
        assert_eq!(ty(&out).as_deref(), Some("Map<Val, Val>"));
        let tested = SorobanStmt::Expr(call("is_void", vec![]));
        let out = type_call_results(vec![bind(), tested, has(key())], None);
        assert_eq!(ty(&out), None);
        assert!(
            matches!(out[2], SorobanStmt::Expr(SorobanExpr::UnknownVal)),
            "{out:?}"
        );
    }

    /// PR #272 review: the copy made before a change is for reads of the old
    /// collection only.
    #[test]
    fn a_copy_is_made_only_for_reads_of_the_old_collection() {
        let v = || SorobanExpr::NamedLocal("v".into());
        let on = |object: SorobanExpr, method: &str, args| SorobanExpr::MethodCall {
            object: Box::new(object),
            method: method.into(),
            args,
        };
        let len = || on(v(), "len", vec![]);
        let bind = || SorobanStmt::Let {
            name: "v".into(),
            mutable: true,
            value: SorobanExpr::CollectionNew("Vec".into()),
        };
        let store = |value| {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Instance,
                key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
                value: Box::new(value),
            })
        };
        let run = |stmts| format!("{:?}", materialize_in_place_mutation_values(stmts));
        // The change reads the collection itself: it is made once.
        let shrink = || on(v(), "remove", vec![len()]);
        let out = run(vec![bind(), SorobanStmt::Expr(shrink()), store(shrink())]);
        assert_eq!(out.matches("\"remove\"").count(), 1, "{out}");
        assert!(!out.contains("v_before"), "{out}");
        // The same call in an arm is a second change, not the first's value.
        let push = || on(v(), "push_back", vec![SorobanExpr::Param("x".into())]);
        let body = vec![
            bind(),
            SorobanStmt::Expr(push()),
            SorobanStmt::If {
                condition: SorobanExpr::Param("c".into()),
                then_body: vec![SorobanStmt::Expr(push())],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(len())),
        ];
        assert_eq!(run(body.clone()), format!("{body:?}"));
        // A slice of the old collection is a read of it.
        let cut = || on(v(), "remove", vec![SorobanExpr::U32Literal(0)]);
        let slice = on(v(), "slice", vec![]);
        let changed = |more: Option<SorobanStmt>| {
            let mut body = vec![bind(), SorobanStmt::Expr(cut()), store(cut())];
            body.extend(more);
            body.push(SorobanStmt::Return(Some(slice.clone())));
            run(body)
        };
        assert!(
            changed(None).contains("object: NamedLocal(\"v_before\"), method: \"slice\""),
            "{}",
            changed(None)
        );
        // The copy does not take a parameter's name.
        let auth = SorobanExpr::RequireAuth(Box::new(SorobanExpr::Param("v_before".into())));
        let out = changed(Some(SorobanStmt::Expr(auth)));
        assert!(!out.contains("name: \"v_before\""), "{out}");
        assert!(
            out.contains("object: NamedLocal(\"v_before_2\"), method: \"slice\""),
            "{out}"
        );
    }
}
