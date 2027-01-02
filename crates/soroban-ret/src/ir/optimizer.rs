use super::soroban_ir::{MatchArm, MatchPattern, SorobanExpr, SorobanStmt, StorageType};

/// Optimize a list of statements, preserving orphan host calls.
/// Used as a fallback when the standard optimization empties a function body
/// that originally had host calls — produces visible output instead of todo!().
pub fn optimize_stmts_preserve_host_calls(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    optimize_stmts_to_fixpoint(stmts, true)
}

/// Optimize a list of statements
pub fn optimize_stmts(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    optimize_stmts_to_fixpoint(stmts, false)
}

/// Defensive fixed-point wrapper around `optimize_stmts_inner`.
///
/// The inner pipeline contains intentional manual unrolling of several passes
/// (`fold_has_get_pattern` ×2, `collapse_trivial_loops` ×3, `remove_empty_matches`
/// ×2) tuned for the common case. This wrapper re-runs the pipeline if a full
/// pass produced new output, catching cases where adding a future pass exposes
/// fresh work for an earlier pass that the manual unrolling didn't anticipate.
///
/// Cap at 4 iterations: in practice convergence is reached in 1 (the manual
/// unrolling already handles the common case). A debug_assert fires if the
/// cap is hit, surfacing a regression to anyone touching the pass order.
fn optimize_stmts_to_fixpoint(stmts: Vec<SorobanStmt>, preserve_orphans: bool) -> Vec<SorobanStmt> {
    let mut lifted = LiftedHasGuards::default();
    lifted.record(&stmts);
    let previous = LIFTED_HAS_GUARDS.with(|g| g.replace(Some(lifted)));
    // While the check of the value's tag is there to read its type from.
    let stmts = crate::ir::correctness::type_compared_gets_by_their_tag(stmts);
    let out = optimize_stmts_to_fixpoint_in(stmts, preserve_orphans);
    LIFTED_HAS_GUARDS.with(|g| g.replace(previous));
    out
}

/// The `if has(k) { .. }` statements of a body as the lift left them,
/// before any pass ran: a bare `if has(k) { panic!() }` there is the
/// contract refusing a present key, while one that turns bare later is a
/// read whose success path the lift lost, cut short at its decode's trap
/// (issue #80, PR #159 review).
#[derive(Default)]
struct LiftedHasGuards {
    /// Keys of a bare `if has(k) { panic!() }`.
    refusals: Vec<SorobanExpr>,
    /// Keys of every other `if has(k) { .. }`.
    others: Vec<SorobanExpr>,
    /// Some key names a variable. The passes inline and rename variables,
    /// so such a key may later read as another recorded key, or as none,
    /// and no guard's shape can be told from its key (PR #159 review).
    keys_rewritable: bool,
}

impl LiftedHasGuards {
    fn record(&mut self, stmts: &[SorobanStmt]) {
        for s in stmts {
            match s {
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    if let Some(key) = tested_has_key(condition) {
                        self.keys_rewritable |= names_a_variable(key);
                        let bare = else_body.is_empty()
                            && matches!(
                                then_body.as_slice(),
                                [SorobanStmt::Expr(SorobanExpr::Panic)]
                            );
                        if bare {
                            self.refusals.push(key.clone());
                        } else {
                            self.others.push(key.clone());
                        }
                    }
                    self.record(then_body);
                    self.record(else_body);
                }
                SorobanStmt::Match { arms, .. } => {
                    for a in arms {
                        self.record(&a.body);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => self.record(body),
                _ => {}
            }
        }
    }
}

/// Whether `e` reads a local, which a pass may inline or rename.
fn names_a_variable(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::Local(_) | SorobanExpr::NamedLocal(_))
        || expr_children(e).into_iter().any(names_a_variable)
}

/// The key `k` of a condition that holds exactly when `has(k)` does, as the
/// lift writes it before the passes tidy it: `has(k)`, `has(k) == 1`, under
/// pairs of `!`.
fn tested_has_key(cond: &SorobanExpr) -> Option<&SorobanExpr> {
    match cond {
        SorobanExpr::StorageHas { key, .. } => Some(key),
        SorobanExpr::Not(inner) => match inner.as_ref() {
            SorobanExpr::Not(e) => tested_has_key(e),
            _ => None,
        },
        SorobanExpr::Eq(a, b) => match (a.as_ref(), b.as_ref()) {
            (
                has @ SorobanExpr::StorageHas { .. },
                SorobanExpr::I64Literal(1)
                | SorobanExpr::I32Literal(1)
                | SorobanExpr::BoolLiteral(true),
            ) => tested_has_key(has),
            _ => None,
        },
        _ => None,
    }
}

thread_local! {
    /// The lifted `if has(k)` guards of the body being optimized.
    static LIFTED_HAS_GUARDS: std::cell::RefCell<Option<LiftedHasGuards>> =
        const { std::cell::RefCell::new(None) };
}

/// What a bare `if has(k) { panic!() }` is: `Some(true)` the lift's own
/// refusal of a present key, kept; `Some(false)` a read cut short by the
/// passes, `get(k).unwrap()`; `None` when that can't be told: the key had
/// both shapes in the lift's output, had neither (a pass rewrote it), or
/// some recorded key names a variable a pass may have rewritten into this
/// one. Outside an optimizer run (unit tests) it is a refusal.
fn bare_has_panic_is_refusal(key: &SorobanExpr) -> Option<bool> {
    LIFTED_HAS_GUARDS.with(|g| match g.borrow().as_ref() {
        None => Some(true),
        Some(l) if l.keys_rewritable => None,
        Some(l) => match (l.refusals.contains(key), l.others.contains(key)) {
            (true, false) => Some(true),
            (false, true) => Some(false),
            _ => None,
        },
    })
}

fn optimize_stmts_to_fixpoint_in(
    stmts: Vec<SorobanStmt>,
    preserve_orphans: bool,
) -> Vec<SorobanStmt> {
    // Each iteration only removes or merges; reflector's price readers take
    // five, a read kept alive by one the fourth removes.
    const MAX_ITERATIONS: usize = 6;
    let mut current = optimize_stmts_inner(stmts, preserve_orphans);
    let mut converged = false;
    for iteration in 1..MAX_ITERATIONS {
        let prev_repr = format!("{:?}", current);
        let next = optimize_stmts_inner(current.clone(), preserve_orphans);
        let next_repr = format!("{:?}", next);
        current = next;
        if prev_repr == next_repr {
            log::trace!(
                "Optimizer reached fixpoint after {} extra iteration(s)",
                iteration - 1
            );
            converged = true;
            break;
        }
    }
    debug_assert!(
        converged,
        "optimizer did not converge in {MAX_ITERATIONS} iterations — pass ordering may need review",
    );
    // Render recovered counted loops as `for i in start..end` AFTER the fixpoint
    // converges, so every other pass (name propagation, DCE, let-binding) has
    // already processed the loop as a `Loop`. This confines `SorobanStmt::For`
    // to a single late rewrite + codegen, instead of every optimizer walker.
    let current = recover_for_loops(current);
    let current = fold_struct_rebuilds(current);
    // Final safety net: replace any provably-broken construct that survived
    // lifting + optimization with honest, compiling output (see `correctness`).
    // Runs dead last, on the final IR shape, so it never masks recoverable work.
    super::correctness::guard_broken_constructs(current)
}

fn optimize_stmts_inner(stmts: Vec<SorobanStmt>, preserve_orphans: bool) -> Vec<SorobanStmt> {
    // First: a pass that inlines or drops a `let`, or merges a statement into
    // the next, makes a second call look like a repeat, or a repeat like a
    // second call. Each numbered call is written once after this.
    let stmts = bind_call_sites(stmts);
    let stmts = bind_collection_calls(stmts);
    let stmts = hoist_post_break_code(stmts);
    log::trace!(
        "Optimizer pass: hoist_post_break_code ({} stmts)",
        stmts.len()
    );
    let stmts = collapse_trivial_loops(stmts);
    log::trace!(
        "Optimizer pass: collapse_trivial_loops [1] ({} stmts)",
        stmts.len()
    );
    let stmts = fold_constants(stmts);
    log::trace!("Optimizer pass: fold_constants ({} stmts)", stmts.len());
    let stmts = crate::ir::correctness::bind_a_found_index_under_its_test(stmts);
    let stmts = fold_constant_conditions(stmts);
    log::trace!(
        "Optimizer pass: fold_constant_conditions ({} stmts)",
        stmts.len()
    );
    let stmts = collapse_trivial_loops(stmts);
    log::trace!(
        "Optimizer pass: collapse_trivial_loops [2] ({} stmts)",
        stmts.len()
    );
    let stmts = fold_constant_matches(stmts);
    log::trace!(
        "Optimizer pass: fold_constant_matches ({} stmts)",
        stmts.len()
    );
    let stmts = fold_has_get_pattern(stmts);
    log::trace!(
        "Optimizer pass: fold_has_get_pattern [1] ({} stmts)",
        stmts.len()
    );
    let stmts = remove_orphan_has_before_get(stmts);
    log::trace!(
        "Optimizer pass: remove_orphan_has_before_get ({} stmts)",
        stmts.len()
    );
    let stmts = remove_redundant_lets(stmts);
    log::trace!(
        "Optimizer pass: remove_redundant_lets ({} stmts)",
        stmts.len()
    );
    let stmts = fold_has_get_pattern(stmts);
    log::trace!(
        "Optimizer pass: fold_has_get_pattern [2] ({} stmts)",
        stmts.len()
    );
    let stmts = remove_leading_panic(stmts);
    log::trace!(
        "Optimizer pass: remove_leading_panic ({} stmts)",
        stmts.len()
    );
    let stmts = recover_discarded_len_into_consumer(stmts);
    log::trace!(
        "Optimizer pass: recover_discarded_len_into_consumer ({} stmts)",
        stmts.len()
    );
    let stmts = recover_discarded_storage_get_into_consumer(stmts);
    log::trace!(
        "Optimizer pass: recover_discarded_storage_get_into_consumer ({} stmts)",
        stmts.len()
    );
    let stmts = remove_spurious_len(stmts, false);
    log::trace!(
        "Optimizer pass: remove_spurious_len ({} stmts)",
        stmts.len()
    );
    let stmts = remove_spurious_get(stmts, false);
    log::trace!(
        "Optimizer pass: remove_spurious_get ({} stmts)",
        stmts.len()
    );
    let stmts = remove_empty_matches(stmts);
    log::trace!(
        "Optimizer pass: remove_empty_matches [1] ({} stmts)",
        stmts.len()
    );
    let stmts = if preserve_orphans {
        stmts
    } else {
        remove_orphan_host_calls(stmts)
    };
    log::trace!(
        "Optimizer pass: remove_orphan_host_calls ({} stmts)",
        stmts.len()
    );
    let stmts = remove_standalone_collection_new(stmts, false);
    log::trace!(
        "Optimizer pass: remove_standalone_collection_new ({} stmts)",
        stmts.len()
    );
    let stmts = remove_duplicate_exprs(stmts);
    log::trace!(
        "Optimizer pass: remove_duplicate_exprs ({} stmts)",
        stmts.len()
    );
    // Recover the generic return type of a cross-contract `invoke_contract` from
    // the SDK's `Val -> T` type-assertion husk that immediately follows it
    // (`if result.get_tag() != Tag::I128Object { panic!() }`), which the lifter
    // left as `if todo!() != 69 { panic!() }`. Run before `remove_val_tag_guards`
    // strips that husk so the tag is still available to read the type from.
    let stmts = recover_invoke_return_types(stmts);
    log::trace!(
        "Optimizer pass: recover_invoke_return_types ({} stmts)",
        stmts.len()
    );
    let stmts = remove_val_tag_guards(stmts);
    log::trace!(
        "Optimizer pass: remove_val_tag_guards ({} stmts)",
        stmts.len()
    );
    // Removing the argument tag-validation guards can expose a now-leading
    // validation-trap `panic!()` that sat between the guards and the real body.
    // The SDK (v26+) emits this prologue trap for arguments whose tag check
    // does not lift to a recognizable `if .get_tag() != Tag::X { panic }` guard
    // (e.g. the `i128` scalar in `events::failed_transfer`), so it survives
    // guard removal as a bare panic. Left in place it would make
    // `remove_dead_code` (below) discard the entire real body as unreachable.
    // Re-run leading-panic removal here, before dead-code elimination, so the
    // trap is stripped and the body that follows it survives.
    let stmts = remove_leading_panic(stmts);
    log::trace!(
        "Optimizer pass: remove_leading_panic [post-guard] ({} stmts)",
        stmts.len()
    );
    let stmts = invert_guard_clauses(stmts);
    log::trace!(
        "Optimizer pass: invert_guard_clauses ({} stmts)",
        stmts.len()
    );
    // Issue #12: an inlined VOID validation helper leaks its `fail_with_error;
    // unreachable` error exits as stray standalone top-level panics between the
    // validation guard and the real body. Drop them before `remove_dead_code`,
    // which would otherwise treat the first as a terminator and truncate the
    // function's live continuation. Runs after guard inversion (so the panic is
    // genuinely standalone) and before dead-code elimination.
    let stmts = drop_stray_panic_before_continuation(stmts);
    log::trace!(
        "Optimizer pass: drop_stray_panic_before_continuation ({} stmts)",
        stmts.len()
    );
    // A trap still followed by writes lost its condition (issue #243): a
    // hole, before `remove_dead_code` would cut the writes. After the passes
    // above drop the SDK's own traps (a parameter's tag check, a proven
    // decode failure, a stray loop-exit trap).
    let stmts = crate::ir::correctness::hole_conditions_of_mid_block_traps(stmts);
    let stmts = remove_dead_code(stmts);
    log::trace!("Optimizer pass: remove_dead_code ({} stmts)", stmts.len());
    // A promoted loop-carried counter that nothing ever reads (`let mut
    // var_N = 0; loop { …; var_N = var_N + 4; }`) is dead vestige of a
    // dropped protocol (e.g. the byte-offset walker of an unmodeled buffer
    // store). Dropping it is not only decluttering — under the canonical
    // `overflow-checks = true` rebuild the checked `var_N + 4` TRAPS on
    // inputs where the original's wrapping `i32.add` did not (issue #38
    // t24: num_list's vestigial byte counter overflows u32 while the live
    // exit counter exits at equality before ever wrapping).
    let stmts = remove_dead_carried_counters(stmts);
    log::trace!(
        "Optimizer pass: remove_dead_carried_counters ({} stmts)",
        stmts.len()
    );
    let stmts = collapse_trivial_loops(stmts);
    log::trace!(
        "Optimizer pass: collapse_trivial_loops [3] ({} stmts)",
        stmts.len()
    );
    // Dead mutable var elimination + orphan host call removal + trivial loop
    // collapse can leave matches with all-empty arms. Clean them up.
    let stmts = remove_empty_matches(stmts);
    log::trace!(
        "Optimizer pass: remove_empty_matches [2] ({} stmts)",
        stmts.len()
    );
    // Phase 5b: Resolve self-referential Let bindings like
    // `Let var_5 = TupleConstruct([Local(5)])`. When preceded by a standalone
    // `Expr(something)`, promotes the Expr to `Let var_5 = something` and
    // removes the self-referential Let. This must run before bind_unbound_locals
    // because self-ref Lets mask truly unbound references.
    let stmts = resolve_self_referential_lets(stmts);
    log::trace!(
        "Optimizer pass: resolve_self_referential_lets ({} stmts)",
        stmts.len()
    );
    // Phase 5c: Bind unbound locals — when a Local(N) is referenced but never
    // defined via Let, promote the immediately preceding standalone Expr to a
    // Let binding.
    let stmts = bind_unbound_locals(stmts);
    log::trace!(
        "Optimizer pass: bind_unbound_locals ({} stmts)",
        stmts.len()
    );
    // Phase 5d: one name per binding — a `Let` that re-binds a name an
    // enclosing scope already bound is a DIFFERENT value in the same wasm slot,
    // and merging the two under one name wrote the immutable inner binding
    // (E0384) across types (E0308) and took the wrong value at every later read
    // of the slot. Runs before naming, so each binding derives its own name.
    let stmts = split_shadowed_bindings(stmts);
    log::trace!(
        "Optimizer pass: split_shadowed_bindings ({} stmts)",
        stmts.len()
    );
    // Phase 6: Improve readability — propagate meaningful names from spec/context
    let stmts = propagate_variable_names(stmts, &[]);
    log::trace!(
        "Optimizer pass: propagate_variable_names ({} stmts)",
        stmts.len()
    );
    // Phase 7: De-shadow variable names (e.g., two `let fp2` → `fp2`, `fp2_2`)
    let stmts = deshadow_variable_names(stmts);
    log::trace!(
        "Optimizer pass: deshadow_variable_names ({} stmts)",
        stmts.len()
    );
    // Phase 8: Remove self-referential assignments created by name propagation
    let stmts = remove_self_assignments(stmts);
    log::trace!(
        "Optimizer pass: remove_self_assignments ({} stmts)",
        stmts.len()
    );
    // Phase 9: Strip trailing `return;` (void returns) which are always redundant
    let stmts = strip_trailing_void_returns(stmts);
    log::trace!(
        "Optimizer pass: strip_trailing_void_returns ({} stmts)",
        stmts.len()
    );
    stmts
}

/// Remove self-referential let bindings like `let var_5 = var_5;` which are
/// invalid Rust. These are created when `propagate_variable_names` maps both
/// sides of a Let to the same name.
pub fn remove_self_assignments(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .filter_map(|stmt| {
            // Filter out self-referential lets like `let x = x`.
            // For immutable lets, always safe to remove.
            // For mutable lets, only remove if value is a Param reference —
            // name propagation creates `let mut amount = amount` from
            // `let mut var_3 = Param("amount")` which is always safe to drop.
            if let SorobanStmt::Let {
                ref name,
                mutable,
                ref value,
            } = stmt
                && is_self_referential(name, value)
                && (!mutable || is_param_expr(value))
            {
                return None;
            }
            // Filter out self-referential assigns (e.g., `var_2 = var_2;`)
            if let SorobanStmt::Assign {
                ref target,
                ref value,
            } = stmt
                && is_self_referential(target, value)
            {
                return None;
            }
            // Recurse into nested bodies
            Some(remove_self_assignments_stmt(stmt))
        })
        .collect()
}

fn remove_self_assignments_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: remove_self_assignments(then_body),
            else_body: remove_self_assignments(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: remove_self_assignments(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: remove_self_assignments(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(remove_self_assignments(stmts)),
        other => other,
    }
}

/// Check if `Let var_N = VecConstruct([..., Local(N), ...])` can inline a
/// preceding `Expr(something)` by replacing the self-referential `Local(N)`
/// element with `something`. Returns the new VecConstruct value and name.
fn try_inline_vec_self_ref(
    name: &str,
    value: &SorobanExpr,
    preceding: &SorobanStmt,
) -> Option<(SorobanExpr, String)> {
    let idx = name
        .strip_prefix("var_")
        .and_then(|s| s.parse::<u32>().ok())?;
    let SorobanExpr::VecConstruct(elements) = value else {
        return None;
    };
    // Check that exactly one element is Local(idx)
    let self_ref_count = elements
        .iter()
        .filter(|e| matches!(e, SorobanExpr::Local(i) if *i == idx))
        .count();
    if self_ref_count != 1 {
        return None;
    }
    let SorobanStmt::Expr(expr) = preceding else {
        return None;
    };
    // Replace Local(idx) with the preceding expression
    let new_elements: Vec<SorobanExpr> = elements
        .iter()
        .map(|e| {
            if matches!(e, SorobanExpr::Local(i) if *i == idx) {
                expr.clone()
            } else {
                e.clone()
            }
        })
        .collect();
    Some((SorobanExpr::VecConstruct(new_elements), name.to_string()))
}

/// Check if a let binding value resolves to the same name as the binding itself.
/// Handles direct references (Local, NamedLocal, Param) and single-element
/// TupleConstruct which codegen flattens to the inner expression.
fn is_self_referential(name: &str, value: &SorobanExpr) -> bool {
    match value {
        SorobanExpr::Local(idx) => *name == format!("var_{}", idx),
        SorobanExpr::NamedLocal(n) | SorobanExpr::Param(n) => n == name,
        // TupleConstruct with 1 element is flattened by codegen
        SorobanExpr::TupleConstruct(fields) if fields.len() == 1 => {
            is_self_referential(name, &fields[0])
        }
        // ValConvert is transparent in codegen — unwrap it
        SorobanExpr::ValConvert { value, .. } => is_self_referential(name, value),
        _ => false,
    }
}

/// Check if an expression is a Param reference, unwrapping transparent wrappers.
fn is_param_expr(expr: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::Param(_) => true,
        SorobanExpr::ValConvert { value, .. } => is_param_expr(value),
        _ => false,
    }
}

/// Strip trailing `Return(None)` (void returns) from statement lists.
/// These are always redundant — the function/block ends naturally.
/// Recurses into nested bodies.
fn strip_trailing_void_returns(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .map(strip_trailing_void_returns_stmt)
        .collect();
    // Remove trailing Return(None) at this level
    if matches!(stmts.last(), Some(SorobanStmt::Return(None))) {
        stmts.pop();
    }
    stmts
}

fn strip_trailing_void_returns_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: strip_trailing_void_returns(then_body),
            else_body: strip_trailing_void_returns(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    body: strip_trailing_void_returns(arm.body),
                    ..arm
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: strip_trailing_void_returns(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(strip_trailing_void_returns(stmts)),
        other => other,
    }
}

/// Remove orphan `.has()` statements that immediately precede a `.get()` on the
/// same storage type and key. The `.has()` return value is discarded and the
/// subsequent `.get()` makes it redundant.
fn remove_orphan_has_before_get(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::with_capacity(stmts.len());
    let mut iter = stmts.into_iter().peekable();
    while let Some(stmt) = iter.next() {
        // Check: current stmt is Expr(StorageHas { .. }) and next stmt contains
        // a matching StorageGet with the same storage_type and key.
        if let SorobanStmt::Expr(SorobanExpr::StorageHas {
            ref storage_type,
            ref key,
        }) = stmt
            && let Some(next) = iter.peek()
            && stmt_contains_matching_get(next, storage_type, key)
        {
            // Skip the orphan .has()
            continue;
        }
        // Recurse into nested bodies
        result.push(remove_orphan_has_before_get_stmt(stmt));
    }
    result
}

fn remove_orphan_has_before_get_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: remove_orphan_has_before_get(then_body),
            else_body: remove_orphan_has_before_get(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: remove_orphan_has_before_get(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: remove_orphan_has_before_get(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(remove_orphan_has_before_get(stmts)),
        other => other,
    }
}

/// `if !has(k) { return todo!() }`: what the contract does where `k` is
/// missing is not known. The hole is under a `return` because a bare hole
/// statement is an artifact the passes drop.
pub(crate) fn missing_key_hole(storage_type: StorageType, key: Box<SorobanExpr>) -> SorobanStmt {
    SorobanStmt::If {
        condition: SorobanExpr::Not(Box::new(SorobanExpr::StorageHas { storage_type, key })),
        then_body: vec![SorobanStmt::Return(Some(SorobanExpr::UnknownVal))],
        else_body: vec![],
    }
}

/// The storage kind and key of a [`missing_key_hole`].
pub(crate) fn missing_key_hole_of(stmt: &SorobanStmt) -> Option<(&StorageType, &SorobanExpr)> {
    let SorobanStmt::If {
        condition: SorobanExpr::Not(has),
        then_body,
        else_body,
    } = stmt
    else {
        return None;
    };
    let SorobanExpr::StorageHas { storage_type, key } = has.as_ref() else {
        return None;
    };
    (else_body.is_empty()
        && matches!(
            then_body.as_slice(),
            [SorobanStmt::Return(Some(SorobanExpr::UnknownVal))]
        ))
    .then_some((storage_type, key.as_ref()))
}

/// A hole for the arm of a missing key ([`missing_key_hole`]) stays only
/// where the lift went on to read that key at once with a read that traps
/// without it, `get(k).unwrap()`: that trap is what the dropped arm made
/// wrong. Where the code after reads the key as an `Option`, or not at all,
/// the output claims nothing for a missing key that the hole would take
/// back (aqua-rewards reads `RewardBoostToken` as an `Option` and tests
/// it).
///
/// Run once on a function's body as the lift left it, in every nested
/// sequence. Judged while lifting, a hole was taken for one with no read
/// after it whenever a nested block ended before the read was lifted
/// (PR #301 review).
pub(crate) fn drop_missing_key_holes_with_no_read(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut out: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
    let mut iter = stmts.into_iter().peekable();
    while let Some(stmt) = iter.next() {
        if let Some((st, key)) = missing_key_hole_of(&stmt) {
            let read_next = iter
                .peek()
                .is_some_and(|next| stmt_unwraps_matching_get_at_once(next, st, key));
            if !read_next {
                cov_mark::hit!(missing_key_hole_with_no_read_after_dropped);
                continue;
            }
            out.push(stmt);
            continue;
        }
        let r = drop_missing_key_holes_with_no_read;
        out.push(match stmt {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: r(then_body),
                else_body: r(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: r(arm.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: r(body) },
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
                body: r(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(r(body)),
            other => other,
        });
    }
    out
}

/// Whether `stmt` evaluates, before any branch of its own, a `get` of the
/// key that traps where the key is missing (`get(k).unwrap()`): its value,
/// or an `if`'s condition. A read in an `if`'s arm may be under a test of
/// the key, and an `Option` or a defaulting read does not trap.
pub(crate) fn stmt_unwraps_matching_get_at_once(
    stmt: &SorobanStmt,
    storage_type: &StorageType,
    key: &SorobanExpr,
) -> bool {
    fn unwraps(expr: &SorobanExpr, st: &StorageType, key: &SorobanExpr) -> bool {
        matches!(expr, SorobanExpr::StorageGet {
            storage_type,
            key: get_key,
            unwrap: true,
            on_missing: None,
        } if storage_type == st && get_key.as_ref() == key)
            || expr_children(expr)
                .into_iter()
                .any(|child| unwraps(child, st, key))
    }
    match stmt {
        SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => {
            unwraps(value, storage_type, key)
        }
        SorobanStmt::Return(Some(expr)) | SorobanStmt::Expr(expr) => {
            unwraps(expr, storage_type, key)
        }
        SorobanStmt::If { condition, .. } => unwraps(condition, storage_type, key),
        _ => false,
    }
}

/// Check if a statement (or any expression within it) contains a `StorageGet`
/// with the given storage type and key.
fn stmt_contains_matching_get(
    stmt: &SorobanStmt,
    storage_type: &StorageType,
    key: &SorobanExpr,
) -> bool {
    match stmt {
        SorobanStmt::Let { value, .. } => expr_contains_matching_get(value, storage_type, key),
        SorobanStmt::Assign { value, .. } => expr_contains_matching_get(value, storage_type, key),
        SorobanStmt::Return(Some(expr)) | SorobanStmt::Expr(expr) => {
            expr_contains_matching_get(expr, storage_type, key)
        }
        // Look inside If bodies — `has(k); if has(k) { get(k) }` is common
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            expr_contains_matching_get(condition, storage_type, key)
                || then_body
                    .iter()
                    .any(|s| stmt_contains_matching_get(s, storage_type, key))
                || else_body
                    .iter()
                    .any(|s| stmt_contains_matching_get(s, storage_type, key))
        }
        _ => false,
    }
}

fn expr_contains_matching_get(expr: &SorobanExpr, st: &StorageType, key: &SorobanExpr) -> bool {
    if let SorobanExpr::StorageGet {
        storage_type,
        key: get_key,
        ..
    } = expr
        && storage_type == st
        && get_key.as_ref() == key
    {
        return true;
    }
    // Recurse into sub-expressions
    for child in expr_children(expr) {
        if expr_contains_matching_get(child, st, key) {
            return true;
        }
    }
    false
}

/// Return references to direct child expressions of an expression node.
fn expr_children(expr: &SorobanExpr) -> Vec<&SorobanExpr> {
    match expr {
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => vec![cond.as_ref(), then_val.as_ref(), else_val.as_ref()],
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
        | SorobanExpr::Or(a, b) => vec![a.as_ref(), b.as_ref()],
        SorobanExpr::Not(a) | SorobanExpr::PanicWithError(a) | SorobanExpr::RequireAuth(a) => {
            vec![a.as_ref()]
        }
        SorobanExpr::ValConvert { value, .. } | SorobanExpr::CastAs { value, .. } => {
            vec![value.as_ref()]
        }
        SorobanExpr::MethodCall { object, args, .. } => {
            let mut children = vec![object.as_ref()];
            children.extend(args.iter());
            children
        }
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => vec![key.as_ref()],
        SorobanExpr::StorageSet { key, value, .. } => vec![key.as_ref(), value.as_ref()],
        SorobanExpr::FieldAccess { object, .. } => vec![object.as_ref()],
        SorobanExpr::TupleConstruct(fields) | SorobanExpr::VecConstruct(fields) => {
            fields.iter().collect()
        }
        SorobanExpr::StructConstruct { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        SorobanExpr::RawHostCall { args, .. } => args.iter().collect(),
        _ => vec![],
    }
}

/// Remove a spurious leading `panic!()` when the function body continues with
/// real statements after it.  The lifter emits this from `Unreachable` instructions
/// in WASM preamble blocks that precede the actual function body.
fn remove_leading_panic(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    if stmts.len() >= 2
        && matches!(
            &stmts[0],
            SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_))
        )
    {
        stmts.remove(0);
    }
    stmts
}

// ---------------------------------------------------------------------------
// Remove spurious .len() statements
// ---------------------------------------------------------------------------

/// Remove standalone `.len()` method call statements that are XDR unpacking
/// artifacts from SDK-internal validation leaking through inlining.
/// At the function's top level (`nested == false`), keeps `.len()` in tail
/// position (last statement) since it may be an implicit return.
/// In nested bodies (`nested == true`), removes all standalone `.len()` calls
/// since their return values are never used.
fn remove_spurious_len(stmts: Vec<SorobanStmt>, nested: bool) -> Vec<SorobanStmt> {
    let len = stmts.len();
    let mut result = Vec::new();
    for (i, stmt) in stmts.into_iter().enumerate() {
        match stmt {
            // Remove standalone Expr(.len()) statements
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                ref method,
                ref args,
                ..
            }) if method == "len" && args.is_empty() && (nested || i + 1 < len) => {
                // Skip — spurious .len() artifact
            }
            // Recurse into nested bodies (always nested=true for children)
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: remove_spurious_len(then_body, true),
                else_body: remove_spurious_len(else_body, true),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: remove_spurious_len(arm.body, true),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => result.push(SorobanStmt::Loop {
                body: remove_spurious_len(body, true),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(remove_spurious_len(body, true)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Recover a discarded pure `.len()` into the next statement's starved consumer
// ---------------------------------------------------------------------------

/// Count `UnknownVal` leaves anywhere within `e`.
fn count_unknown_vals(e: &SorobanExpr) -> usize {
    let here = usize::from(matches!(e, SorobanExpr::UnknownVal));
    here + expr_children(e)
        .iter()
        .map(|c| count_unknown_vals(c))
        .sum::<usize>()
}

/// Replace the (assumed unique) `UnknownVal` leaf in `e` with `repl`, returning
/// `(rebuilt, replaced)`. Only rebuilds the expression shapes that appear in
/// conditions / arithmetic operands (comparisons, logical, arithmetic, `Not`,
/// transparent casts); any other shape yields `replaced == false` so the caller
/// conservatively skips the recovery.
fn replace_sole_unknown(e: SorobanExpr, repl: &SorobanExpr) -> (SorobanExpr, bool) {
    // Try to replace in the first child that contains an UnknownVal; rebuild.
    macro_rules! bin {
        ($a:expr, $b:expr, $ctor:path) => {{
            let a = *$a;
            let b = *$b;
            if count_unknown_vals(&a) > 0 {
                let (na, r) = replace_sole_unknown(a, repl);
                ($ctor(Box::new(na), Box::new(b)), r)
            } else {
                let (nb, r) = replace_sole_unknown(b, repl);
                ($ctor(Box::new(a), Box::new(nb)), r)
            }
        }};
    }
    match e {
        SorobanExpr::UnknownVal => (repl.clone(), true),
        SorobanExpr::Not(a) => {
            let (na, r) = replace_sole_unknown(*a, repl);
            (SorobanExpr::Not(Box::new(na)), r)
        }
        SorobanExpr::Eq(a, b) => bin!(a, b, SorobanExpr::Eq),
        SorobanExpr::Ne(a, b) => bin!(a, b, SorobanExpr::Ne),
        SorobanExpr::Lt(a, b) => bin!(a, b, SorobanExpr::Lt),
        SorobanExpr::Le(a, b) => bin!(a, b, SorobanExpr::Le),
        SorobanExpr::Gt(a, b) => bin!(a, b, SorobanExpr::Gt),
        SorobanExpr::Ge(a, b) => bin!(a, b, SorobanExpr::Ge),
        SorobanExpr::And(a, b) => bin!(a, b, SorobanExpr::And),
        SorobanExpr::Or(a, b) => bin!(a, b, SorobanExpr::Or),
        SorobanExpr::Add(a, b) => bin!(a, b, SorobanExpr::Add),
        SorobanExpr::Sub(a, b) => bin!(a, b, SorobanExpr::Sub),
        SorobanExpr::Mul(a, b) => bin!(a, b, SorobanExpr::Mul),
        SorobanExpr::Div(a, b) => bin!(a, b, SorobanExpr::Div),
        SorobanExpr::Rem(a, b) => bin!(a, b, SorobanExpr::Rem),
        SorobanExpr::ValConvert { value, target_type } => {
            let (nv, r) = replace_sole_unknown(*value, repl);
            (
                SorobanExpr::ValConvert {
                    value: Box::new(nv),
                    target_type,
                },
                r,
            )
        }
        SorobanExpr::CastAs { value, target_type } => {
            let (nv, r) = replace_sole_unknown(*value, repl);
            (
                SorobanExpr::CastAs {
                    value: Box::new(nv),
                    target_type,
                },
                r,
            )
        }
        other => (other, false),
    }
}

/// True for a side-effect-free object a pure `.len()` can be re-evaluated against:
/// a parameter / local / named-local reference, or a field access reaching one.
/// Excludes anything that could carry a side effect (host calls, storage, …).
fn is_pure_len_object(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::Param(_) | SorobanExpr::Local(_) | SorobanExpr::NamedLocal(_) => true,
        SorobanExpr::FieldAccess { object, .. } => is_pure_len_object(object),
        _ => false,
    }
}

/// If `stmt` is a discarded pure `.len()` call (`Expr(obj.len())` with a
/// side-effect-free object), return that expression.
///
/// Restricted to `.len()` deliberately. `.len()` returns a count that is compared
/// directly, so substituting it for the lost consumer value is faithful. By
/// contrast `.get(i)` returns an *element* that the SDK frequently tag-extracts or
/// unwraps before comparing — the lost intermediate (e.g. `Ne(UnknownVal, 77)`,
/// where 77 is an ScVal type tag) is a derivation of the element, NOT the element
/// itself, so recovering the raw `.get(i)` fabricates a wrong condition
/// (`tokens.get(1) != 77`). Correctness over count: only `.len()` qualifies.
pub(crate) fn discarded_pure_len(stmt: &SorobanStmt) -> Option<&SorobanExpr> {
    match stmt {
        SorobanStmt::Expr(
            e @ SorobanExpr::MethodCall {
                object,
                method,
                args,
            },
        ) if method == "len" && args.is_empty() && is_pure_len_object(object) => Some(e),
        _ => None,
    }
}

/// The single "consuming position" of a statement — the condition of an `If`, or
/// the value of a `Let`/`Assign`/`Return`/`Expr`. Returns the rebuilt statement
/// with its consuming expression's sole `UnknownVal` replaced by `repl`, or
/// `None` if that position does not contain exactly one `UnknownVal` (or the
/// replace could not be applied to its shape).
fn fill_sole_unknown_in_consumer(stmt: &SorobanStmt, repl: &SorobanExpr) -> Option<SorobanStmt> {
    fn try_fill(target: &SorobanExpr, repl: &SorobanExpr) -> Option<SorobanExpr> {
        if count_unknown_vals(target) != 1 {
            return None;
        }
        let (rebuilt, replaced) = replace_sole_unknown(target.clone(), repl);
        replaced.then_some(rebuilt)
    }
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => Some(SorobanStmt::If {
            condition: try_fill(condition, repl)?,
            then_body: then_body.clone(),
            else_body: else_body.clone(),
        }),
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => Some(SorobanStmt::Let {
            name: name.clone(),
            mutable: *mutable,
            value: try_fill(value, repl)?,
        }),
        // What a variable two arms set holds is not known to be the length,
        // nor a `u32` like it: the code after may take it as a wider number
        // (PR #311 review).
        SorobanStmt::Assign { target, value }
            if *value == SorobanExpr::UnknownVal
                && crate::pattern::lifter::join_id(target).is_some() =>
        {
            cov_mark::hit!(length_not_guessed_into_a_join);
            None
        }
        SorobanStmt::Assign { target, value } => Some(SorobanStmt::Assign {
            target: target.clone(),
            value: try_fill(value, repl)?,
        }),
        SorobanStmt::Return(Some(e)) => Some(SorobanStmt::Return(Some(try_fill(e, repl)?))),
        SorobanStmt::Expr(e) => Some(SorobanStmt::Expr(try_fill(e, repl)?)),
        _ => None,
    }
}

/// Recover a discarded pure `.len()` whose value the lifter lost to `UnknownVal`
/// in the immediately-following statement's consuming position.
///
/// The lifter computes `vec.len()` (pushing the result), but a structured
/// control-flow boundary flushes it as a discarded `Expr` statement and the
/// consuming comparison underflows to `UnknownVal`
/// (`Expr(tokens.len()); if UnknownVal != 0 { … }`). When a discarded pure
/// `.len()` is directly followed by a statement whose condition/value contains
/// **exactly one** `UnknownVal`, substitute the len into that slot and drop the
/// now-consumed `Expr`.
///
/// Safe because `.len()` is pure and idempotent (re-evaluating it is
/// side-effect-free), and the WASM adjacency — value computed, then immediately
/// consumed by the next instruction — makes the linkage near-certain. The
/// exactly-one-`UnknownVal` gate keeps the target unambiguous; any other shape is
/// left untouched.
fn recover_discarded_len_into_consumer(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // Recurse into child bodies first so inner adjacent pairs are handled too.
    let stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: recover_discarded_len_into_consumer(then_body),
                else_body: recover_discarded_len_into_consumer(else_body),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: recover_discarded_len_into_consumer(body),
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
                body: recover_discarded_len_into_consumer(body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: recover_discarded_len_into_consumer(arm.body),
                    })
                    .collect(),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(recover_discarded_len_into_consumer(body))
            }
            other => other,
        })
        .collect();

    // Adjacent-pair pass at this level.
    let mut result: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
    let mut k = 0;
    while k < stmts.len() {
        if k + 1 < stmts.len()
            && let Some(len_expr) = discarded_pure_len(&stmts[k])
            && let Some(new_next) = fill_sole_unknown_in_consumer(&stmts[k + 1], len_expr)
        {
            cov_mark::hit!(discarded_len_recovered);
            result.push(new_next);
            k += 2;
            continue;
        }
        result.push(stmts[k].clone());
        k += 1;
    }
    result
}

// ---------------------------------------------------------------------------
// Thread a discarded storage load into an immediately-following require_auth
// ---------------------------------------------------------------------------

/// If `stmt` is a discarded storage load (`Expr(StorageGet { unwrap: true })`),
/// return that expression. The SDK's admin/owner gate loads an Address from
/// storage and immediately requires its authorization; a structured-control-flow
/// boundary flushes the load as a value-discarding `Expr` statement, so re-siting
/// it into the adjacent consumer is faithful. Restricted to `unwrap: true` — an
/// unwrapped get yields the stored value itself (the Address), the only shape a
/// `require_auth` target legitimately comes from.
fn discarded_storage_get(stmt: &SorobanStmt) -> Option<&SorobanExpr> {
    match stmt {
        SorobanStmt::Expr(e @ SorobanExpr::StorageGet { unwrap: true, .. }) => Some(e),
        _ => None,
    }
}

/// If `stmt` is `Expr(RequireAuth(UnknownVal))` or
/// `Expr(RequireAuthForArgs { address: UnknownVal, .. })`, return the statement
/// with the lost address replaced by `addr`. Gated on a *bare* `UnknownVal`
/// address so the rewrite is unambiguous — a target that already carries a value
/// is never touched.
fn fill_require_auth_target(stmt: &SorobanStmt, addr: &SorobanExpr) -> Option<SorobanStmt> {
    match stmt {
        SorobanStmt::Expr(SorobanExpr::RequireAuth(target))
            if matches!(**target, SorobanExpr::UnknownVal) =>
        {
            Some(SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(
                addr.clone(),
            ))))
        }
        SorobanStmt::Expr(SorobanExpr::RequireAuthForArgs { address, args })
            if matches!(**address, SorobanExpr::UnknownVal) =>
        {
            Some(SorobanStmt::Expr(SorobanExpr::RequireAuthForArgs {
                address: Box::new(addr.clone()),
                args: args.clone(),
            }))
        }
        _ => None,
    }
}

/// Thread a discarded, just-loaded storage value into an immediately-following
/// `require_auth` whose target the lifter lost to `UnknownVal`.
///
/// The admin/owner authorization idiom — `let admin = get(&Admin).unwrap();
/// admin.require_auth();` — lifts as a discarded load followed by a
/// target-less auth (`get(&k).unwrap(); todo!().require_auth();`) because the
/// loaded value is flushed at a control-flow boundary and the auth's operand
/// underflows to `UnknownVal`. When a discarded `StorageGet` is directly followed
/// by a `require_auth` / `require_auth_for_args` whose address is exactly
/// `UnknownVal`, substitute the get for that target and drop the now-consumed
/// `Expr`.
///
/// Safe because the get is a pure read (idempotent; it executes in both the
/// before and after forms) and the WASM adjacency — value loaded, then
/// immediately consumed by the next instruction — makes the linkage near-certain.
/// Restricted to the auth-target position (never a length / arithmetic consumer)
/// and to a bare `UnknownVal` address, so the rewrite is unambiguous.
fn recover_discarded_storage_get_into_consumer(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // Recurse into child bodies first so inner adjacent pairs are handled too.
    let stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: recover_discarded_storage_get_into_consumer(then_body),
                else_body: recover_discarded_storage_get_into_consumer(else_body),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: recover_discarded_storage_get_into_consumer(body),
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
                body: recover_discarded_storage_get_into_consumer(body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: recover_discarded_storage_get_into_consumer(arm.body),
                    })
                    .collect(),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(recover_discarded_storage_get_into_consumer(body))
            }
            other => other,
        })
        .collect();

    // Adjacent-pair pass at this level.
    let mut result: Vec<SorobanStmt> = Vec::with_capacity(stmts.len());
    let mut k = 0;
    while k < stmts.len() {
        if k + 1 < stmts.len()
            && let Some(get) = discarded_storage_get(&stmts[k])
            && let Some(new_next) = fill_require_auth_target(&stmts[k + 1], get)
        {
            cov_mark::hit!(discarded_get_into_require_auth);
            result.push(new_next);
            k += 2;
            continue;
        }
        // `Expr(StorageGet { key: K }); Return(K)` — the guard-arm getter idiom
        // (`k = key(); if has(k) { k = get(k); br out } trap`) whose key register
        // is conservatively not phi-merged out of the terminating arm: the lift
        // emits the keyed load as a discarded statement and returns the *stale
        // key*. Returning the storage key right after discarding a load on that
        // very key is the evidence the register was overwritten on the only live
        // path — fold both into `Return(get(K))`.
        // `Expr(StorageGet { key: K }); <consumer of K>` — the guard-arm getter
        // idiom (`k = key(); if has(k) { k = get(k); br out } trap`) whose key
        // register is conservatively not phi-merged out of the terminating arm:
        // the lift emits the keyed load as a discarded statement and the
        // consumer (a return, or the admin-auth `require_auth`) receives the
        // *stale key*. Consuming the storage key itself right after discarding
        // a load on that very key is the evidence the register was overwritten
        // on the only live path — thread the load into the consumer.
        if k + 1 < stmts.len()
            && let Some(get) = discarded_storage_get(&stmts[k])
            && let SorobanExpr::StorageGet { key, .. } = get
        {
            match &stmts[k + 1] {
                SorobanStmt::Return(Some(ret)) if expr_is_stale_key(key, ret) => {
                    cov_mark::hit!(discarded_get_into_stale_key_return);
                    result.push(SorobanStmt::Return(Some(get.clone())));
                    k += 2;
                    continue;
                }
                SorobanStmt::Expr(SorobanExpr::RequireAuth(target))
                    if expr_is_stale_key(key, target) =>
                {
                    cov_mark::hit!(discarded_get_into_stale_key_auth);
                    result.push(SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(
                        get.clone(),
                    ))));
                    k += 2;
                    continue;
                }
                SorobanStmt::Expr(SorobanExpr::RequireAuthForArgs { address, args })
                    if expr_is_stale_key(key, address) =>
                {
                    cov_mark::hit!(discarded_get_into_stale_key_auth);
                    result.push(SorobanStmt::Expr(SorobanExpr::RequireAuthForArgs {
                        address: Box::new(get.clone()),
                        args: args.clone(),
                    }));
                    k += 2;
                    continue;
                }
                _ => {}
            }
        }
        result.push(stmts[k].clone());
        k += 1;
    }
    result
}

/// True when `candidate` is the storage key `key` itself — exactly, or as the
/// key's single vec element (`#[contracttype]` unit-variant keys arrive
/// vec-wrapped as `Vec[Symbol]`, while the stale local may surface unwrapped).
///
/// A key containing `UnknownVal` never matches: two unknowns are not evidence
/// of identity, and threading on that would fabricate a value equivalence.
fn expr_is_stale_key(key: &SorobanExpr, candidate: &SorobanExpr) -> bool {
    if expr_contains(key, &SorobanExpr::UnknownVal) {
        return false;
    }
    if key == candidate {
        return true;
    }
    matches!(key, SorobanExpr::VecConstruct(elems) if elems.len() == 1 && &elems[0] == candidate)
}

// ---------------------------------------------------------------------------
// Hoist post-break code from loop bodies
// ---------------------------------------------------------------------------

/// Hoist code trapped after a top-level `break` inside a loop body.
///
/// WASM Stackify creates patterns like:
/// ```text
/// loop { validation; break; actual_body; return }
/// ```
/// The code after `break` is structurally unreachable inside the loop but
/// represents the actual function body. We move it outside the loop:
/// ```text
/// loop { validation; break }; actual_body; return
/// ```
fn hoist_post_break_code(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::Loop { body } => {
                // First, recurse into nested structures within the loop body
                let body = hoist_post_break_code(body);
                // Find the first top-level Break in the loop body
                if let Some(break_pos) = body.iter().position(|s| matches!(s, SorobanStmt::Break)) {
                    let after_break = &body[break_pos + 1..];
                    // Only hoist if the post-break code doesn't contain bare
                    // break/continue — those are loop-specific and would be
                    // invalid outside the loop.
                    if !after_break.is_empty() && !stmts_contain_break_or_continue(after_break) {
                        let hoisted: Vec<_> = after_break.to_vec();
                        let loop_body = body[..=break_pos].to_vec();
                        result.push(SorobanStmt::Loop { body: loop_body });
                        result.extend(hoisted);
                        continue;
                    }
                }
                result.push(SorobanStmt::Loop { body });
            }
            // Recurse into nested structures
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: hoist_post_break_code(then_body),
                else_body: hoist_post_break_code(else_body),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: hoist_post_break_code(arm.body),
                    })
                    .collect(),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(hoist_post_break_code(body)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Collapse trivial loops (SAILR-style deoptimization)
// ---------------------------------------------------------------------------

/// Whether `stmts` are only `break` / `continue` and `if`s on conditions
/// without side effects whose arms are the same.
pub(crate) fn only_pure_control_flow(stmts: &[SorobanStmt]) -> bool {
    stmts.iter().all(|s| match s {
        SorobanStmt::Break | SorobanStmt::Continue => true,
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            is_pure_condition(condition)
                && only_pure_control_flow(then_body)
                && only_pure_control_flow(else_body)
        }
        _ => false,
    })
}

/// Whether `stmts` (control flow only, see [`only_pure_control_flow`]) holds
/// a `continue`, at any depth.
fn pure_control_flow_continues(stmts: &[SorobanStmt]) -> bool {
    stmts.iter().any(|s| match s {
        SorobanStmt::Continue => true,
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => pure_control_flow_continues(then_body) || pure_control_flow_continues(else_body),
        _ => false,
    })
}

/// A condition built only from values and operators that make no call: a
/// hole, a literal or error constant, a local or parameter, compared,
/// combined or added. Anything else (a storage read, a call, a division by
/// a value) may be observable, at any depth.
pub(crate) fn is_pure_condition(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::UnknownVal
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_)
        | SorobanExpr::Param(_)
        | SorobanExpr::Local(_)
        | SorobanExpr::NamedLocal(_)
        | SorobanExpr::ContractError { .. } => true,
        SorobanExpr::Not(a) => is_pure_condition(a),
        SorobanExpr::Add(a, b) | SorobanExpr::Sub(a, b) | SorobanExpr::Mul(a, b) => {
            is_pure_condition(a) && is_pure_condition(b)
        }
        SorobanExpr::Eq(a, b)
        | SorobanExpr::Ne(a, b)
        | SorobanExpr::Lt(a, b)
        | SorobanExpr::Le(a, b)
        | SorobanExpr::Gt(a, b)
        | SorobanExpr::Ge(a, b)
        | SorobanExpr::And(a, b)
        | SorobanExpr::Or(a, b) => is_pure_condition(a) && is_pure_condition(b),
        _ => false,
    }
}

/// Collapse trivial single-iteration loops that result from SDK Val-validation
/// preambles. After constant-condition folding eliminates dead branches, these
/// loops often become `loop { break }` or `loop { stmts; break }`.
fn collapse_trivial_loops(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::Loop { body } => {
                // First, recursively collapse nested loops within the body
                let body = collapse_trivial_loops(body);
                // Strip trailing `continue` — it's redundant at end of loop body
                let body = if matches!(body.last(), Some(SorobanStmt::Continue)) {
                    let mut body = body;
                    body.pop();
                    body
                } else {
                    body
                };
                // `loop { break }` or `loop { }` (after continue strip) → remove entirely
                if body.is_empty() || matches!(body.as_slice(), [SorobanStmt::Break]) {
                    cov_mark::hit!(trivial_loop_collapsed);
                    continue;
                }
                // `loop { continue; ... }` → remove entirely (infinite empty loop,
                // dead validation artifact from SDK-internal code).
                if matches!(body.first(), Some(SorobanStmt::Continue)) {
                    cov_mark::hit!(trivial_loop_collapsed);
                    continue;
                }
                // `loop { if cond { break; } }` → remove entirely, but only
                // when the condition has no side effects. If the condition
                // triggers a host call (storage read, invoke_contract, etc.)
                // the call itself is observable, and even though Soroban is
                // single-threaded and the condition's *value* can't change
                // between iterations, dropping the loop drops the call. Keep
                // the loop in that case.
                if let [
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    },
                ] = body.as_slice()
                    && matches!(then_body.as_slice(), [SorobanStmt::Break])
                    && else_body.is_empty()
                    && !expr_has_side_effects(condition)
                {
                    cov_mark::hit!(trivial_loop_collapsed);
                    continue;
                }
                // `loop { stmts...; break }` → inline stmts (single iteration)
                // Only without an earlier exit: outside the loop, a `break`
                // in the inlined statements would no longer leave anything.
                if matches!(body.last(), Some(SorobanStmt::Break))
                    && !stmts_contain_break_or_continue(&body[..body.len() - 1])
                {
                    cov_mark::hit!(trivial_loop_collapsed);
                    // Inline all statements except the trailing break
                    let count = body.len() - 1;
                    result.extend(body.into_iter().take(count));
                    continue;
                }
                // `loop { stmts...; return }` → inline stmts (single-iteration
                // inlined callee). Return(None) = void return from inlined callee,
                // drop it. Return(Some(val)) = value return, keep it.
                if matches!(body.last(), Some(SorobanStmt::Return(_)))
                    && !stmts_contain_break_or_continue(&body)
                {
                    cov_mark::hit!(trivial_loop_collapsed);
                    match body.last() {
                        Some(SorobanStmt::Return(None)) => {
                            let count = body.len() - 1;
                            result.extend(body.into_iter().take(count));
                        }
                        _ => {
                            result.extend(body);
                        }
                    }
                    continue;
                }
                // `loop { stmts...; panic!() }` → inline stmts (panic never returns,
                // so loop is single-iteration). Same as the return case.
                if matches!(
                    body.last(),
                    Some(SorobanStmt::Expr(
                        SorobanExpr::Panic | SorobanExpr::PanicWithError(_)
                    ))
                ) && !stmts_contain_break_or_continue(&body)
                {
                    cov_mark::hit!(trivial_loop_collapsed);
                    result.extend(body);
                    continue;
                }
                // `loop { stmts... }` whose body has no back-edge (`continue`) and
                // no `break` at this loop's level → inline as straight-line code. A
                // WASM `loop` block only repeats when control explicitly branches
                // back to its label (lifted to `Continue`); without that it runs
                // exactly once and falls through. A genuinely repeating loop keeps
                // its trailing `Continue` (stripped above only when redundant in
                // Rust's auto-repeat sense), or carries a `Break`/`Continue`, so
                // those are preserved by the guard. This recovers function bodies
                // (e.g. SDK v26 wraps `require_auth; invoke` in such a block) that
                // would otherwise render as a spurious `loop { … }`.
                if !stmts_contain_break_or_continue(&body) {
                    cov_mark::hit!(trivial_loop_collapsed);
                    result.extend(body);
                    continue;
                }
                // A loop whose body is only control flow on side-effect-free
                // conditions, with no way back to its top, leaves on its first
                // pass having done nothing the rendered code can observe: the
                // general form of `loop { if cond { break; } }` above. A
                // `continue` in it is a loop whose exit is not proven (the
                // SDK's buffer fill, whose counter is not rendered, reads as
                // `loop { if todo!() { continue } break }`): it stays.
                if only_pure_control_flow(&body) && !pure_control_flow_continues(&body) {
                    cov_mark::hit!(control_only_loop_collapsed);
                    continue;
                }
                result.push(SorobanStmt::Loop { body });
            }
            // Recurse into nested structures
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: collapse_trivial_loops(then_body),
                else_body: collapse_trivial_loops(else_body),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: collapse_trivial_loops(arm.body),
                    })
                    .collect(),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(collapse_trivial_loops(body)));
            }
            // A `for` is never collapsed (it carries its own bound), but recurse
            // into its body so nested trivial loops are still removed.
            SorobanStmt::For {
                var,
                start,
                end,
                step,
                body,
            } => result.push(SorobanStmt::For {
                var,
                start,
                end,
                step,
                body: collapse_trivial_loops(body),
            }),
            other => result.push(other),
        }
    }
    result
}

/// Rewrite a recovered counted loop into a `for var in start..end` (with
/// Recognize the SDK liquidity-pool-router token-list validation and lift it to a
/// faithful canonical form.
///
/// The validation — inlined into ~27 aquarius accessors (`get_total_*`,
/// `distribute_outstanding_reward`, …) — lifts to a structurally mangled loop:
/// the induction variable and the `tokens.len()` bound degrade to `UnknownVal`
/// and an unconditional mid-loop `break` kills the comparison, leaving ~4
/// `todo!()` per occurrence. Its *intent*, however, is fully recovered: the
/// `obj_cmp(prev, tokens.get(..))` direction plus the near-unique error-code pair
/// `TokensNotSorted` + `DuplicatesNotAllowed` prove it asserts the token vec is
/// strictly ascending (sorted, no duplicates). Replace the mangled statement with
/// the behaviorally equivalent, readable
/// ```text
/// for i in 0..tokens.len() - 1 {
///     if tokens.get(i) > tokens.get(i + 1) { panic_with_error!(.., TokensNotSorted) }
///     if tokens.get(i) == tokens.get(i + 1) { panic_with_error!(.., DuplicatesNotAllowed) }
/// }
/// ```
/// An empty list traps on `len() - 1`, as in the bytecode, which `traps_on_empty`
/// must prove for the two error codes: written `1..tokens.len()`, the check
/// let one through (issue #66: 873 cases in which aqua then reported a pool
/// not found). The param name and both `ContractError` exprs are taken from
/// the matched subtree, so this is not contract-specific.
///
/// Tightly gated: fires only on a statement whose subtree contains BOTH panic
/// variants AND a `vec.get(..)` over a parameter — a signature unique to this
/// validation. Anything else is left untouched (no fabricated control flow).
/// The parameter is a `Vec<Address>` (one of `lists`): a list of swap steps
/// is not what the check compares (aqua's `swap_chained`, whose steps each
/// hold a token list). Nor may the statement do anything else: there, the
/// check sits in the loop that makes the swaps, which it would replace
/// (issue #66). Another check or a storage access is something else too:
/// `init_concentrated_pool` goes on to `UnsupportedTokensNum` and `BadFee`
/// in the arm the validation ends in.
pub fn recover_tokens_sorted_validation(
    stmts: Vec<SorobanStmt>,
    lists: &[String],
    traps_on_empty: &dyn Fn(u32, u32) -> bool,
) -> Vec<SorobanStmt> {
    let acts = |stmt: &SorobanStmt| {
        let mut found = false;
        crate::ir::correctness::for_each_expr_in_stmts(std::slice::from_ref(stmt), &mut |e| {
            found = found
                || crate::ir::correctness::expr_any(e, &|e| {
                    matches!(
                        e,
                        SorobanExpr::InvokeContract { .. }
                            | SorobanExpr::StorageSet { .. }
                            | SorobanExpr::StorageRemove { .. }
                            | SorobanExpr::PublishEvent { .. }
                            | SorobanExpr::StorageGet { .. }
                            | SorobanExpr::StorageHas { .. }
                            | SorobanExpr::StorageExtendTtl { .. }
                            | SorobanExpr::ExtendInstanceAndCodeTtl { .. }
                    ) || matches!(e, SorobanExpr::ContractError { variant_name, .. }
                    if !matches!(
                        variant_name.as_deref(),
                        Some("TokensNotSorted" | "DuplicatesNotAllowed")
                    ))
                });
        });
        found
    };
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        if is_token_sort_validation(&stmt)
            && let Some(vec_param) = find_validated_vec_param(&stmt)
            && lists.contains(&vec_param)
            && !acts(&stmt)
            && let Some(sorted_err) = find_panic_error_expr(&stmt, "TokensNotSorted")
            && let Some(dup_err) = find_panic_error_expr(&stmt, "DuplicatesNotAllowed")
            && let (
                SorobanExpr::ContractError {
                    error_code: sorted_code,
                    ..
                },
                SorobanExpr::ContractError {
                    error_code: dup_code,
                    ..
                },
            ) = (&sorted_err, &dup_err)
            && traps_on_empty(*sorted_code, *dup_code)
        {
            cov_mark::hit!(tokens_sorted_validation_recovered);
            let get = |idx: SorobanExpr| SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::Param(vec_param.clone())),
                method: "get".to_string(),
                args: vec![idx],
            };
            let prev = || get(SorobanExpr::NamedLocal("i".to_string()));
            let cur = || {
                get(SorobanExpr::Add(
                    Box::new(SorobanExpr::NamedLocal("i".to_string())),
                    Box::new(SorobanExpr::U32Literal(1)),
                ))
            };
            let panic =
                |e: SorobanExpr| vec![SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(e)))];
            out.push(SorobanStmt::For {
                var: "i".to_string(),
                start: SorobanExpr::U32Literal(0),
                end: SorobanExpr::Sub(
                    Box::new(SorobanExpr::MethodCall {
                        object: Box::new(SorobanExpr::Param(vec_param.clone())),
                        method: "len".to_string(),
                        args: vec![],
                    }),
                    Box::new(SorobanExpr::U32Literal(1)),
                ),
                step: 1,
                body: vec![
                    SorobanStmt::If {
                        condition: SorobanExpr::Gt(Box::new(prev()), Box::new(cur())),
                        then_body: panic(sorted_err),
                        else_body: vec![],
                    },
                    SorobanStmt::If {
                        condition: SorobanExpr::Eq(Box::new(prev()), Box::new(cur())),
                        then_body: panic(dup_err),
                        else_body: vec![],
                    },
                ],
            });
            continue;
        }
        out.push(recover_tokens_sorted_in_stmt(stmt, lists, traps_on_empty));
    }
    out
}

/// Recurse `recover_tokens_sorted_validation` into a statement's nested bodies.
fn recover_tokens_sorted_in_stmt(
    stmt: SorobanStmt,
    lists: &[String],
    traps_on_empty: &dyn Fn(u32, u32) -> bool,
) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: recover_tokens_sorted_validation(then_body, lists, traps_on_empty),
            else_body: recover_tokens_sorted_validation(else_body, lists, traps_on_empty),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: recover_tokens_sorted_validation(body, lists, traps_on_empty),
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
            body: recover_tokens_sorted_validation(body, lists, traps_on_empty),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(recover_tokens_sorted_validation(
            body,
            lists,
            traps_on_empty,
        )),
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: recover_tokens_sorted_validation(arm.body, lists, traps_on_empty),
                })
                .collect(),
        },
        other => other,
    }
}

/// True if `stmt`'s subtree contains BOTH the `TokensNotSorted` and
/// `DuplicatesNotAllowed` panic variants — the unique signature of the router's
/// token-list validation.
fn is_token_sort_validation(stmt: &SorobanStmt) -> bool {
    stmt_subtree_has_error_variant(stmt, "TokensNotSorted")
        && stmt_subtree_has_error_variant(stmt, "DuplicatesNotAllowed")
}

/// Whether `stmt`'s subtree contains a `PanicWithError(ContractError { variant })`.
fn stmt_subtree_has_error_variant(stmt: &SorobanStmt, variant: &str) -> bool {
    find_panic_error_expr(stmt, variant).is_some()
}

/// Find and clone the `ContractError` expr of a `PanicWithError` for `variant`
/// anywhere in `stmt`'s subtree.
fn find_panic_error_expr(stmt: &SorobanStmt, variant: &str) -> Option<SorobanExpr> {
    fn in_stmts(stmts: &[SorobanStmt], variant: &str) -> Option<SorobanExpr> {
        stmts.iter().find_map(|s| find_panic_error_expr(s, variant))
    }
    fn in_expr(e: &SorobanExpr, variant: &str) -> Option<SorobanExpr> {
        if let SorobanExpr::PanicWithError(inner) = e
            && let SorobanExpr::ContractError {
                variant_name: Some(v),
                ..
            } = inner.as_ref()
            && v == variant
        {
            return Some(inner.as_ref().clone());
        }
        None
    }
    match stmt {
        SorobanStmt::Expr(e) => in_expr(e, variant),
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => in_stmts(then_body, variant).or_else(|| in_stmts(else_body, variant)),
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => in_stmts(body, variant),
        SorobanStmt::For { body, .. } => in_stmts(body, variant),
        SorobanStmt::Match { arms, .. } => arms.iter().find_map(|a| in_stmts(&a.body, variant)),
        _ => None,
    }
}

/// Find the parameter name of the vec being validated, from the first
/// `MethodCall { object: Param(p), method: "get", .. }` in `stmt`'s subtree.
fn find_validated_vec_param(stmt: &SorobanStmt) -> Option<String> {
    fn in_stmts(stmts: &[SorobanStmt]) -> Option<String> {
        stmts.iter().find_map(find_validated_vec_param)
    }
    fn in_expr(e: &SorobanExpr) -> Option<String> {
        match e {
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } => {
                if method == "get"
                    && let SorobanExpr::Param(p) = object.as_ref()
                {
                    return Some(p.clone());
                }
                in_expr(object).or_else(|| args.iter().find_map(in_expr))
            }
            SorobanExpr::Gt(a, b)
            | SorobanExpr::Lt(a, b)
            | SorobanExpr::Ge(a, b)
            | SorobanExpr::Le(a, b)
            | SorobanExpr::Eq(a, b)
            | SorobanExpr::Ne(a, b)
            | SorobanExpr::Sub(a, b)
            | SorobanExpr::Add(a, b) => in_expr(a).or_else(|| in_expr(b)),
            SorobanExpr::Not(a) => in_expr(a),
            SorobanExpr::RawHostCall { args, .. } => args.iter().find_map(in_expr),
            _ => None,
        }
    }
    match stmt {
        SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => in_expr(e),
        SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => in_expr(value),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => in_expr(condition)
            .or_else(|| in_stmts(then_body))
            .or_else(|| in_stmts(else_body)),
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => in_stmts(body),
        SorobanStmt::For { body, .. } => in_stmts(body),
        SorobanStmt::Match { arms, .. } => arms.iter().find_map(|a| in_stmts(&a.body)),
        _ => None,
    }
}

/// `.step_by` for non-unit steps) when its induction variable is dead after the
/// loop — `for` scopes the counter, so it must not be read afterward.
///
/// Matches the shape produced by loop-carried recovery in the lifter:
/// ```text
/// let mut var_i = <start>;
/// loop { if var_i == <end> { break; }  <body...>  var_i = var_i + <step>; }
/// ```
/// and rewrites it to `for var_i in start..end { <body without the break-guard
/// and the increment> }`, dropping the now-redundant `let mut`.
fn recover_for_loops(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // Recurse into nested bodies first so inner loops are handled.
    let mut stmts: Vec<SorobanStmt> = stmts.into_iter().map(recover_for_loops_in_stmt).collect();

    let mut i = 0;
    while i < stmts.len() {
        let SorobanStmt::Loop { body } = &stmts[i] else {
            i += 1;
            continue;
        };
        let Some((counter_idx, step, end_expr)) = counted_for_shape(body) else {
            i += 1;
            continue;
        };
        // Only ascending unit-or-positive steps map cleanly to `start..end`.
        if step <= 0 {
            i += 1;
            continue;
        }
        // The counter must be dead after the loop (the `for` binding is scoped).
        if count_local_in_stmts(&stmts[i + 1..], counter_idx, false).0 != 0 {
            i += 1;
            continue;
        }
        // Find the `let mut var_{idx} = <start>` that initializes the counter.
        let name = format!("var_{counter_idx}");
        let Some(let_pos) = stmts[..i].iter().rposition(
            |s| matches!(s, SorobanStmt::Let { name: n, mutable: true, .. } if *n == name),
        ) else {
            i += 1;
            continue;
        };
        // Between the init and the loop the counter must be untouched (it really
        // is just the loop's induction variable).
        if count_local_in_stmts(&stmts[let_pos + 1..i], counter_idx, false).0 != 0 {
            i += 1;
            continue;
        }
        let SorobanStmt::Let {
            value: start_expr, ..
        } = stmts[let_pos].clone()
        else {
            unreachable!()
        };
        // The range must reach the `== end` exit exactly and ascend: otherwise
        // `(start..end).step_by(step)` would iterate a different number of times
        // than the WASM `i == end` loop (e.g. step 2 over 0..5 stops at 4 while
        // the WASM never hits 5). Bail to the plain `while` form in that case.
        match (expr_as_int(&start_expr), expr_as_int(&end_expr)) {
            (Some(s), Some(e)) if e >= s && (e - s) % step == 0 => {}
            _ => {
                i += 1;
                continue;
            }
        }
        let SorobanStmt::Loop { body } = &stmts[i] else {
            unreachable!()
        };
        let for_body = build_for_body(body, counter_idx);
        stmts[i] = SorobanStmt::For {
            var: name,
            start: start_expr,
            end: end_expr,
            step,
            body: for_body,
        };
        stmts.remove(let_pos);
        // `let_pos < i`, so the new `For` now sits at `i - 1`; `i` already points
        // at the following statement. Continue without advancing.
    }
    stmts
}

fn recover_for_loops_in_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: recover_for_loops(then_body),
            else_body: recover_for_loops(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: recover_for_loops(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: recover_for_loops(body),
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
            body: recover_for_loops(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(recover_for_loops(body)),
        other => other,
    }
}

/// Extract a small integer value from an integer literal expression.
fn expr_as_int(expr: &SorobanExpr) -> Option<i64> {
    match expr {
        SorobanExpr::I32Literal(v) => Some(*v as i64),
        SorobanExpr::I64Literal(v) => Some(*v),
        SorobanExpr::U32Literal(v) => Some(*v as i64),
        SorobanExpr::U64Literal(v) => Some(*v as i64),
        _ => None,
    }
}

/// For a counter-exit test `var_i == <const>`, return `(i, end_const_expr)`.
fn eq_counter_and_end(cond: &SorobanExpr) -> Option<(u32, SorobanExpr)> {
    let SorobanExpr::Eq(a, b) = cond else {
        return None;
    };
    match (a.as_ref(), b.as_ref()) {
        (SorobanExpr::Local(idx), other) if expr_as_int(other).is_some() => {
            Some((*idx, (**b).clone()))
        }
        (other, SorobanExpr::Local(idx)) if expr_as_int(other).is_some() => {
            Some((*idx, (**a).clone()))
        }
        _ => None,
    }
}

/// For a counter step `var_i = var_i + C` / `var_i - C`, return the signed step.
fn increment_step(value: &SorobanExpr, idx: u32) -> Option<i64> {
    match value {
        SorobanExpr::Add(a, b) => match (a.as_ref(), b.as_ref()) {
            (SorobanExpr::Local(i), other) if *i == idx => expr_as_int(other),
            (other, SorobanExpr::Local(i)) if *i == idx => expr_as_int(other),
            _ => None,
        },
        SorobanExpr::Sub(a, b) => match (a.as_ref(), b.as_ref()) {
            (SorobanExpr::Local(i), other) if *i == idx => expr_as_int(other).map(|s| -s),
            _ => None,
        },
        _ => None,
    }
}

/// Recognize the `loop { if i == end { break; } ...; i = i + step }` shape and
/// return `(counter_index, step, end_expr)`. Requires the break-guard as the
/// first statement and exactly one counter-increment assignment.
fn counted_for_shape(body: &[SorobanStmt]) -> Option<(u32, i64, SorobanExpr)> {
    if body.len() < 2 {
        return None;
    }
    let SorobanStmt::If {
        condition,
        then_body,
        else_body,
    } = &body[0]
    else {
        return None;
    };
    if !(else_body.is_empty() && then_body.len() == 1 && matches!(then_body[0], SorobanStmt::Break))
    {
        return None;
    }
    let (counter_idx, end_expr) = eq_counter_and_end(condition)?;

    let name = format!("var_{counter_idx}");
    let mut step = None;
    let mut assign_count = 0u32;
    let mut increment_pos = None;
    for (k, s) in body.iter().enumerate().skip(1) {
        if let SorobanStmt::Assign { target, value } = s
            && *target == name
        {
            assign_count += 1;
            if let Some(st) = increment_step(value, counter_idx) {
                step = Some(st);
                increment_pos = Some(k);
            }
        }
    }
    if assign_count != 1 {
        return None;
    }
    // The increment must be the last meaningful statement (a trailing `continue`
    // is fine and gets stripped). Otherwise a statement after it reads the
    // counter post-increment, but `build_for_body` removes the increment and the
    // `for` range steps the counter — so that statement would see the wrong value.
    let last_meaningful = body
        .iter()
        .rposition(|s| !matches!(s, SorobanStmt::Continue))?;
    if increment_pos? != last_meaningful {
        return None;
    }
    Some((counter_idx, step?, end_expr))
}

/// Build the `for` body: the loop body minus the leading break-guard, the
/// counter increment, and a redundant trailing `continue`.
fn build_for_body(body: &[SorobanStmt], counter_idx: u32) -> Vec<SorobanStmt> {
    let name = format!("var_{counter_idx}");
    let mut out: Vec<SorobanStmt> = body
        .iter()
        .enumerate()
        .filter(|(k, s)| {
            if *k == 0 {
                return false; // the break-guard
            }
            // the counter increment
            !matches!(s, SorobanStmt::Assign { target, value }
                if *target == name && increment_step(value, counter_idx).is_some())
        })
        .map(|(_, s)| s.clone())
        .collect();
    if matches!(out.last(), Some(SorobanStmt::Continue)) {
        out.pop();
    }
    out
}

/// Check if a statement list contains a `Break` or `Continue` (but don't recurse
/// into nested loops — those are scoped to the inner loop).
fn stmts_contain_break_or_continue(stmts: &[SorobanStmt]) -> bool {
    stmts.iter().any(stmt_contains_break_or_continue)
}

fn stmt_contains_break_or_continue(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Break | SorobanStmt::Continue => true,
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => {
            stmts_contain_break_or_continue(then_body) || stmts_contain_break_or_continue(else_body)
        }
        SorobanStmt::Match { arms, .. } => arms
            .iter()
            .any(|arm| stmts_contain_break_or_continue(&arm.body)),
        SorobanStmt::Block(body) => stmts_contain_break_or_continue(body),
        SorobanStmt::Loop { .. } => false,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Remove spurious .get() statements
// ---------------------------------------------------------------------------

/// Remove standalone `.get(N)` method call statements that are XDR unpacking
/// artifacts from SDK-internal validation leaking through inlining.
/// At the function's top level (`nested == false`), keeps `.get()` in tail
/// position (last statement) since it may be an implicit return.
/// In nested bodies (`nested == true`), removes all standalone `.get()` calls
/// since their return values are never used.
fn remove_spurious_get(stmts: Vec<SorobanStmt>, nested: bool) -> Vec<SorobanStmt> {
    let len = stmts.len();
    let mut result = Vec::new();
    for (i, stmt) in stmts.into_iter().enumerate() {
        match stmt {
            // Remove standalone Expr(.get(N)) statements
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                ref method,
                ref args,
                ..
            }) if method == "get" && args.len() == 1 && (nested || i + 1 < len) => {
                // Skip — spurious .get() artifact
            }
            // Recurse into nested bodies (always nested=true for children)
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: remove_spurious_get(then_body, true),
                else_body: remove_spurious_get(else_body, true),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: remove_spurious_get(arm.body, true),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => result.push(SorobanStmt::Loop {
                body: remove_spurious_get(body, true),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(remove_spurious_get(body, true)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Remove empty match / if statements
// ---------------------------------------------------------------------------

/// Remove match statements where all arms have empty bodies and if/else
/// where both branches are empty.  These are SDK validation artifacts left
/// behind after spurious `.get()`/`.len()` removal clears arm bodies.
pub(crate) fn remove_empty_matches(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::Match {
                ref scrutinee,
                ref arms,
            } if arms.iter().all(|arm| arm.body.is_empty())
                && !expr_has_side_effects(scrutinee) =>
            {
                cov_mark::hit!(empty_match_removed);
                // Skip — all arms empty and scrutinee is side-effect-free
            }
            SorobanStmt::If {
                ref then_body,
                ref else_body,
                ..
            } if then_body.is_empty() && else_body.is_empty() => {
                cov_mark::hit!(empty_match_removed);
                // Skip — both branches empty, if does nothing
            }
            // Recurse into nested bodies first: an `if` holding only empty
            // `if`s is empty too, in this same pass (issue #140: an exact
            // loop-body tree nests them deeper than the fixpoint's
            // iterations, one level going per pass).
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                let then_body = remove_empty_matches(then_body);
                let else_body = remove_empty_matches(else_body);
                if then_body.is_empty() && else_body.is_empty() {
                    cov_mark::hit!(empty_match_removed);
                } else {
                    result.push(SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    });
                }
            }
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: remove_empty_matches(arm.body),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => result.push(SorobanStmt::Loop {
                body: remove_empty_matches(body),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(remove_empty_matches(body)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Remove orphan host calls / unknown values
// ---------------------------------------------------------------------------

/// Remove standalone `UnknownVal` and discarded-accessor statements.
///
/// These are intermediate computation results whose return values were lost
/// during lifting. As standalone statements they are artifacts, not real code.
///
/// `RawHostCall` is intentionally **kept** here: the sibling predicate
/// `expr_has_side_effects` classifies raw host calls as side-effectful, and
/// silently dropping them would delete real semantically-meaningful calls the
/// lifter failed to recognise. The two predicates must agree.
/// The outermost cross-contract calls in `e`, in evaluation order.
fn collect_contract_calls(e: &SorobanExpr, out: &mut Vec<SorobanExpr>) {
    if matches!(
        e,
        SorobanExpr::InvokeContract { .. } | SorobanExpr::TryInvokeContract { .. }
    ) {
        out.push(e.clone());
        return;
    }
    super::correctness::for_each_subexpr(e, &mut |c| collect_contract_calls(c, out));
}

fn remove_orphan_host_calls(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(SorobanExpr::UnknownVal)
            // Standalone has() is a pure existence check with result discarded
            // — artifact from lost if-guard whose structure was removed.
            | SorobanStmt::Expr(SorobanExpr::StorageHas { .. }) => {
                cov_mark::hit!(orphan_host_call_removed);
                // Skip — orphan artifact
            }
            // Standalone .id() / .address() calls — pure accessors whose results
            // were lost during lifting (e.g., MuxedAddress::id()).
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                ref method,
                ref args,
                ..
            }) if (method == "id" || method == "address") && args.is_empty() => {
                // Skip — pure accessor artifact
            }
            // A discarded search whose needle was lost (issue #140: an exact
            // loop tree reached reflector's `first_index_of(todo!())`, where
            // the hole's `!` falls back to `()` against `impl Borrow<T>`). A
            // pure read: dropping it changes nothing the contract does.
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                ref object,
                ref method,
                ref args,
            }) if matches!(method.as_str(), "first_index_of" | "last_index_of")
                && matches!(args.as_slice(), [SorobanExpr::UnknownVal])
                && !expr_has_side_effects(object) =>
            {
                cov_mark::hit!(discarded_search_for_a_hole_removed);
            }
            // Method call on a discarded temporary collection (e.g.
            // `Vec::new(&env).push_back(todo!(...));` where the Vec is
            // created, mutated, and immediately dropped).
            SorobanStmt::Expr(SorobanExpr::MethodCall { ref object, .. })
                if matches!(object.as_ref(), SorobanExpr::CollectionNew(_)) =>
            {
                // Skip — method call on discarded temporary
            }
            // Standalone linear-memory (de)serialization host calls
            // (`map_unpack_to_linear_memory`, `map_new_from_linear_memory`,
            // `vec_*_linear_memory`, …). These are pure SDK marshalling that the
            // lifter could not fold into a typed construction; codegen renders
            // them as non-public `env.map()…` API, so they neither compile nor
            // carry any contract-observable effect the typed Rust does not
            // already express. Only dropped when the result is discarded (a bare
            // expression statement) — a used result lives inside a Let/expr and
            // is left untouched.
            SorobanStmt::Expr(SorobanExpr::RawHostCall {
                ref function,
                ref args,
                ..
            }) if function.ends_with("_to_linear_memory")
                || function.ends_with("_from_linear_memory") =>
            {
                cov_mark::hit!(orphan_linear_memory_marshalling_removed);
                // Skip — linear-memory marshalling artifact. A cross-contract
                // call it decodes the result of still runs: a single-use
                // binding of the call is inlined into its only use, and that
                // use can be this unpack (issue #80, soroswap router's
                // `remove_liquidity`, where the pair's `withdraw` vanished).
                let mut calls = Vec::new();
                for a in args {
                    collect_contract_calls(a, &mut calls);
                }
                if !calls.is_empty() {
                    cov_mark::hit!(orphan_marshalling_keeps_contract_call);
                }
                result.extend(calls.into_iter().map(SorobanStmt::Expr));
            }
            // Recurse into nested bodies
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: remove_orphan_host_calls(then_body),
                else_body: remove_orphan_host_calls(else_body),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: remove_orphan_host_calls(arm.body),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => result.push(SorobanStmt::Loop {
                body: remove_orphan_host_calls(body),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(remove_orphan_host_calls(body)));
            }
            other => result.push(other),
        }
    }
    result
}

/// Remove standalone `CollectionNew` expressions (e.g., `Vec::new(&env);`)
/// whose results are discarded. These are WASM lifting artifacts — the
/// original code would have captured the collection in a variable.
/// Skips the last statement in the top-level body to preserve tail expressions.
fn remove_standalone_collection_new(stmts: Vec<SorobanStmt>, nested: bool) -> Vec<SorobanStmt> {
    let len = stmts.len();
    let mut result = Vec::new();
    for (i, stmt) in stmts.into_iter().enumerate() {
        match stmt {
            SorobanStmt::Expr(SorobanExpr::CollectionNew(_)) if nested || i + 1 < len => {
                // Skip — orphan collection construction
            }
            // Recurse into nested bodies
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => result.push(SorobanStmt::If {
                condition,
                then_body: remove_standalone_collection_new(then_body, true),
                else_body: remove_standalone_collection_new(else_body, true),
            }),
            SorobanStmt::Match { scrutinee, arms } => result.push(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: remove_standalone_collection_new(arm.body, true),
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => result.push(SorobanStmt::Loop {
                body: remove_standalone_collection_new(body, true),
            }),
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(remove_standalone_collection_new(
                    body, true,
                )));
            }
            other => result.push(other),
        }
    }
    result
}

/// Remove duplicate consecutive expressions: when `Expr(e)` is immediately
/// followed by `Expr(e)` or `Return(Some(e))` with the same expression,
/// the first is a lifter artifact whose result was discarded.
/// Recurses into nested bodies.
fn remove_duplicate_exprs(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result: Vec<SorobanStmt> = Vec::new();
    for stmt in stmts {
        let stmt = remove_duplicate_exprs_nested(stmt);
        // Check if current statement's expression duplicates or subsumes
        // the previous standalone Expr.
        let curr_expr = match &stmt {
            SorobanStmt::Expr(e) => Some(e),
            SorobanStmt::Return(Some(e)) => Some(e),
            SorobanStmt::Let { value: e, .. } => Some(e),
            _ => None,
        };
        // A typed contract call is a call the contract makes: the lift types
        // a call where it ran, so a later identical call, whatever reads its
        // result (`return`, a `let`, a bare statement), is a second call, not
        // the first one inlined (issue #66: blend-backstop's two
        // `get_balance` reads).
        let typed_call = matches!(
            result.last(),
            Some(SorobanStmt::Expr(SorobanExpr::InvokeContract {
                return_type: Some(_),
                ..
            }))
        );
        // A call the lift numbered is bound with its copies before this
        // pass ([`bind_call_sites`]): an equal one after it is another call.
        let numbered_call =
            matches!(result.last(), Some(SorobanStmt::Expr(prev)) if holds_numbered_call(prev));
        if let Some(curr) = curr_expr
            && let Some(SorobanStmt::Expr(prev)) = result.last()
            && !typed_call
            && !numbered_call
        {
            // Remove previous standalone Expr if:
            // 1. It's identical to current expression, OR
            // 2. It appears as a subexpression within current expression
            //    (lifter artifact: result stored in local, then inlined)
            if expr_contains(curr, prev) {
                cov_mark::hit!(duplicate_expr_removed);
                result.pop();
            }
        }
        // The same for a value a numbered call takes, where the call is
        // read into the condition of an `if`: bound by [`bind_call_sites`]
        // and read once, it is written there.
        if let SorobanStmt::If { condition, .. } = &stmt
            && matches!(result.last(), Some(SorobanStmt::Expr(prev))
                if !holds_numbered_call(prev) && taken_by_numbered_call(condition, prev))
        {
            cov_mark::hit!(argument_statement_of_call_in_condition_removed);
            result.pop();
        }
        result.push(stmt);
    }
    result
}

/// Check if `needle` appears anywhere within `haystack` (including at root).
fn expr_contains(haystack: &SorobanExpr, needle: &SorobanExpr) -> bool {
    if haystack == needle {
        return true;
    }
    let c = |e: &SorobanExpr| expr_contains(e, needle);
    let cv = |v: &[SorobanExpr]| v.iter().any(&c);
    match haystack {
        // Leaf nodes — no children
        SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_)
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::SymbolLiteral(_)
        | SorobanExpr::StringLiteral(_)
        | SorobanExpr::BytesLiteral(_)
        | SorobanExpr::Void
        | SorobanExpr::None
        | SorobanExpr::Param(_)
        | SorobanExpr::Local(_)
        | SorobanExpr::NamedLocal(_)
        | SorobanExpr::Env
        | SorobanExpr::Panic
        | SorobanExpr::LedgerSequence
        | SorobanExpr::LedgerTimestamp
        | SorobanExpr::LedgerNetworkId
        | SorobanExpr::CurrentContractAddress
        | SorobanExpr::MaxLiveUntilLedger
        | SorobanExpr::CollectionNew(_)
        | SorobanExpr::UnknownVal
        | SorobanExpr::Deferred
        | SorobanExpr::CyclicSlot { .. }
        | SorobanExpr::EnumPayloadVal { .. }
        | SorobanExpr::ValTagName(_)
        | SorobanExpr::ContractError { .. } => false,

        // One child (Box)
        SorobanExpr::Not(e)
        | SorobanExpr::RequireAuth(e)
        | SorobanExpr::AuthorizeAsCurrContract(e)
        | SorobanExpr::ErrorFromCode(e)
        | SorobanExpr::PanicWithError(e)
        | SorobanExpr::CryptoSha256(e)
        | SorobanExpr::CryptoKeccak256(e)
        | SorobanExpr::PrngReseed(e)
        | SorobanExpr::PrngBytesNew(e)
        | SorobanExpr::PrngVecShuffle(e)
        | SorobanExpr::StrkeyToAddress(e)
        | SorobanExpr::AddressToStrkey(e)
        | SorobanExpr::ValTag(e)
        | SorobanExpr::Some(e)
        | SorobanExpr::SretResult(e) => c(e),

        SorobanExpr::ValConvert { value, .. }
        | SorobanExpr::CastAs { value, .. }
        | SorobanExpr::Try(value) => c(value),
        SorobanExpr::FieldAccess { object, .. } => c(object),
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => c(key),

        // Two children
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
        | SorobanExpr::Or(a, b) => c(a) || c(b),

        SorobanExpr::StorageSet { key, value, .. } => c(key) || c(value),
        SorobanExpr::RequireAuthForArgs { address, args } => c(address) || c(args),
        SorobanExpr::PrngU64InRange { low, high } => c(low) || c(high),
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => c(threshold) || c(extend_to),

        // Three children
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => c(public_key) || c(message) || c(signature),
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => c(msg_digest) || c(signature) || c(recovery_id),
        SorobanExpr::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => c(key) || c(threshold) || c(extend_to),

        // Object + args
        SorobanExpr::MethodCall { object, args, .. } => c(object) || cv(args),
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => c(cond) || c(then_val) || c(else_val),
        SorobanExpr::VecTryIterFold { vec, init } => c(vec) || c(init),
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
        } => c(address) || c(function) || cv(args),

        // Vec children
        SorobanExpr::TupleConstruct(fields)
        | SorobanExpr::VecConstruct(fields)
        | SorobanExpr::Log(fields)
        | SorobanExpr::EnumConstruct { fields, .. } => cv(fields),

        SorobanExpr::RawHostCall { args, .. } => cv(args),
        SorobanExpr::PublishEvent { topics, data, .. } => cv(topics) || c(data),
        SorobanExpr::StructConstruct { fields, .. } => fields.iter().any(|(_, e)| c(e)),
        SorobanExpr::MapConstruct(pairs) => pairs.iter().any(|(k, v)| c(k) || c(v)),
    }
}

fn remove_duplicate_exprs_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: remove_duplicate_exprs(then_body),
            else_body: remove_duplicate_exprs(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: remove_duplicate_exprs(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: remove_duplicate_exprs(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(remove_duplicate_exprs(body)),
        other => other,
    }
}

// ---------------------------------------------------------------------------
// Constant condition folding
// ---------------------------------------------------------------------------

fn is_constant_false(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::I32Literal(0) | SorobanExpr::I64Literal(0) | SorobanExpr::BoolLiteral(false)
    )
}

fn is_constant_true(expr: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::I32Literal(v) => *v != 0,
        SorobanExpr::I64Literal(v) => *v != 0,
        SorobanExpr::BoolLiteral(v) => *v,
        _ => false,
    }
}

/// Fold `if` statements with constant conditions: `if 0 { body }` → drop,
/// `if 1 { body }` → inline body. Operates at statement-list level because
/// folding may produce 0 or N statements.
fn fold_constant_conditions(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                if is_constant_false(&condition) {
                    cov_mark::hit!(constant_condition_folded);
                    // Dead branch → inline else_body (or drop if empty)
                    result.extend(fold_constant_conditions(else_body));
                } else if is_constant_true(&condition) {
                    cov_mark::hit!(constant_condition_folded);
                    // Always true → inline then_body
                    result.extend(fold_constant_conditions(then_body));
                } else {
                    result.push(SorobanStmt::If {
                        condition,
                        then_body: fold_constant_conditions(then_body),
                        else_body: fold_constant_conditions(else_body),
                    });
                }
            }
            SorobanStmt::Loop { body } => {
                result.push(SorobanStmt::Loop {
                    body: fold_constant_conditions(body),
                });
            }
            SorobanStmt::Match { scrutinee, arms } => {
                result.push(SorobanStmt::Match {
                    scrutinee,
                    arms: arms
                        .into_iter()
                        .map(|arm| MatchArm {
                            pattern: arm.pattern,
                            body: fold_constant_conditions(arm.body),
                        })
                        .collect(),
                });
            }
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(fold_constant_conditions(body)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Constant-scrutinee match folding
// ---------------------------------------------------------------------------

/// When a `match` scrutinee is a literal constant, find the matching arm and
/// inline its body, discarding all unreachable arms.
///
/// Example: `match 0 { 0 => { useful }, 1 => { dead }, _ => { dead } }`
/// becomes just `useful`.
fn fold_constant_matches(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        match stmt {
            SorobanStmt::Match { scrutinee, arms } => {
                // Guard against the lifter's `I32Literal(0)` sentinel for
                // untracked stack values. If the scrutinee is exactly that
                // sentinel and the match arms include any enum-variant
                // pattern, this is almost certainly an enum dispatch whose
                // scrutinee the lifter failed to compute — folding to a
                // wildcard arm would silently delete the real variant code.
                // Mirror the guard `try_fold_literal_cmp` uses for the same
                // sentinel.
                let scrut_is_sentinel = matches!(&scrutinee, SorobanExpr::I32Literal(0));
                let has_enum_arm = arms
                    .iter()
                    .any(|arm| matches!(arm.pattern, MatchPattern::EnumVariant { .. }));
                if scrut_is_sentinel && has_enum_arm {
                    result.push(SorobanStmt::Match {
                        scrutinee,
                        arms: arms
                            .into_iter()
                            .map(|arm| MatchArm {
                                pattern: arm.pattern,
                                body: fold_constant_matches(arm.body),
                            })
                            .collect(),
                    });
                    continue;
                }
                // Evaluate the scrutinee. For non-enum dispatch (the inlined
                // `br_table` vec-builders in aquarius/blend, whose arms are all
                // `Literal` patterns), fold constant *arithmetic* selectors like
                // `i64(2) - i32(1)` that `fold_expr`'s same-type arms leave intact.
                // For enum dispatch keep the conservative bare-literal evaluation —
                // an enum scrutinee is a runtime discriminant, never a folded const,
                // so never strip its arms on a fabricated constant.
                let scrutinee_eval = if has_enum_arm {
                    as_literal_i128(&scrutinee)
                } else {
                    const_eval_i128(&scrutinee)
                };
                if let Some(scrutinee_val) = scrutinee_eval {
                    // Find the arm whose literal pattern matches the scrutinee
                    let matching_arm = arms.iter().position(|arm| {
                        if let MatchPattern::Literal(ref lit) = arm.pattern {
                            as_literal_i128(lit) == Some(scrutinee_val)
                        } else {
                            false
                        }
                    });
                    if let Some(idx) = matching_arm {
                        // Inline the matching arm's body
                        let body = arms.into_iter().nth(idx).unwrap().body;
                        result.extend(fold_constant_matches(body));
                    } else {
                        // No literal match — try wildcard fallback
                        let wildcard = arms
                            .iter()
                            .position(|arm| matches!(arm.pattern, MatchPattern::Wildcard));
                        if let Some(idx) = wildcard {
                            let body = arms.into_iter().nth(idx).unwrap().body;
                            result.extend(fold_constant_matches(body));
                        } else {
                            // No match at all — keep as-is (shouldn't happen in practice)
                            result.push(SorobanStmt::Match {
                                scrutinee,
                                arms: arms
                                    .into_iter()
                                    .map(|arm| MatchArm {
                                        pattern: arm.pattern,
                                        body: fold_constant_matches(arm.body),
                                    })
                                    .collect(),
                            });
                        }
                    }
                } else {
                    // Non-constant scrutinee — recurse into arm bodies
                    result.push(SorobanStmt::Match {
                        scrutinee,
                        arms: arms
                            .into_iter()
                            .map(|arm| MatchArm {
                                pattern: arm.pattern,
                                body: fold_constant_matches(arm.body),
                            })
                            .collect(),
                    });
                }
            }
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                result.push(SorobanStmt::If {
                    condition,
                    then_body: fold_constant_matches(then_body),
                    else_body: fold_constant_matches(else_body),
                });
            }
            SorobanStmt::Loop { body } => {
                result.push(SorobanStmt::Loop {
                    body: fold_constant_matches(body),
                });
            }
            SorobanStmt::Block(body) => {
                result.push(SorobanStmt::Block(fold_constant_matches(body)));
            }
            other => result.push(other),
        }
    }
    result
}

// ---------------------------------------------------------------------------
// Storage has/get pattern folding
// ---------------------------------------------------------------------------

/// Detect `has(key); if has(key) { get(key).unwrap() }` and simplify to
/// `storage().get(&key)` (without `.unwrap()`), returning `Option<T>`.
///
/// This handles the common SDK pattern where `storage().get()` compiles to:
///   has_contract_data(key, type);
///   if has_contract_data(key, type) { get_contract_data(key, type).unwrap() }
/// The original source was just `storage().get(&key)` returning `Option<T>`.
/// Check whether any statement in the slice contains a `Param(...)` reference,
/// indicating real user code rather than artifact struct reconstructions from
/// `map_unpack_to_linear_memory`.
fn stmts_contain_param_ref(stmts: &[SorobanStmt]) -> bool {
    stmts.iter().any(stmt_contains_param)
}

fn stmt_contains_param(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Expr(e)
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. } => expr_contains_param(e),
        SorobanStmt::Return(Some(e)) => expr_contains_param(e),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            expr_contains_param(condition)
                || stmts_contain_param_ref(then_body)
                || stmts_contain_param_ref(else_body)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            expr_contains_param(scrutinee)
                || arms.iter().any(|arm| stmts_contain_param_ref(&arm.body))
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => stmts_contain_param_ref(body),
        _ => false,
    }
}

fn expr_contains_param(expr: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            expr_contains_param(cond)
                || expr_contains_param(then_val)
                || expr_contains_param(else_val)
        }
        SorobanExpr::Param(_) => true,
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
        | SorobanExpr::Or(a, b) => expr_contains_param(a) || expr_contains_param(b),
        SorobanExpr::Not(a)
        | SorobanExpr::RequireAuth(a)
        | SorobanExpr::AuthorizeAsCurrContract(a)
        | SorobanExpr::PanicWithError(a)
        | SorobanExpr::PrngReseed(a)
        | SorobanExpr::PrngBytesNew(a)
        | SorobanExpr::PrngVecShuffle(a)
        | SorobanExpr::StrkeyToAddress(a)
        | SorobanExpr::AddressToStrkey(a)
        | SorobanExpr::ErrorFromCode(a)
        | SorobanExpr::CryptoSha256(a)
        | SorobanExpr::CryptoKeccak256(a) => expr_contains_param(a),
        SorobanExpr::ValConvert { value, .. } | SorobanExpr::CastAs { value, .. } => {
            expr_contains_param(value)
        }
        SorobanExpr::FieldAccess { object, .. } => expr_contains_param(object),
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => expr_contains_param(key),
        SorobanExpr::StorageSet { key, value, .. } => {
            expr_contains_param(key) || expr_contains_param(value)
        }
        SorobanExpr::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => {
            expr_contains_param(key)
                || expr_contains_param(threshold)
                || expr_contains_param(extend_to)
        }
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => expr_contains_param(threshold) || expr_contains_param(extend_to),
        SorobanExpr::RequireAuthForArgs { address, args } => {
            expr_contains_param(address) || expr_contains_param(args)
        }
        SorobanExpr::PublishEvent { topics, data, .. } => {
            topics.iter().any(expr_contains_param) || expr_contains_param(data)
        }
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
            expr_contains_param(address)
                || expr_contains_param(function)
                || args.iter().any(expr_contains_param)
        }
        SorobanExpr::StructConstruct { fields, .. } => {
            fields.iter().any(|(_, v)| expr_contains_param(v))
        }
        SorobanExpr::EnumConstruct { fields, .. } => fields.iter().any(expr_contains_param),
        SorobanExpr::TupleConstruct(items) | SorobanExpr::VecConstruct(items) => {
            items.iter().any(expr_contains_param)
        }
        SorobanExpr::MapConstruct(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_contains_param(k) || expr_contains_param(v)),
        SorobanExpr::MethodCall { object, args, .. } => {
            expr_contains_param(object) || args.iter().any(expr_contains_param)
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            expr_contains_param(public_key)
                || expr_contains_param(message)
                || expr_contains_param(signature)
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            expr_contains_param(msg_digest)
                || expr_contains_param(signature)
                || expr_contains_param(recovery_id)
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            expr_contains_param(low) || expr_contains_param(high)
        }
        SorobanExpr::Log(args) | SorobanExpr::RawHostCall { args, .. } => {
            args.iter().any(expr_contains_param)
        }
        _ => false,
    }
}

/// `if has(k) { get(k).unwrap(); .. }` followed, in the same statement list,
/// by another `if` that tests `has(k)`: the code goes on where `k` is
/// missing (fxdao-llp's `set_pool` makes a new pool), so the discarded read
/// in the first arm must not become an unwrap that traps there when
/// [`fold_has_get_pattern`] hoists it. Its unwrap is dropped (the read is
/// discarded, so nothing reads the value) where the read is the arm's first
/// statement, so nothing can have removed `k` since `has(k)` held. Run
/// before optimizing, while the second test is still there; recurses into
/// nested statement lists.
pub fn unwrap_reads_only_where_missing_traps(mut stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    fn has_key(cond: &SorobanExpr) -> Option<&SorobanExpr> {
        match cond {
            SorobanExpr::StorageHas { .. } => Some(cond),
            SorobanExpr::Eq(a, b)
                if matches!(**b, SorobanExpr::I64Literal(1) | SorobanExpr::I32Literal(1)) =>
            {
                has_key(a)
            }
            _ => None,
        }
    }
    for i in 0..stmts.len() {
        let retested = match &stmts[i] {
            SorobanStmt::If {
                condition,
                else_body,
                ..
            } if else_body.is_empty() => has_key(condition).cloned().filter(|has| {
                stmts[i + 1..].iter().any(|s| {
                    matches!(s, SorobanStmt::If { condition, .. } if expr_contains(condition, has))
                })
            }),
            _ => None,
        };
        // Only the arm's first statement: right after `has(k)` held, the
        // read cannot miss, so its unwrap never traps where it stands. A
        // later read may follow a `remove(k)` and must keep its trap.
        if let (
            Some(SorobanExpr::StorageHas { storage_type, key }),
            SorobanStmt::If { then_body, .. },
        ) = (retested, &mut stmts[i])
            && let Some(SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: st,
                key: k,
                unwrap,
                on_missing: None,
            })) = then_body.first_mut()
            && *st == storage_type
            && *k == key
            && *unwrap
        {
            cov_mark::hit!(has_read_unwrap_dropped_for_retest);
            *unwrap = false;
        }
    }
    stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: unwrap_reads_only_where_missing_traps(then_body),
                else_body: unwrap_reads_only_where_missing_traps(else_body),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: unwrap_reads_only_where_missing_traps(body),
            },
            SorobanStmt::Block(body) => {
                SorobanStmt::Block(unwrap_reads_only_where_missing_traps(body))
            }
            other => other,
        })
        .collect()
}

fn fold_has_get_pattern(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < stmts.len() {
        if i + 1 < stmts.len()
            && let Some(folded) = try_fold_has_get(&stmts[i], &stmts[i + 1])
        {
            cov_mark::hit!(fold_has_get_merged);
            result.push(SorobanStmt::Expr(folded));
            i += 2;
            continue;
        }
        // Single-statement fold: If { condition: StorageHas, body: [...], else: [] }
        // Handles the common case where the lifter produces has() only as the If
        // condition (no standalone Expr(StorageHas)), so the pair-based fold above
        // doesn't fire.
        // Two sub-patterns:
        //   [StorageGet] or [Let { StorageGet }] → fold to StorageGet (keeping unwrap)
        //   [Panic] → fold to StorageGet { unwrap: true } (inverted unwrap check)
        if let SorobanStmt::If {
            condition:
                SorobanExpr::StorageHas {
                    storage_type,
                    key: has_key,
                },
            then_body,
            else_body,
        } = &stmts[i]
        {
            if else_body.is_empty() && then_body.len() == 1 {
                // Pattern 1: body is [StorageGet] or [Let { StorageGet }]
                let get_expr = match &then_body[0] {
                    SorobanStmt::Expr(e @ SorobanExpr::StorageGet { .. }) => Some(e),
                    SorobanStmt::Let {
                        value: e @ SorobanExpr::StorageGet { .. },
                        ..
                    } => Some(e),
                    _ => Option::None,
                };
                if let Some(SorobanExpr::StorageGet {
                    storage_type: get_st,
                    key: get_key,
                    unwrap,
                    on_missing,
                }) = get_expr
                    && get_st == storage_type
                    && get_key.as_ref() == has_key.as_ref()
                    // Never fold a recovered fallible-get (`.ok_or(..)`); leave it intact.
                    && on_missing.is_none()
                {
                    cov_mark::hit!(fold_has_get_merged);
                    // The read keeps no unwrap: an unwrap claims a missing
                    // key traps, and here nothing shows it does. The `if`
                    // has no `else` (the optimizer never deletes a trap), so
                    // the lift saw the missing path go on past it: to a
                    // default (aqua's `get_emergency_mode` returns `false`,
                    // reflector's `fee_config` `FeeConfig::None`), or to a
                    // contract error raised next (fxdao-llp's `clone_pool`:
                    // `PoolDoesntExist`). The read alone is all the arm did
                    // where the key is present (issue #66).
                    if *unwrap {
                        cov_mark::hit!(fold_has_get_unwrap_dropped);
                    }
                    result.push(SorobanStmt::Expr(SorobanExpr::StorageGet {
                        storage_type: *get_st,
                        key: get_key.clone(),
                        unwrap: false,
                        on_missing: None,
                    }));
                    i += 1;
                    continue;
                }
            }
            // Pattern 3: body ends with Panic and contains StorageGet + artifact
            // host calls (map_unpack, etc.). This is the same inverted unwrap pattern
            // but with inlined struct deserialization calls that get stripped later.
            // The real logic was in the success path (lost by structurizer).
            if else_body.is_empty()
                && !then_body.is_empty()
                && matches!(
                    then_body.last(),
                    Some(SorobanStmt::Expr(SorobanExpr::Panic))
                )
            {
                // Check that all non-Panic statements are either StorageGet or
                // RawHostCall artifacts (map_unpack, etc.) — no real user logic.
                let all_artifacts = then_body[..then_body.len() - 1].iter().all(|s| {
                    matches!(
                        s,
                        SorobanStmt::Expr(SorobanExpr::StorageGet { .. })
                            | SorobanStmt::Expr(SorobanExpr::RawHostCall { .. })
                            | SorobanStmt::Let {
                                value: SorobanExpr::StorageGet { .. },
                                ..
                            }
                    )
                });
                // A bare `if has(k) { panic!() }` the lift emitted is the
                // contract refusing a present key (`panic!("already
                // initialized")`): read as `get(k).unwrap()` it would refuse
                // a missing one instead. One the passes left bare is a read
                // cut short at its decode's trap. When the lift emitted
                // both for the key, the condition is a hole (issue #80).
                let bare = then_body.len() == 1;
                let fold = if bare {
                    match bare_has_panic_is_refusal(has_key) {
                        Some(true) => {
                            cov_mark::hit!(bare_has_panic_guard_kept);
                            false
                        }
                        Some(false) => true,
                        None => {
                            cov_mark::hit!(bare_has_panic_guard_ambiguous);
                            result.push(SorobanStmt::If {
                                condition: SorobanExpr::UnknownVal,
                                then_body: then_body.clone(),
                                else_body: Vec::new(),
                            });
                            i += 1;
                            continue;
                        }
                    }
                } else {
                    true
                };
                if all_artifacts && fold {
                    cov_mark::hit!(fold_has_get_merged);
                    result.push(SorobanStmt::Expr(SorobanExpr::StorageGet {
                        storage_type: *storage_type,
                        key: has_key.clone(),
                        unwrap: true,
                        on_missing: None,
                    }));
                    i += 1;
                    // The validation preamble often has a trailing Expr(Panic) as the
                    // else-fallthrough (WASM `unreachable` after the if-else block).
                    // Since the folded get().unwrap() already panics on missing key,
                    // this trailing panic is redundant and would cause remove_dead_code
                    // to truncate the real function body after it.
                    // Only consume the panic when the remaining stmts contain Param
                    // references, indicating real user code follows. When no Param
                    // references exist, the code after the panic is artifact struct
                    // reconstruction from map_unpack_to_linear_memory that should
                    // be blocked by remove_dead_code.
                    if i < stmts.len()
                        && matches!(&stmts[i], SorobanStmt::Expr(SorobanExpr::Panic))
                        && i + 1 < stmts.len()
                        && stmts_contain_param_ref(&stmts[i + 1..])
                    {
                        i += 1;
                    }
                    continue;
                }
            }
        }
        // Recurse into nested structures
        let stmt = match stmts[i].clone() {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: fold_has_get_pattern(then_body),
                else_body: fold_has_get_pattern(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: fold_has_get_pattern(arm.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: fold_has_get_pattern(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(fold_has_get_pattern(body)),
            other => other,
        };
        result.push(stmt);
        i += 1;
    }
    result
}

/// Try to fold a `Expr(has(key)); If(has(key), [get(key)], [])` pair into `get(key)`.
fn try_fold_has_get(first: &SorobanStmt, second: &SorobanStmt) -> Option<SorobanExpr> {
    let SorobanStmt::Expr(SorobanExpr::StorageHas {
        storage_type: st1,
        key: key1,
    }) = first
    else {
        return None;
    };
    let SorobanStmt::If {
        condition:
            SorobanExpr::StorageHas {
                storage_type: st2,
                key: key2,
            },
        then_body,
        else_body,
    } = second
    else {
        return None;
    };
    if st1 != st2 || key1 != key2 || !else_body.is_empty() {
        return None;
    }
    extract_storage_get_without_unwrap(then_body, st1, key1)
}

/// Check if a body is `[Expr(StorageGet { same key/type })]` and return a
/// `StorageGet { unwrap: false }` that codegen will emit WITHOUT `.unwrap()`.
fn extract_storage_get_without_unwrap(
    body: &[SorobanStmt],
    expected_st: &StorageType,
    expected_key: &SorobanExpr,
) -> Option<SorobanExpr> {
    if body.len() != 1 {
        return None;
    }
    if let SorobanStmt::Expr(SorobanExpr::StorageGet {
        storage_type,
        key,
        on_missing,
        ..
    }) = &body[0]
        && storage_type == expected_st
        && key.as_ref() == expected_key
        // Never collapse a recovered fallible-get (`.ok_or(..)`) into a bare get.
        && on_missing.is_none()
    {
        return Some(SorobanExpr::StorageGet {
            storage_type: *storage_type,
            key: key.clone(),
            unwrap: false,
            on_missing: None,
        });
    }
    None
}

/// Issue #38 t24: remove a mutable, effect-free-seeded `let` whose ONLY uses
/// in the whole subtree are effect-free assignments to itself (`let mut
/// var_N = 0; loop { …; var_N = var_N + 4; }` with nothing ever reading
/// `var_N`) — the dead vestige of a promoted loop counter whose consumer (a
/// dropped buffer-store protocol) never materialized. Beyond decluttering,
/// removal is a FIDELITY fix: under the canonical `overflow-checks = true`
/// rebuild the checked self-update traps on inputs where the original's
/// wrapping `i32.add` did not. Fires only when the name is bound by exactly
/// ONE `Let` in the subtree — pre-`deshadow` bodies can bind the same
/// `var_N` twice, and name-based reference analysis would conflate them.
fn remove_dead_carried_counters(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let dead: Vec<(String, Option<u32>)> = stmts
        .iter()
        .filter_map(|s| match s {
            SorobanStmt::Let {
                name,
                mutable: true,
                value,
            } if value.is_effect_free() => {
                let idx = name
                    .strip_prefix("var_")
                    .and_then(|r| r.parse::<u32>().ok());
                (count_lets_named(&stmts, name) == 1
                    && !var_read_outside_self_assigns(&stmts, idx, name))
                .then(|| (name.clone(), idx))
            }
            _ => None,
        })
        .collect();
    let mut stmts = stmts;
    for (name, _) in &dead {
        cov_mark::hit!(dead_carried_counter_removed);
        stmts = strip_var_let_and_assigns(stmts, name);
    }
    // Recurse: a candidate `let` may itself live inside a nested body.
    stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: remove_dead_carried_counters(then_body),
                else_body: remove_dead_carried_counters(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|mut a| {
                        a.body = remove_dead_carried_counters(a.body);
                        a
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop {
                body: remove_dead_carried_counters(body),
            },
            SorobanStmt::Block(body) => SorobanStmt::Block(remove_dead_carried_counters(body)),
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
                body: remove_dead_carried_counters(body),
            },
            other => other,
        })
        .collect()
}

/// True when any expression in the subtree reads the variable OUTSIDE the
/// values of effect-free assignments to it (those reads die with the
/// assigns). An assignment to the variable whose value is NOT effect-free
/// counts as a read — it must be kept, so the variable is alive.
fn var_read_outside_self_assigns(stmts: &[SorobanStmt], idx: Option<u32>, name: &str) -> bool {
    let refs = |e: &SorobanExpr| expr_refs_var(e, idx, name);
    stmts.iter().any(|s| match s {
        SorobanStmt::Assign { target, value } if target == name => !value.is_effect_free(),
        SorobanStmt::Expr(e)
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. }
        | SorobanStmt::Return(Some(e)) => refs(e),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            refs(condition)
                || var_read_outside_self_assigns(then_body, idx, name)
                || var_read_outside_self_assigns(else_body, idx, name)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            refs(scrutinee)
                || arms
                    .iter()
                    .any(|a| var_read_outside_self_assigns(&a.body, idx, name))
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
            var_read_outside_self_assigns(body, idx, name)
        }
        SorobanStmt::For {
            var,
            start,
            end,
            body,
            ..
        } => {
            var == name
                || refs(start)
                || refs(end)
                || var_read_outside_self_assigns(body, idx, name)
        }
        SorobanStmt::Return(None)
        | SorobanStmt::Comment(_)
        | SorobanStmt::Break
        | SorobanStmt::Continue => false,
    })
}

/// True when the expression (transitively) references the variable, by
/// lifter index (`Local(idx)`) or by name (`NamedLocal`).
fn expr_refs_var(e: &SorobanExpr, idx: Option<u32>, name: &str) -> bool {
    match e {
        SorobanExpr::Local(i) => Some(*i) == idx,
        SorobanExpr::NamedLocal(n) => n == name,
        _ => crate::pipeline::child_exprs(e)
            .iter()
            .any(|c| expr_refs_var(c, idx, name)),
    }
}

/// Count `Let` bindings of `name` in the whole subtree.
fn count_lets_named(stmts: &[SorobanStmt], name: &str) -> usize {
    stmts
        .iter()
        .map(|s| match s {
            SorobanStmt::Let { name: n, .. } => usize::from(n == name),
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => count_lets_named(then_body, name) + count_lets_named(else_body, name),
            SorobanStmt::Match { arms, .. } => {
                arms.iter().map(|a| count_lets_named(&a.body, name)).sum()
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => count_lets_named(body, name),
            SorobanStmt::For { body, .. } => count_lets_named(body, name),
            _ => 0,
        })
        .sum()
}

/// Remove the `Let` of `name` and every assignment to it, recursively.
fn strip_var_let_and_assigns(stmts: Vec<SorobanStmt>, name: &str) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .filter_map(|s| match s {
            SorobanStmt::Let { name: n, .. } if n == name => None,
            SorobanStmt::Assign { target, .. } if target == name => None,
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => Some(SorobanStmt::If {
                condition,
                then_body: strip_var_let_and_assigns(then_body, name),
                else_body: strip_var_let_and_assigns(else_body, name),
            }),
            SorobanStmt::Match { scrutinee, arms } => Some(SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|mut a| {
                        a.body = strip_var_let_and_assigns(a.body, name);
                        a
                    })
                    .collect(),
            }),
            SorobanStmt::Loop { body } => Some(SorobanStmt::Loop {
                body: strip_var_let_and_assigns(body, name),
            }),
            SorobanStmt::Block(body) => {
                Some(SorobanStmt::Block(strip_var_let_and_assigns(body, name)))
            }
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
                body: strip_var_let_and_assigns(body, name),
            }),
            other => Some(other),
        })
        .collect()
}

/// Remove unreachable statements after terminators.
/// At the top level, uses an extended check that includes infinite loops as terminators.
/// Nested bodies use the standard check (panic/return only) via remove_dead_code_stmt.
fn remove_dead_code(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    let total = stmts.len();
    for (i, stmt) in stmts.into_iter().enumerate() {
        let is_terminator = is_strong_terminator_stmt(&stmt);
        result.push(remove_dead_code_stmt(stmt));
        if is_terminator {
            if i + 1 < total {
                cov_mark::hit!(dead_code_removed);
            }
            break;
        }
    }
    result
}

fn truncate_after_terminator(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::new();
    for stmt in stmts {
        let is_terminator = is_terminator_stmt(&stmt);
        result.push(remove_dead_code_stmt(stmt));
        if is_terminator {
            break;
        }
    }
    result
}

/// Basic terminator check for nested bodies: panic/return only (plus if/match
/// where all branches diverge).
/// Note: Break/Continue are NOT included here because the structurizer
/// sometimes places useful code after break in loop bodies (code that
/// would execute after the loop but is structurally inside it).
fn is_terminator_stmt(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_)) => true,
        SorobanStmt::Return(_) => true,
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && then_body.iter().any(is_terminator_stmt)
                && else_body.iter().any(is_terminator_stmt)
        }
        SorobanStmt::Match { arms, .. } => {
            !arms.is_empty()
                && arms
                    .iter()
                    .all(|arm| arm.body.iter().any(is_terminator_stmt))
        }
        _ => false,
    }
}

/// Extended terminator check for top-level: includes infinite loops (no break),
/// if/else where both branches diverge, and match where all arms diverge.
fn is_strong_terminator_stmt(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_)) => true,
        SorobanStmt::Return(_) => true,
        // Infinite loops (no break) are terminators — code after them is dead
        SorobanStmt::Loop { body } => !stmts_contain_break(body),
        // If/else where both branches always diverge
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && then_body.iter().any(is_strong_terminator_stmt)
                && else_body.iter().any(is_strong_terminator_stmt)
        }
        // Match where all arms always diverge
        SorobanStmt::Match { arms, .. } => {
            !arms.is_empty()
                && arms
                    .iter()
                    .all(|arm| arm.body.iter().any(is_strong_terminator_stmt))
        }
        _ => false,
    }
}

/// Issue #12 backstop: drop a STRAY standalone top-level panic that is followed
/// by real continuation, so `remove_dead_code` does not discard the live body.
///
/// An inlined VOID validation helper (e.g. aquarius `estimate_swap`'s token-sort
/// check) lifts its `fail_with_error; unreachable` error exits to standalone
/// `Expr(PanicWithError)` / `Expr(Panic)` statements that splice into the
/// caller's top level. They sit *between* the validation guard and the real
/// logic, so `remove_dead_code` treats the first as a strong terminator and
/// drops the rest of the function (the issue-#12 truncation).
///
/// Codegen cannot legally emit code after a `-> !` panic, so such a stray panic
/// is a pure artifact: remove only that statement and keep the continuation.
/// TOP-LEVEL ONLY — a panic nested inside an if/match arm is a real conditional
/// error exit and is left untouched (the truncation is exclusively top-level,
/// since `remove_dead_code` only breaks on top-level strong terminators).
///
/// One stray is not dropped. A contract error the function raises nowhere
/// else is not the leftover exit of a check the lift wrote elsewhere: it is
/// the only trace of that check, and dropping it leaves a function that can
/// no longer fail with that error (aqua's pool `swap` went on with swaps
/// killed, issue #66). Its condition is lost, so it is kept under a hole.
///
/// "Raises" is any way the function fails with the error: a
/// `panic_with_error!`, an `Err(E)` it returns, a read's `.ok_or(E)` or
/// `.unwrap_or_else(|| panic_with_error!(..))`. A stray whose error is
/// itself unknown is evidence of nothing, and is dropped as before.
fn drop_stray_panic_before_continuation(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let len = stmts.len();
    if len < 2 {
        return stmts;
    }
    // suffix_has_real[i] = does any stmt at index >= i carry real continuation?
    // The two strays are consecutive, so a stray panic's live continuation can
    // sit *past* the next stray panic — scan the whole tail, not just i+1.
    let mut suffix_has_real = vec![false; len + 1];
    for i in (0..len).rev() {
        suffix_has_real[i] = suffix_has_real[i + 1] || stmt_is_real_continuation(&stmts[i]);
    }
    let is_stray = |i: usize, stmt: &SorobanStmt| {
        matches!(
            stmt,
            SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_))
        ) && suffix_has_real[i + 1]
    };
    // The errors the function fails with anywhere but in a stray.
    let mut raised: Vec<SorobanExpr> = Vec::new();
    for (i, stmt) in stmts.iter().enumerate() {
        if is_stray(i, stmt) {
            continue;
        }
        crate::ir::correctness::for_each_expr_in_stmts(std::slice::from_ref(stmt), &mut |e| {
            collect_raised_errors(e, &mut raised)
        });
    }
    let mut result = Vec::with_capacity(len);
    for (i, stmt) in stmts.into_iter().enumerate() {
        if !is_stray(i, &stmt) {
            result.push(stmt);
            continue;
        }
        match stmt {
            SorobanStmt::Expr(SorobanExpr::PanicWithError(err))
                if !expr_contains(&err, &SorobanExpr::UnknownVal)
                    && !raised.iter().any(|r| is_same_error(r, &err)) =>
            {
                cov_mark::hit!(only_trace_of_a_contract_error_kept);
                raised.push((*err).clone());
                result.push(SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: vec![SorobanStmt::Expr(SorobanExpr::PanicWithError(err))],
                    else_body: vec![],
                });
            }
            _ => {
                cov_mark::hit!(stray_panic_before_continuation_dropped);
            }
        }
    }
    result
}

/// Every error `e` fails with, pushed onto `out`: what a
/// `panic_with_error!` in it raises, and a contract error it holds as a
/// value (returned as `Err(E)`, or a read's `.ok_or(E)`).
fn collect_raised_errors(e: &SorobanExpr, out: &mut Vec<SorobanExpr>) {
    let err = match e {
        SorobanExpr::PanicWithError(err) => Some(&**err),
        SorobanExpr::ContractError { .. } => Some(e),
        _ => None,
    };
    if let Some(err) = err
        && !out.contains(err)
    {
        out.push(err.clone());
    }
    // What a read does for a missing key is not among the subexpressions
    // `for_each_subexpr` visits.
    if let SorobanExpr::StorageGet {
        on_missing: Some(miss),
        ..
    } = e
    {
        collect_raised_errors(miss, out);
    }
    crate::ir::correctness::for_each_subexpr(e, &mut |c| collect_raised_errors(c, out));
}

/// The same error: equal, or two contract errors of one code (one of them
/// may have been named and the other not).
fn is_same_error(a: &SorobanExpr, b: &SorobanExpr) -> bool {
    match (a, b) {
        (
            SorobanExpr::ContractError { error_code: x, .. },
            SorobanExpr::ContractError { error_code: y, .. },
        ) => x == y,
        _ => a == b,
    }
}

/// `if todo!() { panic!() }` with no `else`: a trap whose test is lost
/// (what [`drop_stray_panic_before_continuation`] keeps of a contract
/// error raised in one place only). It produces no value.
fn is_trap_under_a_hole(stmt: &SorobanStmt) -> bool {
    matches!(stmt, SorobanStmt::If { condition: SorobanExpr::UnknownVal, then_body, else_body }
    if else_body.is_empty()
        && matches!(
            then_body.as_slice(),
            [SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_))]
        ))
}

/// A statement that represents live work the function must perform. Used by
/// [`drop_stray_panic_before_continuation`] to decide that a preceding standalone
/// top-level panic is a stray inlined-helper artifact rather than a real
/// terminator. Bindings, assignments, returns, and control flow are always live;
/// a bare `Expr` counts only when it has an observable side effect (a host call).
fn stmt_is_real_continuation(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Let { .. }
        | SorobanStmt::Assign { .. }
        | SorobanStmt::Return(_)
        | SorobanStmt::If { .. }
        | SorobanStmt::Match { .. }
        | SorobanStmt::Loop { .. }
        | SorobanStmt::For { .. }
        | SorobanStmt::Block(_) => true,
        SorobanStmt::Expr(e) => expr_has_side_effects(e),
        SorobanStmt::Comment(_) | SorobanStmt::Break | SorobanStmt::Continue => false,
    }
}

/// Check if a statement list contains a `Break` (but don't recurse into nested loops,
/// since a break inside a nested loop doesn't break the outer one).
fn stmts_contain_break(stmts: &[SorobanStmt]) -> bool {
    stmts.iter().any(stmt_contains_break)
}

/// How many `Break`s a statement list holds, outside nested loops.
pub(crate) fn count_breaks(stmts: &[SorobanStmt]) -> usize {
    stmts
        .iter()
        .map(|s| match s {
            SorobanStmt::Break => 1,
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => count_breaks(then_body) + count_breaks(else_body),
            SorobanStmt::Match { arms, .. } => arms.iter().map(|a| count_breaks(&a.body)).sum(),
            SorobanStmt::Block(body) => count_breaks(body),
            _ => 0,
        })
        .sum()
}

fn stmt_contains_break(stmt: &SorobanStmt) -> bool {
    match stmt {
        SorobanStmt::Break => true,
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => stmts_contain_break(then_body) || stmts_contain_break(else_body),
        SorobanStmt::Match { arms, .. } => arms.iter().any(|arm| stmts_contain_break(&arm.body)),
        SorobanStmt::Block(body) => stmts_contain_break(body),
        // Don't recurse into nested loops — break there doesn't affect the outer loop
        SorobanStmt::Loop { .. } => false,
        _ => false,
    }
}

fn remove_dead_code_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: truncate_after_terminator(then_body),
            else_body: truncate_after_terminator(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: truncate_after_terminator(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: truncate_after_terminator(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(truncate_after_terminator(body)),
        other => other,
    }
}

/// Guard clause inversion: `if C { return } ; <stmts>` becomes `if !C { <stmts> }`.
///
/// Eliminates early-return guards that obscure the actual conditional logic.
/// This transforms `if a >= b { return }; panic!()` into `if a < b { panic!() }`.
/// The rewrite is an identity: the tail runs exactly when `C` does not hold.
///
/// This pass used to also "restore" a panic guard whose condition read `Le`/`Ge`,
/// on the theory that the lifter had emitted `if Not(Gt) { panic }` and the
/// constant folder had degraded it. It had not: `Not(Gt)` IS `Le`, so the fold
/// was exact and flipping it back negated the guard — `if name.len() <= 0 {
/// panic }` rendered as `if name.len() > 0 { panic }`, firing on the complement
/// of the contract's own check (issue #80). Stripping an explicit `Not` wrapper
/// was wrong for the same reason. Readability is never worth a condition that
/// does not hold, so there is no panic-guard inversion here any more.
fn invert_guard_clauses(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // First recurse into nested bodies
    let stmts: Vec<SorobanStmt> = stmts.into_iter().map(invert_guard_clauses_nested).collect();
    // Then apply guard clause inversion at this level
    let mut result = Vec::new();
    let mut i = 0;
    while i < stmts.len() {
        if let SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } = &stmts[i]
            && else_body.is_empty()
            && matches!(then_body.as_slice(), [SorobanStmt::Return(None)])
            && i + 1 < stmts.len()
        {
            cov_mark::hit!(guard_clause_inverted);
            let tail: Vec<SorobanStmt> = stmts[i + 1..].to_vec();
            let negated = fold_expr(SorobanExpr::Not(Box::new(condition.clone())));
            result.push(SorobanStmt::If {
                condition: negated,
                then_body: tail,
                else_body: Vec::new(),
            });
            return result;
        }
        result.push(stmts[i].clone());
        i += 1;
    }
    result
}

fn invert_guard_clauses_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: invert_guard_clauses(then_body),
            else_body: invert_guard_clauses(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: invert_guard_clauses(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: invert_guard_clauses(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(invert_guard_clauses(body)),
        other => other,
    }
}

/// Remove SDK-generated argument tag-validation guards of the shape
/// `if <val>.get_tag() != Tag::<Name> { panic!() }`.
///
/// The Soroban SDK emits these to assert that an incoming `Val` argument carries
/// the expected tag before decoding it into the typed parameter. They are
/// marshalling boilerplate, not contract logic — the typed parameter
/// (`v: Address`, `arg: (u32, i64)`, …) already implies the check. Crucially,
/// `Val::get_tag()` and `Tag` are **not** part of the public `soroban_sdk`
/// surface, so the lifter's `ValTag`/`ValTagName` recovery (issue #4) surfaces
/// code that does not compile. Stripping these guards both restores
/// compilability and matches the canonical SDK source (which never contains
/// them — the SDK re-inserts the marshalling when the typed contract is rebuilt).
fn remove_val_tag_guards(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .flat_map(|stmt| match stmt {
            // The same trap with the rest of the code in its `else` (issue
            // #80: a loop's decode trap, `panic!()` where it read `break`).
            // Nothing proves the check redundant, so both paths stay; only
            // the condition, which cannot compile (`Tag`/`get_tag()` are not
            // public), is a hole (PR #201 review).
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } if !else_body.is_empty()
                && is_val_tag_guard_condition(&condition)
                && is_panic_body(&then_body) =>
            {
                vec![SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body,
                    else_body: remove_val_tag_guards(else_body),
                }]
            }
            // A decode check whose failing path the lift left empty (issue
            // #140: an exact loop tree's `if elem.get_tag() != MapObject {}
            // else { .. }`, where a failed decode sets a flag the code after
            // reads). Both paths stay; the condition, which cannot compile,
            // is a hole.
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } if then_body.is_empty()
                && !else_body.is_empty()
                && is_val_tag_guard_condition(&condition) =>
            {
                cov_mark::hit!(val_tag_check_with_empty_arm_holed);
                vec![SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body,
                    else_body: remove_val_tag_guards(else_body),
                }]
            }
            other => remove_val_tag_guard(other).into_iter().collect(),
        })
        .collect()
}

/// [`remove_val_tag_guards`] for one statement without an `else`.
fn remove_val_tag_guard(stmt: SorobanStmt) -> Option<SorobanStmt> {
    {
        match stmt {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } if else_body.is_empty()
                && is_val_tag_guard_condition(&condition)
                && is_panic_body(&then_body) =>
            {
                None
            }
            // A `Val`-tag guard whose body is a loop-control transfer
            // (`break`/`continue`) is NOT a droppable marshalling trap: the transfer
            // may be a genuine recovered loop exit, and deleting the whole `if` would
            // let the loop run on with state the original control flow excluded
            // (fabricated behavior). But `Tag`/`get_tag()` are not public SDK surface,
            // so the guard as written cannot compile (E0433/E0599). Preserve the exit
            // and hole only the lost condition → `if todo!() { break }`: this keeps the
            // recovered control flow, cannot fabricate continued iteration, and (since
            // the transfer is not moved) cannot introduce a break-outside-loop that
            // was not already present. A bare `todo!()` statement would be stripped by
            // later dead-code passes, silently re-erasing the exit — the `if` survives.
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } if else_body.is_empty()
                && is_val_tag_guard_condition(&condition)
                && is_control_transfer_body(&then_body) =>
            {
                Some(SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body,
                    else_body,
                })
            }
            // SDK `Val -> T` type-assertion husk whose tag-of operand collapsed to
            // `UnknownVal` (rendered `if todo!() != 69 { panic!() }`): the operand
            // is unrecovered but the constant is a genuine non-boolean `Val` type
            // tag and the body is a bare `panic!()`, so it is unambiguously the
            // inlined type check, not user logic. Drop it.
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } if else_body.is_empty()
                && is_unknown_val_type_tag_assert(&condition)
                && is_bare_panic_body(&then_body) =>
            {
                None
            }
            other => Some(remove_val_tag_guards_nested(other)),
        }
    }
}

/// True when `expr` is an (optionally negated) equality/inequality comparison
/// against a recovered `Val` tag (`ValTag` / `ValTagName`).
pub(crate) fn is_val_tag_guard_condition(expr: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::Not(inner) => is_val_tag_guard_condition(inner),
        SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b) => is_val_tag_expr(a) || is_val_tag_expr(b),
        _ => false,
    }
}

fn is_val_tag_expr(expr: &SorobanExpr) -> bool {
    matches!(expr, SorobanExpr::ValTag(_) | SorobanExpr::ValTagName(_))
}

/// True when a guard body begins with a panic (any trailing statements are dead
/// code that later passes truncate).
fn is_panic_body(body: &[SorobanStmt]) -> bool {
    matches!(
        body.first(),
        Some(SorobanStmt::Expr(
            SorobanExpr::Panic | SorobanExpr::PanicWithError(_)
        ))
    )
}

/// True when a guard body is purely a loop control transfer (`break`/`continue`).
/// Unlike a `panic!()` trap, a `break`/`continue` may be a *genuine* recovered loop
/// exit — so a `Val`-tag guard with this body must NOT be dropped (that would erase
/// the exit and let the loop run on with excluded state). The caller instead holes
/// only the lost condition (`Tag`/`get_tag()` are non-public, non-compiling residue)
/// while keeping the transfer: `if todo!() { break }` preserves the recovered exit
/// and compiles, without fabricating continued iteration.
fn is_control_transfer_body(body: &[SorobanStmt]) -> bool {
    matches!(
        body.first(),
        Some(SorobanStmt::Break | SorobanStmt::Continue)
    )
}

/// True when a guard body is a bare `panic!()` (no error code). The SDK's
/// `Val -> T` runtime type check traps with a plain `panic!()`/`unreachable`;
/// user code raises a `panic_with_error!`, so requiring the bare form keeps the
/// husk recognizer from swallowing genuine error guards.
fn is_bare_panic_body(body: &[SorobanStmt]) -> bool {
    matches!(body.first(), Some(SorobanStmt::Expr(SorobanExpr::Panic)))
}

/// A genuine `Val` *type* tag — the small-value tags (`U32`..`SymbolSmall`) and
/// the object tags (`U64Object`..`ExecutableTagObject`, the last added in
/// protocol 28). Excludes the ambiguous
/// `False`/`True`/`Void`/`Error` tags (0..=3), whose small constants routinely
/// appear in real comparisons and must not be mistaken for type checks.
fn is_genuine_val_type_tag(tag: i64) -> bool {
    matches!(tag, 4..=14 | 64..=79)
}

/// The concrete Rust type the SDK decodes a `Val` type tag into, when it is
/// unambiguous from the tag alone. Aggregate/parametric tags (Vec/Map/Bytes,
/// U256/I256, Timepoint/Duration) return `None`: their element type or length is
/// not recoverable from the tag, so the invoke stays `Val`-typed.
fn val_tag_rust_type(tag: i64) -> Option<&'static str> {
    Some(match tag {
        4 => "u32",
        5 => "i32",
        6 | 64 => "u64",
        7 | 65 => "i64",
        10 | 68 => "u128",
        11 | 69 => "i128",
        14 | 74 => "Symbol",
        73 => "String",
        77 => "Address",
        _ => return None,
    })
}

/// True when `expr` compares an unrecovered `UnknownVal` against a genuine `Val`
/// type-tag constant (either operand order, optionally negated) — the shape the
/// SDK's inlined `Val -> T` type assertion lifts to when its tag-of operand was
/// lost. Returns the tag via [`unknown_val_type_tag_assert_tag`] for callers
/// that need the tag itself.
fn is_unknown_val_type_tag_assert(expr: &SorobanExpr) -> bool {
    unknown_val_type_tag_assert_tag(expr).is_some()
}

/// The type tag from an `UnknownVal <cmp> <type-tag>` assertion, or `None`.
fn unknown_val_type_tag_assert_tag(expr: &SorobanExpr) -> Option<i64> {
    let (a, b) = match expr {
        SorobanExpr::Not(inner) => return unknown_val_type_tag_assert_tag(inner),
        SorobanExpr::Eq(a, b) | SorobanExpr::Ne(a, b) => (a.as_ref(), b.as_ref()),
        _ => return None,
    };
    let tag = match (a, b) {
        (SorobanExpr::UnknownVal, other) | (other, SorobanExpr::UnknownVal) => expr_as_int(other)?,
        _ => return None,
    };
    is_genuine_val_type_tag(tag).then_some(tag)
}

/// Recover the generic return type of an `invoke_contract` whose result feeds
/// directly into the SDK's `Val -> T` type-assertion husk on the next statement.
///
/// The lifter leaves the assertion as `if todo!() <cmp> <tag> { panic!() }` with
/// the tag-of operand collapsed to `UnknownVal`, but the constant tag still names
/// the type the SDK decoded the result into. When that type is unambiguous we set
/// it as the invoke's `return_type` (so codegen emits `invoke_contract::<i128>`
/// rather than `::<Val>`); the husk itself is dropped afterwards by
/// `remove_val_tag_guards`. Only fires when the husk is the immediately following
/// statement, matching the SDK's emit order, and never overwrites an already
/// recovered return type.
///
/// A vector or map tag names the collection, not its elements; such a call is
/// typed by [`bind_collection_calls`], where it can be.
fn recover_invoke_return_types(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .map(recover_invoke_return_types_nested)
        .collect();
    for i in 0..stmts.len().saturating_sub(1) {
        let Some(tag) = stmt_as_type_tag_husk(&stmts[i + 1]) else {
            continue;
        };
        let Some(ty) = val_tag_rust_type(tag) else {
            continue;
        };
        if let Some(rt) = stmt_invoke_return_type_mut(&mut stmts[i])
            && rt.is_none()
        {
            *rt = Some(ty.to_string());
        }
    }
    stmts
}

/// The number of the contract call `e` is, if the lift numbered it
/// ([`crate::ir::CallSite`]).
fn call_site(e: &SorobanExpr) -> Option<u32> {
    match e {
        SorobanExpr::InvokeContract { site, .. } | SorobanExpr::TryInvokeContract { site, .. } => {
            site.number()
        }
        _ => None,
    }
}

/// `e` holds a contract call the lift numbered, at any depth.
fn holds_numbered_call(e: &SorobanExpr) -> bool {
    if call_site(e).is_some() {
        return true;
    }
    let mut found = false;
    crate::ir::correctness::for_each_subexpr(e, &mut |x| found = found || holds_numbered_call(x));
    found
}

/// `e` holds a numbered contract call that takes `value`.
fn taken_by_numbered_call(e: &SorobanExpr, value: &SorobanExpr) -> bool {
    if call_site(e).is_some() && e != value && expr_contains(e, value) {
        return true;
    }
    let mut found = false;
    crate::ir::correctness::for_each_subexpr(e, &mut |x| {
        found = found || taken_by_numbered_call(x, value)
    });
    found
}

/// Each contract call the lift wrote more than once is bound where it is
/// made, and every other place reads the binding.
///
/// The lift writes a call's expression again wherever its value is used: a
/// value kept on the stack or by `local.tee` has no name. Each call
/// instruction has a number ([`crate::ir::CallSite`]) that its copies keep, so
/// the expressions with one number are one call, and two calls with the same
/// arguments are two. The first of a number, in order, is where the call is
/// made:
///
/// - a bare statement becomes `let var_F = call;`;
/// - a `let` binds it already; its name is read where the function binds
///   that name once, otherwise the call is bound under a fresh name first;
/// - an assignment, or a place inside a larger expression, has the call
///   bound just before it.
///
/// A copy outside the block its call is bound in (after the `if` whose arm
/// makes it) is a value of one path only: a hole. So is one written before
/// the call's own statement, the value of an earlier pass of a loop.
///
/// Runs first: every later pass may then take an equal call for a second
/// call, which it is.
fn bind_call_sites(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use crate::ir::correctness as c;
    use std::cell::{Cell, RefCell};
    use std::collections::{HashMap, HashSet};

    fn count(e: &SorobanExpr, n: &mut HashMap<u32, usize>) {
        if let Some(site) = call_site(e) {
            *n.entry(site).or_default() += 1;
        }
        c::for_each_subexpr(e, &mut |x| count(x, n));
    }
    let mut written: HashMap<u32, usize> = HashMap::new();
    c::for_each_expr_in_stmts(&stmts, &mut |e| count(e, &mut written));
    let copied: HashSet<u32> = written
        .into_iter()
        .filter_map(|(site, k)| (k > 1).then_some(site))
        .collect();
    if copied.is_empty() {
        return stmts;
    }
    cov_mark::hit!(call_site_bound);

    // Names no statement here has, and the names bound once.
    const BASE: u32 = 1 << 23;
    let names: Vec<String> = stmts.iter().flat_map(bound_names).collect();
    let fresh = names
        .iter()
        .filter_map(|name| name.strip_prefix("var_")?.parse::<u32>().ok())
        .filter(|k| *k >= BASE)
        .max()
        .map_or(BASE, |k| k + 1);
    // Where, in the order the statements are written, each name is bound or
    // assigned, and where each call is last written.
    #[derive(Default)]
    struct Order {
        at: usize,
        binds: HashMap<String, Vec<usize>>,
        last: HashMap<u32, usize>,
        /// The first statement that is the call itself (bare, or a `let`).
        own: HashMap<u32, usize>,
    }
    fn sites(e: &SorobanExpr, at: usize, last: &mut HashMap<u32, usize>) {
        if let Some(site) = call_site(e) {
            last.insert(site, at);
        }
        c::for_each_subexpr(e, &mut |x| sites(x, at, last));
    }
    fn order(stmts: &[SorobanStmt], o: &mut Order) {
        for s in stmts {
            let at = o.at;
            o.at += 1;
            match s {
                SorobanStmt::Let { name, value, .. } => {
                    o.binds.entry(name.clone()).or_default().push(at);
                    if let Some(site) = call_site(value) {
                        o.own.entry(site).or_insert(at);
                    }
                    sites(value, at, &mut o.last);
                }
                SorobanStmt::Assign { target, value } => {
                    o.binds.entry(target.clone()).or_default().push(at);
                    sites(value, at, &mut o.last);
                }
                SorobanStmt::Expr(e) => {
                    if let Some(site) = call_site(e) {
                        o.own.entry(site).or_insert(at);
                    }
                    sites(e, at, &mut o.last);
                }
                SorobanStmt::Return(Some(e)) => sites(e, at, &mut o.last),
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    sites(condition, at, &mut o.last);
                    order(then_body, o);
                    order(else_body, o);
                }
                SorobanStmt::Match { scrutinee, arms } => {
                    sites(scrutinee, at, &mut o.last);
                    arms.iter().for_each(|a| order(&a.body, o));
                }
                SorobanStmt::Loop { body } | SorobanStmt::Block(body) => order(body, o),
                SorobanStmt::For {
                    start, end, body, ..
                } => {
                    sites(start, at, &mut o.last);
                    sites(end, at, &mut o.last);
                    order(body, o);
                }
                SorobanStmt::Return(None)
                | SorobanStmt::Comment(_)
                | SorobanStmt::Break
                | SorobanStmt::Continue => {}
            }
        }
    }
    let mut written_at = Order::default();
    order(&stmts, &mut written_at);

    struct Binder {
        copied: HashSet<u32>,
        order: Order,
        /// The statement being rewritten, counted as [`order`] counts, and
        /// the count.
        at: Cell<usize>,
        next: Cell<usize>,
        fresh: Cell<u32>,
        /// The binding of each call made so far that is in scope.
        bound: RefCell<HashMap<u32, u32>>,
        /// Every call made so far.
        made: RefCell<HashSet<u32>>,
        /// Bindings to put before the statement being rewritten.
        before: RefCell<Vec<SorobanStmt>>,
    }
    impl Binder {
        fn fresh(&self) -> u32 {
            self.fresh.set(self.fresh.get() + 1);
            self.fresh.get() - 1
        }
        /// `var_N` of the `let` being rewritten, which binds the call
        /// `site`, where the name still reads this value at every copy: it
        /// is not bound or assigned again up to the last of them.
        fn own_name(&self, name: &str, mutable: bool, site: u32) -> Option<u32> {
            let n = name.strip_prefix("var_")?.parse::<u32>().ok()?;
            let (at, last) = (self.at.get(), *self.order.last.get(&site)?);
            let again = self
                .order
                .binds
                .get(name)
                .is_some_and(|b| b.iter().any(|k| at < *k && *k <= last));
            (!mutable && !again).then_some(n)
        }
        /// The local a bare call statement's value is put in further on in
        /// its block, `let var_N = <the call>`, where the call can be bound
        /// under that name at once: nothing in between reads or binds
        /// `var_N`, and it is not bound again up to the call's last copy.
        fn local_of(&self, site: u32, rest: &[Option<SorobanStmt>]) -> Option<u32> {
            let (k, name, n) = rest.iter().enumerate().find_map(|(k, s)| match s {
                Some(SorobanStmt::Let {
                    name,
                    mutable: false,
                    value,
                }) if call_site(value) == Some(site) => {
                    let n = name.strip_prefix("var_")?.parse::<u32>().ok()?;
                    Some((k, name, n))
                }
                _ => None,
            })?;
            let between: Vec<SorobanStmt> = rest[..k].iter().flatten().cloned().collect();
            let (at, last) = (self.at.get(), *self.order.last.get(&site)?);
            let binds = self
                .order
                .binds
                .get(name)
                .map_or(0, |b| b.iter().filter(|j| at < **j && **j <= last).count());
            (binds == 1 && count_local_uses(&between, n).0 == 0).then_some(n)
        }
        fn make(&self, site: u32, n: u32) {
            self.bound.borrow_mut().insert(site, n);
            self.made.borrow_mut().insert(site);
        }
        /// The first place a copied call is written, not yet made.
        fn makes(&self, e: &SorobanExpr) -> Option<u32> {
            call_site(e)
                .filter(|site| self.copied.contains(site) && !self.made.borrow().contains(site))
        }
        fn expr(&self, e: SorobanExpr) -> SorobanExpr {
            let Some(site) = call_site(&e).filter(|site| self.copied.contains(site)) else {
                return c::map_subexprs(e, &|x| self.expr(x));
            };
            if let Some(n) = self.bound.borrow().get(&site).copied() {
                cov_mark::hit!(call_copy_reads_its_binding);
                return SorobanExpr::Local(n);
            }
            if self.made.borrow().contains(&site) {
                cov_mark::hit!(call_copy_out_of_scope_is_a_hole);
                return SorobanExpr::UnknownVal;
            }
            // Written before the statement that makes it (a value from the
            // pass before, in a loop): not that statement's value.
            if self
                .order
                .own
                .get(&site)
                .is_some_and(|own| *own > self.at.get())
            {
                cov_mark::hit!(call_copy_before_its_statement_is_a_hole);
                return SorobanExpr::UnknownVal;
            }
            // Made inside a larger expression: bound just before it.
            cov_mark::hit!(call_bound_before_its_statement);
            let value = c::map_subexprs(e, &|x| self.expr(x));
            let n = self.fresh();
            self.before.borrow_mut().push(SorobanStmt::Let {
                name: format!("var_{n}"),
                mutable: false,
                value,
            });
            self.make(site, n);
            SorobanExpr::Local(n)
        }
        /// The arguments of a call rewritten, the call itself kept.
        fn args(&self, call: SorobanExpr) -> SorobanExpr {
            c::map_subexprs(call, &|x| self.expr(x))
        }
        fn nested(&self, body: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
            let outer = self.bound.borrow().clone();
            let body = self.block(body);
            *self.bound.borrow_mut() = outer;
            body
        }
        fn block(&self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
            let mut out = Vec::with_capacity(stmts.len());
            let mut stmts: Vec<Option<SorobanStmt>> = stmts.into_iter().map(Some).collect();
            for i in 0..stmts.len() {
                let Some(s) = stmts[i].take() else {
                    continue;
                };
                self.at.set(self.next.get());
                self.next.set(self.next.get() + 1);
                let s = match s {
                    SorobanStmt::Expr(e) => match self.makes(&e) {
                        Some(site) => {
                            let n = self
                                .local_of(site, &stmts[i + 1..])
                                .unwrap_or_else(|| self.fresh());
                            let value = self.args(e);
                            self.make(site, n);
                            SorobanStmt::Let {
                                name: format!("var_{n}"),
                                mutable: false,
                                value,
                            }
                        }
                        None => SorobanStmt::Expr(self.expr(e)),
                    },
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    } => match self.makes(&value) {
                        Some(site) => {
                            let value = self.args(value);
                            match self.own_name(&name, mutable, site) {
                                Some(n) => {
                                    self.make(site, n);
                                    SorobanStmt::Let {
                                        name,
                                        mutable,
                                        value,
                                    }
                                }
                                None => {
                                    cov_mark::hit!(call_bound_under_a_fresh_name);
                                    let n = self.fresh();
                                    self.before.borrow_mut().push(SorobanStmt::Let {
                                        name: format!("var_{n}"),
                                        mutable: false,
                                        value,
                                    });
                                    self.make(site, n);
                                    SorobanStmt::Let {
                                        name,
                                        mutable,
                                        value: SorobanExpr::Local(n),
                                    }
                                }
                            }
                        }
                        None => {
                            let value = self.expr(value);
                            // The local the call was bound under at its
                            // statement ([`Self::local_of`]).
                            if matches!(value, SorobanExpr::Local(n) if name == format!("var_{n}"))
                            {
                                cov_mark::hit!(call_bound_under_its_locals_name);
                                continue;
                            }
                            SorobanStmt::Let {
                                name,
                                mutable,
                                value,
                            }
                        }
                    },
                    SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
                        target,
                        value: self.expr(value),
                    },
                    SorobanStmt::Return(v) => SorobanStmt::Return(v.map(|e| self.expr(e))),
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        let condition = self.expr(condition);
                        out.append(&mut self.before.borrow_mut());
                        SorobanStmt::If {
                            condition,
                            then_body: self.nested(then_body),
                            else_body: self.nested(else_body),
                        }
                    }
                    SorobanStmt::Match { scrutinee, arms } => {
                        let scrutinee = self.expr(scrutinee);
                        out.append(&mut self.before.borrow_mut());
                        SorobanStmt::Match {
                            scrutinee,
                            arms: arms
                                .into_iter()
                                .map(|a| MatchArm {
                                    pattern: a.pattern,
                                    body: self.nested(a.body),
                                })
                                .collect(),
                        }
                    }
                    SorobanStmt::Loop { body } => SorobanStmt::Loop {
                        body: self.nested(body),
                    },
                    SorobanStmt::Block(body) => SorobanStmt::Block(self.nested(body)),
                    SorobanStmt::For {
                        var,
                        start,
                        end,
                        step,
                        body,
                    } => {
                        let start = self.expr(start);
                        let end = self.expr(end);
                        out.append(&mut self.before.borrow_mut());
                        SorobanStmt::For {
                            var,
                            start,
                            end,
                            step,
                            body: self.nested(body),
                        }
                    }
                    s @ (SorobanStmt::Comment(_) | SorobanStmt::Break | SorobanStmt::Continue) => s,
                };
                out.append(&mut self.before.borrow_mut());
                out.push(s);
            }
            out
        }
    }
    Binder {
        copied,
        order: written_at,
        at: Cell::new(0),
        next: Cell::new(0),
        fresh: Cell::new(fresh),
        bound: RefCell::new(HashMap::new()),
        made: RefCell::new(HashSet::new()),
        before: RefCell::new(Vec::new()),
    }
    .block(stmts)
}

/// The untyped `invoke_contract` a statement directly holds.
fn stmt_invoke(stmt: &SorobanStmt) -> Option<&SorobanExpr> {
    match stmt {
        SorobanStmt::Expr(e)
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. } => matches!(
            e,
            SorobanExpr::InvokeContract {
                return_type: None,
                ..
            }
        )
        .then_some(e),
        _ => None,
    }
}

/// A contract call whose result the next statement checks to be a vector or a
/// map, bound where it is made and typed as that collection: `Vec<Val>`,
/// `Map<Val, Val>`, which the SDK checks the same way (issue #66: aqua's
/// `get_liquidity` result, read by index).
///
/// A call the lift numbered is written once by now ([`bind_call_sites`]), and
/// is typed where it stands.
///
/// The rest is for a call without a number, and only one the function makes
/// once. In the lift's own output each call the contract makes is a statement
/// (`Expr(call)`, or the `let` it is bound by), and any other occurrence is a
/// copy of a call's value; of which call, the copy does not say. With one such
/// statement every copy is its value, and reads the binding. With more, the
/// calls are left as they are, untyped: a type on one of them would make it a
/// call of its own for the passes that merge a call with its copies (PR #270
/// review).
///
/// A `let` right after the check with no check of its own is a copy too: the
/// checked value put in a local.
///
/// Runs first: a pass that inlines or drops a `let`, or merges a statement
/// into the next, leaves copies that are statements.
fn bind_collection_calls(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // Names no statement here has.
    const BASE: u32 = 1 << 22;
    let fresh = stmts
        .iter()
        .flat_map(bound_names)
        .filter_map(|name| name.strip_prefix("var_")?.parse::<u32>().ok())
        .filter(|k| *k >= BASE)
        .max()
        .map_or(BASE, |k| k + 1);
    let whole = stmts.clone();
    bind_collection_calls_in(stmts, &whole, &std::cell::Cell::new(fresh))
}

/// [`bind_collection_calls`] for a statement list of the function `whole`, as
/// the lift left it.
fn bind_collection_calls_in(
    stmts: Vec<SorobanStmt>,
    whole: &[SorobanStmt],
    fresh: &std::cell::Cell<u32>,
) -> Vec<SorobanStmt> {
    use crate::ir::correctness as c;
    let nested = |body: Vec<SorobanStmt>| bind_collection_calls_in(body, whole, fresh);
    let mut stmts: Vec<SorobanStmt> = stmts
        .into_iter()
        .map(|s| match s {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => SorobanStmt::If {
                condition,
                then_body: nested(then_body),
                else_body: nested(else_body),
            },
            SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|a| MatchArm {
                        pattern: a.pattern,
                        body: nested(a.body),
                    })
                    .collect(),
            },
            SorobanStmt::Loop { body } => SorobanStmt::Loop { body: nested(body) },
            SorobanStmt::Block(body) => SorobanStmt::Block(nested(body)),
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
                body: nested(body),
            },
            s => s,
        })
        .collect();
    let checked = |s: Option<&SorobanStmt>| match s.and_then(stmt_as_type_tag_husk) {
        Some(75) => Some("Vec<Val>"),
        Some(76) => Some("Map<Val, Val>"),
        _ => None,
    };
    let mut next = 0;
    while next + 1 < stmts.len() {
        let at = next;
        next += 1;
        let Some(ty) = checked(stmts.get(at + 1)) else {
            continue;
        };
        if stmt_invoke(&stmts[at]).is_none() {
            continue;
        }
        let (call, own) = match &stmts[at] {
            SorobanStmt::Expr(call) => (call.clone(), None),
            SorobanStmt::Let {
                name,
                mutable: false,
                value,
            } => (value.clone(), Some(name.clone())),
            _ => continue,
        };
        // A call the lift numbered is written once by now
        // ([`bind_call_sites`]): an equal call elsewhere is another call.
        if call_site(&call).is_some() {
            cov_mark::hit!(numbered_collection_call_typed);
            if let Some(rt) = stmt_invoke_return_type_mut(&mut stmts[at]) {
                *rt = Some(ty.to_string());
            }
            continue;
        }
        // The checked value put in a local.
        let copy = match stmts.get(at + 2) {
            Some(SorobanStmt::Let {
                name,
                mutable: false,
                value,
            }) if own.is_none() && *value == call && checked(stmts.get(at + 3)).is_none() => {
                Some(name.clone())
            }
            _ => None,
        };
        // The one call of its kind, with every copy after it.
        if statements_making(whole, &call) != 1 + usize::from(copy.is_some())
            || occurrences(whole, &call) != occurrences(&stmts[at..], &call)
        {
            cov_mark::hit!(collection_call_made_again_is_left);
            continue;
        }
        let mut rest = stmts.split_off(at + 1);
        // The lift's name for the value, unless a copy comes after the name
        // is bound to something else.
        let lifted = own.as_ref().or(copy.as_ref()).and_then(|name| {
            let n = name.strip_prefix("var_")?.parse::<u32>().ok()?;
            let after = &rest[1 + usize::from(copy.is_some())..];
            let again = after.iter().position(|s| bound_names(s).contains(name));
            again
                .is_none_or(|at| occurrences(&after[at..], &call) == 0)
                .then_some(n)
        });
        let n = lifted.unwrap_or_else(|| {
            fresh.set(fresh.get() + 1);
            fresh.get() - 1
        });
        match (lifted, own, &copy) {
            // The copy's `let` is the binding.
            (Some(_), None, Some(_)) => {
                cov_mark::hit!(checked_call_bound_by_its_let);
                rest.remove(1);
            }
            // Bound again later, the lift's name still reads this value up to
            // there.
            (None, Some(name), _) => {
                cov_mark::hit!(rebound_name_reads_the_binding);
                let alias = SorobanStmt::Let {
                    name,
                    mutable: false,
                    value: call.clone(),
                };
                rest.insert(1, alias);
            }
            _ => {}
        }
        let read = std::cell::Cell::new(false);
        let rest = c::map_exprs_in_stmts(rest, &|e| read_off(e, &call, n, &read));
        // A bare call nothing reads stays one. The copy's `let` taken above
        // is read by its name.
        let named =
            !matches!(stmts[at], SorobanStmt::Expr(_)) || (lifted.is_some() && copy.is_some());
        if read.get() || named {
            cov_mark::hit!(collection_call_bound);
            stmts[at] = SorobanStmt::Let {
                name: format!("var_{n}"),
                mutable: false,
                value: call,
            };
        }
        if let Some(rt) = stmt_invoke_return_type_mut(&mut stmts[at]) {
            *rt = Some(ty.to_string());
        }
        stmts.extend(rest);
    }
    stmts
}

/// `e` with each copy of `call` read off `var_{n}`; `read` is set if any was.
fn read_off(
    e: SorobanExpr,
    call: &SorobanExpr,
    n: u32,
    read: &std::cell::Cell<bool>,
) -> SorobanExpr {
    if e == *call {
        read.set(true);
        return SorobanExpr::Local(n);
    }
    crate::ir::correctness::map_subexprs(e, &|x| read_off(x, call, n, read))
}

/// How often `call` is written in `stmts`, at any depth.
fn occurrences(stmts: &[SorobanStmt], call: &SorobanExpr) -> usize {
    fn count(e: SorobanExpr, call: &SorobanExpr, n: &std::cell::Cell<usize>) -> SorobanExpr {
        if e == *call {
            n.set(n.get() + 1);
            return e;
        }
        crate::ir::correctness::map_subexprs(e, &|x| count(x, call, n))
    }
    let n = std::cell::Cell::new(0);
    crate::ir::correctness::map_exprs_in_stmts(stmts.to_vec(), &|e| count(e, call, &n));
    n.get()
}

/// The statements of `stmts`, at any depth, whose whole value is `call`: where
/// the lift's output makes it.
fn statements_making(stmts: &[SorobanStmt], call: &SorobanExpr) -> usize {
    let nested = |body: &[SorobanStmt]| statements_making(body, call);
    stmts
        .iter()
        .map(|s| match s {
            SorobanStmt::Expr(e)
            | SorobanStmt::Let { value: e, .. }
            | SorobanStmt::Assign { value: e, .. } => usize::from(e == call),
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => nested(then_body) + nested(else_body),
            SorobanStmt::Match { arms, .. } => arms.iter().map(|a| nested(&a.body)).sum(),
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => nested(body),
            _ => 0,
        })
        .sum()
}

/// The names `s` binds, at any depth.
fn bound_names(s: &SorobanStmt) -> Vec<String> {
    let nested = |b: &[SorobanStmt]| b.iter().flat_map(bound_names).collect::<Vec<_>>();
    match s {
        SorobanStmt::Let { name, .. } => vec![name.clone()],
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => [nested(then_body), nested(else_body)].concat(),
        SorobanStmt::Match { arms, .. } => arms.iter().flat_map(|a| nested(&a.body)).collect(),
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) | SorobanStmt::For { body, .. } => {
            nested(body)
        }
        _ => Vec::new(),
    }
}

/// The type tag of a bare-`panic!()` `UnknownVal <cmp> <type-tag>` husk statement.
fn stmt_as_type_tag_husk(stmt: &SorobanStmt) -> Option<i64> {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } if else_body.is_empty() && is_bare_panic_body(then_body) => {
            unknown_val_type_tag_assert_tag(condition)
        }
        _ => None,
    }
}

/// A mutable handle to the `return_type` of an `invoke_contract` directly held by
/// a statement (bare expression, `let`, or assignment), or `None`.
fn stmt_invoke_return_type_mut(stmt: &mut SorobanStmt) -> Option<&mut Option<String>> {
    let expr = match stmt {
        SorobanStmt::Expr(e)
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. } => e,
        _ => return None,
    };
    match expr {
        SorobanExpr::InvokeContract { return_type, .. }
        | SorobanExpr::TryInvokeContract { return_type, .. } => Some(return_type),
        _ => None,
    }
}

fn recover_invoke_return_types_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: recover_invoke_return_types(then_body),
            else_body: recover_invoke_return_types(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: recover_invoke_return_types(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: recover_invoke_return_types(body),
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
            body: recover_invoke_return_types(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(recover_invoke_return_types(body)),
        other => other,
    }
}

fn remove_val_tag_guards_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: remove_val_tag_guards(then_body),
            else_body: remove_val_tag_guards(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: remove_val_tag_guards(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: remove_val_tag_guards(body),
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
            body: remove_val_tag_guards(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(remove_val_tag_guards(body)),
        other => other,
    }
}

/// Name → Val tag map for a function's uniquely-tagged parameters.
type TagMap<'a> = std::collections::HashMap<&'a str, &'static str>;

/// The single Val tag a type can carry, when it has exactly one. `Address`/`Vec`/
/// `Map`/`Bytes`/`String` are always *objects*, and `u32`/`i32` always *small* —
/// so a value of that type has a statically-known tag and the SDK's inlined
/// `try_from_val` tag check against it is a tautology. Types with both a small
/// and an object representation (`Symbol`, `u64`/`i128`/…) — and value-dependent
/// `bool` — return `None`: their tag is not fixed, so the check is genuine.
fn unique_val_tag(td: &stellar_xdr::ScSpecTypeDef) -> Option<&'static str> {
    use stellar_xdr::ScSpecTypeDef as T;
    Some(match td {
        T::Address => "AddressObject",
        T::Vec(_) => "VecObject",
        T::Map(_) => "MapObject",
        T::Bytes | T::BytesN(_) => "BytesObject",
        T::String => "StringObject",
        T::U32 => "U32Val",
        T::I32 => "I32Val",
        _ => return None,
    })
}

/// Fold a *tautological* SDK type-tag guard to its constant truth value.
///
/// `<param>.get_tag() == Tag::<T>` (and the `!=` form) where `<param>`'s declared
/// type uniquely determines tag `T` (see [`unique_val_tag`]) is provably true: a
/// value of type `Address` is *always* a Val with tag `AddressObject`, a `Vec`
/// always `VecObject`, a `u32` always `U32Val` — a Val-encoding invariant, and the
/// host guarantees a parameter matches its spec type. The check is the SDK's
/// inlined `try_from_val` assertion, redundant once the operand is recovered as
/// the concrete type. Fold `==` to `true` / `!=` to `false`; the constant-`if`
/// folding in [`optimize_stmts`] then drops the guard (`if true { body }` →
/// `body`, `if false { panic }` → removed), clearing the `Val::get_tag()` / `Tag`
/// references (E0599/E0433) that the public `soroban_sdk` surface doesn't expose.
///
/// Only `Param` operands are matched (the genuine parameter — this runs before
/// name propagation, so the lifter's `ValTag(Param(_))` is intact) and only when
/// the param's tag is unique; every other tag check is left untouched.
pub fn fold_tautological_tag_guards(
    stmts: Vec<SorobanStmt>,
    params: &[crate::ir::high_level_ir::FnParam],
) -> Vec<SorobanStmt> {
    let tags: TagMap = params
        .iter()
        .filter_map(|p| unique_val_tag(&p.type_def).map(|t| (p.name.as_str(), t)))
        .collect();
    if tags.is_empty() {
        return stmts;
    }
    stmts
        .into_iter()
        .map(|s| fold_tag_guards_stmt(s, &tags))
        .collect()
}

fn fold_tag_guards_stmt(stmt: SorobanStmt, tags: &TagMap) -> SorobanStmt {
    let body = |b: Vec<SorobanStmt>| {
        b.into_iter()
            .map(|s| fold_tag_guards_stmt(s, tags))
            .collect()
    };
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition: fold_tag_guards_expr(condition, tags),
            then_body: body(then_body),
            else_body: body(else_body),
        },
        SorobanStmt::Expr(e) => SorobanStmt::Expr(fold_tag_guards_expr(e, tags)),
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => SorobanStmt::Let {
            name,
            mutable,
            value: fold_tag_guards_expr(value, tags),
        },
        SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
            target,
            value: fold_tag_guards_expr(value, tags),
        },
        SorobanStmt::Return(Some(e)) => SorobanStmt::Return(Some(fold_tag_guards_expr(e, tags))),
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee: fold_tag_guards_expr(scrutinee, tags),
            arms: arms
                .into_iter()
                .map(|a| MatchArm {
                    pattern: a.pattern,
                    body: body(a.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body: b } => SorobanStmt::Loop { body: body(b) },
        SorobanStmt::For {
            var,
            start,
            end,
            step,
            body: b,
        } => SorobanStmt::For {
            var,
            start,
            end,
            step,
            body: body(b),
        },
        SorobanStmt::Block(b) => SorobanStmt::Block(body(b)),
        other => other,
    }
}

/// Rewrite a boolean expression, folding a tautological `ValTag == ValTagName`
/// comparison to a constant. Recurses through the boolean structure
/// (`&&`/`||`/`!`) so a tag check nested in a compound condition is reached.
fn fold_tag_guards_expr(expr: SorobanExpr, tags: &TagMap) -> SorobanExpr {
    match expr {
        SorobanExpr::Eq(a, b) => {
            let a = fold_tag_guards_expr(*a, tags);
            let b = fold_tag_guards_expr(*b, tags);
            if tag_check_is_tautology(&a, &b, tags) {
                return SorobanExpr::BoolLiteral(true);
            }
            SorobanExpr::Eq(Box::new(a), Box::new(b))
        }
        SorobanExpr::Ne(a, b) => {
            let a = fold_tag_guards_expr(*a, tags);
            let b = fold_tag_guards_expr(*b, tags);
            if tag_check_is_tautology(&a, &b, tags) {
                return SorobanExpr::BoolLiteral(false);
            }
            SorobanExpr::Ne(Box::new(a), Box::new(b))
        }
        SorobanExpr::Not(inner) => SorobanExpr::Not(Box::new(fold_tag_guards_expr(*inner, tags))),
        SorobanExpr::And(a, b) => SorobanExpr::And(
            Box::new(fold_tag_guards_expr(*a, tags)),
            Box::new(fold_tag_guards_expr(*b, tags)),
        ),
        SorobanExpr::Or(a, b) => SorobanExpr::Or(
            Box::new(fold_tag_guards_expr(*a, tags)),
            Box::new(fold_tag_guards_expr(*b, tags)),
        ),
        other => other,
    }
}

/// True when `a`/`b` compare `<param>.get_tag()` against `Tag::<T>` where the
/// param's type uniquely carries tag `T` — i.e. the equality is always true.
fn tag_check_is_tautology(a: &SorobanExpr, b: &SorobanExpr, tags: &TagMap) -> bool {
    let (operand, name) = match (a, b) {
        (SorobanExpr::ValTag(x), SorobanExpr::ValTagName(t))
        | (SorobanExpr::ValTagName(t), SorobanExpr::ValTag(x)) => (x.as_ref(), t.as_str()),
        _ => return false,
    };
    // Only the genuine parameter — not a reassignable local that may shadow it.
    let SorobanExpr::Param(p) = operand else {
        return false;
    };
    tags.get(p.as_str()).is_some_and(|t| *t == name)
}

/// Drop SDK Val-decode dispatch husks left behind in **void** functions.
///
/// Inlining a non-void decoder (e.g. a `Symbol`→index ladder) into a void caller
/// leaves `if <lost-tag-check> { return <int> }` fragments. In a void function the
/// value-return is invalid, so codegen drops it — the guard renders as
/// `if todo!() == 1114112 {}` (1114112 = `0x110000`, the scval `Symbol` tag). When
/// the condition is itself an `UnknownVal` (the lifter lost the decoded tag, so the
/// branch is unrepresentable — it would `todo!()`-panic if reached) the whole guard
/// is a pure artifact; remove it so it does not surface as a stray `todo!()`.
///
/// The CALLER must gate on void return type (`func.return_type.is_none()`). Within
/// that, this fires only when ALL hold: the `then` body is exactly one value-return
/// (`Return(Some(_))`), there is no `else`, and the condition contains an
/// `UnknownVal`. A legitimate void early-return is `Return(None)`; a real guard has
/// a representable condition — neither matches, so genuine control flow is kept.
pub fn drop_void_unknown_value_return_guards(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .filter_map(|stmt| match stmt {
            SorobanStmt::If {
                ref condition,
                ref then_body,
                ref else_body,
            } if else_body.is_empty()
                && matches!(then_body.as_slice(), [SorobanStmt::Return(Some(_))])
                && expr_contains(condition, &SorobanExpr::UnknownVal) =>
            {
                cov_mark::hit!(void_unknown_return_guard_dropped);
                None
            }
            other => Some(drop_void_unknown_value_return_guards_nested(other)),
        })
        .collect()
}

fn drop_void_unknown_value_return_guards_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: drop_void_unknown_value_return_guards(then_body),
            else_body: drop_void_unknown_value_return_guards(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: drop_void_unknown_value_return_guards(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: drop_void_unknown_value_return_guards(body),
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
            body: drop_void_unknown_value_return_guards(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(drop_void_unknown_value_return_guards(body)),
        other => other,
    }
}

/// Fold constant expressions
fn fold_constants(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts.into_iter().map(fold_stmt).collect()
}

fn fold_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => SorobanStmt::Let {
            name,
            mutable,
            value: fold_expr(value),
        },
        SorobanStmt::Return(Some(expr)) => SorobanStmt::Return(Some(fold_expr(expr))),
        SorobanStmt::Expr(expr) => SorobanStmt::Expr(fold_expr(expr)),
        // `if has(k) { get(k).unwrap(); } else { panic!() }` is the read,
        // which panics itself when the key is missing.
        SorobanStmt::If {
            condition: SorobanExpr::StorageHas { storage_type, key },
            then_body,
            else_body,
        } if matches!(
            else_body.as_slice(),
            [SorobanStmt::Expr(SorobanExpr::Panic)]
        ) && matches!(then_body.as_slice(),
                [SorobanStmt::Expr(SorobanExpr::StorageGet {
                    storage_type: st,
                    key: k,
                    unwrap: true,
                    on_missing: None,
                })] if *st == storage_type && *k == key) =>
        {
            cov_mark::hit!(has_guarded_read_is_the_read);
            then_body.into_iter().next().expect("one statement")
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition: {
                // A test is taken where its value is not zero, so one of two
                // integer constants picked by a `bool` is a test of that
                // `bool`: `if (c ? 1 : 0)` is `if c`.
                truth_value_of_a_test(fold_expr(condition), false)
            },
            then_body: fold_constants(then_body),
            else_body: fold_constants(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee: fold_expr(scrutinee),
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: fold_constants(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: fold_constants(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(fold_constants(stmts)),
        SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
            target,
            value: fold_expr(value),
        },
        other => other,
    }
}

/// True for an integer comparison (`<`, `<=`, `>`, `>=`, `==`, `!=`). When such a
/// bool appears as an operand of integer `+`/`-`, it is a carry/borrow bit from a
/// two-i64-limb i128 add/subtract leaking into the recomposed 128-bit value — the
/// SDK's soft-arith lowering. It can never legitimately be added to an integer.
fn is_carry_borrow_flag(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::Lt(..)
            | SorobanExpr::Le(..)
            | SorobanExpr::Gt(..)
            | SorobanExpr::Ge(..)
            | SorobanExpr::Eq(..)
            | SorobanExpr::Ne(..)
    )
}

/// The high half of `C - x` on an `i128` `x` and a constant `C` below 2^64:
/// `0 - (hi + (lo > C))`, both halves of `x` rendered as `x`. That is `C - x`;
/// with the borrow dropped it read `-x` (issue #66: blend-backstop caps its
/// backfilled emissions at `100000000000000 - emitted`).
fn constant_minus_high_half(a: &SorobanExpr, b: &SorobanExpr) -> Option<SorobanExpr> {
    let SorobanExpr::Add(x, y) = b else {
        return None;
    };
    if !is_zero_literal(a) {
        return None;
    }
    let (hi, flag) = if is_carry_borrow_flag(y) {
        (x, y)
    } else {
        (y, x)
    };
    let SorobanExpr::Gt(lo, c) = flag.as_ref() else {
        return None;
    };
    let positive = match c.as_ref() {
        SorobanExpr::I64Literal(c) => *c > 0,
        SorobanExpr::U64Literal(c) => *c > 0,
        _ => false,
    };
    (positive && lo == hi && !hi.is_never_rooted()).then(|| {
        cov_mark::hit!(constant_minus_high_half);
        SorobanExpr::Sub(c.clone(), hi.clone())
    })
}

/// Decode a raw-`Val` length ORDER comparison. Every `*_len` host function
/// returns a `U32Val` — `(len << 32) | 4` — and the SDK's inlined checks
/// compare it without decoding: `len_val < (N << 32)`. The lifter models the
/// host call as the u32 `.len()`, but the constant kept its Val-space bits
/// (`x.len() < 4294967296`, an out-of-range literal for `u32`; issue #80).
///
/// A `.len()` is a `u32`, so a comparison against a constant above
/// `u32::MAX` whose low 32 bits are zero can only be that raw form. Only
/// `<` and `>=` decode here: for those two the answer is `len </>= N`
/// whether or not the tag bits were masked off first. `==` / `!=` are NOT
/// decoded here — unmasked they are constant (the tag bits never match), so
/// they decode only in the lifter, where the mask is proven
/// (`decode_masked_len_compare`). `<=` / `>` differ by one between the two
/// readings and are left untouched.
fn decode_raw_val_len_compare(expr: SorobanExpr) -> SorobanExpr {
    fn is_len(e: &SorobanExpr) -> bool {
        matches!(e, SorobanExpr::MethodCall { method, args, .. } if method == "len" && args.is_empty())
    }
    fn decoded(e: &SorobanExpr) -> Option<SorobanExpr> {
        let k = match e {
            SorobanExpr::I64Literal(k) => *k as u64,
            SorobanExpr::U64Literal(k) => *k,
            _ => return None,
        };
        (k > u32::MAX as u64 && k & 0xFFFF_FFFF == 0)
            .then_some(SorobanExpr::I64Literal((k >> 32) as i64))
    }
    match expr {
        SorobanExpr::Lt(a, b) if is_len(&a) => match decoded(&b) {
            Some(n) => SorobanExpr::Lt(a, Box::new(n)),
            None => SorobanExpr::Lt(a, b),
        },
        SorobanExpr::Ge(a, b) if is_len(&a) => match decoded(&b) {
            Some(n) => SorobanExpr::Ge(a, Box::new(n)),
            None => SorobanExpr::Ge(a, b),
        },
        other => other,
    }
}

/// An `if`'s test with every integer picked by a `bool` in it read as that
/// `bool`: the test itself, and through `!`, `&&` and `||` (PR #308
/// review: `if !(if a < b { 1 } else { 0 })` did not compile either).
///
/// The test as a whole, and the operand of a `!`, is taken where it is not
/// zero, so any two constants do. An operand of `&&` / `||` may have been
/// a bitwise operation on integers, which is the logical one only on 0 and
/// 1: there (`bits`) the constants must be those two.
fn truth_value_of_a_test(test: SorobanExpr, bits: bool) -> SorobanExpr {
    let both = |a: Box<SorobanExpr>, b: Box<SorobanExpr>| {
        (
            Box::new(truth_value_of_a_test(*a, true)),
            Box::new(truth_value_of_a_test(*b, true)),
        )
    };
    match test {
        SorobanExpr::Not(inner) => {
            let before = inner.clone();
            let inner = truth_value_of_a_test(*inner, bits);
            if inner == *before {
                SorobanExpr::Not(before)
            } else {
                fold_expr(SorobanExpr::Not(Box::new(inner)))
            }
        }
        SorobanExpr::And(a, b) => {
            let (a, b) = both(a, b);
            SorobanExpr::And(a, b)
        }
        SorobanExpr::Or(a, b) => {
            let (a, b) = both(a, b);
            SorobanExpr::Or(a, b)
        }
        SorobanExpr::Select {
            ref then_val,
            ref else_val,
            ..
        } if bits
            && !matches!(
                (&**then_val, &**else_val),
                (
                    SorobanExpr::I32Literal(0 | 1),
                    SorobanExpr::I32Literal(0 | 1)
                )
            ) =>
        {
            test
        }
        test => match fold_select_const_compare(&test, &SorobanExpr::I32Literal(0), false) {
            Some(truth) => {
                cov_mark::hit!(select_of_constants_as_a_test_folded);
                truth
            }
            None => test,
        },
    }
}

/// `(c ? K1 : K2) == K` / `!= K` for three integer constants with `K1 != K2`:
/// the compare is `c` when `K` is the arm `c` picks, `!c` when it is the other
/// arm, and a constant when it is neither. `c` must be a `bool` so it can
/// stand as the result. A status code picked by a check and then compared
/// with one of its two values reads back as the check itself.
fn fold_select_const_compare(
    lhs: &SorobanExpr,
    rhs: &SorobanExpr,
    equal: bool,
) -> Option<SorobanExpr> {
    fn int(e: &SorobanExpr) -> Option<i128> {
        match e {
            SorobanExpr::I32Literal(v) => Some(i128::from(*v)),
            SorobanExpr::U32Literal(v) => Some(i128::from(*v)),
            SorobanExpr::I64Literal(v) => Some(i128::from(*v)),
            SorobanExpr::U64Literal(v) => Some(i128::from(*v)),
            _ => None,
        }
    }
    let (cond, then_val, else_val, k) = match (lhs, rhs) {
        (
            SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            },
            k,
        )
        | (
            k,
            SorobanExpr::Select {
                cond,
                then_val,
                else_val,
            },
        ) => (cond, then_val, else_val, k),
        _ => return None,
    };
    let (k1, k2, k) = (int(then_val)?, int(else_val)?, int(k)?);
    if k1 == k2 || !is_bool_typed(cond) {
        return None;
    }
    Some(if k != k1 && k != k2 {
        SorobanExpr::BoolLiteral(!equal)
    } else if (k == k1) == equal {
        (**cond).clone()
    } else {
        fold_expr(SorobanExpr::Not(cond.clone()))
    })
}

/// Constant/boolean-fold one expression (`bool == 1` → `bool`, …) — for
/// lifter code that builds a condition outside the statement-level passes.
/// `S { a: v.a, b: v.b }` → `v` when `v` provably holds an `S` (issue #73:
/// lightecho pushes the price it read; band returns the config it read).
///
/// The proof is the binding: every `let v = …` of the name is a storage read
/// typed `S` (`get::<_, S>(&k).unwrap()` for `v`, `get::<_, S>(&k)` for
/// `v.unwrap()`). A struct literal of `S` lists every field of `S`, so the
/// fields cover the value. Anything else (an untyped or differently typed
/// binding, a parameter, a name bound twice with different types) stays a
/// literal: the field names alone do not prove the source is an `S`.
pub fn fold_struct_rebuilds(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::HashMap;
    let mut types: HashMap<String, Option<(String, bool)>> = HashMap::new();
    collect_typed_get_bindings(&stmts, &mut types);
    let types: HashMap<String, (String, bool)> = types
        .into_iter()
        .filter_map(|(n, t)| t.map(|t| (n, t)))
        .collect();
    if types.is_empty() {
        return stmts;
    }
    super::correctness::map_exprs_in_stmts(stmts, &|e| fold_struct_rebuild_expr(e, &types))
}

/// Record, per `let` name, the `(type, unwrapped)` of a typed storage read it
/// is bound to; `None` once any binding of the name is something else.
fn collect_typed_get_bindings(
    stmts: &[SorobanStmt],
    out: &mut std::collections::HashMap<String, Option<(String, bool)>>,
) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, value, .. } => {
                let typed = match value {
                    SorobanExpr::CastAs { value, target_type } => match &**value {
                        SorobanExpr::StorageGet {
                            unwrap,
                            on_missing: None,
                            ..
                        } => Some((target_type.clone(), *unwrap)),
                        _ => None,
                    },
                    _ => None,
                };
                let entry = out.entry(name.clone()).or_insert_with(|| typed.clone());
                if *entry != typed {
                    *entry = None;
                }
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_typed_get_bindings(then_body, out);
                collect_typed_get_bindings(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    collect_typed_get_bindings(&a.body, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_typed_get_bindings(body, out)
            }
            SorobanStmt::For { var, body, .. } => {
                out.insert(var.clone(), None);
                collect_typed_get_bindings(body, out);
            }
            _ => {}
        }
    }
}

fn fold_struct_rebuild_expr(
    expr: SorobanExpr,
    types: &std::collections::HashMap<String, (String, bool)>,
) -> SorobanExpr {
    let expr = super::correctness::map_subexprs(expr, &|e| fold_struct_rebuild_expr(e, types));
    match expr {
        SorobanExpr::StructConstruct { type_name, fields } => {
            match struct_rebuilt_from(&type_name, &fields, types) {
                Some(v) => v,
                None => SorobanExpr::StructConstruct { type_name, fields },
            }
        }
        other => other,
    }
}

/// The value `v` when every field `f` of a struct literal of `type_name` is
/// `v.f` (through a `ValConvert`) and `v`'s binding is a read typed
/// `type_name` (see [`fold_struct_rebuilds`]).
fn struct_rebuilt_from(
    type_name: &str,
    fields: &[(String, SorobanExpr)],
    types: &std::collections::HashMap<String, (String, bool)>,
) -> Option<SorobanExpr> {
    let mut source: Option<&SorobanExpr> = None;
    for (name, e) in fields {
        let e = match e {
            SorobanExpr::ValConvert { value, .. } => value,
            other => other,
        };
        let SorobanExpr::FieldAccess { object, field } = e else {
            return None;
        };
        if field != name || source.is_some_and(|s| s != &**object) {
            return None;
        }
        source = Some(object);
    }
    let v = source?;
    let name = |e: &SorobanExpr| match e {
        SorobanExpr::Local(i) => Some(format!("var_{i}")),
        SorobanExpr::NamedLocal(n) => Some(n.clone()),
        _ => None,
    };
    let (binding, unwrapped) = match v {
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } if method == "unwrap" && args.is_empty() => (name(object)?, false),
        other => (name(other)?, true),
    };
    let (ty, is_unwrapped) = types.get(&binding)?;
    (ty == type_name && *is_unwrapped == unwrapped).then(|| v.clone())
}

pub(crate) fn fold_expr_standalone(expr: SorobanExpr) -> SorobanExpr {
    fold_expr(expr)
}

fn fold_expr(expr: SorobanExpr) -> SorobanExpr {
    let expr = decode_raw_val_len_compare(expr);
    match expr {
        // A value chosen by a condition (a wasm `select`): a condition that
        // folds to a constant picks its arm.
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            let cond = fold_expr(*cond);
            let then_val = fold_expr(*then_val);
            let else_val = fold_expr(*else_val);
            match &cond {
                SorobanExpr::BoolLiteral(true) => then_val,
                SorobanExpr::BoolLiteral(false) => else_val,
                _ => SorobanExpr::Select {
                    cond: Box::new(cond),
                    then_val: Box::new(then_val),
                    else_val: Box::new(else_val),
                },
            }
        }
        SorobanExpr::Add(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U64Literal(x), SorobanExpr::U64Literal(y)) => {
                    SorobanExpr::U64Literal(x.wrapping_add(*y))
                }
                (SorobanExpr::I64Literal(x), SorobanExpr::I64Literal(y)) => {
                    SorobanExpr::I64Literal(x.wrapping_add(*y))
                }
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) => {
                    SorobanExpr::U32Literal(x.wrapping_add(*y))
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) => {
                    SorobanExpr::I32Literal(x.wrapping_add(*y))
                }
                // Algebraic identity: x + 0 → x, 0 + x → x
                _ if is_zero_literal(&b) => a,
                _ if is_zero_literal(&a) => b,
                // Drop a leaked carry flag: `x + (lo < other)` is the carry bit of a
                // two-limb i128 add bleeding into the recomposed value. Adding a bool
                // to an integer never type-checks, so the comparison is always a
                // soft-arith artifact — recover the clean `x`. Require the other
                // operand to be a non-comparison so the `(a > b) - (a < b)` ordering
                // idiom (both operands comparisons) is left for its own recognizer.
                _ if is_carry_borrow_flag(&b) && !is_carry_borrow_flag(&a) => a,
                _ if is_carry_borrow_flag(&a) && !is_carry_borrow_flag(&b) => b,
                // `x + (-k)` → `x - k` (descending counters lift as adds of a
                // negative constant; the `+ -k` form needs `Neg` and fails on
                // unsigned bindings — issue #38 t21). `MIN` has no positive
                // negation and stays as-is.
                (_, SorobanExpr::I32Literal(n)) if *n < 0 && *n != i32::MIN => {
                    SorobanExpr::Sub(Box::new(a), Box::new(SorobanExpr::I32Literal(-n)))
                }
                (_, SorobanExpr::I64Literal(n)) if *n < 0 && *n != i64::MIN => {
                    SorobanExpr::Sub(Box::new(a), Box::new(SorobanExpr::I64Literal(-n)))
                }
                _ => SorobanExpr::Add(Box::new(a), Box::new(b)),
            }
        }
        SorobanExpr::Sub(a, b) => {
            // Before the flag is dropped from the sum below.
            if let Some(e) = constant_minus_high_half(&a, &b) {
                return fold_expr(e);
            }
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U64Literal(x), SorobanExpr::U64Literal(y)) => {
                    SorobanExpr::U64Literal(x.wrapping_sub(*y))
                }
                (SorobanExpr::I64Literal(x), SorobanExpr::I64Literal(y)) => {
                    SorobanExpr::I64Literal(x.wrapping_sub(*y))
                }
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) => {
                    SorobanExpr::U32Literal(x.wrapping_sub(*y))
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) => {
                    SorobanExpr::I32Literal(x.wrapping_sub(*y))
                }
                // Algebraic identity: x - 0 → x
                _ if is_zero_literal(&b) => a,
                // Drop a leaked borrow flag: `x - (lo < other)` is the borrow bit of a
                // two-limb i128 subtraction bleeding into the recomposed value (same
                // rationale as the carry case in `Add`). The non-comparison guard on
                // `a` preserves the `(a > b) - (a < b)` ordering idiom.
                _ if is_carry_borrow_flag(&b) && !is_carry_borrow_flag(&a) => a,
                _ => SorobanExpr::Sub(Box::new(a), Box::new(b)),
            }
        }
        SorobanExpr::Mul(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U64Literal(x), SorobanExpr::U64Literal(y)) => {
                    SorobanExpr::U64Literal(x.wrapping_mul(*y))
                }
                (SorobanExpr::I64Literal(x), SorobanExpr::I64Literal(y)) => {
                    SorobanExpr::I64Literal(x.wrapping_mul(*y))
                }
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) => {
                    SorobanExpr::U32Literal(x.wrapping_mul(*y))
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) => {
                    SorobanExpr::I32Literal(x.wrapping_mul(*y))
                }
                // Algebraic identities: x * 1 → x, 1 * x → x
                _ if is_one_literal(&b) => a,
                _ if is_one_literal(&a) => b,
                // x * 0 → 0, 0 * x → 0
                _ if is_zero_literal(&b) => b,
                _ if is_zero_literal(&a) => a,
                _ => SorobanExpr::Mul(Box::new(a), Box::new(b)),
            }
        }
        // Shl: recurse and const-fold with WRAPPING semantics (that is the
        // variant's contract — it renders the WASM `shl`). `x << 0 → x`.
        // Deliberately NO `x << k == 0 → x == 0` style algebra: shl wraps,
        // so a non-zero x can shift to zero.
        SorobanExpr::Shl(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) if *y < 32 => {
                    SorobanExpr::U32Literal(x.wrapping_shl(*y))
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) if (0..32).contains(y) => {
                    SorobanExpr::I32Literal(x.wrapping_shl(*y as u32))
                }
                _ if is_zero_literal(&b) => a,
                _ => SorobanExpr::Shl(Box::new(a), Box::new(b)),
            }
        }
        // Div: recurse into sub-expressions and apply algebraic identities
        SorobanExpr::Div(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U64Literal(x), SorobanExpr::U64Literal(y)) if *y != 0 => {
                    SorobanExpr::U64Literal(x / y)
                }
                (SorobanExpr::I64Literal(x), SorobanExpr::I64Literal(y)) if *y != 0 => {
                    SorobanExpr::I64Literal(x.wrapping_div(*y))
                }
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) if *y != 0 => {
                    SorobanExpr::U32Literal(x / y)
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) if *y != 0 => {
                    SorobanExpr::I32Literal(x.wrapping_div(*y))
                }
                // x / 1 → x
                _ if is_one_literal(&b) => a,
                _ => SorobanExpr::Div(Box::new(a), Box::new(b)),
            }
        }
        // Rem: recurse into sub-expressions and fold constants
        SorobanExpr::Rem(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                (SorobanExpr::U64Literal(x), SorobanExpr::U64Literal(y)) if *y != 0 => {
                    SorobanExpr::U64Literal(x % y)
                }
                (SorobanExpr::I64Literal(x), SorobanExpr::I64Literal(y)) if *y != 0 => {
                    SorobanExpr::I64Literal(x.wrapping_rem(*y))
                }
                (SorobanExpr::U32Literal(x), SorobanExpr::U32Literal(y)) if *y != 0 => {
                    SorobanExpr::U32Literal(x % y)
                }
                (SorobanExpr::I32Literal(x), SorobanExpr::I32Literal(y)) if *y != 0 => {
                    SorobanExpr::I32Literal(x.wrapping_rem(*y))
                }
                // x % 1 → 0 (use divisor's type for the zero)
                _ if is_one_literal(&b) => match &b {
                    SorobanExpr::U64Literal(_) => SorobanExpr::U64Literal(0),
                    SorobanExpr::I64Literal(_) => SorobanExpr::I64Literal(0),
                    SorobanExpr::U32Literal(_) => SorobanExpr::U32Literal(0),
                    SorobanExpr::I32Literal(_) => SorobanExpr::I32Literal(0),
                    _ => unreachable!("is_one_literal matched but no type found"),
                },
                _ => SorobanExpr::Rem(Box::new(a), Box::new(b)),
            }
        }
        // And/Or: recurse and apply short-circuit identities
        SorobanExpr::And(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                // true && x → x, x && true → x
                (SorobanExpr::BoolLiteral(true), _) => b,
                (_, SorobanExpr::BoolLiteral(true)) => a,
                // false && x → false, x && false → false
                (SorobanExpr::BoolLiteral(false), _) | (_, SorobanExpr::BoolLiteral(false)) => {
                    SorobanExpr::BoolLiteral(false)
                }
                _ if a == b => a, // a && a → a
                _ => SorobanExpr::And(Box::new(a), Box::new(b)),
            }
        }
        SorobanExpr::Or(a, b) => {
            let a = fold_expr(*a);
            let b = fold_expr(*b);
            match (&a, &b) {
                // false || x → x, x || false → x
                (SorobanExpr::BoolLiteral(false), _) => b,
                (_, SorobanExpr::BoolLiteral(false)) => a,
                // true || x → true, x || true → true
                (SorobanExpr::BoolLiteral(true), _) | (_, SorobanExpr::BoolLiteral(true)) => {
                    SorobanExpr::BoolLiteral(true)
                }
                _ if a == b => a, // a || a → a
                _ => SorobanExpr::Or(Box::new(a), Box::new(b)),
            }
        }
        // Not(comparison) → negated comparison (boolean identity).
        // Critical for br_if patterns where the condition is the exit guard (NOT the body guard).
        // Re-fold the result since the negated comparison may now be constant-foldable.
        SorobanExpr::Not(inner) => match fold_expr(*inner) {
            SorobanExpr::Not(inner2) => *inner2, // !!x → x
            // !true → false, !false → true.
            // Safe now that collapse_trivial_loops runs first and removes
            // `loop { continue; }` dead validation artifacts.
            SorobanExpr::BoolLiteral(v) => SorobanExpr::BoolLiteral(!v),
            SorobanExpr::Lt(a, b) => fold_expr(SorobanExpr::Ge(a, b)),
            SorobanExpr::Ge(a, b) => fold_expr(SorobanExpr::Lt(a, b)),
            SorobanExpr::Gt(a, b) => fold_expr(SorobanExpr::Le(a, b)),
            SorobanExpr::Le(a, b) => fold_expr(SorobanExpr::Gt(a, b)),
            SorobanExpr::Eq(a, b) => fold_expr(SorobanExpr::Ne(a, b)),
            SorobanExpr::Ne(a, b) => fold_expr(SorobanExpr::Eq(a, b)),
            // !o.is_some() → o.is_none(), and back.
            SorobanExpr::MethodCall {
                object,
                method,
                args,
            } if args.is_empty() && (method == "is_some" || method == "is_none") => {
                SorobanExpr::MethodCall {
                    object,
                    method: if method == "is_some" {
                        "is_none"
                    } else {
                        "is_some"
                    }
                    .to_string(),
                    args,
                }
            }
            other => SorobanExpr::Not(Box::new(other)),
        },

        // obj_cmp(a, b) comparison_with_constant → direct comparison a op b.
        // obj_cmp returns: -1 if a < b, 0 if a == b, 1 if a > b.
        SorobanExpr::Eq(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some(folded) = fold_select_const_compare(&lhs, &rhs, true) {
                return folded;
            }
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(-1) => SorobanExpr::Lt(a, b), // == -1 → a < b
                    Some(0) => SorobanExpr::Eq(a, b),  // == 0  → a == b
                    Some(1) => SorobanExpr::Gt(a, b),  // == 1  → a > b
                    _ => SorobanExpr::Eq(Box::new(lhs), Box::new(rhs)),
                };
            }
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Eq(a, b);
            }
            // bool_expr == 1 → bool_expr;  bool_expr == 0 → !bool_expr
            if is_bool_typed(&lhs) {
                if is_one_expr(&rhs) {
                    return lhs;
                }
                if is_zero_expr(&rhs) {
                    return SorobanExpr::Not(Box::new(lhs));
                }
            }
            // expr == true → expr;  expr == false → !expr
            if matches!(rhs, SorobanExpr::BoolLiteral(true)) {
                return lhs;
            }
            if matches!(rhs, SorobanExpr::BoolLiteral(false)) {
                return fold_expr(SorobanExpr::Not(Box::new(lhs)));
            }
            if matches!(lhs, SorobanExpr::BoolLiteral(true)) {
                return rhs;
            }
            if matches!(lhs, SorobanExpr::BoolLiteral(false)) {
                return fold_expr(SorobanExpr::Not(Box::new(rhs)));
            }
            // x * c == 0 → x == 0 (c is non-zero constant)
            if is_zero_literal(&rhs)
                && let Some(x) = extract_mul_nonzero(&lhs)
            {
                return SorobanExpr::Eq(Box::new(x.clone()), Box::new(rhs));
            }
            if is_zero_literal(&lhs)
                && let Some(x) = extract_mul_nonzero(&rhs)
            {
                return SorobanExpr::Eq(Box::new(lhs), Box::new(x.clone()));
            }
            // Constant comparison: Eq(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a == b) {
                return result;
            }
            // Tautology: a == a → true (SorobanExpr derives PartialEq).
            // Not for an operand with a hole in it: two `todo!()`s are two
            // values the lift lost, not one.
            if lhs == rhs && !compare_has_hole(&lhs) {
                return SorobanExpr::BoolLiteral(true);
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Eq(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Eq(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Eq(Box::new(lhs), Box::new(rhs))
        }
        SorobanExpr::Ne(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some(folded) = fold_select_const_compare(&lhs, &rhs, false) {
                return folded;
            }
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(-1) => SorobanExpr::Ge(a, b), // != -1 → a >= b
                    Some(0) => SorobanExpr::Ne(a, b),  // != 0  → a != b
                    Some(1) => SorobanExpr::Le(a, b),  // != 1  → a <= b
                    _ => SorobanExpr::Ne(Box::new(lhs), Box::new(rhs)),
                };
            }
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Ne(a, b);
            }
            // bool_expr != 0 → bool_expr;  bool_expr != 1 → !bool_expr
            if is_bool_typed(&lhs) {
                if is_zero_expr(&rhs) {
                    return lhs;
                }
                if is_one_expr(&rhs) {
                    return SorobanExpr::Not(Box::new(lhs));
                }
            }
            // expr != false → expr;  expr != true → !expr
            if matches!(rhs, SorobanExpr::BoolLiteral(false)) {
                return lhs;
            }
            if matches!(rhs, SorobanExpr::BoolLiteral(true)) {
                return fold_expr(SorobanExpr::Not(Box::new(lhs)));
            }
            if matches!(lhs, SorobanExpr::BoolLiteral(false)) {
                return rhs;
            }
            if matches!(lhs, SorobanExpr::BoolLiteral(true)) {
                return fold_expr(SorobanExpr::Not(Box::new(rhs)));
            }
            // x * c != 0 → x != 0 (c is non-zero constant)
            if is_zero_literal(&rhs)
                && let Some(x) = extract_mul_nonzero(&lhs)
            {
                return SorobanExpr::Ne(Box::new(x.clone()), Box::new(rhs));
            }
            if is_zero_literal(&lhs)
                && let Some(x) = extract_mul_nonzero(&rhs)
            {
                return SorobanExpr::Ne(Box::new(lhs), Box::new(x.clone()));
            }
            // Constant comparison: Ne(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a != b) {
                return result;
            }
            // Tautology: a != a → false, with the same exception: aqua-rewards
            // tests the ledger sequence against the one it last synced at,
            // and with both lost the whole sync was folded away.
            if lhs == rhs && !compare_has_hole(&lhs) {
                return SorobanExpr::BoolLiteral(false);
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Ne(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Ne(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Ne(Box::new(lhs), Box::new(rhs))
        }
        SorobanExpr::Lt(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(0) => SorobanExpr::Lt(a, b), // < 0 → a < b
                    _ => SorobanExpr::Lt(Box::new(lhs), Box::new(rhs)),
                };
            }
            // Signum fold: Sub(Gt(a,b), Lt(a,b)) < 0  →  a < b
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Lt(a, b);
            }
            // Constant comparison: Lt(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a < b) {
                return result;
            }
            // Canonicalize: lit < expr → expr > lit
            if is_numeric_literal(&lhs) && !is_numeric_literal(&rhs) {
                return SorobanExpr::Gt(Box::new(rhs), Box::new(lhs));
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Lt(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Lt(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Lt(Box::new(lhs), Box::new(rhs))
        }
        SorobanExpr::Le(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(0) => SorobanExpr::Le(a, b), // <= 0 → a <= b
                    _ => SorobanExpr::Le(Box::new(lhs), Box::new(rhs)),
                };
            }
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Le(a, b);
            }
            // Constant comparison: Le(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a <= b) {
                return result;
            }
            // Canonicalize: lit <= expr → expr >= lit
            if is_numeric_literal(&lhs) && !is_numeric_literal(&rhs) {
                return SorobanExpr::Ge(Box::new(rhs), Box::new(lhs));
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Le(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Le(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Le(Box::new(lhs), Box::new(rhs))
        }
        SorobanExpr::Gt(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(0) => SorobanExpr::Gt(a, b), // > 0 → a > b
                    _ => SorobanExpr::Gt(Box::new(lhs), Box::new(rhs)),
                };
            }
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Gt(a, b);
            }
            // Constant comparison: Gt(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a > b) {
                return result;
            }
            // Canonicalize: lit > expr → expr < lit
            if is_numeric_literal(&lhs) && !is_numeric_literal(&rhs) {
                return SorobanExpr::Lt(Box::new(rhs), Box::new(lhs));
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Gt(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Gt(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Gt(Box::new(lhs), Box::new(rhs))
        }
        SorobanExpr::Ge(lhs, rhs) => {
            let lhs = fold_expr(*lhs);
            let rhs = fold_expr(*rhs);
            if let Some((a, b)) = try_fold_obj_cmp(&lhs, &rhs) {
                return match as_cmp_int(&rhs) {
                    Some(0) => SorobanExpr::Ge(a, b), // >= 0 → a >= b
                    _ => SorobanExpr::Ge(Box::new(lhs), Box::new(rhs)),
                };
            }
            if is_zero_expr(&rhs)
                && let Some((a, b)) = try_fold_signum(&lhs)
            {
                return SorobanExpr::Ge(a, b);
            }
            // Constant comparison: Ge(lit, lit) → BoolLiteral
            if let Some(result) = try_fold_literal_cmp(&lhs, &rhs, |a, b| a >= b) {
                return result;
            }
            // Canonicalize: lit >= expr → expr <= lit
            if is_numeric_literal(&lhs) && !is_numeric_literal(&rhs) {
                return SorobanExpr::Le(Box::new(rhs), Box::new(lhs));
            }
            // Decode Val-encoded threshold: (N << 32) | 0xFFFFFFFF → U32Literal(N)
            if let Some(n) = try_decode_val_threshold(&rhs) {
                return SorobanExpr::Ge(Box::new(lhs), Box::new(SorobanExpr::U32Literal(n)));
            }
            if let Some(n) = try_decode_val_threshold(&lhs) {
                return SorobanExpr::Ge(Box::new(SorobanExpr::U32Literal(n)), Box::new(rhs));
            }
            SorobanExpr::Ge(Box::new(lhs), Box::new(rhs))
        }

        // Recurse into MethodCall arguments for constant folding
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => SorobanExpr::MethodCall {
            object: Box::new(fold_expr(*object)),
            method,
            args: args.into_iter().map(fold_expr).collect(),
        },

        // Recurse into ValConvert for constant folding; strip identity conversions
        // where the inner literal already matches the target type (e.g.,
        // ValConvert { I64Literal(v), "i64" } → I64Literal(v)).
        SorobanExpr::ValConvert { value, target_type } => {
            let inner = fold_expr(*value);
            if is_identity_val_convert(&inner, &target_type) {
                inner
            } else {
                SorobanExpr::ValConvert {
                    value: Box::new(inner),
                    target_type,
                }
            }
        }

        // Recurse into CastAs for constant folding
        SorobanExpr::CastAs { value, target_type } => SorobanExpr::CastAs {
            value: Box::new(fold_expr(*value)),
            target_type,
        },

        // Recurse into composite expressions so sub-expression folding
        // applies inside storage ops, construction, invocations, etc.
        SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap,
            on_missing,
        } => SorobanExpr::StorageGet {
            storage_type,
            key: Box::new(fold_expr(*key)),
            unwrap,
            on_missing,
        },
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } => SorobanExpr::StorageSet {
            storage_type,
            key: Box::new(fold_expr(*key)),
            value: Box::new(fold_expr(*value)),
        },
        SorobanExpr::StorageHas { storage_type, key } => SorobanExpr::StorageHas {
            storage_type,
            key: Box::new(fold_expr(*key)),
        },
        SorobanExpr::StorageRemove { storage_type, key } => SorobanExpr::StorageRemove {
            storage_type,
            key: Box::new(fold_expr(*key)),
        },
        SorobanExpr::StorageExtendTtl {
            storage_type,
            key,
            threshold,
            extend_to,
        } => SorobanExpr::StorageExtendTtl {
            storage_type,
            key: Box::new(fold_expr(*key)),
            threshold: Box::new(fold_expr(*threshold)),
            extend_to: Box::new(fold_expr(*extend_to)),
        },
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold: Box::new(fold_expr(*threshold)),
            extend_to: Box::new(fold_expr(*extend_to)),
        },
        SorobanExpr::StructConstruct { type_name, fields } => SorobanExpr::StructConstruct {
            type_name,
            fields: fields.into_iter().map(|(n, e)| (n, fold_expr(e))).collect(),
        },
        SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields,
        } => SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields: fields.into_iter().map(fold_expr).collect(),
        },
        SorobanExpr::TupleConstruct(fields) => {
            SorobanExpr::TupleConstruct(fields.into_iter().map(fold_expr).collect())
        }
        SorobanExpr::VecConstruct(elems) => {
            SorobanExpr::VecConstruct(elems.into_iter().map(fold_expr).collect())
        }
        SorobanExpr::MapConstruct(entries) => SorobanExpr::MapConstruct(
            entries
                .into_iter()
                .map(|(k, v)| (fold_expr(k), fold_expr(v)))
                .collect(),
        ),
        SorobanExpr::InvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => SorobanExpr::InvokeContract {
            address: Box::new(fold_expr(*address)),
            function: Box::new(fold_expr(*function)),
            args: args.into_iter().map(fold_expr).collect(),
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
            address: Box::new(fold_expr(*address)),
            function: Box::new(fold_expr(*function)),
            args: args.into_iter().map(fold_expr).collect(),
            return_type,
            site,
        },
        SorobanExpr::FieldAccess { object, field } => SorobanExpr::FieldAccess {
            object: Box::new(fold_expr(*object)),
            field,
        },
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => SorobanExpr::PublishEvent {
            event_name,
            topics: topics.into_iter().map(fold_expr).collect(),
            data: Box::new(fold_expr(*data)),
        },
        SorobanExpr::Log(args) => SorobanExpr::Log(args.into_iter().map(fold_expr).collect()),
        SorobanExpr::PanicWithError(err) => SorobanExpr::PanicWithError(Box::new(fold_expr(*err))),
        SorobanExpr::ErrorFromCode(e) => SorobanExpr::ErrorFromCode(Box::new(fold_expr(*e))),
        SorobanExpr::RequireAuth(addr) => SorobanExpr::RequireAuth(Box::new(fold_expr(*addr))),
        SorobanExpr::RequireAuthForArgs { address, args } => {
            // Auth args are tuples, not Vecs — convert VecConstruct back
            let folded_args = fold_expr(*args);
            let args = match folded_args {
                SorobanExpr::VecConstruct(elems) => SorobanExpr::TupleConstruct(elems),
                other => other,
            };
            SorobanExpr::RequireAuthForArgs {
                address: Box::new(fold_expr(*address)),
                args: Box::new(args),
            }
        }
        SorobanExpr::AuthorizeAsCurrContract(args) => {
            SorobanExpr::AuthorizeAsCurrContract(Box::new(fold_expr(*args)))
        }
        SorobanExpr::CryptoSha256(data) => SorobanExpr::CryptoSha256(Box::new(fold_expr(*data))),
        SorobanExpr::CryptoKeccak256(data) => {
            SorobanExpr::CryptoKeccak256(Box::new(fold_expr(*data)))
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => SorobanExpr::CryptoEd25519Verify {
            public_key: Box::new(fold_expr(*public_key)),
            message: Box::new(fold_expr(*message)),
            signature: Box::new(fold_expr(*signature)),
        },
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => SorobanExpr::CryptoSecp256k1Recover {
            msg_digest: Box::new(fold_expr(*msg_digest)),
            signature: Box::new(fold_expr(*signature)),
            recovery_id: Box::new(fold_expr(*recovery_id)),
        },
        SorobanExpr::PrngReseed(seed) => SorobanExpr::PrngReseed(Box::new(fold_expr(*seed))),
        SorobanExpr::PrngBytesNew(len) => SorobanExpr::PrngBytesNew(Box::new(fold_expr(*len))),
        SorobanExpr::PrngU64InRange { low, high } => SorobanExpr::PrngU64InRange {
            low: Box::new(fold_expr(*low)),
            high: Box::new(fold_expr(*high)),
        },
        SorobanExpr::PrngVecShuffle(vec) => SorobanExpr::PrngVecShuffle(Box::new(fold_expr(*vec))),
        SorobanExpr::StrkeyToAddress(addr) => {
            SorobanExpr::StrkeyToAddress(Box::new(fold_expr(*addr)))
        }
        SorobanExpr::AddressToStrkey(addr) => {
            SorobanExpr::AddressToStrkey(Box::new(fold_expr(*addr)))
        }
        SorobanExpr::RawHostCall {
            module,
            function,
            args,
        } => SorobanExpr::RawHostCall {
            module,
            function,
            args: args.into_iter().map(fold_expr).collect(),
        },

        other => other,
    }
}

/// If `lhs` is `RawHostCall { function: "obj_cmp", args: [a, b] }`, returns `(Box<a>, Box<b>)`.
fn try_fold_obj_cmp(
    lhs: &SorobanExpr,
    _rhs: &SorobanExpr,
) -> Option<(Box<SorobanExpr>, Box<SorobanExpr>)> {
    if let SorobanExpr::RawHostCall { function, args, .. } = lhs
        && function == "obj_cmp"
        && args.len() == 2
    {
        return Some((Box::new(args[0].clone()), Box::new(args[1].clone())));
    }
    None
}

/// Detects Sub(Gt(a,b), Lt(a,b)) -- the WASM signum idiom for obj_cmp results.
/// Returns Some((a, b)) if the pattern matches.
fn try_fold_signum(e: &SorobanExpr) -> Option<(Box<SorobanExpr>, Box<SorobanExpr>)> {
    if let SorobanExpr::Sub(lhs, rhs) = e
        && let (SorobanExpr::Gt(a1, b1), SorobanExpr::Lt(a2, b2)) = (lhs.as_ref(), rhs.as_ref())
        && a1 == a2
        && b1 == b2
    {
        return Some((a1.clone(), b1.clone()));
    }
    None
}

fn is_zero_expr(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::I32Literal(0) | SorobanExpr::I64Literal(0))
}

/// Check if an expression is a numeric literal (any integer type, bool, or Val-like constant).
/// Used for comparison canonicalization: `lit OP expr` → `expr FLIPPED_OP lit`.
fn is_numeric_literal(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::U64Literal(_)
            | SorobanExpr::I64Literal(_)
            | SorobanExpr::U32Literal(_)
            | SorobanExpr::I32Literal(_)
            | SorobanExpr::BoolLiteral(_)
    )
}

/// Decode a Val-encoded u32 threshold constant.
/// The SDK uses `(N << 32) | 0xFFFFFFFF` as unsigned comparison thresholds
/// to check if a Val-encoded u32's value portion exceeds N.
fn try_decode_val_threshold(expr: &SorobanExpr) -> Option<u32> {
    if let SorobanExpr::I64Literal(v) = expr {
        let uv = *v as u64;
        // Pattern: low 32 bits are all 1s, value > 0xFFFFFFFF (excludes N=0),
        // and high 32 bits < 0xFFFFFFFF (excludes -1 as i64)
        if uv > 0xFFFFFFFF && (uv & 0xFFFFFFFF) == 0xFFFFFFFF {
            let n = (uv >> 32) as u32;
            if n < 0xFFFFFFFF {
                cov_mark::hit!(val_threshold_decoded);
                return Some(n);
            }
        }
    }
    None
}

fn is_one_expr(e: &SorobanExpr) -> bool {
    matches!(e, SorobanExpr::I32Literal(1) | SorobanExpr::I64Literal(1))
}

/// Check if an expression is a zero literal of any integer type.
fn is_zero_literal(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::I32Literal(0)
            | SorobanExpr::U32Literal(0)
            | SorobanExpr::I64Literal(0)
            | SorobanExpr::U64Literal(0)
    )
}

/// Check if an expression is a one literal of any integer type.
fn is_one_literal(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::I32Literal(1)
            | SorobanExpr::U32Literal(1)
            | SorobanExpr::I64Literal(1)
            | SorobanExpr::U64Literal(1)
    )
}

/// Check if an expression is a non-zero integer literal.
fn is_nonzero_literal(e: &SorobanExpr) -> bool {
    matches!(
        e,
        SorobanExpr::I32Literal(v) if *v != 0
    ) || matches!(
        e,
        SorobanExpr::U32Literal(v) if *v != 0
    ) || matches!(
        e,
        SorobanExpr::I64Literal(v) if *v != 0
    ) || matches!(
        e,
        SorobanExpr::U64Literal(v) if *v != 0
    )
}

/// Extract the non-constant operand from `Mul(x, c)` or `Mul(c, x)` where c is a non-zero literal.
/// Returns the non-constant operand if the pattern matches.
fn extract_mul_nonzero(e: &SorobanExpr) -> Option<&SorobanExpr> {
    if let SorobanExpr::Mul(a, b) = e {
        if is_nonzero_literal(b) {
            return Some(a);
        }
        if is_nonzero_literal(a) {
            return Some(b);
        }
    }
    None
}

/// Check if a ValConvert is an identity conversion (inner type already matches target).
fn is_identity_val_convert(inner: &SorobanExpr, target_type: &str) -> bool {
    matches!(
        (inner, target_type),
        (SorobanExpr::I32Literal(_), "i32")
            | (SorobanExpr::U32Literal(_), "u32")
            | (SorobanExpr::I64Literal(_), "i64")
            | (SorobanExpr::U64Literal(_), "u64")
            | (SorobanExpr::BoolLiteral(_), "bool")
    )
}

/// Returns true for expressions known to produce a boolean value at the SDK level,
/// even though WASM represents them as integers.
pub(crate) fn is_bool_typed(e: &SorobanExpr) -> bool {
    if matches!(
        e,
        SorobanExpr::StorageHas { .. }
            | SorobanExpr::BoolLiteral(_)
            | SorobanExpr::Lt(_, _)
            | SorobanExpr::Le(_, _)
            | SorobanExpr::Gt(_, _)
            | SorobanExpr::Ge(_, _)
            | SorobanExpr::Eq(_, _)
            | SorobanExpr::Ne(_, _)
            | SorobanExpr::And(_, _)
            | SorobanExpr::Or(_, _)
            | SorobanExpr::Not(_)
    ) {
        return true;
    }
    // A select whose arms are `bool`s, or a hole and a `bool` (the hole
    // takes the other arm's type; issue #66: blend pools' `q4w_pct` status
    // test, `(if c { todo!() } else { q4w > 0 }) != 0`).
    if let SorobanExpr::Select {
        then_val, else_val, ..
    } = e
    {
        let (t, f) = (then_val.as_ref(), else_val.as_ref());
        let bool_or_hole = |x: &SorobanExpr| x.is_never_rooted() || is_bool_typed(x);
        if bool_or_hole(t) && bool_or_hole(f) && (is_bool_typed(t) || is_bool_typed(f)) {
            return true;
        }
    }
    // A storage read defaulting to `false`: `get(..).unwrap_or(false)` is a
    // `bool` (issue #66, comet's `Freeze` flag).
    if let SorobanExpr::StorageGet {
        on_missing: Some(miss),
        ..
    } = e
        && matches!(**miss, SorobanExpr::BoolLiteral(_))
    {
        return true;
    }
    // Soroban methods that return `bool`: collection membership/emptiness queries
    // (`Map::contains_key`, `Vec::contains`, `*::is_empty`), crypto checks and
    // `Option`/`Result` tests. The lifter lowers the WASM `i32` result of these
    // against a `0`/`1` literal (`map.contains_key(k) == 1`, or a `try_call`
    // status test negated for a `br_if` past the failure: `r.is_ok() == 0`);
    // recognising them lets the existing `bool == 1 → bool` / `bool == 0 →
    // !bool` fold recover the logical comparison (fixes E0308 "expected bool,
    // found integer").
    if let SorobanExpr::MethodCall { method, .. } = e {
        return matches!(
            method.as_str(),
            "contains_key"
                | "contains"
                | "is_empty"
                | "pairing_check"
                | "g1_is_in_subgroup"
                | "g2_is_in_subgroup"
                | "is_none"
                | "is_some"
                | "is_ok"
                | "is_err"
        );
    }
    false
}

/// Extract an integer constant from a comparison operand.
/// Handles both I32Literal and I64Literal since the lifter may produce either
/// depending on the WASM instruction width (i32_eq vs i64_gt_s).
fn as_cmp_int(e: &SorobanExpr) -> Option<i64> {
    match e {
        SorobanExpr::I32Literal(v) => Some(*v as i64),
        SorobanExpr::I64Literal(v) => Some(*v),
        _ => None,
    }
}

/// Extract any integer literal as i128 for constant comparison folding.
/// Returns None for non-literal expressions.
fn as_literal_i128(e: &SorobanExpr) -> Option<i128> {
    match e {
        SorobanExpr::BoolLiteral(false) => Some(0),
        SorobanExpr::BoolLiteral(true) => Some(1),
        SorobanExpr::I32Literal(v) => Some(*v as i128),
        SorobanExpr::U32Literal(v) => Some(*v as i128),
        SorobanExpr::I64Literal(v) => Some(*v as i128),
        SorobanExpr::U64Literal(v) => Some(*v as i128),
        SorobanExpr::I128Literal(v) => Some(*v),
        SorobanExpr::U128Literal(v) => {
            // u128 values that fit in i128
            if *v <= i128::MAX as u128 {
                Some(*v as i128)
            } else {
                None
            }
        }
        // Unwrap transparent wrappers around literals — these are lifter artifacts
        // where the br_table index went through Val-encoding/decoding paths
        SorobanExpr::ErrorFromCode(inner)
        | SorobanExpr::ValConvert { value: inner, .. }
        | SorobanExpr::CastAs { value: inner, .. } => as_literal_i128(inner),
        // ContractError with error_code is a constant expression (used as br_table
        // index in enum dispatch, not a real error)
        SorobanExpr::ContractError { error_code, .. } => Some(*error_code as i128),
        _ => None,
    }
}

/// Evaluate a *fully constant* integer expression to its `i128` value.
///
/// Extends [`as_literal_i128`] (which only recognizes leaf literals) by folding
/// constant arithmetic — `2 - 1`, `(3 * 4) + 5`, … — but **only when every leaf
/// is a literal**. Returns `None` the instant a non-literal leaf is reached
/// (`UnknownVal`, a `Param`, a host call, …), so a runtime selector such as
/// `Sub(UnknownVal, 1)` is never mistaken for a constant.
///
/// Used to fold inlined `br_table` dispatches whose discriminant the lifter
/// resolved to a constant of *mixed* literal types (e.g. `i64(2) - i32(1)`),
/// which `fold_expr`'s same-type-only arithmetic arms leave intact. A match on a
/// genuine constant takes exactly one arm, so collapsing to it is faithful.
fn const_eval_i128(e: &SorobanExpr) -> Option<i128> {
    // Leaf literals (and the transparent wrappers `as_literal_i128` peels).
    if let Some(v) = as_literal_i128(e) {
        return Some(v);
    }
    match e {
        SorobanExpr::Add(a, b) => const_eval_i128(a)?.checked_add(const_eval_i128(b)?),
        SorobanExpr::Sub(a, b) => const_eval_i128(a)?.checked_sub(const_eval_i128(b)?),
        SorobanExpr::Mul(a, b) => const_eval_i128(a)?.checked_mul(const_eval_i128(b)?),
        SorobanExpr::Div(a, b) => {
            let d = const_eval_i128(b)?;
            if d == 0 {
                None
            } else {
                const_eval_i128(a)?.checked_div(d)
            }
        }
        SorobanExpr::Rem(a, b) => {
            let d = const_eval_i128(b)?;
            if d == 0 {
                None
            } else {
                const_eval_i128(a)?.checked_rem(d)
            }
        }
        _ => None,
    }
}

/// Try to fold a comparison of two literal values into a BoolLiteral.
/// Only folds to `false` — never to `true` — because `I32Literal(0)` often
/// represents an untracked stack value from the lifter, not a genuine constant.
/// Folding `0 != 16` to `true` would inline `continue` in validation preambles,
/// eliminating the actual function body that follows. Folding to `false` safely
/// removes dead branches without this risk.
fn try_fold_literal_cmp(
    lhs: &SorobanExpr,
    rhs: &SorobanExpr,
    cmp: fn(i128, i128) -> bool,
) -> Option<SorobanExpr> {
    let a = as_literal_i128(lhs)?;
    let b = as_literal_i128(rhs)?;
    let result = cmp(a, b);
    // Only fold to false — conservatively preserves code after always-true guards
    if result {
        None
    } else {
        Some(SorobanExpr::BoolLiteral(false))
    }
}

// ---------------------------------------------------------------------------
// Remove redundant let bindings
// ---------------------------------------------------------------------------

/// Remove let bindings that are unused (dead store) or used exactly once
/// and whose value is side-effect-free (safe to inline).
/// Public entry point for dead-let elimination (used by pipeline post-cleanup).
pub fn remove_redundant_lets_public(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    remove_redundant_lets(stmts)
}

/// Invalidate StorageGet CSE entries when a statement may have mutated
/// observable storage. Conservative: a StorageSet/StorageRemove matching the
/// exact `(storage_type, key)` of an entry invalidates only that entry; any
/// other potential mutation (storage write with non-comparable key,
/// RawHostCall, nested control flow) clears the entire table.
fn invalidate_seen_gets_for_stmt(
    stmt: &SorobanStmt,
    seen_gets: &mut Vec<(StorageType, SorobanExpr, bool, u32, String)>,
) {
    let exprs: Vec<&SorobanExpr> = match stmt {
        SorobanStmt::Expr(e) => vec![e],
        SorobanStmt::Let { value, .. } => vec![value],
        SorobanStmt::Assign { value, .. } => vec![value],
        SorobanStmt::Return(Some(e)) => vec![e],
        // Control flow: we don't track CSE across branches/loops. Just clear.
        SorobanStmt::If { .. }
        | SorobanStmt::Match { .. }
        | SorobanStmt::Loop { .. }
        | SorobanStmt::For { .. }
        | SorobanStmt::Block(_) => {
            seen_gets.clear();
            return;
        }
        SorobanStmt::Return(None)
        | SorobanStmt::Break
        | SorobanStmt::Continue
        | SorobanStmt::Comment(_) => return,
    };

    for e in exprs {
        invalidate_seen_gets_for_expr(e, seen_gets);
        if seen_gets.is_empty() {
            return;
        }
    }
}

fn invalidate_seen_gets_for_expr(
    expr: &SorobanExpr,
    seen_gets: &mut Vec<(StorageType, SorobanExpr, bool, u32, String)>,
) {
    match expr {
        SorobanExpr::StorageSet {
            storage_type, key, ..
        }
        | SorobanExpr::StorageRemove { storage_type, key } => {
            seen_gets.retain(|(st, k, _, _, _)| !(st == storage_type && k == key.as_ref()));
        }
        SorobanExpr::StorageExtendTtl { .. } | SorobanExpr::ExtendInstanceAndCodeTtl { .. } => {
            // TTL extensions do not change observed values; no invalidation.
        }
        SorobanExpr::RawHostCall { .. }
        | SorobanExpr::InvokeContract { .. }
        | SorobanExpr::TryInvokeContract { .. } => {
            // Unknown effects — flush conservatively.
            seen_gets.clear();
        }
        // Recurse into composite expressions to find nested mutations.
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
        | SorobanExpr::Or(a, b) => {
            invalidate_seen_gets_for_expr(a, seen_gets);
            invalidate_seen_gets_for_expr(b, seen_gets);
        }
        SorobanExpr::Not(inner)
        | SorobanExpr::RequireAuth(inner)
        | SorobanExpr::AuthorizeAsCurrContract(inner)
        | SorobanExpr::PanicWithError(inner)
        | SorobanExpr::CryptoSha256(inner)
        | SorobanExpr::CryptoKeccak256(inner)
        | SorobanExpr::PrngReseed(inner)
        | SorobanExpr::PrngBytesNew(inner)
        | SorobanExpr::PrngVecShuffle(inner)
        | SorobanExpr::StrkeyToAddress(inner)
        | SorobanExpr::AddressToStrkey(inner)
        | SorobanExpr::FieldAccess { object: inner, .. }
        | SorobanExpr::ValConvert { value: inner, .. }
        | SorobanExpr::CastAs { value: inner, .. }
        | SorobanExpr::Try(inner)
        | SorobanExpr::ValTag(inner)
        | SorobanExpr::Some(inner)
        | SorobanExpr::SretResult(inner)
        | SorobanExpr::ErrorFromCode(inner) => {
            invalidate_seen_gets_for_expr(inner, seen_gets);
        }
        SorobanExpr::MethodCall { object, args, .. } => {
            invalidate_seen_gets_for_expr(object, seen_gets);
            for a in args {
                invalidate_seen_gets_for_expr(a, seen_gets);
            }
        }
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            invalidate_seen_gets_for_expr(cond, seen_gets);
            invalidate_seen_gets_for_expr(then_val, seen_gets);
            invalidate_seen_gets_for_expr(else_val, seen_gets);
        }
        SorobanExpr::VecTryIterFold { vec, init } => {
            invalidate_seen_gets_for_expr(vec, seen_gets);
            invalidate_seen_gets_for_expr(init, seen_gets);
        }
        SorobanExpr::PublishEvent { topics, data, .. } => {
            for t in topics {
                invalidate_seen_gets_for_expr(t, seen_gets);
            }
            invalidate_seen_gets_for_expr(data, seen_gets);
        }
        SorobanExpr::StructConstruct { fields, .. } => {
            for (_, v) in fields {
                invalidate_seen_gets_for_expr(v, seen_gets);
            }
        }
        SorobanExpr::EnumConstruct { fields, .. }
        | SorobanExpr::TupleConstruct(fields)
        | SorobanExpr::VecConstruct(fields)
        | SorobanExpr::Log(fields) => {
            for v in fields {
                invalidate_seen_gets_for_expr(v, seen_gets);
            }
        }
        SorobanExpr::MapConstruct(entries) => {
            for (k, v) in entries {
                invalidate_seen_gets_for_expr(k, seen_gets);
                invalidate_seen_gets_for_expr(v, seen_gets);
            }
        }
        SorobanExpr::RequireAuthForArgs { address, args } => {
            invalidate_seen_gets_for_expr(address, seen_gets);
            invalidate_seen_gets_for_expr(args, seen_gets);
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            invalidate_seen_gets_for_expr(public_key, seen_gets);
            invalidate_seen_gets_for_expr(message, seen_gets);
            invalidate_seen_gets_for_expr(signature, seen_gets);
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            invalidate_seen_gets_for_expr(msg_digest, seen_gets);
            invalidate_seen_gets_for_expr(signature, seen_gets);
            invalidate_seen_gets_for_expr(recovery_id, seen_gets);
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            invalidate_seen_gets_for_expr(low, seen_gets);
            invalidate_seen_gets_for_expr(high, seen_gets);
        }
        // Pure StorageGet and StorageHas are read-only; do not invalidate.
        SorobanExpr::StorageGet { key, .. } | SorobanExpr::StorageHas { key, .. } => {
            invalidate_seen_gets_for_expr(key, seen_gets);
        }
        // Leaves with no side effects.
        SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_)
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::SymbolLiteral(_)
        | SorobanExpr::StringLiteral(_)
        | SorobanExpr::BytesLiteral(_)
        | SorobanExpr::Void
        | SorobanExpr::None
        | SorobanExpr::Param(_)
        | SorobanExpr::Local(_)
        | SorobanExpr::NamedLocal(_)
        | SorobanExpr::Env
        | SorobanExpr::Panic
        | SorobanExpr::LedgerSequence
        | SorobanExpr::LedgerTimestamp
        | SorobanExpr::LedgerNetworkId
        | SorobanExpr::CurrentContractAddress
        | SorobanExpr::MaxLiveUntilLedger
        | SorobanExpr::CollectionNew(_)
        | SorobanExpr::UnknownVal
        | SorobanExpr::Deferred
        | SorobanExpr::CyclicSlot { .. }
        | SorobanExpr::EnumPayloadVal { .. }
        | SorobanExpr::ValTagName(_)
        | SorobanExpr::ContractError { .. } => {}
    }
}

fn remove_redundant_lets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    // The names a nested scope binds or assigns between a `let` of the name
    // and the next one, read off before the recursion below takes such a
    // binding into its use.
    let mut taken_nested = std::collections::HashSet::new();
    for (i, s) in stmts.iter().enumerate() {
        if let SorobanStmt::Let { name, .. } = s {
            let redef = find_next_redef(&stmts[i + 1..], name);
            if i + 1 + redef < stmts.len() {
                let mut between = std::collections::HashSet::new();
                names_taken_in_nested_scopes(&stmts[i + 1..i + 1 + redef], false, &mut between);
                if between.contains(name) {
                    taken_nested.insert(name.clone());
                }
            }
        }
    }
    // Recurse into nested scopes first so inner lets are cleaned up.
    let mut stmts: Vec<SorobanStmt> = stmts.into_iter().map(recurse_nested).collect();

    // StorageGet CSE: run FIRST, before dead-store removal. Dead-store removal
    // converts unused `let var_N = StorageGet` to `Expr(StorageGet)` which the
    // CSE can't match. Running CSE first eliminates duplicates while both
    // bindings are still Let statements.
    //
    // Invalidation: a StorageSet of the same (storage_type, key) between two
    // gets makes the second get observe a different value, so we must drop
    // the seen entry. Conservatively, any statement that might mutate storage
    // (a write of an unknown key, or a RawHostCall whose effects we cannot
    // model) flushes the whole table.
    let mut i = 0;
    let mut seen_gets: Vec<(StorageType, SorobanExpr, bool, u32, String)> = Vec::new();
    while i < stmts.len() {
        if let SorobanStmt::Let {
            name,
            mutable: false,
            value:
                SorobanExpr::StorageGet {
                    storage_type,
                    key,
                    unwrap,
                    // Never CSE a recovered fallible-get (`.ok_or(..)`): it is not
                    // interchangeable with a bare get of the same key.
                    on_missing: None,
                },
        } = &stmts[i]
            && let Some(idx) = let_name_to_local_idx(name)
        {
            let seen = (*storage_type, (**key).clone(), *unwrap, idx, name.clone());
            if let Some((_, _, _, earlier_idx, _)) = seen_gets
                .iter()
                .find(|(st, k, uw, _, _)| *st == seen.0 && *k == seen.1 && *uw == seen.2)
                && merge_binding(&mut stmts, i, idx, *earlier_idx)
            {
                cov_mark::hit!(cse_duplicate_storage_get_eliminated);
                continue;
            }
            seen_gets.push(seen);
        } else {
            // For any non-StorageGet-let statement, check whether it might
            // mutate storage and invalidate seen_gets accordingly.
            invalidate_seen_gets_for_stmt(&stmts[i], &mut seen_gets);
        }
        i += 1;
    }

    // Resolve unbound Local(N) in ValConvert args: when Local(N) has no
    // Let binding but there's a Let { var_M = ValConvert { FieldAccess } }
    // with the same target type, replace Local(N) → Local(M). This MUST
    // run before dead-store removal because var_M would otherwise be
    // stripped as unused, losing the FieldAccess reference.
    resolve_valconvert_locals(&mut stmts);

    let mut i = 0;
    while i < stmts.len() {
        if let SorobanStmt::Let {
            name,
            mutable,
            value,
        } = &stmts[i]
            && let Some(idx) = let_name_to_local_idx(name)
        {
            // Only count uses up to the next redefinition of the same var_N.
            // Uses after a redefinition refer to the later binding, not this one.
            let redef_limit = find_next_redef(&stmts[i + 1..], name);
            let (uses, in_loop) = count_local_uses(&stmts[i + 1..i + 1 + redef_limit], idx);
            // A call or a change made inside the value (`<call> - x`, once
            // a call's binding was inlined into its one reader) is not the
            // value's own kind, and it still runs: where, and how often,
            // matters as it does for a value that is one.
            let own_effect = expr_has_side_effects(value);
            let side_effect = own_effect || makes_a_call_or_change(value);
            // A list makes each of its items where it is built. Unread,
            // their effects are what is left of it; read once, it goes to
            // its reader only where that is the next statement, as a value
            // that is an effect itself does. Carried further, a read that
            // fails where its key is missing ran after the writes and
            // calls in between (PR #292 review: aqua's `deposit` read
            // `TokenB` after it had stored the reserves).
            let list_effect = is_a_list_with_an_effect_for_an_item(value);

            // The `let` that takes the name again works out its value before
            // its binding exists: a read of the name there is of this one.
            // It is not among the uses counted above, so this binding was
            // dropped as unread and the read left a hole
            // (`let m = Map::new(); let m = m.set(k, v)`, a map built one
            // entry at a time: aqua's `get_privileged_addrs`).
            //
            // Read there and nowhere else, and the same value there as here:
            // it goes into the read, as it would into a use before. The read
            // is one the redefinition always makes (not in an arm of a
            // `Select`, where a read that fails on a missing key would no
            // longer fail on the other arm: PR #297 review).
            //
            // Anything else is left to the code below, and the read is a
            // hole as before. The binding is not kept for the redefinition
            // to read: two live bindings of one name are more than the
            // passes after this one allow for (PR #297 review: the
            // self-reference pass took the statement before the second for
            // its lost value, and the merging of equal values below took
            // the second's value, which reads the first, for a later
            // binding's).
            //
            // A hole stays one, whatever is done, and so does a call on one
            // (`<hole>.push_back(x)`). A value that reads only parameters
            // goes into the read below ([`replace_redefining_let_read`]).
            // Not where a nested scope takes the name between two `let`s of
            // it (an arm that binds or assigns it): the read may be of that
            // value.
            let redefinition = stmts.get(i + 1 + redef_limit);
            let read_by_redefinition = redefinition.map_or(0, |redef| {
                count_local_uses(std::slice::from_ref(redef), idx).0
            });
            if uses == 0
                && read_by_redefinition == 1
                && redefinition.is_some_and(|redef| count_unconditional_uses(redef, idx) == 1)
                && !*mutable
                && !side_effect
                && !list_effect
                && !is_rooted_in_a_hole(value)
                && !reads_only_params(value)
                && !taken_nested.contains(name.as_str())
                && !reads_var_assigned_before_use(value, idx, &stmts[i + 1..])
                && !storage_changes_before_use(value, idx, &stmts[i + 1..])
            {
                cov_mark::hit!(binding_read_by_its_redefinition_inlined);
                let SorobanStmt::Let { value, .. } = stmts.remove(i) else {
                    unreachable!()
                };
                replace_redefining_let_read(&mut stmts, i + redef_limit, idx, Some(value));
                continue;
            }

            // Dead store: never used and no side effects → drop it.
            if uses == 0 && !side_effect && !list_effect {
                cov_mark::hit!(dead_let_removed);
                // `stmts[i]` is removed below in either case; the `Let` that
                // redefines the name then sits at `i + redef_limit`.
                let redef_at = i + redef_limit;
                // An immutable binding of a parameter-only value is the same
                // value wherever it is read; anything else is a hole there.
                let dropped = (!*mutable && reads_only_params(value)).then(|| value.clone());
                if *mutable {
                    // Dead mutable variable: defined and possibly assigned in
                    // match/if arms, but never READ in any expression.
                    // Remove subsequent Assign statements targeting this var.
                    let removed_name = name.clone();
                    stmts.remove(i);
                    remove_dead_assigns(&mut stmts[i..], &removed_name);
                } else {
                    stmts.remove(i);
                }
                replace_redefining_let_read(&mut stmts, redef_at, idx, dropped);
                continue;
            }

            // Dead store with side effects: never used but the expression
            // might have side effects → keep the expression, drop the binding.
            // A mutable one whose value is itself the effect stays as it is.
            if uses == 0 && (side_effect || list_effect) && (!*mutable || !own_effect) {
                if !own_effect && side_effect {
                    cov_mark::hit!(dead_let_with_a_call_inside_kept);
                }
                if !side_effect {
                    cov_mark::hit!(unread_list_left_its_items_effects);
                }
                let SorobanStmt::Let {
                    name,
                    mutable,
                    value,
                } = stmts.remove(i)
                else {
                    unreachable!()
                };
                if mutable {
                    // Top-level statements stay where they are: the
                    // redefinition's place is unchanged.
                    remove_dead_assigns(&mut stmts[i..], &name);
                }
                let kept = remains_of_unread_value(value);
                let redef_at = i + kept.len() + redef_limit;
                let next = i + kept.len();
                stmts.splice(i..i, kept);
                replace_redefining_let_read(&mut stmts, redef_at, idx, None);
                i = next;
                continue;
            }

            // Immutable single-use, not inside a loop, and side-effect-free → inline.
            // Not when the value reads a variable that is reassigned before
            // the use: the binding holds the OLD value, and the inlined
            // read would land after the assignment (`let t = a; a = b;
            // b = t;` is a swap; `a = b; b = a;` is not — PR #87 review).
            if !*mutable
                && uses == 1
                && !in_loop
                && !side_effect
                && !list_effect
                && !reads_var_assigned_before_use(value, idx, &stmts[i + 1..])
                && !storage_changes_before_use(value, idx, &stmts[i + 1..])
            {
                cov_mark::hit!(redundant_let_inlined);
                let SorobanStmt::Let { value, .. } = stmts.remove(i) else {
                    unreachable!()
                };
                substitute_local(&mut stmts[i..], idx, &value);
                // Don't advance i: re-check the (now different) statement at i.
                continue;
            }

            // Immutable single-use with side effects, used in immediately next
            // statement → safe to inline (execution order unchanged).
            // A list's reader may stand behind bindings of constants (an
            // event's topic, bound before the event is published): nothing
            // runs in them, so the list is still made where it was.
            //
            // Not where one of them takes the name of a variable the list
            // reads: the item would read the constant (PR #292 review).
            let reader = if list_effect
                && !side_effect
                && !reads_var_assigned_before_use(value, idx, &stmts[i + 1..])
            {
                i + 1
                    + stmts[i + 1..]
                        .iter()
                        .take_while(|s| is_a_binding_of_a_constant(s))
                        .count()
            } else {
                i + 1
            };
            if !*mutable
                && uses == 1
                && !in_loop
                && (side_effect || list_effect)
                && reader < stmts.len()
            {
                // The use must be in a position the next statement ALWAYS
                // evaluates. Counting uses anywhere in it also accepted a
                // use nested in an `if`/`match` arm: the read then moved
                // into the branch, so the path not taking it skipped a
                // trapping read the original always performs (PR #83
                // review).
                //
                // Nor a numbered contract call into a condition: a later
                // pass that takes the comparison for a hole would take the
                // call with it, and nothing else in the output makes it
                // (PR #274 review).
                let call_into_condition = holds_numbered_call(value)
                    && matches!(
                        &stmts[reader],
                        SorobanStmt::If { .. } | SorobanStmt::Match { .. }
                    );
                if call_into_condition {
                    cov_mark::hit!(numbered_call_kept_out_of_a_condition);
                } else if count_unconditional_uses(&stmts[reader], idx) == 1 {
                    if reader > i + 1 {
                        cov_mark::hit!(list_inlined_past_bindings_of_constants);
                    }
                    let SorobanStmt::Let { value, .. } = stmts.remove(i) else {
                        unreachable!()
                    };
                    substitute_local(&mut stmts[reader - 1..reader], idx, &value);
                    continue;
                }
            }
        }
        i += 1;
    }

    // CSE pass: eliminate duplicate immutable let bindings with identical
    // side-effect-free values. When two lets in the same scope have the same
    // value expression, replace uses of the later binding with the earlier one.
    let mut i = 0;
    // Map from (value expression) → (local index, binding name)
    let mut seen_values: Vec<(SorobanExpr, u32, String)> = Vec::new();
    while i < stmts.len() {
        // A remembered value is only reusable while the variables it reads
        // still hold what they held: forget it once this statement assigns
        // (at any depth) or redeclares one of them. Otherwise
        // `let t = a; a = y; let u = a;` merges `u` into `t` — the OLD `a`
        // (PR #87 review).
        if !seen_values.is_empty() {
            // So is one that reads a key this statement may write.
            seen_values.retain(|(v, _, _)| !may_write_any(&stmts[i..=i], &storage_reads(v)));
            let mut changed = Vec::new();
            assigned_var_names(&stmts[i..=i], &mut changed);
            if let SorobanStmt::Let { name, .. } = &stmts[i] {
                changed.push(name.clone());
            }
            if !changed.is_empty() {
                let before = seen_values.len();
                seen_values.retain(|(v, _, _)| !expr_reads_any_var(v, &changed));
                if seen_values.len() != before {
                    cov_mark::hit!(cse_value_forgotten_after_reassignment);
                }
            }
        }
        if let SorobanStmt::Let {
            name,
            mutable: false,
            value,
        } = &stmts[i]
            && let Some(idx) = let_name_to_local_idx(name)
            && !expr_has_side_effects(value)
            && !makes_a_call_or_change(value)
        {
            // Check if we've seen an identical value before
            let seen = (value.clone(), idx, name.clone());
            if let Some((_, earlier_idx, _)) = seen_values.iter().find(|(v, _, _)| *v == seen.0)
                && merge_binding(&mut stmts, i, idx, *earlier_idx)
            {
                cov_mark::hit!(cse_duplicate_let_eliminated);
                continue; // Don't advance i; re-check statement at i
            }
            // First occurrence — record it
            seen_values.push(seen);
        }
        i += 1;
    }

    stmts
}

/// Whether `e` is itself a contract call or a change the host records: a
/// storage write, an authorization, an event, a random draw, a log line.
/// Reads are not counted, and neither is a host function of the modules
/// that only compute values (integers, buffers, vectors, maps, hashes).
fn is_call_or_change(e: &SorobanExpr) -> bool {
    if let SorobanExpr::RawHostCall { module, .. } = e {
        return !["Int", "Buf", "Vec", "Map", "Crypto"].contains(&module.as_str());
    }
    // A deployment or an upgrade, which the host-call lift writes as a
    // method of `env.deployer()` (`pattern/host_calls.rs`).
    if let SorobanExpr::MethodCall { object, method, .. } = e
        && matches!(
            method.as_str(),
            "deploy" | "deploy_v2" | "update_current_contract_wasm"
        )
        && matches!(
            object.as_ref(),
            SorobanExpr::MethodCall { method, .. } if method == "deployer" || method == "with_address"
        )
    {
        return true;
    }
    matches!(
        e,
        SorobanExpr::InvokeContract { .. }
            | SorobanExpr::TryInvokeContract { .. }
            | SorobanExpr::StorageSet { .. }
            | SorobanExpr::StorageRemove { .. }
            | SorobanExpr::StorageExtendTtl { .. }
            | SorobanExpr::ExtendInstanceAndCodeTtl { .. }
            | SorobanExpr::RequireAuth(_)
            | SorobanExpr::RequireAuthForArgs { .. }
            | SorobanExpr::AuthorizeAsCurrContract(_)
            | SorobanExpr::PublishEvent { .. }
            | SorobanExpr::PrngReseed(_)
            | SorobanExpr::PrngBytesNew(_)
            | SorobanExpr::PrngU64InRange { .. }
            | SorobanExpr::PrngVecShuffle(_)
            | SorobanExpr::Log(_)
    )
}

/// Whether `value` makes a call or a change ([`is_call_or_change`]) at any
/// depth.
fn makes_a_call_or_change(value: &SorobanExpr) -> bool {
    contains_expr(value, &is_call_or_change)
}

/// Whether `value` is a list one of whose items is an effect of its own
/// ([`expr_has_side_effects`]: a storage read among them, which fails
/// where the key is missing). Each item of a list is made, so the list
/// cannot be dropped around it: a list of two tokens read from storage,
/// built for a consumer the walk lost, took the read of the second with
/// it. Only an item itself: a field of a struct read from storage is one
/// of several copies of that read.
fn is_a_list_with_an_effect_for_an_item(value: &SorobanExpr) -> bool {
    let SorobanExpr::VecConstruct(items) = value else {
        return false;
    };
    items.iter().any(|item| {
        let mut item = item;
        while let SorobanExpr::ValConvert { value, .. } = item {
            item = value;
        }
        expr_has_side_effects(item)
    })
}

/// Whether `test` holds for `e` or for an expression inside it.
fn contains_expr(e: &SorobanExpr, test: &dyn Fn(&SorobanExpr) -> bool) -> bool {
    if test(e) {
        return true;
    }
    let mut found = false;
    crate::ir::correctness::for_each_subexpr(e, &mut |child| {
        found = found || contains_expr(child, test);
    });
    found
}

/// What is left of a value nobody reads, as statements: nothing when it
/// does nothing; itself when it is an effect; otherwise the effects inside
/// it, in the order it makes them, when arithmetic, comparisons and
/// conversions are all that stands around them (`<call> - x` leaves
/// `<call>;`). An effect anywhere else (a choice's arm, an argument) may not
/// run every time, and the value is kept whole.
fn remains_of_unread_value(value: SorobanExpr) -> Vec<SorobanStmt> {
    fn always_made(e: &SorobanExpr, out: &mut Vec<SorobanExpr>) -> bool {
        if expr_has_side_effects(e) {
            out.push(e.clone());
            return true;
        }
        match e {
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
            | SorobanExpr::Ge(a, b) => always_made(a, out) && always_made(b, out),
            SorobanExpr::Not(a)
            | SorobanExpr::ValConvert { value: a, .. }
            | SorobanExpr::CastAs { value: a, .. } => always_made(a, out),
            // Every item of a list is made, in order.
            SorobanExpr::VecConstruct(items) => items.iter().all(|i| always_made(i, out)),
            _ => !contains_expr(e, &expr_has_side_effects),
        }
    }
    if expr_has_side_effects(&value) {
        return vec![SorobanStmt::Expr(value)];
    }
    if !makes_a_call_or_change(&value) && !is_a_list_with_an_effect_for_an_item(&value) {
        return Vec::new();
    }
    let mut effects = Vec::new();
    if always_made(&value, &mut effects) {
        cov_mark::hit!(unread_value_left_its_effects);
        effects.into_iter().map(SorobanStmt::Expr).collect()
    } else {
        vec![SorobanStmt::Expr(value)]
    }
}

/// The storage keys `value` reads, at any depth.
fn storage_reads(value: &SorobanExpr) -> Vec<(StorageType, &SorobanExpr)> {
    let mut reads = Vec::new();
    let mut stack = vec![value];
    while let Some(e) = stack.pop() {
        if let SorobanExpr::StorageGet {
            storage_type, key, ..
        }
        | SorobanExpr::StorageHas { storage_type, key } = e
        {
            reads.push((*storage_type, key.as_ref()));
        }
        stack.extend(expr_children(e));
    }
    reads
}

/// Whether two storage keys may be one: always, unless each starts with a
/// name (a variant, a symbol, a string) and the names differ. `Balance(a)`
/// and `Balance(b)` are one key when `a == b`.
fn keys_may_be_one(a: &SorobanExpr, b: &SorobanExpr) -> bool {
    fn head(k: &SorobanExpr) -> Option<&str> {
        match k {
            SorobanExpr::SymbolLiteral(s) | SorobanExpr::StringLiteral(s) => Some(s),
            SorobanExpr::EnumConstruct { variant, .. } => Some(variant),
            SorobanExpr::VecConstruct(items) => head(items.first()?),
            _ => None,
        }
    }
    match (head(a), head(b)) {
        (Some(x), Some(y)) => x == y,
        _ => true,
    }
}

/// Whether a statement of `stmts`, at any depth, may write a key `reads`
/// reads: a read of it before is not a read of it after (issue #66: the
/// Soroswap factory's `NewPairEvent` gave the pair count from before the new
/// pair). A contract call cannot: the host refuses reentry.
fn may_write_any(stmts: &[SorobanStmt], reads: &[(StorageType, &SorobanExpr)]) -> bool {
    if reads.is_empty() {
        return false;
    }
    let mut found = false;
    crate::ir::correctness::for_each_expr_in_stmts(stmts, &mut |e| {
        found = found
            || crate::ir::correctness::expr_any(e, &|e| match e {
                SorobanExpr::StorageSet {
                    storage_type, key, ..
                }
                | SorobanExpr::StorageRemove { storage_type, key } => reads
                    .iter()
                    .any(|(st, k)| st == storage_type && keys_may_be_one(k, key)),
                SorobanExpr::RawHostCall { .. } => true,
                _ => false,
            });
    });
    found
}

/// Whether reading `value` at the first use of `var_idx` in `rest`, the
/// statements after its binding, may read storage they wrote in between. The
/// statement that uses it reads its operands first, unless it holds a body.
fn storage_changes_before_use(value: &SorobanExpr, idx: u32, rest: &[SorobanStmt]) -> bool {
    let reads = storage_reads(value);
    if reads.is_empty() {
        return false;
    }
    let at = (0..rest.len())
        .find(|i| count_local_uses(&rest[*i..=*i], idx).0 > 0)
        .unwrap_or(rest.len());
    let body = rest.get(at).is_some_and(|s| {
        !matches!(
            s,
            SorobanStmt::Expr(_)
                | SorobanStmt::Let { .. }
                | SorobanStmt::Assign { .. }
                | SorobanStmt::Return(_)
        )
    });
    let end = if body { at + 1 } else { at };
    may_write_any(&rest[..end], &reads)
}

/// Drop `stmts[at]`, `let var_idx = v`, and read `var_earlier`, bound to the
/// same `v`, at every use of it: every one, or the uses after the first name
/// a binding that is gone, and [`bind_unbound_locals`] gives them the value
/// of whatever stands before them (issue #66: comet's pool exits wrote the
/// contract's balance under `Balance(contains_key(..))`). Up to the next
/// `let` of the same name in this list, whose uses are its own. `false`,
/// with nothing changed, when a nested list binds the name again.
fn merge_binding(stmts: &mut Vec<SorobanStmt>, at: usize, idx: u32, earlier: u32) -> bool {
    let name = format!("var_{idx}");
    let end = at + 1 + find_next_redef(&stmts[at + 1..], &name);
    let mut bound = Vec::new();
    let_names_anywhere(&stmts[at + 1..end], &mut bound);
    if idx == earlier || bound.contains(&name) {
        return false;
    }
    stmts.remove(at);
    let to = SorobanExpr::Local(earlier);
    while substitute_local(&mut stmts[at..end - 1], idx, &to) {}
    true
}

/// Recurse `remove_redundant_lets` into nested statement scopes.
/// Resolve unbound Local(N) inside ValConvert expressions by finding a
/// Let binding with matching type and FieldAccess value.
///
/// Pattern: `ValConvert { Local(N), "i128" }` where var_N has no Let binding,
/// but `Let { var_M = ValConvert { FieldAccess { "amount" }, "i128" } }` exists.
/// Replace Local(N) → Local(M) so the FieldAccess is used instead.
fn resolve_valconvert_locals(stmts: &mut [SorobanStmt]) {
    // Collect defined locals and typed FieldAccess bindings
    let mut defined: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut typed_field_bindings: Vec<(u32, String)> = Vec::new(); // (idx, target_type)

    for stmt in stmts.iter() {
        if let SorobanStmt::Let { name, value, .. } = stmt
            && let Some(idx) = let_name_to_local_idx(name)
        {
            defined.insert(idx);
            if let SorobanExpr::ValConvert {
                value: inner,
                target_type,
            } = value
                && matches!(inner.as_ref(), SorobanExpr::FieldAccess { .. })
            {
                typed_field_bindings.push((idx, target_type.clone()));
            }
        }
    }

    if typed_field_bindings.is_empty() {
        return;
    }

    // Walk all expressions and replace unbound Local(N) in ValConvert
    for stmt in stmts.iter_mut() {
        resolve_valconvert_in_stmt(stmt, &defined, &typed_field_bindings);
    }
}

fn resolve_valconvert_in_stmt(
    stmt: &mut SorobanStmt,
    defined: &std::collections::HashSet<u32>,
    bindings: &[(u32, String)],
) {
    match stmt {
        SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => {
            resolve_valconvert_in_expr(e, defined, bindings);
        }
        SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => {
            resolve_valconvert_in_expr(value, defined, bindings);
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            resolve_valconvert_in_expr(condition, defined, bindings);
            for s in then_body {
                resolve_valconvert_in_stmt(s, defined, bindings);
            }
            for s in else_body {
                resolve_valconvert_in_stmt(s, defined, bindings);
            }
        }
        SorobanStmt::Match { arms, .. } => {
            for arm in arms {
                for s in &mut arm.body {
                    resolve_valconvert_in_stmt(s, defined, bindings);
                }
            }
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
            for s in body {
                resolve_valconvert_in_stmt(s, defined, bindings);
            }
        }
        _ => {}
    }
}

fn resolve_valconvert_in_expr(
    expr: &mut SorobanExpr,
    defined: &std::collections::HashSet<u32>,
    bindings: &[(u32, String)],
) {
    match expr {
        SorobanExpr::ValConvert { value, target_type } => {
            if let SorobanExpr::Local(idx) = value.as_ref()
                && !defined.contains(idx)
                && let Some((binding_idx, _)) = bindings.iter().find(|(_, t)| t == target_type)
            {
                **value = SorobanExpr::Local(*binding_idx);
            }
            resolve_valconvert_in_expr(value, defined, bindings);
        }
        SorobanExpr::InvokeContract { args, address, .. }
        | SorobanExpr::TryInvokeContract { args, address, .. } => {
            resolve_valconvert_in_expr(address, defined, bindings);
            for arg in args {
                resolve_valconvert_in_expr(arg, defined, bindings);
            }
        }
        SorobanExpr::VecConstruct(elems) | SorobanExpr::TupleConstruct(elems) => {
            for e in elems {
                resolve_valconvert_in_expr(e, defined, bindings);
            }
        }
        SorobanExpr::Add(a, b) | SorobanExpr::Sub(a, b) | SorobanExpr::Mul(a, b) => {
            resolve_valconvert_in_expr(a, defined, bindings);
            resolve_valconvert_in_expr(b, defined, bindings);
        }
        _ => {}
    }
}

fn recurse_nested(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: remove_redundant_lets(then_body),
            else_body: remove_redundant_lets(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: remove_redundant_lets(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: remove_redundant_lets(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(remove_redundant_lets(stmts)),
        other => other,
    }
}

/// If `name` has the form `var_N`, return `Some(N)`.
/// Named lets (e.g. "key", "result") are never auto-inlined.
fn let_name_to_local_idx(name: &str) -> Option<u32> {
    name.strip_prefix("var_").and_then(|s| s.parse().ok())
}

/// The `Let` at `at`, which redefines `var_{idx}`, evaluates its value before
/// its new binding exists: a read of `var_{idx}` there is of the binding a
/// dead-store pass just dropped, since uses are counted only before the
/// redefinition (`let v = q.current; let v = Quota { current: v, .. }`).
/// Left as it is, the read names whatever else codegen calls that local
/// (fxdao-oracle stored a `CoreData` as its quota count, issue #80).
///
/// The read becomes `dropped`, the dropped binding's value, when that value
/// reads only parameters: nothing between the two `let`s changes it. Any
/// other value is a lift-time value the passes here do not keep, and the
/// read is a hole.
fn replace_redefining_let_read(
    stmts: &mut [SorobanStmt],
    at: usize,
    idx: u32,
    dropped: Option<SorobanExpr>,
) {
    if let Some(SorobanStmt::Let { value, .. }) = stmts.get_mut(at) {
        let with = dropped.clone().unwrap_or(SorobanExpr::UnknownVal);
        // Every read, however deeply wrapped (`Some(..)`, `..?`, a fold's
        // seed): one left behind would name whatever else codegen calls
        // the local (PR #167 review).
        let hit = std::cell::Cell::new(false);
        *value = replace_local_reads(
            std::mem::replace(value, SorobanExpr::UnknownVal),
            idx,
            &with,
            &hit,
        );
        let replaced = hit.get();
        if replaced && dropped.is_some() {
            cov_mark::hit!(redefining_let_read_of_param_value_inlined);
        } else if replaced {
            cov_mark::hit!(redefining_let_read_of_dead_binding_holed);
        }
    }
}

/// `e` with every read of local `idx` replaced by `with`; `hit` records
/// whether there was one.
fn replace_local_reads(
    e: SorobanExpr,
    idx: u32,
    with: &SorobanExpr,
    hit: &std::cell::Cell<bool>,
) -> SorobanExpr {
    match e {
        SorobanExpr::Local(i) if i == idx => {
            hit.set(true);
            with.clone()
        }
        other => {
            crate::ir::correctness::map_subexprs(other, &|x| replace_local_reads(x, idx, with, hit))
        }
    }
}

/// An immutable binding of a constant: a parameter or a literal
/// ([`reads_only_params`]), a symbol or a text. Nothing runs in it.
fn is_a_binding_of_a_constant(stmt: &SorobanStmt) -> bool {
    matches!(
        stmt,
        SorobanStmt::Let { mutable: false, value, .. }
            if reads_only_params(value)
                || matches!(
                    value,
                    SorobanExpr::SymbolLiteral(_) | SorobanExpr::StringLiteral(_)
                )
    )
}

/// `e` is built from parameters and literals only (field reads and
/// conversions of them): its value cannot change within a function.
fn reads_only_params(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::Param(_)
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U32Literal(_)
        | SorobanExpr::U64Literal(_) => true,
        SorobanExpr::FieldAccess { object: v, .. }
        | SorobanExpr::ValConvert { value: v, .. }
        | SorobanExpr::CastAs { value: v, .. } => reads_only_params(v),
        _ => false,
    }
}

/// A hole, or a method call or a field read on one: nothing known.
fn is_rooted_in_a_hole(e: &SorobanExpr) -> bool {
    match e {
        SorobanExpr::UnknownVal => true,
        SorobanExpr::MethodCall { object, .. } | SorobanExpr::FieldAccess { object, .. } => {
            is_rooted_in_a_hole(object)
        }
        _ => false,
    }
}

/// The names bound by a `let` or assigned in a scope nested in `stmts` (an
/// arm, a loop body, a block), into `out`.
fn names_taken_in_nested_scopes(
    stmts: &[SorobanStmt],
    nested: bool,
    out: &mut std::collections::HashSet<String>,
) {
    for s in stmts {
        match s {
            SorobanStmt::Let { name, .. } | SorobanStmt::Assign { target: name, .. } => {
                if nested {
                    out.insert(name.clone());
                }
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                names_taken_in_nested_scopes(then_body, true, out);
                names_taken_in_nested_scopes(else_body, true, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for a in arms {
                    names_taken_in_nested_scopes(&a.body, true, out);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                names_taken_in_nested_scopes(body, true, out)
            }
            SorobanStmt::For { body, .. } => names_taken_in_nested_scopes(body, true, out),
            _ => {}
        }
    }
}

/// Find the index of the next `Let` statement that redefines the same variable.
/// Returns `stmts.len()` if no redefinition is found.
fn find_next_redef(stmts: &[SorobanStmt], name: &str) -> usize {
    for (j, stmt) in stmts.iter().enumerate() {
        if let SorobanStmt::Let { name: n, .. } = stmt
            && n == name
        {
            return j;
        }
    }
    stmts.len()
}

/// Remove all `Assign { target: name }` statements from a slice of statements,
/// recursing into match/if/loop/block bodies. If the assign's value has side
/// effects, convert to `Expr(value)` instead of dropping entirely.
fn remove_dead_assigns(stmts: &mut [SorobanStmt], name: &str) {
    let limit = find_next_redef(stmts, name);
    for stmt in stmts.iter_mut().take(limit) {
        remove_dead_assigns_stmt(stmt, name);
    }
}

fn remove_dead_assigns_stmt(stmt: &mut SorobanStmt, name: &str) {
    match stmt {
        SorobanStmt::Match { arms, .. } => {
            for arm in arms {
                remove_dead_assigns_from_body(&mut arm.body, name);
            }
        }
        SorobanStmt::If {
            then_body,
            else_body,
            ..
        } => {
            remove_dead_assigns_from_body(then_body, name);
            remove_dead_assigns_from_body(else_body, name);
        }
        SorobanStmt::Loop { body } => {
            remove_dead_assigns_from_body(body, name);
        }
        SorobanStmt::Block(body) => {
            remove_dead_assigns_from_body(body, name);
        }
        _ => {}
    }
}

fn remove_dead_assigns_from_body(body: &mut Vec<SorobanStmt>, name: &str) {
    for mut stmt in std::mem::take(body) {
        match stmt {
            SorobanStmt::Assign { target, value } if target == name => {
                body.extend(remains_of_unread_value(value));
            }
            _ => {
                remove_dead_assigns_stmt(&mut stmt, name);
                body.push(stmt);
            }
        }
    }
}

/// Count how many times `Local(idx)` appears in `stmts`.
/// Returns `(count, any_use_inside_loop)`.
/// True when `value` reads a variable that is assigned between the binding
/// `var_{idx}` and its use in `rest`: in a statement before the one holding
/// the use, or anywhere inside that statement when it is a compound one
/// (the assignment may then run first).
fn reads_var_assigned_before_use(value: &SorobanExpr, idx: u32, rest: &[SorobanStmt]) -> bool {
    let Some(j) = (0..rest.len()).find(|j| count_local_uses(&rest[*j..=*j], idx).0 > 0) else {
        return false;
    };
    let compound = matches!(
        rest[j],
        SorobanStmt::If { .. }
            | SorobanStmt::Match { .. }
            | SorobanStmt::Loop { .. }
            | SorobanStmt::For { .. }
            | SorobanStmt::Block(_)
    );
    let rest = if compound { &rest[..=j] } else { &rest[..j] };
    let mut names = Vec::new();
    assigned_var_names(rest, &mut names);
    if !names.is_empty() && expr_reads_any_var(value, &names) {
        cov_mark::hit!(let_reading_reassigned_var_not_inlined);
        return true;
    }
    // A `let` of the same name in between shadows the variable: the
    // inlined read would name the new binding (`let b = a; let a = c;
    // S { x: b }` is not `S { x: a }` — fxdao's `clone_pool` copied a
    // pool's `factor` into its `deposits`; issue #66).
    names.clear();
    let_names_anywhere(rest, &mut names);
    if !names.is_empty() && expr_reads_any_var(value, &names) {
        cov_mark::hit!(let_reading_shadowed_var_not_inlined);
        return true;
    }
    false
}

/// Every `Let` name in `stmts`, at any depth.
fn let_names_anywhere(stmts: &[SorobanStmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            SorobanStmt::Let { name, .. } => out.push(name.clone()),
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                let_names_anywhere(then_body, out);
                let_names_anywhere(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    let_names_anywhere(&arm.body, out);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => let_names_anywhere(body, out),
            _ => {}
        }
    }
}

/// Every `Assign` target in `stmts`, at any depth.
fn assigned_var_names(stmts: &[SorobanStmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            SorobanStmt::Assign { target, .. } => out.push(target.clone()),
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                assigned_var_names(then_body, out);
                assigned_var_names(else_body, out);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    assigned_var_names(&arm.body, out);
                }
            }
            SorobanStmt::Loop { body }
            | SorobanStmt::Block(body)
            | SorobanStmt::For { body, .. } => assigned_var_names(body, out),
            _ => {}
        }
    }
}

/// True when `e` reads one of the variables in `names`.
fn expr_reads_any_var(e: &SorobanExpr, names: &[String]) -> bool {
    match e {
        SorobanExpr::Local(i) => names.contains(&format!("var_{i}")),
        SorobanExpr::NamedLocal(n) => names.contains(n),
        _ => crate::pipeline::child_exprs(e)
            .iter()
            .any(|c| expr_reads_any_var(c, names)),
    }
}

fn count_local_uses(stmts: &[SorobanStmt], idx: u32) -> (u32, bool) {
    count_local_in_stmts(stmts, idx, false)
}

fn count_local_in_stmts(stmts: &[SorobanStmt], idx: u32, inside_loop: bool) -> (u32, bool) {
    let mut count = 0u32;
    let mut any_loop = false;
    for stmt in stmts {
        let (c, l) = count_local_in_stmt(stmt, idx, inside_loop);
        count += c;
        any_loop |= l;
    }
    (count, any_loop)
}

fn count_local_in_stmt(stmt: &SorobanStmt, idx: u32, inside_loop: bool) -> (u32, bool) {
    match stmt {
        SorobanStmt::Expr(e) => {
            let c = count_local_in_expr(e, idx);
            (c, inside_loop && c > 0)
        }
        SorobanStmt::Let { value, .. } => {
            let c = count_local_in_expr(value, idx);
            (c, inside_loop && c > 0)
        }
        SorobanStmt::Assign { value, .. } => {
            let c = count_local_in_expr(value, idx);
            (c, inside_loop && c > 0)
        }
        SorobanStmt::Return(Some(e)) => {
            let c = count_local_in_expr(e, idx);
            (c, inside_loop && c > 0)
        }
        SorobanStmt::Return(None)
        | SorobanStmt::Comment(_)
        | SorobanStmt::Break
        | SorobanStmt::Continue => (0, false),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            let cc = count_local_in_expr(condition, idx);
            let (tc, tl) = count_local_in_stmts(then_body, idx, inside_loop);
            let (ec, el) = count_local_in_stmts(else_body, idx, inside_loop);
            (cc + tc + ec, (inside_loop && cc > 0) | tl | el)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            let sc = count_local_in_expr(scrutinee, idx);
            let mut total = sc;
            let mut any_loop = inside_loop && sc > 0;
            for arm in arms {
                let (c, l) = count_local_in_stmts(&arm.body, idx, inside_loop);
                total += c;
                any_loop |= l;
            }
            (total, any_loop)
        }
        SorobanStmt::Loop { body } => {
            // Any use inside a loop body is flagged as in_loop.
            let (c, _) = count_local_in_stmts(body, idx, true);
            (c, c > 0)
        }
        SorobanStmt::For {
            start, end, body, ..
        } => {
            let sc = count_local_in_expr(start, idx);
            let ec = count_local_in_expr(end, idx);
            let (bc, _) = count_local_in_stmts(body, idx, true);
            let total = sc + ec + bc;
            (total, total > 0)
        }
        SorobanStmt::Block(stmts) => count_local_in_stmts(stmts, idx, inside_loop),
    }
}

/// Uses of local `idx` in the positions `stmt` evaluates UNCONDITIONALLY,
/// before any nested body runs: a plain statement's own expression, an
/// `if` condition, a `match` scrutinee. Uses inside branch arms, loop
/// bodies or loop bounds do not count.
fn count_unconditional_uses(stmt: &SorobanStmt, idx: u32) -> u32 {
    match stmt {
        SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => count_unconditional_in_expr(e, idx),
        SorobanStmt::Let { value, .. } | SorobanStmt::Assign { value, .. } => {
            count_unconditional_in_expr(value, idx)
        }
        SorobanStmt::If { condition, .. } => count_unconditional_in_expr(condition, idx),
        SorobanStmt::Match { scrutinee, .. } => count_unconditional_in_expr(scrutinee, idx),
        _ => 0,
    }
}

/// Reads of `Local(idx)` that run whenever `expr` is evaluated. An arm of a
/// [`SorobanExpr::Select`] runs only when its condition picks it, so a read
/// there is not one of them: moving a trapping value into an arm would skip
/// the trap on the other path. Only the condition counts.
fn count_unconditional_in_expr(expr: &SorobanExpr, idx: u32) -> u32 {
    count_local_in_expr(expr, idx) - count_local_in_select_arms(expr, idx)
}

/// Reads of `Local(idx)` inside the arms of any `Select` in `expr`.
fn count_local_in_select_arms(expr: &SorobanExpr, idx: u32) -> u32 {
    match expr {
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            count_local_in_select_arms(cond, idx)
                + count_local_in_expr(then_val, idx)
                + count_local_in_expr(else_val, idx)
        }
        other => expr_children(other)
            .into_iter()
            .map(|c| count_local_in_select_arms(c, idx))
            .sum(),
    }
}

fn count_local_in_expr(expr: &SorobanExpr, idx: u32) -> u32 {
    match expr {
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            count_local_in_expr(cond, idx)
                + count_local_in_expr(then_val, idx)
                + count_local_in_expr(else_val, idx)
        }
        SorobanExpr::Local(i) => u32::from(*i == idx),
        // Binary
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
        | SorobanExpr::Or(a, b) => count_local_in_expr(a, idx) + count_local_in_expr(b, idx),
        // Unary
        SorobanExpr::Not(a)
        | SorobanExpr::RequireAuth(a)
        | SorobanExpr::AuthorizeAsCurrContract(a)
        | SorobanExpr::PanicWithError(a)
        | SorobanExpr::PrngReseed(a)
        | SorobanExpr::PrngBytesNew(a)
        | SorobanExpr::PrngVecShuffle(a)
        | SorobanExpr::StrkeyToAddress(a)
        | SorobanExpr::AddressToStrkey(a)
        | SorobanExpr::ErrorFromCode(a)
        | SorobanExpr::CryptoSha256(a)
        | SorobanExpr::CryptoKeccak256(a)
        // Not `ValTag`: a tag test can become a hole, and a call inlined
        // into one would go with it (aqua's `get_reward_config`).
        | SorobanExpr::Some(a)
        | SorobanExpr::Try(a) => count_local_in_expr(a, idx),
        SorobanExpr::ValConvert { value, .. } | SorobanExpr::CastAs { value, .. } => {
            count_local_in_expr(value, idx)
        }
        SorobanExpr::FieldAccess { object, .. } => count_local_in_expr(object, idx),
        // Storage
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => count_local_in_expr(key, idx),
        SorobanExpr::StorageSet { key, value, .. } => {
            count_local_in_expr(key, idx) + count_local_in_expr(value, idx)
        }
        SorobanExpr::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => {
            count_local_in_expr(key, idx)
                + count_local_in_expr(threshold, idx)
                + count_local_in_expr(extend_to, idx)
        }
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => count_local_in_expr(threshold, idx) + count_local_in_expr(extend_to, idx),
        SorobanExpr::RequireAuthForArgs { address, args } => {
            count_local_in_expr(address, idx) + count_local_in_expr(args, idx)
        }
        SorobanExpr::PublishEvent { topics, data, .. } => {
            topics
                .iter()
                .map(|t| count_local_in_expr(t, idx))
                .sum::<u32>()
                + count_local_in_expr(data, idx)
        }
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
            count_local_in_expr(address, idx)
                + count_local_in_expr(function, idx)
                + args
                    .iter()
                    .map(|a| count_local_in_expr(a, idx))
                    .sum::<u32>()
        }
        SorobanExpr::StructConstruct { fields, .. } => fields
            .iter()
            .map(|(_, v)| count_local_in_expr(v, idx))
            .sum(),
        SorobanExpr::EnumConstruct { fields, .. } => {
            fields.iter().map(|f| count_local_in_expr(f, idx)).sum()
        }
        SorobanExpr::TupleConstruct(items) | SorobanExpr::VecConstruct(items) => {
            items.iter().map(|i| count_local_in_expr(i, idx)).sum()
        }
        SorobanExpr::MapConstruct(pairs) => pairs
            .iter()
            .map(|(k, v)| count_local_in_expr(k, idx) + count_local_in_expr(v, idx))
            .sum(),
        SorobanExpr::MethodCall { object, args, .. } => {
            count_local_in_expr(object, idx)
                + args
                    .iter()
                    .map(|a| count_local_in_expr(a, idx))
                    .sum::<u32>()
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            count_local_in_expr(public_key, idx)
                + count_local_in_expr(message, idx)
                + count_local_in_expr(signature, idx)
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            count_local_in_expr(msg_digest, idx)
                + count_local_in_expr(signature, idx)
                + count_local_in_expr(recovery_id, idx)
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            count_local_in_expr(low, idx) + count_local_in_expr(high, idx)
        }
        SorobanExpr::Log(args) | SorobanExpr::RawHostCall { args, .. } => {
            args.iter().map(|a| count_local_in_expr(a, idx)).sum()
        }
        // Leaves: literals, Param, Env, LedgerX, ContractError
        _ => 0,
    }
}

/// Replace the **first** occurrence of `Local(idx)` in `stmts` with `value`.
/// Returns `true` when the substitution was performed.
fn substitute_local(stmts: &mut [SorobanStmt], idx: u32, value: &SorobanExpr) -> bool {
    for stmt in stmts.iter_mut() {
        if substitute_local_in_stmt(stmt, idx, value) {
            return true;
        }
    }
    false
}

fn substitute_local_in_stmt(stmt: &mut SorobanStmt, idx: u32, value: &SorobanExpr) -> bool {
    match stmt {
        SorobanStmt::Expr(e) => substitute_local_in_expr(e, idx, value),
        SorobanStmt::Let { value: v, .. } => substitute_local_in_expr(v, idx, value),
        SorobanStmt::Assign { value: v, .. } => substitute_local_in_expr(v, idx, value),
        SorobanStmt::Return(Some(e)) => substitute_local_in_expr(e, idx, value),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            substitute_local_in_expr(condition, idx, value)
                || substitute_local(then_body, idx, value)
                || substitute_local(else_body, idx, value)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            if substitute_local_in_expr(scrutinee, idx, value) {
                return true;
            }
            for arm in arms.iter_mut() {
                if substitute_local(&mut arm.body, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanStmt::Loop { body } => substitute_local(body, idx, value),
        SorobanStmt::Block(stmts) => substitute_local(stmts, idx, value),
        _ => false,
    }
}

fn substitute_local_in_expr(expr: &mut SorobanExpr, idx: u32, value: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            substitute_local_in_expr(cond, idx, value)
                || substitute_local_in_expr(then_val, idx, value)
                || substitute_local_in_expr(else_val, idx, value)
        }
        SorobanExpr::Local(i) if *i == idx => {
            *expr = value.clone();
            true
        }
        // Binary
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
        | SorobanExpr::Or(a, b) => {
            substitute_local_in_expr(a, idx, value) || substitute_local_in_expr(b, idx, value)
        }
        // Unary
        SorobanExpr::Not(a)
        | SorobanExpr::RequireAuth(a)
        | SorobanExpr::AuthorizeAsCurrContract(a)
        | SorobanExpr::PanicWithError(a)
        | SorobanExpr::PrngReseed(a)
        | SorobanExpr::PrngBytesNew(a)
        | SorobanExpr::PrngVecShuffle(a)
        | SorobanExpr::StrkeyToAddress(a)
        | SorobanExpr::AddressToStrkey(a)
        | SorobanExpr::ErrorFromCode(a)
        | SorobanExpr::CryptoSha256(a)
        | SorobanExpr::CryptoKeccak256(a)
        | SorobanExpr::Some(a)
        | SorobanExpr::Try(a) => substitute_local_in_expr(a, idx, value),
        SorobanExpr::ValConvert { value: v, .. } | SorobanExpr::CastAs { value: v, .. } => {
            substitute_local_in_expr(v, idx, value)
        }
        SorobanExpr::FieldAccess { object, .. } => substitute_local_in_expr(object, idx, value),
        // Storage
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => substitute_local_in_expr(key, idx, value),
        SorobanExpr::StorageSet {
            key, value: val, ..
        } => substitute_local_in_expr(key, idx, value) || substitute_local_in_expr(val, idx, value),
        SorobanExpr::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => {
            substitute_local_in_expr(key, idx, value)
                || substitute_local_in_expr(threshold, idx, value)
                || substitute_local_in_expr(extend_to, idx, value)
        }
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => {
            substitute_local_in_expr(threshold, idx, value)
                || substitute_local_in_expr(extend_to, idx, value)
        }
        SorobanExpr::RequireAuthForArgs { address, args } => {
            substitute_local_in_expr(address, idx, value)
                || substitute_local_in_expr(args, idx, value)
        }
        SorobanExpr::PublishEvent { topics, data, .. } => {
            for t in topics.iter_mut() {
                if substitute_local_in_expr(t, idx, value) {
                    return true;
                }
            }
            substitute_local_in_expr(data, idx, value)
        }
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
            if substitute_local_in_expr(address, idx, value) {
                return true;
            }
            if substitute_local_in_expr(function, idx, value) {
                return true;
            }
            for a in args.iter_mut() {
                if substitute_local_in_expr(a, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::StructConstruct { fields, .. } => {
            for (_, v) in fields.iter_mut() {
                if substitute_local_in_expr(v, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::EnumConstruct { fields, .. } => {
            for f in fields.iter_mut() {
                if substitute_local_in_expr(f, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::TupleConstruct(items) | SorobanExpr::VecConstruct(items) => {
            for item in items.iter_mut() {
                if substitute_local_in_expr(item, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::MapConstruct(pairs) => {
            for (k, v) in pairs.iter_mut() {
                if substitute_local_in_expr(k, idx, value) {
                    return true;
                }
                if substitute_local_in_expr(v, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::MethodCall { object, args, .. } => {
            if substitute_local_in_expr(object, idx, value) {
                return true;
            }
            for a in args.iter_mut() {
                if substitute_local_in_expr(a, idx, value) {
                    return true;
                }
            }
            false
        }
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            substitute_local_in_expr(public_key, idx, value)
                || substitute_local_in_expr(message, idx, value)
                || substitute_local_in_expr(signature, idx, value)
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            substitute_local_in_expr(msg_digest, idx, value)
                || substitute_local_in_expr(signature, idx, value)
                || substitute_local_in_expr(recovery_id, idx, value)
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            substitute_local_in_expr(low, idx, value) || substitute_local_in_expr(high, idx, value)
        }
        SorobanExpr::Log(args) | SorobanExpr::RawHostCall { args, .. } => {
            for a in args.iter_mut() {
                if substitute_local_in_expr(a, idx, value) {
                    return true;
                }
            }
            false
        }
        // Leaves: literals, Param, Env, LedgerX, ContractError, etc.
        _ => false,
    }
}

/// True when a compared operand holds a value the lift lost: equal-looking
/// operands then need not be equal.
fn compare_has_hole(e: &SorobanExpr) -> bool {
    let hole = expr_contains(e, &SorobanExpr::UnknownVal);
    if hole {
        cov_mark::hit!(self_compare_with_hole_kept);
    }
    hole
}

/// Returns true for expressions that call out to the host environment or have
/// observable side effects.  Such lets are never inlined (even with one use)
/// because moving the call from a guaranteed-execute position into a
/// conditional branch would change semantics.
/// Crate-visible [`expr_has_side_effects`].
pub(crate) fn expr_has_side_effects_pub(expr: &SorobanExpr) -> bool {
    expr_has_side_effects(expr)
}

fn expr_has_side_effects(expr: &SorobanExpr) -> bool {
    // A type annotation around a TRAPPING storage read is still that read:
    // `CastAs { StorageGet { on_missing: panic_with_error!(..) } }` (the
    // fallible-getter recoveries) panics on a missing key, so deleting an
    // unused binding of it drops the panic, and relocating it past a later
    // `set` reads a different value (issue #67); `.unwrap()` traps the same
    // way. A plain typed read (`on_missing: None`, the storage try-get
    // lowering) is the bare `StorageGet` below with an annotation, so it is
    // treated the same: treated as pure, the CSE pass merged a read made
    // after a `set` of the same key into the one made before it, and the
    // caller used the old value (PR #94 review). Deliberately narrow: the
    // defaulting forms (`unwrap_or(..)`) cannot trap and stay droppable.
    if let SorobanExpr::CastAs { value, .. } = expr
        && let SorobanExpr::StorageGet {
            on_missing, unwrap, ..
        } = value.as_ref()
        && (*unwrap
            || matches!(
                on_missing.as_deref(),
                None | Some(SorobanExpr::PanicWithError(_))
            ))
    {
        return true;
    }
    // A choice with an arm that fails is a check, whether or not its value
    // is read: the number of a name, failing for an unknown one (issue #66:
    // aqua's roles; PR #273 review).
    fn fails(e: &SorobanExpr) -> bool {
        match e {
            SorobanExpr::Panic | SorobanExpr::PanicWithError(_) => true,
            SorobanExpr::Select {
                then_val, else_val, ..
            } => fails(then_val) || fails(else_val),
            _ => false,
        }
    }
    if matches!(expr, SorobanExpr::Select { .. }) && fails(expr) {
        return true;
    }
    matches!(
        expr,
        SorobanExpr::StorageGet { .. }
            | SorobanExpr::StorageSet { .. }
            | SorobanExpr::StorageHas { .. }
            | SorobanExpr::StorageRemove { .. }
            | SorobanExpr::StorageExtendTtl { .. }
            | SorobanExpr::ExtendInstanceAndCodeTtl { .. }
            | SorobanExpr::RequireAuth(_)
            | SorobanExpr::RequireAuthForArgs { .. }
            | SorobanExpr::AuthorizeAsCurrContract(_)
            | SorobanExpr::PublishEvent { .. }
            | SorobanExpr::InvokeContract { .. }
            | SorobanExpr::TryInvokeContract { .. }
            | SorobanExpr::RawHostCall { .. }
            | SorobanExpr::PrngReseed(_)
            | SorobanExpr::PrngBytesNew(_)
            | SorobanExpr::PrngU64InRange { .. }
            | SorobanExpr::PrngVecShuffle(_)
            | SorobanExpr::Log(_)
    ) || matches!(
        expr,
        SorobanExpr::MethodCall { method, .. } if method != "len" && method != "id" && method != "address"
    )
    // Pure reads: LedgerSequence, LedgerTimestamp, LedgerNetworkId,
    // CurrentContractAddress, MaxLiveUntilLedger, StrkeyToAddress,
    // AddressToStrkey — these don't modify state and can be safely
    // inlined or dropped if unused.
}

// ---------------------------------------------------------------------------
// Recover storage keys from match scrutinees
// ---------------------------------------------------------------------------

/// When a `match param { EnumVariant => storage_op(&todo!("unknown value")) }` pattern
/// is found, replace the unknown storage key with the match scrutinee.
/// Replace `Void` and `UnknownVal` with `None` in struct/event fields that are
/// typed `Option<T>` in the XDR spec. This runs after the main optimizer since
/// it needs access to the `TypeRegistry`.
pub fn replace_void_with_none_in_option_fields(
    stmts: Vec<SorobanStmt>,
    registry: &crate::spec::registry::TypeRegistry,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|s| void_to_none_stmt(s, registry))
        .collect()
}

fn void_to_none_stmt(
    stmt: SorobanStmt,
    registry: &crate::spec::registry::TypeRegistry,
) -> SorobanStmt {
    match stmt {
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => SorobanStmt::Let {
            name,
            mutable,
            value: void_to_none_expr(value, registry),
        },
        SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
            target,
            value: void_to_none_expr(value, registry),
        },
        SorobanStmt::Return(Some(expr)) => {
            SorobanStmt::Return(Some(void_to_none_expr(expr, registry)))
        }
        SorobanStmt::Expr(expr) => SorobanStmt::Expr(void_to_none_expr(expr, registry)),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition: void_to_none_expr(condition, registry),
            then_body: replace_void_with_none_in_option_fields(then_body, registry),
            else_body: replace_void_with_none_in_option_fields(else_body, registry),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee: void_to_none_expr(scrutinee, registry),
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: replace_void_with_none_in_option_fields(arm.body, registry),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: replace_void_with_none_in_option_fields(body, registry),
        },
        SorobanStmt::Block(stmts) => {
            SorobanStmt::Block(replace_void_with_none_in_option_fields(stmts, registry))
        }
        other => other,
    }
}

fn void_to_none_expr(
    expr: SorobanExpr,
    registry: &crate::spec::registry::TypeRegistry,
) -> SorobanExpr {
    match expr {
        SorobanExpr::StructConstruct { type_name, fields } => {
            let new_fields = fields
                .into_iter()
                .map(|(name, value)| {
                    let value = void_to_none_expr(value, registry);
                    if is_void(&value) && is_option_field(registry, &type_name, &name) {
                        return (name, SorobanExpr::None);
                    }
                    if is_variant_lost_union_value(registry, &type_name, &name, &value) {
                        return (name, SorobanExpr::UnknownVal);
                    }
                    (name, value)
                })
                .collect();
            SorobanExpr::StructConstruct {
                type_name,
                fields: new_fields,
            }
        }
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => SorobanExpr::PublishEvent {
            event_name,
            topics: topics
                .into_iter()
                .map(|e| void_to_none_expr(e, registry))
                .collect(),
            data: Box::new(void_to_none_expr(*data, registry)),
        },
        // Recurse into method calls to catch structs inside publish() args etc.
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => SorobanExpr::MethodCall {
            object: Box::new(void_to_none_expr(*object, registry)),
            method,
            args: args
                .into_iter()
                .map(|a| void_to_none_expr(a, registry))
                .collect(),
        },
        SorobanExpr::TupleConstruct(fields) => SorobanExpr::TupleConstruct(
            fields
                .into_iter()
                .map(|f| void_to_none_expr(f, registry))
                .collect(),
        ),
        // A struct written to storage (issue #149: fxdao-oracle's `init`).
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } => SorobanExpr::StorageSet {
            storage_type,
            key,
            value: Box::new(void_to_none_expr(*value, registry)),
        },
        SorobanExpr::VecConstruct(elements) => SorobanExpr::VecConstruct(
            elements
                .into_iter()
                .map(|e| void_to_none_expr(e, registry))
                .collect(),
        ),
        other => other,
    }
}

/// Check if an expression is Void, UnknownVal, or a ValConvert wrapping one of those.
/// A `Void` in an `Option` slot IS `None` (that is how the SDK encodes it).
/// An unknown value is not: it stays a hole, since reading it as `None`
/// would publish or store `None` where the original has a value.
fn is_void(expr: &SorobanExpr) -> bool {
    match expr {
        SorobanExpr::Void => true,
        SorobanExpr::ValConvert { value, .. } => is_void(value),
        _ => false,
    }
}

/// A struct field typed as a `contracttype` enum holding the raw `[variant,
/// payload]` vector the SDK encodes it as, with a variant the walk could not
/// name: the enum value is unknown, and a `Vec` there does not compile
/// (issue #149: fxdao-oracle's `init` re-encodes a decoded `Asset` whose
/// variant the lift cannot tell).
fn is_variant_lost_union_value(
    registry: &crate::spec::registry::TypeRegistry,
    type_name: &str,
    field_name: &str,
    value: &SorobanExpr,
) -> bool {
    use stellar_xdr::ScSpecTypeDef;
    let SorobanExpr::VecConstruct(elements) = value else {
        return false;
    };
    if matches!(elements.first(), Some(SorobanExpr::SymbolLiteral(_))) {
        return false;
    }
    let Some(spec) = registry.structs.get(type_name) else {
        return false;
    };
    spec.fields.iter().any(|f| {
        f.name.to_utf8_string().is_ok_and(|n| n == field_name)
            && matches!(&f.type_, ScSpecTypeDef::Udt(u)
                if u.name.to_utf8_string().is_ok_and(|u| registry.unions.contains_key(&u)))
    })
}

/// Check if a field in a struct or event is typed `Option<T>` in the XDR spec.
fn is_option_field(
    registry: &crate::spec::registry::TypeRegistry,
    type_name: &str,
    field_name: &str,
) -> bool {
    use stellar_xdr::ScSpecTypeDef;
    // Check structs
    if let Some(spec) = registry.structs.get(type_name) {
        for field in spec.fields.iter() {
            if let Ok(name) = field.name.to_utf8_string()
                && name == field_name
            {
                return matches!(field.type_, ScSpecTypeDef::Option(_));
            }
        }
    }
    // Check events (params)
    if let Some(spec) = registry.events.get(type_name) {
        for param in spec.params.iter() {
            if let Ok(name) = param.name.to_utf8_string()
                && name == field_name
            {
                return matches!(param.type_, ScSpecTypeDef::Option(_));
            }
        }
    }
    false
}

///
/// This is safe because Soroban SDK match-on-DataKey patterns always pass the
/// matched parameter as the storage key within each arm.
pub fn recover_match_arm_storage_keys(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    stmts.into_iter().map(recover_keys_in_stmt).collect()
}

fn recover_keys_in_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::Match { scrutinee, arms } => {
            let has_enum_arms = arms
                .iter()
                .any(|arm| matches!(arm.pattern, MatchPattern::EnumVariant { .. }));

            if has_enum_arms && let SorobanExpr::Param(ref param_name) = scrutinee {
                let replacement = SorobanExpr::Param(param_name.clone());
                // Narrow the rewrite: only replace UnknownVal storage keys in
                // arms that have no references to other params. If an arm
                // mentions another param, the lifter most likely lost a key
                // computed from that other param — substituting the scrutinee
                // would silently attribute storage to the wrong key.
                let mut arms: Vec<MatchArm> = arms
                    .into_iter()
                    .map(|arm| {
                        let mentions_other_params =
                            arm_mentions_other_params(&arm.body, param_name);
                        let body = if mentions_other_params {
                            arm.body
                        } else {
                            replace_unknown_storage_keys(arm.body, &replacement)
                        };
                        MatchArm {
                            pattern: arm.pattern,
                            body,
                        }
                    })
                    .collect();
                // A uniform storage-dispatch match (e.g. `constructor::get_data`) may
                // come back with some arms empty because WASM LTO merged the per-tier
                // reads — fill them from the surviving arm.
                fill_empty_storage_dispatch_arms(&mut arms);
                return SorobanStmt::Match { scrutinee, arms };
            }
            // Recurse into arms even if no substitution
            SorobanStmt::Match {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern,
                        body: recover_match_arm_storage_keys(arm.body),
                    })
                    .collect(),
            }
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: recover_match_arm_storage_keys(then_body),
            else_body: recover_match_arm_storage_keys(else_body),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: recover_match_arm_storage_keys(body),
        },
        SorobanStmt::Block(stmts) => SorobanStmt::Block(recover_match_arm_storage_keys(stmts)),
        other => other,
    }
}

/// Fill empty arms of a uniform storage-dispatch match.
///
/// `constructor::get_data` lowers to
/// `match key { DataKey::Persistent(_) => env.storage().persistent().get(&key),
///              DataKey::Temp(_)       => env.storage().temporary().get(&key),
///              DataKey::Instance(_)   => env.storage().instance().get(&key) }`,
/// but WASM LTO merges the three per-tier reads into one site, so the lifter recovers a
/// `StorageGet` for only one arm; the others come back empty and codegen renders them
/// `()`, breaking the `Option<i64>` return. When every non-empty arm is a single
/// `StorageGet`, clone that surviving read into each empty arm, picking the tier from the
/// arm's enum-variant name so the faithful `persistent()`/`temporary()`/`instance()` is
/// restored (falling back to the template's tier for an unrecognized name, which still
/// compiles). `unwrap` follows the template; pipeline stage 4e later normalizes it to
/// `false` for `Option`-returning functions.
fn fill_empty_storage_dispatch_arms(arms: &mut [MatchArm]) {
    // Template: an arm whose body is exactly one `Expr(StorageGet { .. })`.
    let template = arms.iter().find_map(|arm| match arm.body.as_slice() {
        [SorobanStmt::Expr(sg @ SorobanExpr::StorageGet { .. })] => Some(sg.clone()),
        _ => None,
    });
    let Some(SorobanExpr::StorageGet {
        storage_type: tmpl_type,
        key,
        unwrap,
        on_missing,
    }) = template
    else {
        return;
    };

    // Only act on a uniform storage-dispatch match: at least one empty arm to fill, and
    // every non-empty arm is itself a single `StorageGet`. This keeps the rewrite from
    // touching any match that merely happens to contain a storage read.
    if !arms.iter().any(|arm| arm.body.is_empty()) {
        return;
    }
    let all_nonempty_are_storage_get = arms.iter().filter(|arm| !arm.body.is_empty()).all(|arm| {
        matches!(
            arm.body.as_slice(),
            [SorobanStmt::Expr(SorobanExpr::StorageGet { .. })]
        )
    });
    if !all_nonempty_are_storage_get {
        return;
    }

    for arm in arms.iter_mut() {
        if !arm.body.is_empty() {
            continue;
        }
        let storage_type = match &arm.pattern {
            MatchPattern::EnumVariant { variant, .. } => {
                storage_type_from_variant(variant).unwrap_or(tmpl_type)
            }
            _ => tmpl_type,
        };
        cov_mark::hit!(storage_dispatch_arm_filled);
        arm.body = vec![SorobanStmt::Expr(SorobanExpr::StorageGet {
            storage_type,
            key: key.clone(),
            unwrap,
            on_missing: on_missing.clone(),
        })];
    }
}

/// Map a storage-key enum variant name to its storage tier, following the
/// `DataKey::{Persistent,Temp,Instance}` convention.
fn storage_type_from_variant(variant: &str) -> Option<StorageType> {
    let v = variant.to_ascii_lowercase();
    if v.contains("persist") {
        Some(StorageType::Persistent)
    } else if v.contains("temp") {
        Some(StorageType::Temporary)
    } else if v.contains("instance") {
        Some(StorageType::Instance)
    } else {
        None
    }
}

/// Replace `UnknownVal` in storage key positions with `replacement`.
fn replace_unknown_storage_keys(
    stmts: Vec<SorobanStmt>,
    replacement: &SorobanExpr,
) -> Vec<SorobanStmt> {
    stmts
        .into_iter()
        .map(|stmt| replace_unknown_keys_in_stmt(stmt, replacement))
        .collect()
}

fn replace_unknown_keys_in_stmt(stmt: SorobanStmt, replacement: &SorobanExpr) -> SorobanStmt {
    match stmt {
        SorobanStmt::Expr(expr) => {
            SorobanStmt::Expr(replace_unknown_keys_in_expr(expr, replacement))
        }
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => SorobanStmt::Let {
            name,
            mutable,
            value: replace_unknown_keys_in_expr(value, replacement),
        },
        SorobanStmt::Return(Some(expr)) => {
            SorobanStmt::Return(Some(replace_unknown_keys_in_expr(expr, replacement)))
        }
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: replace_unknown_storage_keys(then_body, replacement),
            else_body: replace_unknown_storage_keys(else_body, replacement),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: replace_unknown_storage_keys(arm.body, replacement),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: replace_unknown_storage_keys(body, replacement),
        },
        SorobanStmt::Block(stmts) => {
            SorobanStmt::Block(replace_unknown_storage_keys(stmts, replacement))
        }
        SorobanStmt::Assign { target, value } => SorobanStmt::Assign {
            target,
            value: replace_unknown_keys_in_expr(value, replacement),
        },
        other => other,
    }
}

/// Return true if any expression in the body references a `SorobanExpr::Param`
/// whose name differs from `excluded`. Used to detect arms whose unknown
/// storage key was likely composed from a different parameter than the
/// matched scrutinee — those arms must NOT have their key rewritten.
fn arm_mentions_other_params(body: &[SorobanStmt], excluded: &str) -> bool {
    body.iter().any(|s| stmt_mentions_other_params(s, excluded))
}

fn stmt_mentions_other_params(stmt: &SorobanStmt, excluded: &str) -> bool {
    match stmt {
        SorobanStmt::Expr(e)
        | SorobanStmt::Let { value: e, .. }
        | SorobanStmt::Assign { value: e, .. } => expr_mentions_other_params(e, excluded),
        SorobanStmt::Return(Some(e)) => expr_mentions_other_params(e, excluded),
        SorobanStmt::Return(None)
        | SorobanStmt::Break
        | SorobanStmt::Continue
        | SorobanStmt::Comment(_) => false,
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => {
            expr_mentions_other_params(condition, excluded)
                || arm_mentions_other_params(then_body, excluded)
                || arm_mentions_other_params(else_body, excluded)
        }
        SorobanStmt::Match { scrutinee, arms } => {
            expr_mentions_other_params(scrutinee, excluded)
                || arms
                    .iter()
                    .any(|a| arm_mentions_other_params(&a.body, excluded))
        }
        SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
            arm_mentions_other_params(body, excluded)
        }
        SorobanStmt::For {
            start, end, body, ..
        } => {
            expr_mentions_other_params(start, excluded)
                || expr_mentions_other_params(end, excluded)
                || arm_mentions_other_params(body, excluded)
        }
    }
}

fn expr_mentions_other_params(expr: &SorobanExpr, excluded: &str) -> bool {
    match expr {
        SorobanExpr::Param(name) | SorobanExpr::EnumPayloadVal { param: name, .. } => {
            name != excluded
        }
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
        | SorobanExpr::Or(a, b) => {
            expr_mentions_other_params(a, excluded) || expr_mentions_other_params(b, excluded)
        }
        SorobanExpr::Not(inner)
        | SorobanExpr::RequireAuth(inner)
        | SorobanExpr::AuthorizeAsCurrContract(inner)
        | SorobanExpr::PanicWithError(inner)
        | SorobanExpr::CryptoSha256(inner)
        | SorobanExpr::CryptoKeccak256(inner)
        | SorobanExpr::PrngReseed(inner)
        | SorobanExpr::PrngBytesNew(inner)
        | SorobanExpr::PrngVecShuffle(inner)
        | SorobanExpr::StrkeyToAddress(inner)
        | SorobanExpr::AddressToStrkey(inner)
        | SorobanExpr::FieldAccess { object: inner, .. }
        | SorobanExpr::ValConvert { value: inner, .. }
        | SorobanExpr::CastAs { value: inner, .. }
        | SorobanExpr::Try(inner)
        | SorobanExpr::ValTag(inner)
        | SorobanExpr::Some(inner)
        | SorobanExpr::SretResult(inner)
        | SorobanExpr::ErrorFromCode(inner) => expr_mentions_other_params(inner, excluded),
        SorobanExpr::MethodCall { object, args, .. } => {
            expr_mentions_other_params(object, excluded)
                || args.iter().any(|a| expr_mentions_other_params(a, excluded))
        }
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            expr_mentions_other_params(cond, excluded)
                || expr_mentions_other_params(then_val, excluded)
                || expr_mentions_other_params(else_val, excluded)
        }
        SorobanExpr::VecTryIterFold { vec, init } => {
            expr_mentions_other_params(vec, excluded) || expr_mentions_other_params(init, excluded)
        }
        SorobanExpr::StorageGet { key, .. }
        | SorobanExpr::StorageHas { key, .. }
        | SorobanExpr::StorageRemove { key, .. } => expr_mentions_other_params(key, excluded),
        SorobanExpr::StorageSet { key, value, .. } => {
            expr_mentions_other_params(key, excluded) || expr_mentions_other_params(value, excluded)
        }
        SorobanExpr::StorageExtendTtl {
            key,
            threshold,
            extend_to,
            ..
        } => {
            expr_mentions_other_params(key, excluded)
                || expr_mentions_other_params(threshold, excluded)
                || expr_mentions_other_params(extend_to, excluded)
        }
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => {
            expr_mentions_other_params(threshold, excluded)
                || expr_mentions_other_params(extend_to, excluded)
        }
        SorobanExpr::RequireAuthForArgs { address, args } => {
            expr_mentions_other_params(address, excluded)
                || expr_mentions_other_params(args, excluded)
        }
        SorobanExpr::PublishEvent { topics, data, .. } => {
            topics
                .iter()
                .any(|t| expr_mentions_other_params(t, excluded))
                || expr_mentions_other_params(data, excluded)
        }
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
            expr_mentions_other_params(address, excluded)
                || expr_mentions_other_params(function, excluded)
                || args.iter().any(|a| expr_mentions_other_params(a, excluded))
        }
        SorobanExpr::StructConstruct { fields, .. } => fields
            .iter()
            .any(|(_, v)| expr_mentions_other_params(v, excluded)),
        SorobanExpr::EnumConstruct { fields, .. }
        | SorobanExpr::TupleConstruct(fields)
        | SorobanExpr::VecConstruct(fields)
        | SorobanExpr::Log(fields)
        | SorobanExpr::RawHostCall { args: fields, .. } => fields
            .iter()
            .any(|v| expr_mentions_other_params(v, excluded)),
        SorobanExpr::MapConstruct(entries) => entries.iter().any(|(k, v)| {
            expr_mentions_other_params(k, excluded) || expr_mentions_other_params(v, excluded)
        }),
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => {
            expr_mentions_other_params(public_key, excluded)
                || expr_mentions_other_params(message, excluded)
                || expr_mentions_other_params(signature, excluded)
        }
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => {
            expr_mentions_other_params(msg_digest, excluded)
                || expr_mentions_other_params(signature, excluded)
                || expr_mentions_other_params(recovery_id, excluded)
        }
        SorobanExpr::PrngU64InRange { low, high } => {
            expr_mentions_other_params(low, excluded) || expr_mentions_other_params(high, excluded)
        }
        // Leaves with no Param children.
        SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_)
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::SymbolLiteral(_)
        | SorobanExpr::StringLiteral(_)
        | SorobanExpr::BytesLiteral(_)
        | SorobanExpr::Void
        | SorobanExpr::None
        | SorobanExpr::Local(_)
        | SorobanExpr::NamedLocal(_)
        | SorobanExpr::Env
        | SorobanExpr::Panic
        | SorobanExpr::LedgerSequence
        | SorobanExpr::LedgerTimestamp
        | SorobanExpr::LedgerNetworkId
        | SorobanExpr::CurrentContractAddress
        | SorobanExpr::MaxLiveUntilLedger
        | SorobanExpr::CollectionNew(_)
        | SorobanExpr::UnknownVal
        | SorobanExpr::Deferred
        | SorobanExpr::CyclicSlot { .. }
        | SorobanExpr::ValTagName(_)
        | SorobanExpr::ContractError { .. } => false,
    }
}

fn is_enum_construct_with_unknown(expr: &SorobanExpr) -> bool {
    matches!(
        expr,
        SorobanExpr::EnumConstruct { fields, .. }
            if fields.contains(&SorobanExpr::UnknownVal)
    )
}

fn replace_unknown_keys_in_expr(expr: SorobanExpr, replacement: &SorobanExpr) -> SorobanExpr {
    match expr {
        SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap,
            on_missing,
        } if *key == SorobanExpr::UnknownVal || is_enum_construct_with_unknown(&key) => {
            SorobanExpr::StorageGet {
                storage_type,
                key: Box::new(replacement.clone()),
                unwrap,
                on_missing,
            }
        }
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } if *key == SorobanExpr::UnknownVal || is_enum_construct_with_unknown(&key) => {
            SorobanExpr::StorageSet {
                storage_type,
                key: Box::new(replacement.clone()),
                value,
            }
        }
        SorobanExpr::StorageHas { storage_type, key }
            if *key == SorobanExpr::UnknownVal || is_enum_construct_with_unknown(&key) =>
        {
            SorobanExpr::StorageHas {
                storage_type,
                key: Box::new(replacement.clone()),
            }
        }
        SorobanExpr::StorageRemove { storage_type, key }
            if *key == SorobanExpr::UnknownVal || is_enum_construct_with_unknown(&key) =>
        {
            SorobanExpr::StorageRemove {
                storage_type,
                key: Box::new(replacement.clone()),
            }
        }
        other => other,
    }
}

// ---------------------------------------------------------------------------
// Variable Name Propagation
// ---------------------------------------------------------------------------

/// Propagate meaningful names to `var_N` bindings based on their value expressions.
///
/// Uses spec-derived parameter names and expression context to replace generic
/// `var_N` names with descriptive alternatives. Also renames all references
/// (Local(N) → Local with new name) throughout the statement tree.
pub fn propagate_variable_names(
    stmts: Vec<SorobanStmt>,
    reserved_names: &[String],
) -> Vec<SorobanStmt> {
    use std::collections::HashMap;

    let mut used_names: std::collections::HashSet<String> = std::collections::HashSet::new();
    // Seed with reserved names (function parameters) to prevent shadowing.
    for name in reserved_names {
        used_names.insert(name.clone());
    }
    collect_used_names(&stmts, &mut used_names);

    // Parameters these statements read. A binding that takes such a name
    // hides the parameter from the reads after it (aqua's role check became
    // `admin == admin.unwrap()`, issue #66). A copy of the parameter itself
    // may: it is dropped, and its uses collapse onto the parameter.
    // By statement, those it and the ones after it read.
    let mut read_from: Vec<std::collections::HashSet<String>> =
        vec![Default::default(); stmts.len() + 1];
    // An enum has no fields: a field read off a parameter matched as one is
    // the lift's leftover, which a later pass drops (`a.a + a + b`, #14).
    let enums: std::collections::HashSet<String> = stmts
        .iter()
        .filter_map(|s| match s {
            SorobanStmt::Match {
                scrutinee: SorobanExpr::Param(p),
                arms,
            } if arms.iter().any(|a| {
                matches!(
                    a.pattern,
                    crate::ir::soroban_ir::MatchPattern::EnumVariant { .. }
                )
            }) =>
            {
                Some(p.clone())
            }
            _ => None,
        })
        .collect();
    fn note_params(
        e: &SorobanExpr,
        enums: &std::collections::HashSet<String>,
        out: &mut std::collections::HashSet<String>,
    ) {
        match e {
            SorobanExpr::FieldAccess { object, .. } if matches!(&**object, SorobanExpr::Param(p) if enums.contains(p)) =>
            {
                return;
            }
            SorobanExpr::Param(p) => {
                out.insert(p.clone());
            }
            _ => {}
        }
        crate::ir::correctness::for_each_subexpr(e, &mut |x| note_params(x, enums, out));
    }
    for i in (0..stmts.len()).rev() {
        let mut read = read_from[i + 1].clone();
        crate::ir::correctness::for_each_expr_in_stmts(&stmts[i..=i], &mut |e| {
            note_params(e, &enums, &mut read)
        });
        read_from[i] = read;
    }

    // Names genuinely mutated later (an `Assign` targets them, at any nesting
    // depth — loop-accumulator assigns live inside `Loop` bodies). Used to
    // scope the mutable-self-rename guard below: a mutated binding must keep
    // its `var_N` name, while a never-mutated param spill keeps the old
    // rename-then-drop behavior downstream passes rely on.
    let mut mutated_names: std::collections::HashSet<String> = std::collections::HashSet::new();
    collect_assign_targets(&stmts, &mut mutated_names);

    // Pre-pass: detect let-match pairs where `let mut var_N = init` is followed
    // by `Match { scrutinee: Param(p), arms all assign to var_N }`. Derive the
    // variable name from the match scrutinee instead of the init value.
    let mut let_match_names: HashMap<String, String> = HashMap::new();
    for w in stmts.windows(2) {
        if let (
            SorobanStmt::Let {
                name,
                mutable: true,
                ..
            },
            SorobanStmt::Match { scrutinee, arms },
        ) = (&w[0], &w[1])
            && name.starts_with("var_")
            && !arms.is_empty() && arms.iter().all(|arm| {
            arm.body.is_empty()
                || (arm.body.len() == 1
                    && matches!(&arm.body[0], SorobanStmt::Assign { target, .. } if target == name))
        }) && let Some(derived) = derive_name_from_expr(scrutinee)
        {
            let_match_names.insert(name.clone(), derived);
        }
    }
    // Of those, the pairs the code generator writes as one `let x = match p
    // { .. }` (`try_combine_let_match`): nothing assigns `x` after the match,
    // and neither the scrutinee nor an arm's value reads it. Only there is
    // `p` read before `x` is bound.
    let mut folds_into_its_match: std::collections::HashSet<String> =
        std::collections::HashSet::new();
    for (i, w) in stmts.windows(2).enumerate() {
        if let (SorobanStmt::Let { name, .. }, SorobanStmt::Match { scrutinee, arms }) =
            (&w[0], &w[1])
            && let_match_names.contains_key(name)
        {
            // As the code generator looks (`has_assign_to_in`): into a
            // `for` body too, which `collect_assign_targets` passes over.
            fn assigns(stmts: &[SorobanStmt], name: &str) -> bool {
                stmts.iter().any(|s| match s {
                    SorobanStmt::Assign { target, .. } => target == name,
                    SorobanStmt::If {
                        then_body,
                        else_body,
                        ..
                    } => assigns(then_body, name) || assigns(else_body, name),
                    SorobanStmt::Match { arms, .. } => {
                        arms.iter().any(|arm| assigns(&arm.body, name))
                    }
                    SorobanStmt::Loop { body }
                    | SorobanStmt::Block(body)
                    | SorobanStmt::For { body, .. } => assigns(body, name),
                    _ => false,
                })
            }
            let assigned_later = assigns(&stmts[i + 2..], name);
            let reads = |e: &SorobanExpr| crate::ir::correctness::expr_reads_name(e, name);
            let read_in_the_match = reads(scrutinee)
                || arms.iter().any(|arm| {
                    arm.body
                        .iter()
                        .any(|s| matches!(s, SorobanStmt::Assign { value, .. } if reads(value)))
                });
            if !assigned_later && !read_in_the_match {
                folds_into_its_match.insert(name.clone());
            } else {
                cov_mark::hit!(let_match_left_apart_is_not_named_over_its_param);
            }
        }
    }

    // Streaming approach: process each statement sequentially, accumulating
    // renames as we go. This correctly handles shadowed var_N bindings —
    // each Let gets its own derived name and subsequent references use the
    // latest rename.
    let mut active_renames: HashMap<String, String> = HashMap::new();
    let mut any_rename = false;

    let result: Vec<SorobanStmt> = stmts
        .into_iter()
        .enumerate()
        .map(|(i, stmt)| {
            // Derive a name from the ORIGINAL value (before renames), so the
            // semantic meaning drives naming, not previously renamed variables.
            let new_rename = if let SorobanStmt::Let {
                ref name,
                ref value,
                ref mutable,
            } = stmt
            {
                if name.starts_with("var_") {
                    // First try let-match scrutinee name, then fall back to value-based
                    let derived = let_match_names
                        .get(name)
                        .cloned()
                        .or_else(|| derive_name_from_expr(value));
                    // `let x = init; match p { .. x = .. }` is one `let x =
                    // match p { .. }`: `p` is read before `x` is bound.
                    let after = if folds_into_its_match.contains(name) {
                        i + 2
                    } else {
                        i + 1
                    };
                    let read_params = &read_from[after.min(read_from.len() - 1)];
                    derived.and_then(|new_name| {
                        let copies_param = {
                            let mut v = value;
                            while let SorobanExpr::ValConvert { value: inner, .. }
                            | SorobanExpr::CastAs { value: inner, .. } = v
                            {
                                v = inner;
                            }
                            matches!(v, SorobanExpr::Param(p) if *p == new_name)
                        };
                        let hides_param = !copies_param && read_params.contains(&new_name);
                        if hides_param {
                            cov_mark::hit!(binding_name_does_not_hide_a_param);
                        }
                        let final_name = if used_names.contains(&new_name) || hides_param {
                            // For void enum constructs used as storage keys,
                            // use "_key" suffix instead of "_N" for readability.
                            // E.g., DataKey::Admin with param "admin" → "admin_key"
                            let candidate = if hides_param
                                && matches!(
                                    value,
                                    SorobanExpr::StorageGet { .. } | SorobanExpr::CastAs { .. }
                                )
                                && !used_names.contains(&format!("stored_{new_name}"))
                                && !read_params.contains(&format!("stored_{new_name}"))
                            {
                                format!("stored_{new_name}")
                            } else if matches!(
                                value,
                                SorobanExpr::EnumConstruct { fields, .. } if fields.is_empty()
                            ) {
                                format!("{}_key", new_name)
                            } else {
                                format!("{}_{}", new_name, name.trim_start_matches("var_"))
                            };
                            if used_names.contains(&candidate) || read_params.contains(&candidate) {
                                return None; // give up
                            }
                            candidate
                        } else {
                            new_name
                        };
                        // A MUTATED mutable let renamed onto its own init
                        // identifier (`let mut x = x;` from `let mut var_N =
                        // x` with later `var_N = ...` assigns) is
                        // self-defeating: `remove_self_assignments` drops the
                        // param form, leaving the body's `x = ...` assigns
                        // mutating an immutable binding. Reachable when the
                        // identifier is not in `used_names` (e.g. synthesized
                        // `argN` params of spec-less functions, which are
                        // never in `reserved_names`). Keep the `var_N` name
                        // instead (issue #38 loop-accumulator seeds). A
                        // never-mutated spill (`let mut var_N = to` with no
                        // assigns) deliberately keeps the rename-then-drop
                        // behavior: downstream passes (move-clone repair, type
                        // annotation) rely on the spill collapsing onto its
                        // param.
                        // The init may carry its conversion (`desired_a` as
                        // an `i128` merge seed, issue #74): look through it.
                        let mut seed = value;
                        while let SorobanExpr::ValConvert { value: v, .. }
                        | SorobanExpr::CastAs { value: v, .. } = seed
                        {
                            seed = v;
                        }
                        if *mutable
                            && mutated_names.contains(name)
                            && matches!(
                                seed,
                                SorobanExpr::Param(p) | SorobanExpr::NamedLocal(p)
                                    if *p == final_name
                            )
                        {
                            return None;
                        }
                        if final_name != *name {
                            used_names.insert(final_name.clone());
                            Some((name.clone(), final_name))
                        } else {
                            None
                        }
                    })
                } else {
                    None
                }
            } else {
                None
            };

            // Apply existing renames to this statement
            let stmt = if !active_renames.is_empty() {
                rename_in_stmt(stmt, &active_renames)
            } else {
                stmt
            };

            // Add new rename and override the Let name with the derived name.
            // The Let name may have been changed by rename_in_stmt (from an
            // earlier rename for the same var_N), so we set it explicitly.
            if let Some((old_name, new_name)) = new_rename {
                active_renames.insert(old_name, new_name.clone());
                any_rename = true;
                if let SorobanStmt::Let { mutable, value, .. } = stmt {
                    return SorobanStmt::Let {
                        name: new_name,
                        mutable,
                        value,
                    };
                }
            }

            stmt
        })
        .collect();

    // Recurse into nested statement bodies (If/Match/Loop/Block) to rename
    // var_N bindings that appear inside conditional/loop blocks, not just
    // at the top level.
    result
        .into_iter()
        .map(|stmt| propagate_names_in_nested(stmt, reserved_names))
        .collect()
}

/// Recursively apply `propagate_variable_names` to nested statement bodies.
fn propagate_names_in_nested(stmt: SorobanStmt, reserved_names: &[String]) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: propagate_variable_names(then_body, reserved_names),
            else_body: propagate_variable_names(else_body, reserved_names),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| crate::ir::soroban_ir::MatchArm {
                    body: propagate_variable_names(arm.body, reserved_names),
                    ..arm
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: propagate_variable_names(body, reserved_names),
        },
        SorobanStmt::Block(body) => {
            SorobanStmt::Block(propagate_variable_names(body, reserved_names))
        }
        other => other,
    }
}

/// Convert a CamelCase identifier to snake_case.
fn camel_to_snake(s: &str) -> String {
    let mut result = String::new();
    for (i, c) in s.chars().enumerate() {
        if c.is_uppercase() {
            if i > 0 {
                result.push('_');
            }
            result.push(c.to_lowercase().next().unwrap());
        } else {
            result.push(c);
        }
    }
    result
}

/// Derive a meaningful variable name from an expression.
fn derive_name_from_expr(expr: &SorobanExpr) -> Option<String> {
    match expr {
        // Direct parameter reference → use param name
        SorobanExpr::Param(name) => Some(name.clone()),

        // Field access → use field name
        SorobanExpr::FieldAccess { field, .. } => Some(field.clone()),

        // Storage get → derive from key.  CamelCase symbol keys (e.g., "Offer")
        // are lowercased to produce valid Rust variable names ("offer").
        SorobanExpr::StorageGet { key, .. } => match key.as_ref() {
            SorobanExpr::SymbolLiteral(sym) => {
                if sym.chars().next().is_some_and(|c| c.is_uppercase())
                    && sym.chars().any(|c| c.is_lowercase())
                {
                    Some(camel_to_snake(sym))
                } else {
                    Some(sym.clone())
                }
            }
            SorobanExpr::EnumConstruct { variant, .. } => Some(camel_to_snake(variant)),
            SorobanExpr::NamedLocal(name) => Some(name.clone()),
            // VecConstruct key: derive from the first meaningful element.
            // E.g., vec![DataKey::Balance] → "balance"
            SorobanExpr::VecConstruct(elems) => elems.iter().find_map(|e| match e {
                SorobanExpr::EnumConstruct { variant, .. } => Some(camel_to_snake(variant)),
                SorobanExpr::SymbolLiteral(s) => Some(camel_to_snake(s)),
                _ => None,
            }),
            _ => None,
        },

        // ValConvert / CastAs — derive name from inner value
        SorobanExpr::ValConvert { value, .. } | SorobanExpr::CastAs { value, .. } => {
            derive_name_from_expr(value)
        }

        // A number picked by a name (`if role_name == "Admin" { 0 } ..`).
        SorobanExpr::Select { cond, then_val, .. }
            if matches!(**then_val, SorobanExpr::I32Literal(_))
                && matches!(&**cond, SorobanExpr::Eq(_, s)
                    if matches!(**s, SorobanExpr::SymbolLiteral(_))) =>
        {
            match &**cond {
                SorobanExpr::Eq(name, _) => match &**name {
                    SorobanExpr::Param(p) => Some(format!("{p}_index")),
                    _ => None,
                },
                _ => None,
            }
        }

        // Method call → derive from method name for specific patterns
        SorobanExpr::MethodCall { method, object, .. } => {
            match method.as_str() {
                "len" => Some("len".to_string()),
                "ledger" => Some("ledger".to_string()),
                "timestamp" => Some("timestamp".to_string()),
                "sequence" => Some("sequence".to_string()),
                // env.crypto() chain → crypto
                "crypto" => Some("crypto".to_string()),
                // object.get(N) → derive from object + index
                "get" => derive_name_from_expr(object).map(|n| format!("{}_elem", n)),
                // address/id on MuxedAddress — use method name
                "address" => Some("address".to_string()),
                "id" => Some("id".to_string()),
                // Crypto: BLS12-381 / BN254 operations
                "g1_mul" | "map_fp_to_g1" => Some("g1".to_string()),
                "g2_mul" | "map_fp2_to_g2" => Some("g2".to_string()),
                "g1_add" => Some("g1_sum".to_string()),
                "g2_add" => Some("g2_sum".to_string()),
                "pairing_check" => Some("pairing_ok".to_string()),
                // Crypto: hashing / signatures
                "sha256" => Some("hash".to_string()),
                "keccak256" => Some("hash".to_string()),
                // The address of a contract the deployer deployed.
                "deploy" | "deploy_v2" => Some("deployed".to_string()),
                // unwrap → delegate to inner expression
                "unwrap" => derive_name_from_expr(object),
                _ => None,
            }
        }

        // Crypto expressions (direct variants, not MethodCall)
        SorobanExpr::CryptoSha256(_) | SorobanExpr::CryptoKeccak256(_) => Some("hash".to_string()),
        SorobanExpr::CryptoEd25519Verify { .. } | SorobanExpr::CryptoSecp256k1Recover { .. } => {
            Some("verified".to_string())
        }

        // Ledger / address
        SorobanExpr::CurrentContractAddress => Some("self_addr".to_string()),
        SorobanExpr::LedgerSequence => Some("sequence".to_string()),
        SorobanExpr::LedgerTimestamp => Some("timestamp".to_string()),
        SorobanExpr::LedgerNetworkId => Some("network_id".to_string()),
        SorobanExpr::MaxLiveUntilLedger => Some("max_live_until".to_string()),

        // Cross-contract call → derive from called function name
        SorobanExpr::InvokeContract { function, .. }
        | SorobanExpr::TryInvokeContract { function, .. } => {
            if let SorobanExpr::SymbolLiteral(name) = function.as_ref() {
                Some(name.clone())
            } else {
                None
            }
        }

        // Address operations
        SorobanExpr::AddressToStrkey(_) => Some("strkey".to_string()),
        SorobanExpr::StrkeyToAddress(_) => Some("address".to_string()),

        // PRNG
        SorobanExpr::PrngU64InRange { .. } => Some("random".to_string()),
        SorobanExpr::PrngBytesNew(_) => Some("random_bytes".to_string()),

        // Storage has → "exists"
        SorobanExpr::StorageHas { .. } => Some("exists".to_string()),

        // Type construction → use type/variant name in snake_case
        SorobanExpr::StructConstruct { type_name, .. } => Some(camel_to_snake(type_name)),
        SorobanExpr::EnumConstruct { variant, .. } => Some(camel_to_snake(variant)),

        // Vec construct → derive from single element content, or use "vp" fallback
        SorobanExpr::VecConstruct(elems) => {
            if elems.len() == 1 {
                Some(
                    derive_name_from_expr(&elems[0])
                        .map(|n| format!("{}_vec", n))
                        .unwrap_or_else(|| "vp".to_string()),
                )
            } else {
                None
            }
        }

        // Collection constructors
        SorobanExpr::CollectionNew(ty_name) => match ty_name.as_str() {
            "Vec" => Some("vec".to_string()),
            "Map" => Some("map".to_string()),
            _ => Some(camel_to_snake(ty_name)),
        },

        // Error → "error"
        SorobanExpr::ContractError { .. } | SorobanExpr::ErrorFromCode(_) => {
            Some("error".to_string())
        }

        _ => None,
    }
}

/// Collect all non-var names already used in the statement tree.
/// Collect every `Assign` target name, at any nesting depth (loop-accumulator
/// assigns live inside `Loop` bodies). Drives the mutable-self-rename guard in
/// `propagate_variable_names`.
fn collect_assign_targets(stmts: &[SorobanStmt], names: &mut std::collections::HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Assign { target, .. } => {
                names.insert(target.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assign_targets(then_body, names);
                collect_assign_targets(else_body, names);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    collect_assign_targets(&arm.body, names);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_assign_targets(body, names);
            }
            _ => {}
        }
    }
}

fn collect_used_names(stmts: &[SorobanStmt], names: &mut std::collections::HashSet<String>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, .. } => {
                names.insert(name.clone());
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_used_names(then_body, names);
                collect_used_names(else_body, names);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    collect_used_names(&arm.body, names);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_used_names(body, names);
            }
            _ => {}
        }
    }
}

/// Phase 5d: one name per binding, and an `Assign` keeps writing the slot's
/// home binding.
///
/// A wasm local is a slot, not a variable: one slot carries several values over
/// a function's life, and the lifter emits a `Let` for each of them under the
/// slot's own name (`var_3`). Two `Let var_3` in nested scopes are therefore two
/// different values, and rendering both under one name merged them — the inner
/// `let` shadowed the outer binding, so the assignment that follows wrote the
/// immutable inner binding (E0384) across types (E0308), and every later read of
/// the slot took the wrong value:
///
/// ```text
/// let mut vp = CoreDataKeys::CoreData;              // slot 3: the key
/// if has(&CoreDataKeys::CoreData) {
///     let vp = get::<_, CoreData>(..).unwrap();     // slot 3: the struct
///     let min_duration = vp.min_duration;
///     vp = vp.adm;                                  // slot 3: the admin
/// }
/// ```
///
/// This pass gives the shadowing `Let` its own name and points the reads inside
/// its region at it, while an `Assign` keeps writing the slot's HOME binding —
/// the one an enclosing scope declared, and so the one a reader after the block
/// sees. The result splits the three values of slot 3 apart:
///
/// ```text
/// let mut vp = CoreDataKeys::CoreData;
/// if has(&CoreDataKeys::CoreData) {
///     let core_data = get::<_, CoreData>(..).unwrap();
///     let min_duration_2 = core_data.min_duration;
///     vp = core_data.adm;
/// }
/// ```
///
/// (`vp`'s own init is the storage KEY of that same read — the lost default arm
/// of the `if has` idiom — which stage 4m6 holes once this split makes the
/// binding unambiguous.)
///
/// Why an `Assign` is never redirected to the shadow: the shadow's scope ends
/// with its block, so a write parked there would be invisible to a reader after
/// the block, which would silently read the stale home value. Writing the home
/// binding is what the wasm does — one slot — and reads that follow the write in
/// the same scope are pointed back at the home binding.
///
/// Two guards keep the split to the slots it can prove. A shadow is refused
/// when:
///
/// - a `Loop` or `For` in its region assigns the same slot. Such a loop reads
///   the slot's PREVIOUS iteration value, which lives in the home binding, so a
///   shadow would be right on the first iteration and wrong on every later one.
/// - its region writes the slot from inside a block and then reads it again,
///   while the shadow carries a value of its own. That read wants the merge of
///   the two: soroswap's `create_pair` builds the `PairWasmHash` key in the
///   slot, writes an error sentinel over it when the key is absent, and then
///   reads the slot as the key of its own read. One mutable variable is what
///   models that merge, so those slots keep today's single-name rendering.
///
/// The merge guard has one exemption, and it needs BOTH incoming values of the
/// merge to be holes: the shadow's value and the home binding's. A read that
/// follows the write then lands on the home binding, which offers the home's
/// value in place of the shadow's — exact when both are holes, a fabricated
/// value when the home holds a vec, a literal or a field read, because the
/// rendering would then claim that value on the path where the truth is
/// unknown. 37 of the corpus's 45 merge-guarded shadows have a hole on both
/// sides and split; the other 8 keep today's rendering.
///
/// Where the slot is only read through the shadow, and a write ends its life
/// (`vp = core_data.adm` is the last use of slot 3), the split is exact.
fn split_shadowed_bindings(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::{HashMap, HashSet};

    /// Every `Assign` target in the tree, `For` bodies included (the shared
    /// `collect_assign_targets` stops at `For`).
    fn assign_targets(stmts: &[SorobanStmt], names: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Assign { target, .. } => {
                    names.insert(target.clone());
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    assign_targets(then_body, names);
                    assign_targets(else_body, names);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        assign_targets(&arm.body, names);
                    }
                }
                SorobanStmt::Loop { body }
                | SorobanStmt::Block(body)
                | SorobanStmt::For { body, .. } => assign_targets(body, names),
                _ => {}
            }
        }
    }

    /// Does a `Loop`/`For` anywhere in `stmts` assign `name`?
    fn loop_assigns(stmts: &[SorobanStmt], name: &str) -> bool {
        for stmt in stmts {
            let hit = match stmt {
                SorobanStmt::Loop { body } | SorobanStmt::For { body, .. } => {
                    let mut assigned = HashSet::new();
                    assign_targets(body, &mut assigned);
                    assigned.contains(name) || loop_assigns(body, name)
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => loop_assigns(then_body, name) || loop_assigns(else_body, name),
                SorobanStmt::Match { arms, .. } => {
                    arms.iter().any(|arm| loop_assigns(&arm.body, name))
                }
                SorobanStmt::Block(body) => loop_assigns(body, name),
                _ => false,
            };
            if hit {
                return true;
            }
        }
        false
    }

    /// Does `stmts` write `name` and then read it again? The read wants the
    /// merge of the written value and the one the shadow holds, and only a
    /// single mutable variable can carry that.
    fn write_then_read(stmts: &[SorobanStmt], name: &str, written: &mut bool) -> bool {
        let names = [name.to_string()];
        let reads = |e: &SorobanExpr| expr_reads_any_var(e, &names);
        for stmt in stmts {
            match stmt {
                SorobanStmt::Assign { target, value } => {
                    if *written && reads(value) {
                        return true;
                    }
                    if target == name {
                        *written = true;
                    }
                }
                SorobanStmt::Let { value, .. } => {
                    if *written && reads(value) {
                        return true;
                    }
                }
                SorobanStmt::Expr(e) | SorobanStmt::Return(Some(e)) => {
                    if *written && reads(e) {
                        return true;
                    }
                }
                SorobanStmt::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    if *written && reads(condition) {
                        return true;
                    }
                    if write_then_read(then_body, name, written)
                        || write_then_read(else_body, name, written)
                    {
                        return true;
                    }
                }
                SorobanStmt::Match { scrutinee, arms } => {
                    if *written && reads(scrutinee) {
                        return true;
                    }
                    for arm in arms {
                        if write_then_read(&arm.body, name, written) {
                            return true;
                        }
                    }
                }
                SorobanStmt::For {
                    start, end, body, ..
                } => {
                    if *written && (reads(start) || reads(end)) {
                        return true;
                    }
                    if write_then_read(body, name, written) {
                        return true;
                    }
                }
                SorobanStmt::Loop { body } | SorobanStmt::Block(body)
                    if write_then_read(body, name, written) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    struct Splitter {
        /// slot name → (home binding name, name the reads currently see)
        env: HashMap<String, (String, String)>,
        /// every name in the tree, plus the ones minted here
        used: HashSet<String>,
        /// home binding name → the value it is known to hold (its init, or the
        /// last value written to it)
        home_value: HashMap<String, SorobanExpr>,
    }

    impl Splitter {
        fn rewrite(&self, expr: SorobanExpr) -> SorobanExpr {
            let map: HashMap<String, String> = self
                .env
                .iter()
                .filter(|(slot, (_, current))| current != *slot)
                .map(|(slot, (_, current))| (slot.clone(), current.clone()))
                .collect();
            if map.is_empty() {
                expr
            } else {
                rename_in_expr(expr, &map)
            }
        }

        /// Does the slot's home binding hold no value of its own — a hole?
        ///
        /// Only then may a shadow be split off THROUGH a merge. A read that
        /// follows a conditional write of the slot wants the merge of two
        /// incoming values: the one the shadow bound, and the written one.
        /// After a split that read lands on the home binding, which offers the
        /// home's value in place of the shadow's. When both are holes the
        /// substitution is exact. When the home holds a real value — a vec, a
        /// literal, a field — the rendering would claim that value on the path
        /// where the truth is unknown, which is a fabrication, so the merge
        /// guard stands and the slot keeps its single-name rendering.
        fn home_is_a_hole(&self, slot: &str) -> bool {
            let home = match self.env.get(slot) {
                Some((home, _)) => home,
                None => return false,
            };
            self.home_value
                .get(home)
                .is_some_and(|value| value.is_never_rooted())
        }

        fn fresh(&mut self, base: &str) -> String {
            let mut n = 2u32;
            loop {
                let candidate = format!("{base}_{n}");
                if !self.used.contains(&candidate) {
                    self.used.insert(candidate.clone());
                    return candidate;
                }
                n += 1;
            }
        }

        /// Walk a nested body. `extra` are names the body itself binds (a `for`
        /// variable, a match arm's payload bindings), which are not slots.
        fn scoped(&mut self, extra: &[String], body: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
            let snapshot = self.env.clone();
            for name in extra {
                self.env.insert(name.clone(), (name.clone(), name.clone()));
            }
            let body = self.walk(body);
            let mut assigned = HashSet::new();
            assign_targets(&body, &mut assigned);
            self.env = snapshot;
            // A write inside the body lands in the slot's home binding, so a
            // read after the body must see the home binding and not a shadow an
            // enclosing scope had introduced.
            for name in assigned {
                if let Some(entry) = self.env.get_mut(&name) {
                    entry.1 = entry.0.clone();
                }
            }
            body
        }

        /// A loop body reads the slot it assigns across iterations, so the reads
        /// must see the home binding from the first iteration on.
        fn home_for_loop_assigns(&mut self, body: &[SorobanStmt]) {
            let mut assigned = HashSet::new();
            assign_targets(body, &mut assigned);
            for name in assigned {
                if let Some(entry) = self.env.get_mut(&name) {
                    entry.1 = entry.0.clone();
                }
            }
        }

        fn walk(&mut self, stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
            let mut rest: Vec<SorobanStmt> = stmts;
            let mut out: Vec<SorobanStmt> = Vec::with_capacity(rest.len());
            let mut i = 0;
            while i < rest.len() {
                let stmt = std::mem::replace(&mut rest[i], SorobanStmt::Break);
                let stmt = match stmt {
                    SorobanStmt::Let {
                        name,
                        mutable,
                        value,
                    } => {
                        let value = self.rewrite(value);
                        let region = &rest[i + 1..];
                        // `&&` short-circuits: the region scans run only for a
                        // name an enclosing scope already bound. A shadow with
                        // no value of its own — a hole, or the key of the read
                        // that fills the slot — has nothing to lose at a merge,
                        // so the write-then-read guard does not apply to it: the
                        // slot's only real value is the written one, which lives
                        // in the home binding.
                        // `&&` short-circuits: the region scans run only for
                        // a name an enclosing scope already bound.
                        if self.env.contains_key(&name)
                            && !loop_assigns(region, &name)
                            && (!write_then_read(region, &name, &mut false)
                                || (value.is_never_rooted() && self.home_is_a_hole(&name)))
                        {
                            cov_mark::hit!(shadowed_binding_split);
                            let fresh = self.fresh(&name);
                            if let Some(entry) = self.env.get_mut(&name) {
                                entry.1 = fresh.clone();
                            }
                            SorobanStmt::Let {
                                name: fresh,
                                mutable,
                                value,
                            }
                        } else {
                            self.used.insert(name.clone());
                            self.env
                                .entry(name.clone())
                                .or_insert_with(|| (name.clone(), name.clone()));
                            self.home_value.insert(name.clone(), value.clone());
                            SorobanStmt::Let {
                                name,
                                mutable,
                                value,
                            }
                        }
                    }
                    SorobanStmt::Assign { target, value } => {
                        let value = self.rewrite(value);
                        let target = match self.env.get_mut(&target) {
                            Some(entry) => {
                                entry.1 = entry.0.clone();
                                entry.0.clone()
                            }
                            None => target,
                        };
                        // The write lands in the home binding, so this is the
                        // home's value from here on — what a later shadow has
                        // to answer for at a merge.
                        self.home_value.insert(target.clone(), value.clone());
                        SorobanStmt::Assign { target, value }
                    }
                    SorobanStmt::Expr(e) => SorobanStmt::Expr(self.rewrite(e)),
                    SorobanStmt::Return(v) => SorobanStmt::Return(v.map(|e| self.rewrite(e))),
                    SorobanStmt::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        let condition = self.rewrite(condition);
                        let then_body = self.scoped(&[], then_body);
                        let else_body = self.scoped(&[], else_body);
                        SorobanStmt::If {
                            condition,
                            then_body,
                            else_body,
                        }
                    }
                    SorobanStmt::Match { scrutinee, arms } => {
                        let scrutinee = self.rewrite(scrutinee);
                        let arms = arms
                            .into_iter()
                            .map(|arm| {
                                let extra =
                                    if let crate::ir::soroban_ir::MatchPattern::EnumVariant {
                                        bindings,
                                        ..
                                    } = &arm.pattern
                                    {
                                        bindings.clone()
                                    } else {
                                        Vec::new()
                                    };
                                let body = self.scoped(&extra, arm.body);
                                crate::ir::soroban_ir::MatchArm { body, ..arm }
                            })
                            .collect();
                        SorobanStmt::Match { scrutinee, arms }
                    }
                    SorobanStmt::Loop { body } => {
                        self.home_for_loop_assigns(&body);
                        SorobanStmt::Loop {
                            body: self.scoped(&[], body),
                        }
                    }
                    SorobanStmt::For {
                        var,
                        start,
                        end,
                        step,
                        body,
                    } => {
                        let start = self.rewrite(start);
                        let end = self.rewrite(end);
                        self.home_for_loop_assigns(&body);
                        let body = self.scoped(std::slice::from_ref(&var), body);
                        SorobanStmt::For {
                            var,
                            start,
                            end,
                            step,
                            body,
                        }
                    }
                    SorobanStmt::Block(body) => SorobanStmt::Block(self.scoped(&[], body)),
                    other => other,
                };
                out.push(stmt);
                i += 1;
            }
            out
        }
    }

    /// Every binding name in the tree (`collect_used_names` stops at `For`).
    fn binding_names(stmts: &[SorobanStmt], names: &mut HashSet<String>) {
        for stmt in stmts {
            match stmt {
                SorobanStmt::Let { name, .. } => {
                    names.insert(name.clone());
                }
                SorobanStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    binding_names(then_body, names);
                    binding_names(else_body, names);
                }
                SorobanStmt::Match { arms, .. } => {
                    for arm in arms {
                        if let crate::ir::soroban_ir::MatchPattern::EnumVariant {
                            bindings, ..
                        } = &arm.pattern
                        {
                            names.extend(bindings.iter().cloned());
                        }
                        binding_names(&arm.body, names);
                    }
                }
                SorobanStmt::For { var, body, .. } => {
                    names.insert(var.clone());
                    binding_names(body, names);
                }
                SorobanStmt::Loop { body } | SorobanStmt::Block(body) => binding_names(body, names),
                _ => {}
            }
        }
    }

    let mut used = HashSet::new();
    binding_names(&stmts, &mut used);
    assign_targets(&stmts, &mut used);
    let mut splitter = Splitter {
        env: HashMap::new(),
        used,
        home_value: HashMap::new(),
    };
    splitter.walk(stmts)
}

/// De-shadow variable names: when multiple Let bindings have the same name,
/// rename later ones to `name_2`, `name_3`, etc. and update references.
/// This only processes top-level statements (not nested scopes where shadowing
/// within a nested block is intentional).
fn deshadow_variable_names(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::{HashMap, HashSet};

    // Pre-collect every top-level binding name so a generated `_N` suffix never
    // collides with a name defined *elsewhere* in the body. Without this a
    // lifter-produced `var_2_5_4_3` could collide with a generated
    // `var_2_5_4_3` candidate and get re-suffixed on every fixpoint iteration —
    // a non-idempotency that the issue #12 body recovery exposed.
    let mut used: HashSet<String> = HashSet::new();
    for stmt in &stmts {
        if let SorobanStmt::Let { name, .. } = stmt {
            used.insert(name.clone());
        }
    }

    // Single forward pass: the first binding of a name keeps it; every later
    // shadow gets its own fresh, globally-unique name (each occurrence distinct —
    // the old name→single-rename map collapsed 3+ shadows onto one name, which
    // re-shadowed and oscillated). `active` rewrites downstream references.
    let mut bound_once: HashSet<String> = HashSet::new();
    let mut active: HashMap<String, String> = HashMap::new();
    stmts
        .into_iter()
        .map(|stmt| {
            if let SorobanStmt::Let { ref name, .. } = stmt {
                if bound_once.contains(name) {
                    let base = name.clone();
                    let mut suffix = 2u32;
                    let mut candidate = format!("{}_{}", base, suffix);
                    while used.contains(&candidate) {
                        suffix += 1;
                        candidate = format!("{}_{}", base, suffix);
                    }
                    used.insert(candidate.clone());
                    active.insert(base, candidate);
                    // Applies the new rename to this Let's binding name (and any
                    // earlier active renames to its value).
                    return rename_in_stmt(stmt, &active);
                }
                bound_once.insert(name.clone());
            }
            if active.is_empty() {
                stmt
            } else {
                rename_in_stmt(stmt, &active)
            }
        })
        .collect()
}

/// Rename variable references in a statement.
pub(crate) fn rename_in_stmt(
    stmt: SorobanStmt,
    renames: &std::collections::HashMap<String, String>,
) -> SorobanStmt {
    match stmt {
        SorobanStmt::Let {
            name,
            mutable,
            value,
        } => {
            let new_name = renames.get(&name).cloned().unwrap_or(name);
            SorobanStmt::Let {
                name: new_name,
                mutable,
                value: rename_in_expr(value, renames),
            }
        }
        SorobanStmt::Assign { target, value } => {
            let new_target = renames.get(&target).cloned().unwrap_or(target);
            SorobanStmt::Assign {
                target: new_target,
                value: rename_in_expr(value, renames),
            }
        }
        SorobanStmt::Expr(e) => SorobanStmt::Expr(rename_in_expr(e, renames)),
        SorobanStmt::Return(Some(e)) => SorobanStmt::Return(Some(rename_in_expr(e, renames))),
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition: rename_in_expr(condition, renames),
            then_body: then_body
                .into_iter()
                .map(|s| rename_in_stmt(s, renames))
                .collect(),
            else_body: else_body
                .into_iter()
                .map(|s| rename_in_stmt(s, renames))
                .collect(),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee: rename_in_expr(scrutinee, renames),
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: arm
                        .body
                        .into_iter()
                        .map(|s| rename_in_stmt(s, renames))
                        .collect(),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: body
                .into_iter()
                .map(|s| rename_in_stmt(s, renames))
                .collect(),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(
            body.into_iter()
                .map(|s| rename_in_stmt(s, renames))
                .collect(),
        ),
        // A `for` the lifter built (an SDK iterator loop, issue #69) is here
        // during optimization: a binding renamed outside it is read inside
        // it (issue #73 — aqua's salt accumulator kept its old name in the
        // loop, and the read was holed as unbound).
        SorobanStmt::For {
            var,
            start,
            end,
            step,
            body,
        } => SorobanStmt::For {
            var: renames.get(&var).cloned().unwrap_or(var),
            start: rename_in_expr(start, renames),
            end: rename_in_expr(end, renames),
            step,
            body: body
                .into_iter()
                .map(|s| rename_in_stmt(s, renames))
                .collect(),
        },
        other => other,
    }
}

/// Rename variable references in an expression.
fn rename_in_expr(
    expr: SorobanExpr,
    renames: &std::collections::HashMap<String, String>,
) -> SorobanExpr {
    let r = |e: SorobanExpr| rename_in_expr(e, renames);
    let rb = |e: Box<SorobanExpr>| Box::new(r(*e));
    let rv = |v: Vec<SorobanExpr>| v.into_iter().map(&r).collect();

    match expr {
        SorobanExpr::Local(idx) => {
            let old_name = format!("var_{}", idx);
            if let Some(new_name) = renames.get(&old_name) {
                // A plain binding name stays a binding reference.
                match new_name
                    .strip_prefix("var_")
                    .and_then(|d| d.parse::<u32>().ok())
                {
                    Some(n) if format!("var_{n}") == *new_name => SorobanExpr::Local(n),
                    _ => SorobanExpr::NamedLocal(new_name.clone()),
                }
            } else {
                SorobanExpr::Local(idx)
            }
        }
        SorobanExpr::NamedLocal(ref name) => {
            if let Some(new_name) = renames.get(name) {
                SorobanExpr::NamedLocal(new_name.clone())
            } else {
                expr
            }
        }
        // Binary operators
        SorobanExpr::Add(a, b) => SorobanExpr::Add(rb(a), rb(b)),
        SorobanExpr::Sub(a, b) => SorobanExpr::Sub(rb(a), rb(b)),
        SorobanExpr::Mul(a, b) => SorobanExpr::Mul(rb(a), rb(b)),
        SorobanExpr::Div(a, b) => SorobanExpr::Div(rb(a), rb(b)),
        SorobanExpr::Rem(a, b) => SorobanExpr::Rem(rb(a), rb(b)),
        SorobanExpr::Eq(a, b) => SorobanExpr::Eq(rb(a), rb(b)),
        SorobanExpr::Ne(a, b) => SorobanExpr::Ne(rb(a), rb(b)),
        SorobanExpr::Lt(a, b) => SorobanExpr::Lt(rb(a), rb(b)),
        SorobanExpr::Le(a, b) => SorobanExpr::Le(rb(a), rb(b)),
        SorobanExpr::Gt(a, b) => SorobanExpr::Gt(rb(a), rb(b)),
        SorobanExpr::Ge(a, b) => SorobanExpr::Ge(rb(a), rb(b)),
        SorobanExpr::And(a, b) => SorobanExpr::And(rb(a), rb(b)),
        SorobanExpr::Or(a, b) => SorobanExpr::Or(rb(a), rb(b)),
        // Unary
        SorobanExpr::Not(e) => SorobanExpr::Not(rb(e)),
        // Composite expressions
        SorobanExpr::MethodCall {
            object,
            method,
            args,
        } => SorobanExpr::MethodCall {
            object: rb(object),
            method,
            args: rv(args),
        },
        SorobanExpr::FieldAccess { object, field } => SorobanExpr::FieldAccess {
            object: rb(object),
            field,
        },
        SorobanExpr::ValConvert { value, target_type } => SorobanExpr::ValConvert {
            value: rb(value),
            target_type,
        },
        SorobanExpr::CastAs { value, target_type } => SorobanExpr::CastAs {
            value: rb(value),
            target_type,
        },
        // Storage
        SorobanExpr::StorageGet {
            storage_type,
            key,
            unwrap,
            on_missing,
        } => SorobanExpr::StorageGet {
            storage_type,
            key: rb(key),
            unwrap,
            on_missing,
        },
        SorobanExpr::StorageSet {
            storage_type,
            key,
            value,
        } => SorobanExpr::StorageSet {
            storage_type,
            key: rb(key),
            value: rb(value),
        },
        SorobanExpr::StorageHas { storage_type, key } => SorobanExpr::StorageHas {
            storage_type,
            key: rb(key),
        },
        SorobanExpr::StorageRemove { storage_type, key } => SorobanExpr::StorageRemove {
            storage_type,
            key: rb(key),
        },
        SorobanExpr::StorageExtendTtl {
            storage_type,
            key,
            threshold,
            extend_to,
        } => SorobanExpr::StorageExtendTtl {
            storage_type,
            key: rb(key),
            threshold: rb(threshold),
            extend_to: rb(extend_to),
        },
        SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold,
            extend_to,
        } => SorobanExpr::ExtendInstanceAndCodeTtl {
            threshold: rb(threshold),
            extend_to: rb(extend_to),
        },
        // Auth
        SorobanExpr::RequireAuth(a) => SorobanExpr::RequireAuth(rb(a)),
        SorobanExpr::RequireAuthForArgs { address, args } => SorobanExpr::RequireAuthForArgs {
            address: rb(address),
            args: rb(args),
        },
        SorobanExpr::AuthorizeAsCurrContract(a) => SorobanExpr::AuthorizeAsCurrContract(rb(a)),
        // Events
        SorobanExpr::PublishEvent {
            event_name,
            topics,
            data,
        } => SorobanExpr::PublishEvent {
            event_name,
            topics: rv(topics),
            data: rb(data),
        },
        // Cross-contract
        SorobanExpr::InvokeContract {
            address,
            function,
            args,
            return_type,
            site,
        } => SorobanExpr::InvokeContract {
            address: rb(address),
            function: rb(function),
            args: rv(args),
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
            address: rb(address),
            function: rb(function),
            args: rv(args),
            return_type,
            site,
        },
        // Type construction
        SorobanExpr::StructConstruct { type_name, fields } => SorobanExpr::StructConstruct {
            type_name,
            fields: fields.into_iter().map(|(n, v)| (n, r(v))).collect(),
        },
        SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields,
        } => SorobanExpr::EnumConstruct {
            type_name,
            variant,
            fields: rv(fields),
        },
        SorobanExpr::TupleConstruct(items) => SorobanExpr::TupleConstruct(rv(items)),
        SorobanExpr::VecConstruct(items) => SorobanExpr::VecConstruct(rv(items)),
        SorobanExpr::MapConstruct(pairs) => {
            SorobanExpr::MapConstruct(pairs.into_iter().map(|(k, v)| (r(k), r(v))).collect())
        }
        // Crypto
        SorobanExpr::CryptoSha256(a) => SorobanExpr::CryptoSha256(rb(a)),
        SorobanExpr::CryptoKeccak256(a) => SorobanExpr::CryptoKeccak256(rb(a)),
        SorobanExpr::CryptoEd25519Verify {
            public_key,
            message,
            signature,
        } => SorobanExpr::CryptoEd25519Verify {
            public_key: rb(public_key),
            message: rb(message),
            signature: rb(signature),
        },
        SorobanExpr::CryptoSecp256k1Recover {
            msg_digest,
            signature,
            recovery_id,
        } => SorobanExpr::CryptoSecp256k1Recover {
            msg_digest: rb(msg_digest),
            signature: rb(signature),
            recovery_id: rb(recovery_id),
        },
        // PRNG
        SorobanExpr::PrngReseed(a) => SorobanExpr::PrngReseed(rb(a)),
        SorobanExpr::PrngBytesNew(a) => SorobanExpr::PrngBytesNew(rb(a)),
        SorobanExpr::PrngU64InRange { low, high } => SorobanExpr::PrngU64InRange {
            low: rb(low),
            high: rb(high),
        },
        SorobanExpr::PrngVecShuffle(a) => SorobanExpr::PrngVecShuffle(rb(a)),
        // Address
        SorobanExpr::StrkeyToAddress(a) => SorobanExpr::StrkeyToAddress(rb(a)),
        SorobanExpr::AddressToStrkey(a) => SorobanExpr::AddressToStrkey(rb(a)),
        SorobanExpr::ErrorFromCode(a) => SorobanExpr::ErrorFromCode(rb(a)),
        SorobanExpr::PanicWithError(a) => SorobanExpr::PanicWithError(rb(a)),
        SorobanExpr::Log(args) => SorobanExpr::Log(rv(args)),
        SorobanExpr::RawHostCall {
            module,
            function,
            args,
        } => SorobanExpr::RawHostCall {
            module,
            function,
            args: rv(args),
        },
        SorobanExpr::Shl(a, b) => SorobanExpr::Shl(rb(a), rb(b)),
        SorobanExpr::Some(a) => SorobanExpr::Some(rb(a)),
        SorobanExpr::Try(a) => SorobanExpr::Try(rb(a)),
        SorobanExpr::SretResult(a) => SorobanExpr::SretResult(rb(a)),
        SorobanExpr::ValTag(a) => SorobanExpr::ValTag(rb(a)),
        SorobanExpr::Select {
            cond,
            then_val,
            else_val,
        } => SorobanExpr::Select {
            cond: rb(cond),
            then_val: rb(then_val),
            else_val: rb(else_val),
        },
        SorobanExpr::VecTryIterFold { vec, init } => SorobanExpr::VecTryIterFold {
            vec: rb(vec),
            init: rb(init),
        },
        // Leaves. Listed one by one on purpose: a catch-all `other => other`
        // silently stopped the walk at any variant that was added later and
        // carries children, which renamed a binding while leaving reads inside
        // such an expression on the OLD name — a wrong value, not a hole. An
        // exhaustive match makes the compiler name the next one.
        SorobanExpr::U32Literal(_)
        | SorobanExpr::I32Literal(_)
        | SorobanExpr::U64Literal(_)
        | SorobanExpr::I64Literal(_)
        | SorobanExpr::U128Literal(_)
        | SorobanExpr::I128Literal(_)
        | SorobanExpr::BoolLiteral(_)
        | SorobanExpr::SymbolLiteral(_)
        | SorobanExpr::StringLiteral(_)
        | SorobanExpr::BytesLiteral(_)
        | SorobanExpr::Void
        | SorobanExpr::None
        | SorobanExpr::Param(_)
        | SorobanExpr::Env
        | SorobanExpr::ContractError { .. }
        | SorobanExpr::Panic
        | SorobanExpr::LedgerSequence
        | SorobanExpr::LedgerTimestamp
        | SorobanExpr::LedgerNetworkId
        | SorobanExpr::CurrentContractAddress
        | SorobanExpr::MaxLiveUntilLedger
        | SorobanExpr::CollectionNew(_)
        | SorobanExpr::UnknownVal
        | SorobanExpr::Deferred
        | SorobanExpr::CyclicSlot { .. }
        | SorobanExpr::EnumPayloadVal { .. }
        | SorobanExpr::ValTagName(_) => expr,
    }
}

// ---------------------------------------------------------------------------
// Bind unbound locals
// ---------------------------------------------------------------------------

/// Detect `Local(N)` references that have no corresponding `Let var_N = ...`
/// definition and promote a preceding standalone `Expr(...)` to a `Let`
/// binding. This recovers host-call return values that were lost during
/// lifting (e.g., BLS g2_mul result stored to a WASM local but emitted as a
/// standalone expression).
///
/// Resolve self-referential Let bindings: `Let var_N = TupleConstruct([Local(N)])`.
/// When a standalone `Expr(something)` immediately precedes such a Let, promotes
/// the Expr to `Let var_N = something` and removes the self-ref Let.
/// This happens when the lifter loses a host-call return value (emits it as
/// standalone Expr) and then constructs a self-referential binding from the
/// untracked local.
fn resolve_self_referential_lets(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    let mut result = Vec::with_capacity(stmts.len());
    let mut iter = stmts.into_iter().peekable();

    while let Some(stmt) = iter.next() {
        // Check: current is Expr, next is self-referential Let
        if matches!(&stmt, SorobanStmt::Expr(_))
            && let Some(SorobanStmt::Let {
                name,
                mutable: false,
                value,
            }) = iter.peek()
        {
            if is_self_referential(name, value) {
                let name = name.clone();
                // Extract the Expr value
                let SorobanStmt::Expr(expr) = stmt else {
                    unreachable!()
                };
                // Skip the self-referential Let
                iter.next();
                // Emit Let binding with the Expr's value
                result.push(SorobanStmt::Let {
                    name,
                    mutable: false,
                    value: expr,
                });
                continue;
            }

            // Check: Expr(something) + Let var_N = VecConstruct([..., Local(N), ...])
            // Inline the Expr value into the VecConstruct, replacing the
            // self-referential Local(N) element.
            if let Some((replaced_value, replaced_name)) =
                try_inline_vec_self_ref(name, value, &stmt)
            {
                iter.next();
                result.push(SorobanStmt::Let {
                    name: replaced_name,
                    mutable: false,
                    value: replaced_value,
                });
                continue;
            }
        }

        result.push(resolve_self_referential_lets_stmt(stmt));
    }

    result
}

fn resolve_self_referential_lets_stmt(stmt: SorobanStmt) -> SorobanStmt {
    match stmt {
        SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } => SorobanStmt::If {
            condition,
            then_body: resolve_self_referential_lets(then_body),
            else_body: resolve_self_referential_lets(else_body),
        },
        SorobanStmt::Match { scrutinee, arms } => SorobanStmt::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern,
                    body: resolve_self_referential_lets(arm.body),
                })
                .collect(),
        },
        SorobanStmt::Loop { body } => SorobanStmt::Loop {
            body: resolve_self_referential_lets(body),
        },
        SorobanStmt::Block(body) => SorobanStmt::Block(resolve_self_referential_lets(body)),
        other => other,
    }
}

/// Conservative heuristic: only fires when the standalone `Expr` is
/// immediately before the statement containing the unbound reference, and
/// each unbound local is matched to exactly one standalone `Expr` (working
/// backwards from the reference point).
fn bind_unbound_locals(stmts: Vec<SorobanStmt>) -> Vec<SorobanStmt> {
    use std::collections::HashSet;

    // 1. Collect all var_N indices defined by Let bindings
    let mut defined: HashSet<u32> = HashSet::new();
    collect_let_indices(&stmts, &mut defined);

    // 2. Collect all Local(N) indices referenced in expressions
    let mut referenced: HashSet<u32> = HashSet::new();
    collect_local_refs_stmts(&stmts, &mut referenced);

    // 3. Find unbound: referenced but not defined. In index order: the
    //    set's own order changes from run to run (issue #80).
    let mut unbound: Vec<u32> = referenced.difference(&defined).copied().collect();
    if unbound.is_empty() {
        return stmts;
    }
    unbound.sort_unstable();

    // 4. For each unbound local, scan backwards from the statement that
    //    references it to find a standalone Expr to bind.
    let mut stmts = stmts;
    let mut bound: HashSet<u32> = HashSet::new();

    // A statement two unbound locals would both claim is neither's: which
    // one holds its value can't be told, and either choice is a guess
    // (blend's `flash_loan` named the contract's own address after an
    // inlined helper's empty collections, whichever local came first).
    let claim = |stmts: &[SorobanStmt], idx: u32| -> Option<usize> {
        let ref_pos = stmts.iter().position(|s| stmt_refs_local(s, idx))?;
        let i = ref_pos.checked_sub(1)?;
        let mut i = i;
        loop {
            match &stmts[i] {
                SorobanStmt::Expr(SorobanExpr::Panic | SorobanExpr::PanicWithError(_)) => {
                    i = i.checked_sub(1)?;
                }
                // Nor does a trap kept under a hole hold one (PR #307
                // review: kept between a read and its use, it left the
                // read's local unbound).
                s if is_trap_under_a_hole(s) => {
                    cov_mark::hit!(unbound_local_bound_across_a_trap_under_a_hole);
                    i = i.checked_sub(1)?;
                }
                // An operation that returns `()` holds no value a local
                // could have kept (issue #66: comet's `swap_exact_amount_in`
                // bound its lost i256 product as `extend_ttl(..)`).
                SorobanStmt::Expr(e) if crate::codegen::module::expr_is_unit_typed(e) => {
                    cov_mark::hit!(unbound_local_not_bound_to_unit_op);
                    return None;
                }
                SorobanStmt::Expr(_) => return Some(i),
                _ => return None,
            }
        }
    };
    let mut claims: std::collections::HashMap<usize, u32> = std::collections::HashMap::new();
    for &idx in &unbound {
        if let Some(pos) = claim(&stmts, idx) {
            *claims.entry(pos).or_default() += 1;
        }
    }
    unbound.retain(|&idx| {
        claim(&stmts, idx).is_none_or(|pos| {
            let shared = claims.get(&pos).is_some_and(|&n| n > 1);
            if shared {
                cov_mark::hit!(unbound_locals_sharing_a_value_left_unbound);
            }
            !shared
        })
    });

    for &idx in &unbound {
        // Find the first statement that references Local(idx)
        let ref_pos = stmts.iter().position(|s| stmt_refs_local(s, idx));
        let Some(ref_pos) = ref_pos else {
            continue;
        };

        // Walk backwards from ref_pos to find a standalone Expr to bind
        let mut expr_pos = None;
        for i in (0..ref_pos).rev() {
            if let SorobanStmt::Expr(expr) = &stmts[i] {
                // Skip expressions that are obviously not host-call results
                if matches!(expr, SorobanExpr::Panic | SorobanExpr::PanicWithError(_)) {
                    continue;
                }
                if crate::codegen::module::expr_is_unit_typed(expr) {
                    break;
                }
                expr_pos = Some(i);
                break;
            }
            if is_trap_under_a_hole(&stmts[i]) {
                continue;
            }
            // Stop searching if we hit a non-Expr statement (Let, If, Match, etc.)
            // to avoid binding expressions from unrelated code sections
            break;
        }

        if let Some(pos) = expr_pos
            && !bound.contains(&idx)
        {
            // Replace the standalone Expr with a Let binding
            let expr = match std::mem::replace(&mut stmts[pos], SorobanStmt::Break) {
                SorobanStmt::Expr(e) => e,
                _ => unreachable!(),
            };
            stmts[pos] = SorobanStmt::Let {
                name: format!("var_{}", idx),
                mutable: false,
                value: expr,
            };
            bound.insert(idx);
        }
    }

    stmts
}

/// Collect all u32 indices from `Let { name: "var_N" }` bindings.
fn collect_let_indices(stmts: &[SorobanStmt], defined: &mut std::collections::HashSet<u32>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Let { name, .. } => {
                if let Some(idx) = name
                    .strip_prefix("var_")
                    .and_then(|s| s.parse::<u32>().ok())
                {
                    defined.insert(idx);
                }
            }
            SorobanStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_let_indices(then_body, defined);
                collect_let_indices(else_body, defined);
            }
            SorobanStmt::Match { arms, .. } => {
                for arm in arms {
                    collect_let_indices(&arm.body, defined);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_let_indices(body, defined);
            }
            _ => {}
        }
    }
}

/// Collect all `Local(N)` indices referenced in expressions.
fn collect_local_refs_stmts(stmts: &[SorobanStmt], refs: &mut std::collections::HashSet<u32>) {
    for stmt in stmts {
        match stmt {
            SorobanStmt::Expr(e) | SorobanStmt::Let { value: e, .. } => {
                collect_local_refs_expr(e, refs);
            }
            SorobanStmt::Assign { value, .. } => collect_local_refs_expr(value, refs),
            SorobanStmt::Return(Some(e)) => collect_local_refs_expr(e, refs),
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                collect_local_refs_expr(condition, refs);
                collect_local_refs_stmts(then_body, refs);
                collect_local_refs_stmts(else_body, refs);
            }
            SorobanStmt::Match { scrutinee, arms } => {
                collect_local_refs_expr(scrutinee, refs);
                for arm in arms {
                    collect_local_refs_stmts(&arm.body, refs);
                }
            }
            SorobanStmt::Loop { body } | SorobanStmt::Block(body) => {
                collect_local_refs_stmts(body, refs);
            }
            _ => {}
        }
    }
}

/// Collect Local(N) indices from an expression tree.
pub(crate) fn collect_local_refs_expr(
    expr: &SorobanExpr,
    refs: &mut std::collections::HashSet<u32>,
) {
    match expr {
        SorobanExpr::Local(idx) => {
            refs.insert(*idx);
        }
        _ => {
            // Use the existing child-walking infrastructure
            for child in expr_children(expr) {
                collect_local_refs_expr(child, refs);
            }
        }
    }
}

/// Check if a statement references Local(idx) in any of its expressions.
fn stmt_refs_local(stmt: &SorobanStmt, idx: u32) -> bool {
    count_local_in_stmt(stmt, idx, false).0 > 0
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// A select of a hole and a comparison is a `bool`; of a hole and an
    /// integer it is not.
    #[test]
    fn a_select_of_a_hole_and_a_bool_is_bool_typed() {
        let sel = |v: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(SorobanExpr::Param("c".into())),
            then_val: Box::new(SorobanExpr::UnknownVal),
            else_val: Box::new(v),
        };
        let gt = SorobanExpr::Gt(
            Box::new(SorobanExpr::Param("q".into())),
            Box::new(SorobanExpr::I64Literal(0)),
        );
        assert!(is_bool_typed(&sel(gt)));
        assert!(!is_bool_typed(&sel(SorobanExpr::I64Literal(0))));
        assert!(!is_bool_typed(&sel(SorobanExpr::UnknownVal)));
    }

    /// The shape of fxdao-oracle's `set_quota`: a dead `let var_2` before a
    /// `let var_2` whose value reads it, as `wrap(var_2)`.
    fn shadowing_let_body(wrap: impl Fn(SorobanExpr) -> SorobanExpr) -> Vec<SorobanStmt> {
        let key = || SorobanExpr::EnumConstruct {
            type_name: "K".into(),
            variant: "Quota".into(),
            fields: vec![SorobanExpr::Param("caller".into())],
        };
        let get = || SorobanExpr::StorageGet {
            storage_type: StorageType::Temporary,
            key: Box::new(key()),
            unwrap: true,
            on_missing: None,
        };
        let field = |f: &str| SorobanExpr::FieldAccess {
            object: Box::new(get()),
            field: f.into(),
        };
        let core = SorobanStmt::Let {
            name: "var_9".into(),
            mutable: false,
            value: SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: Box::new(SorobanExpr::Param("core".into())),
                unwrap: false,
                on_missing: None,
            },
        };
        let body = vec![
            core,
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::If {
                condition: SorobanExpr::Lt(Box::new(field("exp")), Box::new(SorobanExpr::Local(2))),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::Add(
                    Box::new(field("current")),
                    Box::new(SorobanExpr::I64Literal(1)),
                ),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::StructConstruct {
                    type_name: "Q".into(),
                    fields: vec![
                        ("current".into(), wrap(SorobanExpr::Local(2))),
                        ("exp".into(), field("exp")),
                    ],
                },
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(key()),
                value: Box::new(SorobanExpr::Local(2)),
            }),
        ];
        body
    }

    /// `let v = q.current + 1; let v = Quota { current: v, .. }; set(k, v)`:
    /// the second `let` reads the first, and nothing else does. The value
    /// is the same where it is read, so it goes into the read (issue #80,
    /// fxdao-oracle's quota increment; a hole before issue #68).
    #[test]
    fn a_let_read_by_the_let_that_shadows_it_goes_into_the_read() {
        cov_mark::check!(binding_read_by_its_redefinition_inlined);
        let out = format!("{:?}", optimize_stmts(shadowing_let_body(|e| e)));
        // Not a dangling `Local(2)` that codegen would name after another
        // binding, and not a hole.
        assert!(!out.contains("(\"current\", Local(2))"), "{out}");
        assert!(
            out.contains("(\"current\", Add(FieldAccess { object: StorageGet"),
            "{out}"
        );
    }

    /// A read wrapped in another expression is a read too (PR #167 review).
    #[test]
    fn a_wrapped_read_by_the_let_that_shadows_it_goes_into_the_read() {
        for wrap in [
            (|e| SorobanExpr::Some(Box::new(e))) as fn(SorobanExpr) -> SorobanExpr,
            |e| SorobanExpr::Try(Box::new(e)),
            |e| SorobanExpr::SretResult(Box::new(e)),
        ] {
            let out = format!("{:?}", optimize_stmts(shadowing_let_body(wrap)));
            assert!(!out.contains("Local(2))"), "{out}");
            // The value, or a hole where the read is not counted as one (an
            // out-pointer result's): never the name.
            assert!(
                out.contains("(Add(FieldAccess { object: StorageGet")
                    || out.contains("SretResult(UnknownVal)"),
                "{out}"
            );
        }
    }

    /// `let v = <a>; ..; let v = Q { current: v }; set(k, v)`, with `between`
    /// standing between the two and the second `let` mutable or not.
    fn redefined_let_body(
        first: SorobanExpr,
        between: Vec<SorobanStmt>,
        mutable: bool,
    ) -> Vec<SorobanStmt> {
        let mut body = vec![SorobanStmt::Let {
            name: "var_2".into(),
            mutable: false,
            value: first,
        }];
        body.extend(between);
        body.push(SorobanStmt::Let {
            name: "var_2".into(),
            mutable,
            value: SorobanExpr::StructConstruct {
                type_name: "Q".into(),
                fields: vec![("current".into(), SorobanExpr::Local(2))],
            },
        });
        if mutable {
            body.push(SorobanStmt::If {
                condition: SorobanExpr::Param("flag".into()),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_2".into(),
                    value: SorobanExpr::Param("other".into()),
                }],
                else_body: vec![],
            });
        }
        body.push(SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Temporary,
            key: Box::new(SorobanExpr::Param("caller".into())),
            value: Box::new(SorobanExpr::Local(2)),
        }));
        body
    }

    /// The count read from storage, as [`redefined_let_body`]'s first value.
    fn stored_count() -> SorobanExpr {
        SorobanExpr::Add(
            Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param("caller".into())),
                unwrap: true,
                on_missing: None,
            }),
            Box::new(SorobanExpr::I64Literal(1)),
        )
    }

    /// A write to what the first binding read, between it and the `let` that
    /// reads it: the value is not the same there.
    fn a_write_between() -> Vec<SorobanStmt> {
        vec![SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Temporary,
            key: Box::new(SorobanExpr::Param("caller".into())),
            value: Box::new(SorobanExpr::I64Literal(0)),
        })]
    }

    /// A hole read by the `let` that shadows it is a hole there (issue #80),
    /// and so is a call on one (blend-backstop's `queue_withdrawal` pushes
    /// onto a queue the lift lost).
    #[test]
    fn a_hole_read_by_the_let_that_shadows_it_is_a_hole() {
        cov_mark::check!(redefining_let_read_of_dead_binding_holed);
        let push = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::UnknownVal),
            method: "push_back".into(),
            args: vec![SorobanExpr::Param("entry".into())],
        };
        for first in [SorobanExpr::UnknownVal, push] {
            let body = redefined_let_body(first, a_write_between(), false);
            let out = format!("{:?}", optimize_stmts(body));
            assert!(!out.contains("Local(2))"), "{out}");
            assert!(!out.contains("name: \"var_2\""), "{out}");
            assert!(out.contains("(\"current\", UnknownVal)"), "{out}");
        }
    }

    /// The value cannot move to the read (storage is written in between):
    /// the read is a hole, as before. The binding is not kept for the `let`
    /// that shadows it to read (PR #297 review).
    #[test]
    fn a_let_read_by_the_let_that_shadows_it_is_a_hole_where_its_value_cannot_move() {
        let body = redefined_let_body(stored_count(), a_write_between(), false);
        let out = format!("{:?}", optimize_stmts(body));
        assert!(out.contains("(\"current\", UnknownVal)"), "{out}");
        assert!(!out.contains("Local(2)"), "{out}");
        assert!(!out.contains("Add(StorageGet"), "{out}");
    }

    /// A read in one arm of a `Select` is not one the `let` always makes: a
    /// storage read that fails on a missing key would no longer fail on the
    /// other arm. A hole, as before (PR #297 review).
    #[test]
    fn a_let_read_in_an_arm_of_the_let_that_shadows_it_is_a_hole() {
        let body = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: stored_count(),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::Select {
                    cond: Box::new(SorobanExpr::Param("flag".into())),
                    then_val: Box::new(SorobanExpr::Local(2)),
                    else_val: Box::new(SorobanExpr::I64Literal(0)),
                },
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param("a".into())),
                value: Box::new(SorobanExpr::Local(2)),
            }),
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param("b".into())),
                value: Box::new(SorobanExpr::Local(2)),
            }),
        ];
        let out = format!("{:?}", optimize_stmts(body));
        assert!(!out.contains("then_val: Add(StorageGet"), "{out}");
        assert!(out.contains("then_val: UnknownVal"), "{out}");
    }

    /// `let v = a; let v = v + 1; let w = v + 1;`: `w` is one more than the
    /// second `v`, not the same value (PR #297 review: with the first
    /// binding kept, the two `v + 1` compared equal and `w` was merged).
    #[test]
    fn an_increment_after_a_let_that_shadows_is_not_merged_into_it() {
        let plus_one = || {
            SorobanExpr::Add(
                Box::new(SorobanExpr::Local(2)),
                Box::new(SorobanExpr::I64Literal(1)),
            )
        };
        let set = |key: &str, local: u32| {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param(key.into())),
                value: Box::new(SorobanExpr::Local(local)),
            })
        };
        let body = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: stored_count(),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: plus_one(),
            },
            SorobanStmt::Let {
                name: "var_5".into(),
                mutable: false,
                value: plus_one(),
            },
            set("a", 2),
            set("b", 5),
            set("c", 5),
        ];
        let out = format!("{:?}", optimize_stmts(body));
        assert!(
            out.contains("name: \"var_5\", mutable: false, value: Add(Local(2), I64Literal(1))"),
            "{out}"
        );
    }

    /// Three in a row, the last mutable and assigned later: each value goes
    /// into the next one's read, and none reads the name it binds
    /// (PR #297 review).
    #[test]
    fn a_chain_of_lets_that_shadow_ends_in_one_that_does_not_read_itself() {
        let get = || SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("m".into())),
            method: "get".into(),
            args: vec![SorobanExpr::U32Literal(1)],
        };
        let plus_one = || {
            SorobanExpr::Add(
                Box::new(SorobanExpr::Local(2)),
                Box::new(SorobanExpr::I64Literal(1)),
            )
        };
        let set = |key: &str| {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param(key.into())),
                value: Box::new(SorobanExpr::Local(2)),
            })
        };
        let body = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: get(),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: plus_one(),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: plus_one(),
            },
            SorobanStmt::If {
                condition: SorobanExpr::Param("flag".into()),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_2".into(),
                    value: SorobanExpr::Param("other".into()),
                }],
                else_body: vec![],
            },
            set("a"),
            set("b"),
        ];
        let out = optimize_stmts(body);
        let lets: Vec<_> = out
            .iter()
            .filter_map(|s| match s {
                SorobanStmt::Let { name, value, .. } => Some((name.clone(), format!("{value:?}"))),
                _ => None,
            })
            .collect();
        assert_eq!(lets.len(), 1, "{out:?}");
        let (name, value) = &lets[0];
        assert!(!value.contains("Local(2)"), "{out:?}");
        assert!(
            !value.contains(&format!("NamedLocal(\"{name}\")")),
            "{out:?}"
        );
    }

    /// Under a mutable `let` the binding is not kept: the naming passes give
    /// that one's later assignments to the first of the two. The read is a
    /// hole, as before.
    #[test]
    fn a_let_read_by_a_mutable_let_that_shadows_it_is_a_hole() {
        let body = redefined_let_body(stored_count(), a_write_between(), true);
        let out = format!("{:?}", optimize_stmts(body));
        assert!(out.contains("(\"current\", UnknownVal)"), "{out}");
    }

    /// Nor where a statement between the two takes the name in a scope of
    /// its own: the read may be of that value.
    #[test]
    fn a_let_read_by_the_let_that_shadows_it_is_a_hole_past_a_nested_let() {
        let mut between = a_write_between();
        between.push(SorobanStmt::If {
            condition: SorobanExpr::Param("flag".into()),
            then_body: vec![
                SorobanStmt::Let {
                    name: "var_2".into(),
                    mutable: false,
                    value: SorobanExpr::Param("other".into()),
                },
                SorobanStmt::Expr(SorobanExpr::StorageSet {
                    storage_type: StorageType::Temporary,
                    key: Box::new(SorobanExpr::Param("k2".into())),
                    value: Box::new(SorobanExpr::Local(2)),
                }),
            ],
            else_body: vec![],
        });
        let body = redefined_let_body(stored_count(), between, false);
        let out = format!("{:?}", optimize_stmts(body));
        assert!(out.contains("(\"current\", UnknownVal)"), "{out}");
    }

    /// `let v = quota.current; let v = Q { current: v, .. }`: the dropped
    /// binding reads only a parameter, so the read in the shadowing `let` is
    /// that read (fxdao-oracle's `set_quota` stores the `quota` it was given).
    #[test]
    fn a_shadowed_parameter_read_is_kept_in_the_let_that_reads_it() {
        cov_mark::check!(redefining_let_read_of_param_value_inlined);
        let field = |f: &str| SorobanExpr::ValConvert {
            value: Box::new(SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::Param("quota".into())),
                field: f.into(),
            }),
            target_type: "u64".into(),
        };
        let body = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: field("current"),
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: false,
                value: field("exp"),
            },
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: false,
                value: SorobanExpr::StructConstruct {
                    type_name: "Q".into(),
                    fields: vec![
                        ("current".into(), SorobanExpr::Local(2)),
                        ("exp".into(), SorobanExpr::Local(3)),
                    ],
                },
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::Param("caller".into())),
                value: Box::new(SorobanExpr::Local(2)),
            }),
        ];
        let out = format!("{:?}", optimize_stmts(body));
        assert!(!out.contains("UnknownVal"), "{out}");
        assert!(out.contains("field: \"current\""), "{out}");
    }

    /// `if has(k) { get(k).unwrap() }` folds to the read; it stays unwrapped
    /// (the missing key traps) unless the next statement raises a contract
    /// error, where the missing path goes on to that check. `r.is_ok() == 0`
    /// is `!r.is_ok()`.
    /// A bare `if has(k) { panic!() }` the lift emitted refuses a present
    /// key and stays as it is; one only the passes left bare is a read cut
    /// short (`get(k).unwrap()`); with both in the lift's output the
    /// condition is a hole (issue #80, PR #159 review).
    #[test]
    fn a_bare_has_panic_guard_is_not_read_as_get_unwrap() {
        let key = || Box::new(SorobanExpr::Param("k".into()));
        let refusal = SorobanStmt::If {
            condition: SorobanExpr::StorageHas {
                storage_type: StorageType::Instance,
                key: key(),
            },
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let with_lifted = |refusals: Vec<SorobanExpr>, others: Vec<SorobanExpr>| {
            let keys_rewritable = refusals.iter().chain(&others).any(names_a_variable);
            LIFTED_HAS_GUARDS.with(|g| {
                g.replace(Some(LiftedHasGuards {
                    refusals,
                    others,
                    keys_rewritable,
                }))
            });
            let out = format!("{:?}", fold_has_get_pattern(vec![refusal.clone()]));
            LIFTED_HAS_GUARDS.with(|g| g.replace(None));
            out
        };
        {
            cov_mark::check!(bare_has_panic_guard_kept);
            assert_eq!(
                with_lifted(vec![*key()], vec![]),
                format!("{:?}", vec![refusal.clone()])
            );
        }
        let read = SorobanStmt::Expr(SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: key(),
            unwrap: true,
            on_missing: None,
        });
        assert_eq!(
            with_lifted(vec![], vec![*key()]),
            format!("{:?}", vec![read])
        );
        cov_mark::check!(bare_has_panic_guard_ambiguous);
        let holed = SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        assert_eq!(
            with_lifted(vec![*key()], vec![*key()]),
            format!("{:?}", vec![holed.clone()])
        );
        // A key the lift never tested was rewritten by a pass: it may have
        // been either shape.
        assert_eq!(
            with_lifted(vec![SorobanExpr::Param("j".into())], vec![]),
            format!("{:?}", vec![holed.clone()])
        );
        // `let var_1 = k; if has(var_1) { panic!() }`: inlining `var_1`
        // turns the refusal's key into `k`, so `k` recorded as a read
        // proves nothing.
        assert_eq!(
            with_lifted(vec![SorobanExpr::Local(1)], vec![*key()]),
            format!("{:?}", vec![holed])
        );
    }

    #[test]
    fn a_has_guarded_read_is_unwrapped_only_where_a_missing_key_traps() {
        let key = || Box::new(SorobanExpr::Param("k".into()));
        let get = SorobanStmt::If {
            condition: SorobanExpr::StorageHas {
                storage_type: StorageType::Persistent,
                key: key(),
            },
            then_body: vec![SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: key(),
                unwrap: true,
                on_missing: None,
            })],
            else_body: vec![],
        };
        let guard = SorobanStmt::If {
            condition: SorobanExpr::UnknownVal,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
                SorobanExpr::U32Literal(1),
            )))],
            else_body: vec![],
        };
        let unwrapped = |stmts: &[SorobanStmt]| match stmts.first() {
            Some(SorobanStmt::Expr(SorobanExpr::StorageGet { unwrap, .. })) => *unwrap,
            other => panic!("not a read: {other:?}"),
        };
        // Folded, the read keeps no unwrap: the empty `else` is the
        // missing key's path, and it does not trap (issue #66).
        {
            cov_mark::check_count!(fold_has_get_unwrap_dropped, 2);
            assert!(!unwrapped(&fold_has_get_pattern(vec![get.clone()])));
            assert!(!unwrapped(&fold_has_get_pattern(vec![get.clone(), guard])));
        }
        // A later `if` tests the key's presence again: the code goes on
        // where it is missing, so the read in the first arm is not unwrapped.
        let has = || SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: key(),
        };
        let retest_again = || SorobanStmt::If {
            condition: SorobanExpr::Not(Box::new(has())),
            then_body: vec![],
            else_body: vec![SorobanStmt::Expr(SorobanExpr::U32Literal(0))],
        };
        let retest = retest_again();
        let marked = {
            cov_mark::check!(has_read_unwrap_dropped_for_retest);
            unwrap_reads_only_where_missing_traps(vec![get.clone(), retest])
        };
        let SorobanStmt::If { then_body, .. } = &marked[0] else {
            panic!("not an if: {marked:?}");
        };
        assert!(!unwrapped(then_body));
        // A read after a `remove(k)` in the arm keeps its trap.
        let SorobanStmt::If {
            condition,
            then_body,
            ..
        } = get.clone()
        else {
            unreachable!()
        };
        let mut removed_first = vec![SorobanStmt::Expr(SorobanExpr::StorageRemove {
            storage_type: StorageType::Persistent,
            key: key(),
        })];
        removed_first.extend(then_body);
        let after_remove = SorobanStmt::If {
            condition,
            then_body: removed_first,
            else_body: vec![],
        };
        let kept = unwrap_reads_only_where_missing_traps(vec![after_remove, retest_again()]);
        let SorobanStmt::If { then_body, .. } = &kept[0] else {
            panic!("not an if: {kept:?}");
        };
        assert!(unwrapped(&then_body[1..]));
        let alone = unwrap_reads_only_where_missing_traps(vec![get.clone()]);
        let SorobanStmt::If { then_body, .. } = &alone[0] else {
            panic!("not an if: {alone:?}");
        };
        assert!(unwrapped(then_body));
        let is_ok = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(1)),
            method: "is_ok".into(),
            args: vec![],
        };
        assert_eq!(
            fold_expr(SorobanExpr::Eq(
                Box::new(is_ok.clone()),
                Box::new(SorobanExpr::I32Literal(0))
            )),
            SorobanExpr::Not(Box::new(is_ok))
        );
    }

    /// A binding renamed outside a `for` is renamed where the loop reads it
    /// (issue #73: aqua's salt accumulator, renamed `bytes`, was read as the
    /// unbound `var_N` inside the loop and holed).
    #[test]
    fn rename_reaches_into_a_for_body() {
        let renames: std::collections::HashMap<String, String> =
            [("var_7".to_string(), "bytes".to_string())].into();
        let f = SorobanStmt::For {
            var: "i".into(),
            start: SorobanExpr::U32Literal(0),
            end: SorobanExpr::Local(7),
            step: 1,
            body: vec![SorobanStmt::Expr(SorobanExpr::Local(7))],
        };
        let SorobanStmt::For { end, body, .. } = rename_in_stmt(f, &renames) else {
            panic!("not a for");
        };
        assert_eq!(end, SorobanExpr::NamedLocal("bytes".into()));
        assert!(matches!(
            &body[..],
            [SorobanStmt::Expr(SorobanExpr::NamedLocal(n))] if n == "bytes"
        ));
    }

    #[test]
    fn negated_option_test_flips() {
        let opt = || Box::new(SorobanExpr::Param("o".to_string()));
        let call = |m: &str| SorobanExpr::MethodCall {
            object: opt(),
            method: m.to_string(),
            args: Vec::new(),
        };
        assert_eq!(
            fold_expr(SorobanExpr::Not(Box::new(call("is_some")))),
            call("is_none")
        );
        assert_eq!(
            fold_expr(SorobanExpr::Not(Box::new(call("is_none")))),
            call("is_some")
        );
    }
    use crate::ir::soroban_ir::StorageType;

    #[test]
    fn dead_carried_counter_removed_live_counter_kept() {
        // `let mut var_4 = 0; loop { if count != var_3 …; var_3 += 1;
        // var_4 += 4; }` — var_4 is written but never read: its Let and
        // self-assignments go (under a checked rebuild the `var_4 + 4`
        // would trap where the original's wrapping add did not — issue #38
        // t24). var_3 is read by the exit condition and stays.
        cov_mark::check!(dead_carried_counter_removed);
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Let {
                name: "var_4".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Loop {
                body: vec![
                    SorobanStmt::If {
                        condition: SorobanExpr::Eq(
                            Box::new(SorobanExpr::Param("count".into())),
                            Box::new(SorobanExpr::Local(3)),
                        ),
                        then_body: vec![SorobanStmt::Break],
                        else_body: vec![],
                    },
                    SorobanStmt::Assign {
                        target: "var_3".into(),
                        value: SorobanExpr::Add(
                            Box::new(SorobanExpr::Local(3)),
                            Box::new(SorobanExpr::I32Literal(1)),
                        ),
                    },
                    SorobanStmt::Assign {
                        target: "var_4".into(),
                        value: SorobanExpr::Add(
                            Box::new(SorobanExpr::Local(4)),
                            Box::new(SorobanExpr::I32Literal(4)),
                        ),
                    },
                    SorobanStmt::Continue,
                ],
            },
        ];
        let out = remove_dead_carried_counters(stmts);
        let repr = format!("{out:?}");
        assert!(
            !repr.contains("var_4"),
            "dead counter must be removed:\n{repr}"
        );
        assert!(
            repr.contains("var_3") && repr.contains("Local(3)"),
            "live exit counter must survive:\n{repr}"
        );
    }

    #[test]
    fn shadowed_and_read_counters_are_kept() {
        // Two Lets binding the same name: name-based analysis would conflate
        // them — the exactly-one-Let gate must refuse. And a counter READ
        // after the loop is alive.
        let shadowed = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Assign {
                target: "var_3".into(),
                value: SorobanExpr::Add(
                    Box::new(SorobanExpr::Local(3)),
                    Box::new(SorobanExpr::I32Literal(4)),
                ),
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(7),
            },
        ];
        let out = format!("{:?}", remove_dead_carried_counters(shadowed));
        assert_eq!(
            out.matches("var_3").count(),
            3,
            "shadowed lets untouched:\n{out}"
        );

        let read_after = vec![
            SorobanStmt::Let {
                name: "var_4".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Assign {
                target: "var_4".into(),
                value: SorobanExpr::Add(
                    Box::new(SorobanExpr::Local(4)),
                    Box::new(SorobanExpr::I32Literal(4)),
                ),
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(4))),
        ];
        let out = format!("{:?}", remove_dead_carried_counters(read_after));
        assert!(out.contains("var_4"), "read counter must be kept:\n{out}");
    }

    /// A read of the key `Admin` compared to the parameter `admin` does not
    /// take its name (issue #66: aqua's role checks); one the parameter is
    /// not read after may.
    #[test]
    fn a_binding_does_not_hide_a_parameter_read_after_it() {
        use SorobanExpr as E;
        let read = SorobanStmt::Let {
            name: "var_7".into(),
            mutable: false,
            value: E::StorageGet {
                storage_type: crate::ir::soroban_ir::StorageType::Instance,
                key: Box::new(E::SymbolLiteral("Admin".into())),
                unwrap: true,
                on_missing: None,
            },
        };
        let compared = SorobanStmt::Expr(E::Eq(
            Box::new(E::Param("admin".into())),
            Box::new(E::NamedLocal("var_7".into())),
        ));
        let name = |stmts: Vec<SorobanStmt>| match &propagate_variable_names(stmts, &[])[0] {
            SorobanStmt::Let { name, .. } => name.clone(),
            s => panic!("{s:?}"),
        };
        {
            cov_mark::check!(binding_name_does_not_hide_a_param);
            assert_eq!(name(vec![read.clone(), compared]), "stored_admin");
        }
        assert_eq!(name(vec![read.clone()]), "admin");
        // Nor the name of another parameter read later (PR #271 review).
        let reads = |p: &str| SorobanStmt::Expr(E::RequireAuth(Box::new(E::Param(p.into()))));
        let taken = name(vec![read, reads("admin"), reads("stored_admin")]);
        assert_eq!(taken, "admin_7");
        let key = SorobanStmt::Let {
            name: "var_7".into(),
            mutable: false,
            value: E::EnumConstruct {
                type_name: "DataKey".into(),
                variant: "Admin".into(),
                fields: vec![],
            },
        };
        assert_eq!(name(vec![key.clone(), reads("admin")]), "admin_key");
        assert_eq!(name(vec![key, reads("admin"), reads("admin_key")]), "var_7");
    }

    /// `let mut var_1 = 0; match a { .. var_1 = v .. }` takes the scrutinee's
    /// name only where the code generator writes the pair as one `let a =
    /// match a { .. }`. Assigned again after the match it stays two
    /// statements, and a binding named `a` would be what `match a` reads.
    #[test]
    fn a_let_match_assigned_again_is_not_named_over_its_scrutinee() {
        use SorobanExpr as E;
        let pair = || {
            vec![
                SorobanStmt::Let {
                    name: "var_1".into(),
                    mutable: true,
                    value: E::I64Literal(0),
                },
                SorobanStmt::Match {
                    scrutinee: E::Param("a".into()),
                    arms: vec![
                        MatchArm {
                            pattern: crate::ir::soroban_ir::MatchPattern::EnumVariant {
                                type_name: "UdtEnum".into(),
                                variant: "UdtC".into(),
                                bindings: vec!["val".into()],
                            },
                            body: vec![SorobanStmt::Assign {
                                target: "var_1".into(),
                                value: E::NamedLocal("val".into()),
                            }],
                        },
                        MatchArm {
                            pattern: crate::ir::soroban_ir::MatchPattern::Wildcard,
                            body: vec![],
                        },
                    ],
                },
            ]
        };
        let name_of = |stmts: Vec<SorobanStmt>| {
            let out = propagate_variable_names(stmts, &[]);
            let SorobanStmt::Let { name, .. } = &out[0] else {
                panic!("expected the let to survive, got {:?}", out[0]);
            };
            name.clone()
        };
        assert_eq!(name_of(pair()), "a");
        let mut again = pair();
        again.push(SorobanStmt::Assign {
            target: "var_1".into(),
            value: E::I64Literal(7),
        });
        cov_mark::check!(let_match_left_apart_is_not_named_over_its_param);
        assert_ne!(name_of(again), "a");
        // The same when the later assignment sits in a `for` body.
        let mut in_a_for = pair();
        in_a_for.push(SorobanStmt::For {
            var: "i".into(),
            start: E::U32Literal(0),
            end: E::U32Literal(3),
            step: 1,
            body: vec![SorobanStmt::Assign {
                target: "var_1".into(),
                value: E::I64Literal(7),
            }],
        });
        assert_ne!(name_of(in_a_for), "a");
    }

    #[test]
    fn mutable_let_never_renamed_onto_its_param_seed() {
        // `let mut var_2 = arg0; var_2 = var_2 + 1;` — renaming var_2 onto
        // "arg0" (reachable when the param name is NOT in reserved/used names,
        // e.g. synthesized `argN` params of spec-less functions) would create
        // `let mut arg0 = arg0`, which `remove_self_assignments` drops,
        // leaving `arg0 = ...` mutating the immutable param. The mutable let
        // must keep its var_N name (issue #38 loop-accumulator seeds).
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_2".into(),
                mutable: true,
                value: SorobanExpr::Param("arg0".into()),
            },
            SorobanStmt::Assign {
                target: "var_2".into(),
                value: SorobanExpr::Add(
                    Box::new(SorobanExpr::NamedLocal("var_2".into())),
                    Box::new(SorobanExpr::U32Literal(1)),
                ),
            },
        ];
        let out = propagate_variable_names(stmts, &[]);
        let SorobanStmt::Let { name, mutable, .. } = &out[0] else {
            panic!("expected the let to survive, got {:?}", out[0]);
        };
        assert!(*mutable);
        assert_eq!(name, "var_2", "mutable let renamed onto its param seed");
        // An IMMUTABLE copy is still renamed (existing benign behavior: the
        // self-let is dropped and uses collapse onto the param).
        let stmts = vec![SorobanStmt::Let {
            name: "var_3".into(),
            mutable: false,
            value: SorobanExpr::Param("arg0".into()),
        }];
        let out = propagate_variable_names(stmts, &[]);
        let SorobanStmt::Let { name, .. } = &out[0] else {
            panic!("expected a let, got {:?}", out[0]);
        };
        assert_eq!(name, "arg0");
    }

    #[test]
    fn fold_drops_leaked_borrow_and_carry_flags() {
        // `total_shares - (a < b)` is a two-limb i128 borrow bit leaking into the
        // recomposed value; recover the clean `total_shares`.
        let borrow = SorobanExpr::Sub(
            Box::new(SorobanExpr::Param("total_shares".into())),
            Box::new(SorobanExpr::Lt(
                Box::new(SorobanExpr::Param("a".into())),
                Box::new(SorobanExpr::Param("b".into())),
            )),
        );
        assert_eq!(fold_expr(borrow), SorobanExpr::Param("total_shares".into()));
        // `x + (lo != 0)` — the carry case.
        let carry = SorobanExpr::Add(
            Box::new(SorobanExpr::Param("x".into())),
            Box::new(SorobanExpr::Ne(
                Box::new(SorobanExpr::Param("lo".into())),
                Box::new(SorobanExpr::I64Literal(0)),
            )),
        );
        assert_eq!(fold_expr(carry), SorobanExpr::Param("x".into()));
    }

    /// The Soroswap factory's pair count, read before and after it is
    /// written: two values. With no write of the key between, one.
    #[test]
    fn a_read_does_not_move_past_a_write_of_its_key() {
        let key = |k: &str, who: &str| {
            Box::new(SorobanExpr::VecConstruct(vec![
                SorobanExpr::SymbolLiteral(k.into()),
                SorobanExpr::Param(who.into()),
            ]))
        };
        let read = |n: u32, who: &str| SorobanStmt::Let {
            name: format!("var_{n}"),
            mutable: false,
            value: SorobanExpr::CastAs {
                value: Box::new(SorobanExpr::StorageGet {
                    storage_type: StorageType::Instance,
                    key: key("Count", who),
                    unwrap: false,
                    on_missing: Some(Box::new(SorobanExpr::U32Literal(0))),
                }),
                target_type: "u32".into(),
            },
        };
        let write = |k: &str| {
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Instance,
                key: key(k, "b"),
                value: Box::new(SorobanExpr::U32Literal(1)),
            })
        };
        let give = |n| {
            SorobanStmt::Expr(SorobanExpr::Log(vec![
                SorobanExpr::Local(n),
                SorobanExpr::Local(n),
            ]))
        };
        let reads = |k: &str| {
            let out =
                remove_redundant_lets(vec![read(1, "a"), give(1), write(k), read(2, "a"), give(2)]);
            out.iter()
                .filter(|s| matches!(s, SorobanStmt::Let { .. }))
                .count()
        };
        // `Count(b)` may be `Count(a)`; `Total(b)` is not.
        assert_eq!(reads("Count"), 2);
        assert_eq!(reads("Total"), 1);
        // Nor is a read used once inlined where it would come after the write.
        let once = |k: &str| {
            let out = remove_redundant_lets(vec![
                read(1, "a"),
                write(k),
                SorobanStmt::Return(Some(SorobanExpr::Local(1))),
            ]);
            matches!(out[0], SorobanStmt::Let { .. })
        };
        assert!(once("Count"));
        assert!(!once("Total"));
    }

    /// A read behind its own presence check, which traps without it, is the
    /// read. One of another key keeps the check.
    #[test]
    fn a_read_behind_its_presence_check_is_the_read() {
        let get = |k: &str| {
            SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::Param(k.into())),
                unwrap: true,
                on_missing: None,
            })
        };
        let guarded = |k: &str| SorobanStmt::If {
            condition: SorobanExpr::StorageHas {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::Param("k".into())),
            },
            then_body: vec![get(k)],
            else_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
        };
        assert_eq!(
            format!("{:?}", fold_stmt(guarded("k"))),
            format!("{:?}", get("k"))
        );
        assert!(matches!(fold_stmt(guarded("j")), SorobanStmt::If { .. }));
    }

    /// `0 - (x + (x > C))`, both halves of an `i128` read as it, is `C - x`.
    /// `0 - (x + (x != 0))` is `-x`, its flag dropped as before.
    #[test]
    fn a_constant_minus_an_i128_keeps_its_constant() {
        let x = || Box::new(SorobanExpr::Param("x".into()));
        let n = |c| Box::new(SorobanExpr::I64Literal(c));
        let minus = |flag| {
            fold_expr(SorobanExpr::Sub(
                n(0),
                Box::new(SorobanExpr::Add(x(), Box::new(flag))),
            ))
        };
        assert_eq!(
            minus(SorobanExpr::Gt(x(), n(100))),
            SorobanExpr::Sub(n(100), x())
        );
        assert_eq!(
            minus(SorobanExpr::Ne(x(), n(0))),
            SorobanExpr::Sub(n(0), x())
        );
    }

    /// `a == a` / `a != a` fold only when `a` has no hole: two `todo!()`s
    /// are two lost values (aqua-rewards's reserve sync, `sequence !=
    /// last_synced`, was folded away with both sides lost).
    #[test]
    fn a_self_compare_with_a_hole_is_kept() {
        let lost = || {
            SorobanExpr::Add(
                Box::new(SorobanExpr::UnknownVal),
                Box::new(SorobanExpr::U32Literal(1)),
            )
        };
        cov_mark::check!(self_compare_with_hole_kept);
        assert!(matches!(
            fold_expr(SorobanExpr::Ne(Box::new(lost()), Box::new(lost()))),
            SorobanExpr::Ne(..)
        ));
        assert!(matches!(
            fold_expr(SorobanExpr::Eq(Box::new(lost()), Box::new(lost()))),
            SorobanExpr::Eq(..)
        ));
        let x = || SorobanExpr::Param("x".into());
        assert_eq!(
            fold_expr(SorobanExpr::Ne(Box::new(x()), Box::new(x()))),
            SorobanExpr::BoolLiteral(false)
        );
        assert_eq!(
            fold_expr(SorobanExpr::Eq(Box::new(x()), Box::new(x()))),
            SorobanExpr::BoolLiteral(true)
        );
    }

    #[test]
    fn fold_preserves_comparison_minus_comparison_ordering_idiom() {
        // `(a > b) - (a < b)` is the `cmp` ordering idiom, NOT a borrow leak — both
        // operands are comparisons, so neither may be dropped (a later pass folds it
        // to `a < b`). Dropping one here regressed `test_fuzz` to `(a > b) < 0`.
        let cmp = SorobanExpr::Sub(
            Box::new(SorobanExpr::Gt(
                Box::new(SorobanExpr::Param("a".into())),
                Box::new(SorobanExpr::Param("b".into())),
            )),
            Box::new(SorobanExpr::Lt(
                Box::new(SorobanExpr::Param("a".into())),
                Box::new(SorobanExpr::Param("b".into())),
            )),
        );
        assert_eq!(
            fold_expr(cmp.clone()),
            cmp,
            "ordering idiom must be preserved"
        );
    }

    fn param(name: &str) -> SorobanExpr {
        SorobanExpr::Param(name.to_string())
    }
    fn local(idx: u32) -> SorobanExpr {
        SorobanExpr::Local(idx)
    }
    fn u64_lit(v: u64) -> SorobanExpr {
        SorobanExpr::U64Literal(v)
    }
    fn i64_lit(v: i64) -> SorobanExpr {
        SorobanExpr::I64Literal(v)
    }
    fn let_var(idx: u32, value: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Let {
            name: format!("var_{}", idx),
            mutable: false,
            value,
        }
    }
    fn ret(e: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Return(Some(e))
    }

    // ----- Constant folding -----

    #[test]
    fn fold_add_u64() {
        let stmts = vec![ret(SorobanExpr::Add(
            Box::new(u64_lit(3)),
            Box::new(u64_lit(4)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            out[0],
            SorobanStmt::Return(Some(SorobanExpr::U64Literal(7)))
        ));
    }

    #[test]
    fn fold_sub_u64() {
        let stmts = vec![ret(SorobanExpr::Sub(
            Box::new(u64_lit(10)),
            Box::new(u64_lit(3)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            out[0],
            SorobanStmt::Return(Some(SorobanExpr::U64Literal(7)))
        ));
    }

    #[test]
    fn fold_mul_i64() {
        let stmts = vec![ret(SorobanExpr::Mul(
            Box::new(i64_lit(6)),
            Box::new(i64_lit(7)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            out[0],
            SorobanStmt::Return(Some(SorobanExpr::I64Literal(42)))
        ));
    }

    // ----- Let inlining -----

    #[test]
    fn unbound_locals_sharing_a_value_are_left_unbound() {
        cov_mark::check!(unbound_locals_sharing_a_value_left_unbound);
        let call = |o: u32, m: &str| {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::Local(o)),
                method: m.into(),
                args: vec![],
            })
        };
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::CurrentContractAddress),
            SorobanStmt::Block(vec![call(2, "push_back"), call(1, "contains_key")]),
        ];
        let out = bind_unbound_locals(stmts);
        assert!(
            matches!(
                out[0],
                SorobanStmt::Expr(SorobanExpr::CurrentContractAddress)
            ),
            "neither local may claim the call: {out:?}"
        );
    }

    #[test]
    fn a_lone_unbound_local_binds_the_value_before_it() {
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::CurrentContractAddress),
            SorobanStmt::Return(Some(SorobanExpr::Local(4))),
        ];
        let out = bind_unbound_locals(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Let { name, .. } if name == "var_4"),
            "{out:?}"
        );
    }

    /// A collection's mutator gives the changed collection in the host's
    /// call: a lost local after it may be that value (PR #297 review).
    #[test]
    fn an_unbound_local_binds_a_collection_mutator_before_it() {
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::NamedLocal("v".into())),
                method: "push_back".into(),
                args: vec![SorobanExpr::Param("x".into())],
            }),
            SorobanStmt::Return(Some(SorobanExpr::Local(7))),
        ];
        let out = bind_unbound_locals(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Let { name, .. } if name == "var_7"),
            "{out:?}"
        );
    }

    /// An operation that returns `()` is not a value a local held: the
    /// local stays unbound (issue #66).
    #[test]
    fn an_unbound_local_is_not_bound_to_a_unit_operation() {
        cov_mark::check!(unbound_local_not_bound_to_unit_op);
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Param(
                "user".into(),
            )))),
            SorobanStmt::Return(Some(SorobanExpr::Local(4))),
        ];
        let out = bind_unbound_locals(stmts);
        assert!(
            !out.iter()
                .any(|s| matches!(s, SorobanStmt::Let { name, .. } if name == "var_4")),
            "{out:?}"
        );
    }

    /// Two bindings of one value merge at every use, not at the first alone;
    /// not where an arm binds the name again.
    #[test]
    fn a_merged_binding_is_replaced_at_every_use() {
        let bind = |n: u32, value| SorobanStmt::Let {
            name: format!("var_{n}"),
            mutable: false,
            value,
        };
        let me = || SorobanExpr::CurrentContractAddress;
        let auth = |n| SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Local(n))));
        let arm = |body| SorobanStmt::If {
            condition: SorobanExpr::Param("c".into()),
            then_body: body,
            else_body: vec![],
        };
        let body = vec![
            bind(1, me()),
            auth(1),
            auth(1),
            bind(2, me()),
            auth(2),
            arm(vec![auth(2)]),
            auth(2),
        ];
        let out = {
            cov_mark::check!(cse_duplicate_let_eliminated);
            remove_redundant_lets(body)
        };
        let want = vec![
            bind(1, me()),
            auth(1),
            auth(1),
            auth(1),
            arm(vec![auth(1)]),
            auth(1),
        ];
        assert_eq!(format!("{out:?}"), format!("{want:?}"));
        let mut kept = vec![
            bind(2, me()),
            auth(2),
            arm(vec![bind(2, SorobanExpr::Param("u".into())), auth(2)]),
        ];
        let before = format!("{kept:?}");
        assert!(!merge_binding(&mut kept, 0, 2, 1));
        assert_eq!(format!("{kept:?}"), before);
    }

    /// A read inside `Some(..)` is a use: a binding read there and once more
    /// is not single-use, so it is not inlined into the first and dropped
    /// from under the second (issue #66: reflector's
    /// `if p != 0 { Some(p / 1000) }`).
    #[test]
    fn a_use_inside_some_is_counted() {
        for wrap in [SorobanExpr::Some, SorobanExpr::Try] {
            let e = SorobanExpr::Eq(
                Box::new(SorobanExpr::Local(3)),
                Box::new(wrap(Box::new(SorobanExpr::Local(3)))),
            );
            assert_eq!(count_local_in_expr(&e, 3), 2);
            let mut only = wrap(Box::new(SorobanExpr::Local(3)));
            assert!(substitute_local_in_expr(
                &mut only,
                3,
                &SorobanExpr::U64Literal(7)
            ));
            assert_eq!(count_local_in_expr(&only, 3), 0);
        }
    }

    #[test]
    fn single_use_inline() {
        // let var_0 = a; return var_0;  →  return a;
        let stmts = vec![let_var(0, param("a")), ret(local(0))];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "a"));
    }

    #[test]
    fn multi_use_preserved() {
        // let var_0 = a; expr(var_0); return var_0;
        // After name propagation: let a = a; expr(a); return a;
        // Self-assignment removed → expr(a); return a;
        // Duplicate expr removal → return a;
        let stmts = vec![
            let_var(0, param("a")),
            SorobanStmt::Expr(local(0)),
            ret(local(0)),
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1, "out = {:#?}", out);
    }

    #[test]
    fn dead_store_removed() {
        // let var_0 = a;  (never used)  return b;  →  return b;
        let stmts = vec![let_var(0, param("a")), ret(param("b"))];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "b"));
    }

    #[test]
    fn named_let_not_inlined() {
        // let key = a;  (no var_ prefix)  return key (as Local(0));
        // Named lets are kept as-is — let_name_to_local_idx returns None for "key".
        let stmts = vec![
            SorobanStmt::Let {
                name: "key".to_string(),
                mutable: false,
                value: param("k"),
            },
            ret(local(0)),
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 2);
    }

    #[test]
    fn side_effect_inlined_when_immediately_used() {
        // let var_3 = storage_get; return var_3;  → return storage_get (inlined)
        // Side-effectful let is safe to inline when the sole use is in the next stmt.
        let stmts = vec![
            let_var(
                3,
                SorobanExpr::StorageGet {
                    storage_type: StorageType::Persistent,
                    key: Box::new(param("key")),
                    unwrap: true,
                    on_missing: None,
                },
            ),
            ret(local(3)),
        ];
        let out = optimize_stmts(stmts);
        // Inlined: `return storage_get`
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Return(Some(_))));
    }

    #[test]
    fn backedge_free_loop_inlined_with_name_propagation() {
        // let var_0 = x;  loop { expr(var_0) }
        // The `loop` has no back-edge (`continue`) and no `break`, so it is a WASM
        // `loop` block that runs exactly once and is inlined to straight-line code.
        // Name propagation still applies: the self-assignment `let x = x` is removed
        // and the inlined body references `x` directly (no dangling `var_0`).
        let stmts = vec![
            let_var(0, param("x")),
            SorobanStmt::Loop {
                body: vec![SorobanStmt::Expr(local(0))],
            },
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(
            matches!(&out[0], SorobanStmt::Expr(_)),
            "back-edge-free loop should inline to its body expression; got: {out:?}"
        );
        assert!(
            !matches!(&out[0], SorobanStmt::Loop { .. }),
            "loop wrapper should be gone: {out:?}"
        );
    }

    #[test]
    fn loop_with_breaking_condition_preserved() {
        // A loop that exits via a `break` carries a real back-edge and must be
        // preserved (only back-edge-free loops inline). The break is inside an
        // `if` whose condition has a side effect, so the loop is not a trivial
        // pure-condition loop either.
        let stmts = vec![SorobanStmt::Loop {
            body: vec![
                SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(param("a")))),
                SorobanStmt::If {
                    condition: SorobanExpr::Param("cond".to_string()),
                    then_body: vec![SorobanStmt::Break],
                    else_body: vec![],
                },
            ],
        }];
        let out = optimize_stmts(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Loop { .. }),
            "loop containing a break must be preserved; got: {out:?}"
        );
    }

    #[test]
    fn chained_inline() {
        // let var_0 = a + b; let var_1 = var_0; return var_1;
        // → return a + b;
        let stmts = vec![
            let_var(
                0,
                SorobanExpr::Add(Box::new(param("a")), Box::new(param("b"))),
            ),
            let_var(1, local(0)),
            ret(local(1)),
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(
            matches!(&out[0], SorobanStmt::Return(Some(SorobanExpr::Add(_, _)))),
            "Expected Return(Add(...))"
        );
    }

    // ----- Constant condition folding -----

    #[test]
    fn fold_constant_false_if() {
        // if 0i32 { break; }  →  (nothing)
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::I32Literal(0),
            then_body: vec![SorobanStmt::Break],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        assert!(out.is_empty(), "Expected empty, got {:?}", out);
    }

    // Side-effecting `StorageRemove` markers (which survive optimization, unlike
    // a bare `break`/`continue` — those are now dropped outside a loop by the
    // correctness guard) prove the constant condition keeps the right branch.
    fn remove_marker(key: &str) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::StorageRemove {
            storage_type: StorageType::Persistent,
            key: Box::new(param(key)),
        })
    }
    fn marker_key(stmt: &SorobanStmt) -> Option<&str> {
        match stmt {
            SorobanStmt::Expr(SorobanExpr::StorageRemove { key, .. }) => match key.as_ref() {
                SorobanExpr::Param(p) => Some(p.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn fold_constant_true_if() {
        // if 1i32 { remove("then"); }  →  remove("then");
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::I32Literal(1),
            then_body: vec![remove_marker("then")],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert_eq!(marker_key(&out[0]), Some("then"));
    }

    #[test]
    fn fold_constant_false_if_else() {
        // if 0i64 { remove("then"); } else { remove("else"); }  →  remove("else");
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::I64Literal(0),
            then_body: vec![remove_marker("then")],
            else_body: vec![remove_marker("else")],
        }];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert_eq!(marker_key(&out[0]), Some("else"));
    }

    // ----- Leading panic removal -----

    #[test]
    fn remove_leading_panic_with_tail() {
        // panic!(); storage_remove(key);  →  storage_remove(key);
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::Panic),
            SorobanStmt::Expr(SorobanExpr::StorageRemove {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            }),
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(
            &out[0],
            SorobanStmt::Expr(SorobanExpr::StorageRemove { .. })
        ));
    }

    #[test]
    fn preserve_lone_panic() {
        // panic!();  →  panic!();  (no tail → keep it)
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::Panic)];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Panic)));
    }

    // ----- Stray leaked panic removal (issue #12) -----

    #[test]
    fn drop_stray_panic_keeps_host_call_continuation() {
        // var_0 = seed; panic!(); storage_remove(key);  →  drop the mid-body
        // stray panic, keep the continuation. (Non-leading, so this exercises the
        // issue #12 backstop rather than remove_leading_panic.)
        let stmts = vec![
            let_var(0, param("seed")),
            SorobanStmt::Expr(SorobanExpr::Panic),
            SorobanStmt::Expr(SorobanExpr::StorageRemove {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            }),
        ];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 2);
        assert!(matches!(&out[0], SorobanStmt::Let { .. }));
        assert!(matches!(
            &out[1],
            SorobanStmt::Expr(SorobanExpr::StorageRemove { .. })
        ));
    }

    #[test]
    fn drop_stray_panic_two_consecutive_before_real_body() {
        // The estimate_swap shape: a check the lift wrote, then [Panic,
        // PanicWithError, Let, Return]. The first stray's live continuation
        // sits *past* the second stray, so the whole tail must be scanned —
        // both panics are dropped.
        let fail = || SorobanExpr::PanicWithError(Box::new(SorobanExpr::I64Literal(2002)));
        let stmts = vec![
            SorobanStmt::If {
                condition: param("unsorted"),
                then_body: vec![SorobanStmt::Expr(fail())],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Panic),
            SorobanStmt::Expr(fail()),
            let_var(2, param("x")),
            ret(local(2)),
        ];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 3, "both stray panics dropped");
        assert!(matches!(&out[0], SorobanStmt::If { .. }));
        assert!(matches!(&out[1], SorobanStmt::Let { .. }));
        assert!(matches!(&out[2], SorobanStmt::Return(_)));
    }

    #[test]
    fn drop_stray_panic_preserves_lone_terminal_panic() {
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::Panic)];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Panic)));
    }

    #[test]
    fn drop_stray_panic_ignores_nested_panic() {
        // `if c { panic!() }` is a real conditional error exit — top-level-only
        // scope must leave it untouched even when real work follows.
        let stmts = vec![
            SorobanStmt::If {
                condition: param("c"),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            },
            let_var(0, param("x")),
        ];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 2);
        if let SorobanStmt::If { then_body, .. } = &out[0] {
            assert_eq!(then_body.len(), 1);
            assert!(matches!(
                &then_body[0],
                SorobanStmt::Expr(SorobanExpr::Panic)
            ));
        } else {
            panic!("Expected If preserved");
        }
    }

    #[test]
    fn drop_stray_panic_preserves_terminal_panic_after_real_work() {
        // publish(&env); panic!()  — the `failed_transfer` shape: the panic is
        // terminal (nothing after) so it is the function's genuine divergence.
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::PublishEvent {
                event_name: None,
                topics: vec![],
                data: Box::new(SorobanExpr::Void),
            }),
            SorobanStmt::Expr(SorobanExpr::Panic),
        ];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 2);
        assert!(matches!(&out[1], SorobanStmt::Expr(SorobanExpr::Panic)));
    }

    #[test]
    fn drop_stray_panic_preserves_when_tail_has_no_real_continuation() {
        // panic!(); <pure expr>; continue;  — the tail carries no real work, so
        // the panic is a genuine terminator and is preserved.
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::Panic),
            SorobanStmt::Expr(param("pure")),
            SorobanStmt::Continue,
        ];
        let out = drop_stray_panic_before_continuation(stmts);
        assert_eq!(out.len(), 3);
        assert!(matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Panic)));
    }

    #[test]
    fn pipeline_recovers_body_after_stray_panic() {
        // End-to-end: a stray panic between real work must not truncate the body.
        let stmts = vec![
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(param("user")))),
            SorobanStmt::Expr(SorobanExpr::Panic),
            SorobanStmt::Expr(SorobanExpr::StorageRemove {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            }),
        ];
        let out = optimize_stmts(stmts);
        assert!(
            out.iter()
                .any(|s| matches!(s, SorobanStmt::Expr(SorobanExpr::StorageRemove { .. }))),
            "real continuation dropped"
        );
        assert!(
            !out.iter()
                .any(|s| matches!(s, SorobanStmt::Expr(SorobanExpr::Panic))),
            "stray panic not removed"
        );
    }

    /// A contract error standing alone before live code, which the function
    /// raises nowhere else, is the only trace of a check: it is kept under
    /// a hole. Where the function raises the same error under a test of its
    /// own, the stray is that check's leftover exit and is dropped, as a
    /// plain `panic!()` is.
    #[test]
    fn the_only_trace_of_a_contract_error_is_kept_under_a_hole() {
        let fail = |code: u32| SorobanExpr::PanicWithError(Box::new(SorobanExpr::U32Literal(code)));
        let body = |stray: SorobanExpr, guarded: u32| {
            vec![
                SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(param("user")))),
                SorobanStmt::If {
                    condition: SorobanExpr::Gt(
                        Box::new(param("fee")),
                        Box::new(SorobanExpr::U32Literal(100)),
                    ),
                    then_body: vec![SorobanStmt::Expr(fail(guarded))],
                    else_body: vec![],
                },
                SorobanStmt::Expr(stray),
                SorobanStmt::Expr(SorobanExpr::StorageRemove {
                    storage_type: StorageType::Persistent,
                    key: Box::new(param("key")),
                }),
            ]
        };
        // Error 7 is raised nowhere else: kept.
        {
            cov_mark::check!(only_trace_of_a_contract_error_kept);
            let out = optimize_stmts(body(fail(7), 3));
            assert!(
                matches!(
                    out.as_slice(),
                    [
                        SorobanStmt::Expr(SorobanExpr::RequireAuth(_)),
                        SorobanStmt::If { .. },
                        SorobanStmt::If {
                            condition: SorobanExpr::UnknownVal,
                            then_body,
                            else_body,
                        },
                        SorobanStmt::Expr(SorobanExpr::StorageRemove { .. }),
                    ] if matches!(then_body.as_slice(), [SorobanStmt::Expr(e)] if *e == fail(7))
                        && else_body.is_empty()
                ),
                "{out:?}"
            );
        }
        // Error 3 is raised under the fee test: the stray is dropped. So is
        // a plain `panic!()`.
        for stray in [fail(3), SorobanExpr::Panic] {
            cov_mark::check_count!(only_trace_of_a_contract_error_kept, 0);
            let out = optimize_stmts(body(stray, 3));
            assert!(
                matches!(
                    out.as_slice(),
                    [
                        SorobanStmt::Expr(SorobanExpr::RequireAuth(_)),
                        SorobanStmt::If { .. },
                        SorobanStmt::Expr(SorobanExpr::StorageRemove { .. }),
                    ]
                ),
                "{out:?}"
            );
        }
        // Two strays of one error: the first is kept, the second dropped.
        let mut twice = body(fail(7), 3);
        twice.insert(3, SorobanStmt::Expr(fail(7)));
        let out = optimize_stmts(twice);
        let holes = out
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    SorobanStmt::If {
                        condition: SorobanExpr::UnknownVal,
                        ..
                    }
                )
            })
            .count();
        assert_eq!(holes, 1, "{out:?}");
        assert_eq!(out.len(), 4, "{out:?}");
    }

    /// PR #307 review: an error the function fails with another way is
    /// raised too (a read's missing-key error, a returned `Err(E)`), and a
    /// stray whose error is unknown is evidence of no check: each is
    /// dropped as before, with no second, invented check.
    #[test]
    fn a_stray_of_an_error_raised_another_way_is_dropped() {
        let fail = |err: SorobanExpr| SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(err)));
        let auth = || SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(param("user"))));
        let remove = || {
            SorobanStmt::Expr(SorobanExpr::StorageRemove {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            })
        };
        let named = |name: Option<&str>| SorobanExpr::ContractError {
            error_code: 7,
            error_type: name.map(|_| "Error".to_string()),
            variant_name: name.map(str::to_string),
        };
        let get = |on_missing: SorobanExpr| SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::SymbolLiteral("cfg".into())),
            unwrap: false,
            on_missing: Some(Box::new(on_missing)),
        };
        let holes = |stmts: Vec<SorobanStmt>| {
            let out = optimize_stmts(stmts);
            let n = out
                .iter()
                .filter(|s| {
                    matches!(
                        s,
                        SorobanStmt::If {
                            condition: SorobanExpr::UnknownVal,
                            ..
                        }
                    )
                })
                .count();
            (n, format!("{out:?}"))
        };
        let cases = [
            // `.get(&k).unwrap_or_else(|| panic_with_error!(&env, 7))`.
            vec![
                auth(),
                SorobanStmt::Let {
                    name: "var_1".into(),
                    mutable: false,
                    value: get(SorobanExpr::PanicWithError(Box::new(
                        SorobanExpr::U32Literal(7),
                    ))),
                },
                fail(SorobanExpr::U32Literal(7)),
                remove(),
                ret(local(1)),
            ],
            // `.get(&k).ok_or(Error::E)`, the stray's error not yet named.
            vec![
                auth(),
                SorobanStmt::Let {
                    name: "var_1".into(),
                    mutable: false,
                    value: get(named(Some("E"))),
                },
                fail(named(None)),
                remove(),
                ret(local(1)),
            ],
            // `return Err(Error::E)` under the function's own check.
            vec![
                auth(),
                SorobanStmt::If {
                    condition: param("c"),
                    then_body: vec![ret(named(Some("E")))],
                    else_body: vec![],
                },
                fail(named(Some("E"))),
                remove(),
                ret(SorobanExpr::U32Literal(1)),
            ],
            // An error the lift lost.
            vec![
                auth(),
                SorobanStmt::If {
                    condition: param("c"),
                    then_body: vec![fail(SorobanExpr::U32Literal(7))],
                    else_body: vec![],
                },
                fail(SorobanExpr::UnknownVal),
                remove(),
            ],
        ];
        for case in cases {
            cov_mark::check_count!(only_trace_of_a_contract_error_kept, 0);
            let (n, out) = holes(case);
            assert_eq!(n, 0, "{out}");
        }
    }

    /// PR #307 review: the kept check holds no value, so a local whose
    /// value is the read before it is still bound to that read.
    #[test]
    fn a_kept_check_does_not_unbind_the_read_before_it() {
        cov_mark::check!(only_trace_of_a_contract_error_kept);
        cov_mark::check!(unbound_local_bound_across_a_trap_under_a_hole);
        let out = optimize_stmts(vec![
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(param("user")))),
            SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: Box::new(SorobanExpr::SymbolLiteral("cfg".into())),
                unwrap: true,
                on_missing: None,
            }),
            SorobanStmt::Expr(SorobanExpr::PanicWithError(Box::new(
                SorobanExpr::U32Literal(7),
            ))),
            ret(local(5)),
        ]);
        assert!(
            matches!(
                out.as_slice(),
                [
                    SorobanStmt::Expr(SorobanExpr::RequireAuth(_)),
                    SorobanStmt::Let {
                        name,
                        value: SorobanExpr::StorageGet { .. },
                        ..
                    },
                    SorobanStmt::If {
                        condition: SorobanExpr::UnknownVal,
                        ..
                    },
                    SorobanStmt::Return(Some(SorobanExpr::NamedLocal(read))),
                ] if name == read
            ),
            "{out:?}"
        );
    }

    // ----- Bool comparison folding -----

    #[test]
    fn fold_bool_eq_one() {
        // has(key) == 1  →  has(key)
        let stmts = vec![ret(SorobanExpr::Eq(
            Box::new(SorobanExpr::StorageHas {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            }),
            Box::new(SorobanExpr::I32Literal(1)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::StorageHas { .. }))
        ));
    }

    #[test]
    fn fold_contains_key_eq_one() {
        // map.contains_key(k) == 1  →  map.contains_key(k)
        let stmts = vec![ret(SorobanExpr::Eq(
            Box::new(SorobanExpr::MethodCall {
                object: Box::new(param("map")),
                method: "contains_key".into(),
                args: vec![param("k")],
            }),
            Box::new(SorobanExpr::I32Literal(1)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Return(Some(SorobanExpr::MethodCall { method, .. })) if method == "contains_key"
            ),
            "contains_key == 1 should fold to the bare call: {out:?}"
        );
    }

    fn tag_guard(operand: &str, tag: &str) -> SorobanStmt {
        SorobanStmt::If {
            condition: SorobanExpr::Eq(
                Box::new(SorobanExpr::ValTag(Box::new(param(operand)))),
                Box::new(SorobanExpr::ValTagName(tag.into())),
            ),
            then_body: vec![ret(SorobanExpr::U32Literal(0))],
            else_body: vec![],
        }
    }

    fn fnparam(name: &str, td: stellar_xdr::ScSpecTypeDef) -> crate::ir::high_level_ir::FnParam {
        crate::ir::high_level_ir::FnParam {
            name: name.into(),
            type_def: td,
        }
    }

    #[test]
    fn folds_tautological_address_tag_guard() {
        // addr: Address  →  `addr.get_tag() == Tag::AddressObject` is always true.
        use stellar_xdr::ScSpecTypeDef;
        let out = fold_tautological_tag_guards(
            vec![tag_guard("addr", "AddressObject")],
            &[fnparam("addr", ScSpecTypeDef::Address)],
        );
        let SorobanStmt::If { condition, .. } = &out[0] else {
            panic!("expected if, got {out:?}");
        };
        assert!(
            matches!(condition, SorobanExpr::BoolLiteral(true)),
            "Address tag guard should fold to true: {condition:?}"
        );
    }

    #[test]
    fn keeps_ambiguous_symbol_tag_guard() {
        // Symbol has both SymbolSmall and SymbolObject forms — the tag is value-
        // dependent, so the check is genuine and must be left untouched.
        use stellar_xdr::ScSpecTypeDef;
        let out = fold_tautological_tag_guards(
            vec![tag_guard("s", "SymbolObject")],
            &[fnparam("s", ScSpecTypeDef::Symbol)],
        );
        let SorobanStmt::If { condition, .. } = &out[0] else {
            panic!("expected if, got {out:?}");
        };
        assert!(
            matches!(condition, SorobanExpr::Eq(..)),
            "ambiguous Symbol tag guard must be preserved: {condition:?}"
        );
    }

    #[test]
    fn keeps_mismatched_tag_guard() {
        // addr: Address checked against VecObject — not a tautology (and a likely
        // lifter confusion); leave it visible rather than fold to a wrong constant.
        use stellar_xdr::ScSpecTypeDef;
        let out = fold_tautological_tag_guards(
            vec![tag_guard("addr", "VecObject")],
            &[fnparam("addr", ScSpecTypeDef::Address)],
        );
        let SorobanStmt::If { condition, .. } = &out[0] else {
            panic!("expected if, got {out:?}");
        };
        assert!(
            matches!(condition, SorobanExpr::Eq(..)),
            "mismatched tag guard must be preserved: {condition:?}"
        );
    }

    #[test]
    fn fold_bool_eq_zero() {
        // has(key) == 0  →  !has(key)
        let stmts = vec![ret(SorobanExpr::Eq(
            Box::new(SorobanExpr::StorageHas {
                storage_type: StorageType::Persistent,
                key: Box::new(param("key")),
            }),
            Box::new(SorobanExpr::I32Literal(0)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::Not(_)))
        ));
    }

    #[test]
    fn fold_double_not() {
        // !!a  →  a
        let stmts = vec![ret(SorobanExpr::Not(Box::new(SorobanExpr::Not(Box::new(
            param("a"),
        )))))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "a"
        ));
    }

    // ----- Guard clause inversion -----

    #[test]
    fn invert_guard_clause() {
        // if a >= b { return; } ; panic!()  →  if a < b { panic!() }
        let stmts = vec![
            SorobanStmt::If {
                condition: SorobanExpr::Ge(Box::new(param("a")), Box::new(param("b"))),
                then_body: vec![SorobanStmt::Return(None)],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Panic),
        ];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        if let SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } = &out[0]
        {
            assert!(matches!(condition, SorobanExpr::Lt(_, _)));
            assert_eq!(then_body.len(), 1);
            assert!(else_body.is_empty());
        } else {
            panic!("Expected If statement");
        }
    }

    // ----- Dead code removal -----

    #[test]
    fn remove_dead_code_after_panic_in_if() {
        // if c { panic!(); unreachable_stmt; }  →  if c { panic!(); }
        let stmts = vec![SorobanStmt::If {
            condition: param("c"),
            then_body: vec![
                SorobanStmt::Expr(SorobanExpr::Panic),
                SorobanStmt::Expr(param("unreachable")),
            ],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        if let SorobanStmt::If { then_body, .. } = &out[0] {
            assert_eq!(then_body.len(), 1, "dead code not removed");
        } else {
            panic!("Expected If statement");
        }
    }

    #[test]
    fn remove_dead_code_after_return_in_match() {
        // match x { _ => { return a; unreachable; } }
        let stmts = vec![SorobanStmt::Match {
            scrutinee: param("x"),
            arms: vec![MatchArm {
                pattern: crate::ir::soroban_ir::MatchPattern::Wildcard,
                body: vec![
                    SorobanStmt::Return(Some(param("a"))),
                    SorobanStmt::Expr(param("dead")),
                ],
            }],
        }];
        let out = optimize_stmts(stmts);
        if let SorobanStmt::Match { arms, .. } = &out[0] {
            assert_eq!(arms[0].body.len(), 1, "dead code not removed in match arm");
        } else {
            panic!("Expected Match statement");
        }
    }

    // ----- Constant comparison folding -----

    #[test]
    fn fold_le_false_comparison() {
        // if 10 <= 9 { break; }  →  (nothing, since 10 <= 9 is false)
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::Le(
                Box::new(SorobanExpr::I32Literal(10)),
                Box::new(SorobanExpr::I32Literal(9)),
            ),
            then_body: vec![SorobanStmt::Break],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        assert!(
            out.is_empty(),
            "Expected dead branch eliminated, got {:?}",
            out
        );
    }

    #[test]
    fn preserve_ne_true_comparison() {
        // if 0 != 16 { continue; }  → preserved (not folded to true)
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::I32Literal(0)),
                Box::new(SorobanExpr::I32Literal(16)),
            ),
            then_body: vec![SorobanStmt::Continue],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1, "true-constant if should be preserved");
        assert!(matches!(&out[0], SorobanStmt::If { .. }));
    }

    #[test]
    fn fold_eq_false_comparison() {
        // if 0 == 1 { panic!(); }  →  (nothing, since 0 == 1 is false)
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::Eq(
                Box::new(SorobanExpr::I32Literal(0)),
                Box::new(SorobanExpr::I32Literal(1)),
            ),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        }];
        let out = optimize_stmts(stmts);
        assert!(
            out.is_empty(),
            "Expected dead branch eliminated, got {:?}",
            out
        );
    }

    // ----- Dead code after break/continue -----

    #[test]
    fn hoist_code_after_break_in_loop() {
        // loop { break; expr(a); }  → expr(a) (hoisted out, loop collapsed)
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::Break, SorobanStmt::Expr(param("useful"))],
        }];
        let out = optimize_stmts(stmts);
        // Code after break is hoisted outside the loop, then loop { break } collapses
        assert_eq!(out.len(), 1, "should be just the hoisted statement");
        assert!(matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Param(s)) if s == "useful"));
    }

    // ----- Loop collapse -----

    #[test]
    fn collapse_loop_break() {
        // loop { break; }  →  (nothing)
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::Break],
        }];
        let out = optimize_stmts(stmts);
        assert!(out.is_empty(), "Expected loop {{ break }} collapsed");
    }

    #[test]
    fn collapse_single_iteration_loop() {
        // loop { expr(a); break; }  →  expr(a);
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::Expr(param("a")), SorobanStmt::Break],
        }];
        let out = optimize_stmts(stmts);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::Expr(SorobanExpr::Param(n)) if n == "a"));
    }

    // ----- Algebraic identities -----

    #[test]
    fn fold_add_zero() {
        // x + 0 → x
        let stmts = vec![ret(SorobanExpr::Add(
            Box::new(param("x")),
            Box::new(SorobanExpr::I32Literal(0)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "x"
        ));
    }

    #[test]
    fn fold_mul_one() {
        // x * 1 → x
        let stmts = vec![ret(SorobanExpr::Mul(
            Box::new(param("x")),
            Box::new(SorobanExpr::U64Literal(1)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "x"
        ));
    }

    #[test]
    fn fold_mul_zero() {
        // x * 0u64 → 0u64
        let stmts = vec![ret(SorobanExpr::Mul(
            Box::new(param("x")),
            Box::new(SorobanExpr::U64Literal(0)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::U64Literal(0)))
        ));
    }

    #[test]
    fn fold_div_constants() {
        // 42i64 / 7i64 → 6i64
        let stmts = vec![ret(SorobanExpr::Div(
            Box::new(SorobanExpr::I64Literal(42)),
            Box::new(SorobanExpr::I64Literal(7)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::I64Literal(6)))
        ));
    }

    #[test]
    fn fold_rem_constants() {
        // 10u32 % 3u32 → 1u32
        let stmts = vec![ret(SorobanExpr::Rem(
            Box::new(SorobanExpr::U32Literal(10)),
            Box::new(SorobanExpr::U32Literal(3)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::U32Literal(1)))
        ));
    }

    #[test]
    fn fold_div_by_zero_not_folded() {
        // x / 0 is NOT folded (division by zero)
        let stmts = vec![ret(SorobanExpr::Div(
            Box::new(SorobanExpr::I64Literal(42)),
            Box::new(SorobanExpr::I64Literal(0)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::Div(..)))
        ));
    }

    #[test]
    fn strip_identity_val_convert() {
        // ValConvert { I64Literal(42), "i64" } → I64Literal(42)
        let stmts = vec![ret(SorobanExpr::ValConvert {
            value: Box::new(SorobanExpr::I64Literal(42)),
            target_type: "i64".to_string(),
        })];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::I64Literal(42)))
        ));
    }

    #[test]
    fn strip_identity_val_convert_enables_folding() {
        // ValConvert { I64Literal(10), "i64" } * I64Literal(5) → I64Literal(50)
        let stmts = vec![ret(SorobanExpr::Mul(
            Box::new(SorobanExpr::ValConvert {
                value: Box::new(SorobanExpr::I64Literal(10)),
                target_type: "i64".to_string(),
            }),
            Box::new(SorobanExpr::I64Literal(5)),
        ))];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::I64Literal(50)))
        ));
    }

    #[test]
    fn non_identity_val_convert_preserved() {
        // ValConvert { I32Literal(42), "i64" } is NOT stripped (type mismatch)
        let stmts = vec![ret(SorobanExpr::ValConvert {
            value: Box::new(SorobanExpr::I32Literal(42)),
            target_type: "i64".to_string(),
        })];
        let out = optimize_stmts(stmts);
        assert!(matches!(
            &out[0],
            SorobanStmt::Return(Some(SorobanExpr::ValConvert { .. }))
        ));
    }

    #[test]
    fn fold_method_call_args_i64() {
        // v.get(1i64 + 1i64) → v.get(2i64)
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(param("a")),
            method: "get".to_string(),
            args: vec![SorobanExpr::Add(Box::new(i64_lit(1)), Box::new(i64_lit(1)))],
        })];
        let out = optimize_stmts(stmts);
        match &out[0] {
            SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) => {
                assert_eq!(
                    args[0],
                    i64_lit(2),
                    "Expected I64Literal(2), got {:?}",
                    args[0]
                );
            }
            other => panic!("expected Expr(MethodCall), got {:?}", other),
        }
    }

    #[test]
    fn fold_method_call_args_i32() {
        // v.get(1i32 + 1i32) → v.get(2i32)
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::MethodCall {
            object: Box::new(param("a")),
            method: "get".to_string(),
            args: vec![SorobanExpr::Add(
                Box::new(SorobanExpr::I32Literal(1)),
                Box::new(SorobanExpr::I32Literal(1)),
            )],
        })];
        let out = optimize_stmts(stmts);
        match &out[0] {
            SorobanStmt::Expr(SorobanExpr::MethodCall { args, .. }) => {
                assert_eq!(
                    args[0],
                    SorobanExpr::I32Literal(2),
                    "Expected I32Literal(2), got {:?}",
                    args[0]
                );
            }
            other => panic!("expected Expr(MethodCall), got {:?}", other),
        }
    }

    #[test]
    fn collapse_trivial_loops_keeps_loop_if_cond_has_side_effects() {
        // `loop { if storage_get { break } }` must NOT be collapsed — the
        // storage read is observable and the collapse would drop it.
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::If {
                condition: SorobanExpr::StorageHas {
                    storage_type: StorageType::Persistent,
                    key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
                },
                then_body: vec![SorobanStmt::Break],
                else_body: Vec::new(),
            }],
        }];
        let out = optimize_stmts(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Loop { .. }),
            "expected loop to survive; got: {out:?}"
        );
    }

    #[test]
    fn collapse_trivial_loops_still_collapses_pure_cond() {
        // Regression-protect happy path: pure condition still gets collapsed.
        let stmts = vec![SorobanStmt::Loop {
            body: vec![SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Break],
                else_body: Vec::new(),
            }],
        }];
        let out = optimize_stmts(stmts);
        assert!(
            out.is_empty(),
            "expected pure-condition trivial loop to collapse; got: {out:?}"
        );
    }

    #[test]
    fn a_loop_of_only_pure_control_flow_is_dropped() {
        // `loop { if c { break } break }` leaves on every path and nothing
        // in it is observable.
        let once = vec![SorobanStmt::Loop {
            body: vec![
                SorobanStmt::If {
                    condition: SorobanExpr::UnknownVal,
                    then_body: vec![SorobanStmt::Break],
                    else_body: Vec::new(),
                },
                SorobanStmt::Break,
            ],
        }];
        {
            cov_mark::check!(control_only_loop_collapsed);
            assert!(collapse_trivial_loops(once).is_empty());
        }
        // A fill loop whose stores are not rendered:
        // `loop { if c { continue } break }`. Nothing here shows it ends, so
        // it stays: the lifter drops only the ones the wasm proves count to
        // their test.
        let fill = |condition: SorobanExpr| {
            vec![SorobanStmt::Loop {
                body: vec![
                    SorobanStmt::If {
                        condition,
                        then_body: vec![SorobanStmt::Continue],
                        else_body: Vec::new(),
                    },
                    SorobanStmt::Break,
                ],
            }]
        };
        let kept = collapse_trivial_loops(fill(SorobanExpr::UnknownVal));
        assert!(
            matches!(kept.as_slice(), [SorobanStmt::Loop { .. }]),
            "{kept:?}"
        );
        // An observable condition keeps the loop, at any depth: negated or
        // compared, the storage read is still made.
        let has = || SorobanExpr::StorageHas {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
        };
        for condition in [
            has(),
            SorobanExpr::Not(Box::new(has())),
            SorobanExpr::Eq(Box::new(has()), Box::new(SorobanExpr::BoolLiteral(true))),
        ] {
            let kept = collapse_trivial_loops(fill(condition));
            assert!(
                matches!(kept.as_slice(), [SorobanStmt::Loop { .. }]),
                "{kept:?}"
            );
        }
    }

    #[test]
    fn a_loop_with_an_earlier_exit_is_not_flattened() {
        // `loop { if stop { break } work(); break }`: inlined, `work()` would
        // run when `stop` holds.
        let work = SorobanStmt::Expr(SorobanExpr::Log(Vec::new()));
        let stmts = vec![SorobanStmt::Loop {
            body: vec![
                SorobanStmt::If {
                    condition: SorobanExpr::Param("stop".into()),
                    then_body: vec![SorobanStmt::Break],
                    else_body: Vec::new(),
                },
                work.clone(),
                SorobanStmt::Break,
            ],
        }];
        let out = collapse_trivial_loops(stmts);
        assert!(
            matches!(out.as_slice(), [SorobanStmt::Loop { body }] if body.len() == 3),
            "{out:?}"
        );
        // Without the earlier exit it runs once: inlined.
        let once = collapse_trivial_loops(vec![SorobanStmt::Loop {
            body: vec![work, SorobanStmt::Break],
        }]);
        assert!(
            matches!(once.as_slice(), [SorobanStmt::Expr(SorobanExpr::Log(_))]),
            "{once:?}"
        );
    }

    #[test]
    fn fold_constant_matches_preserves_enum_dispatch_with_sentinel_scrutinee() {
        // The lifter emits `I32Literal(0)` as a placeholder for untracked
        // stack values. If a match scrutinee comes through as that sentinel
        // and the arms are enum dispatch, the old folder would pick the
        // wildcard arm and silently delete the variant code.
        let arms = vec![
            MatchArm {
                pattern: MatchPattern::EnumVariant {
                    type_name: "DataKey".into(),
                    variant: "Persistent".into(),
                    bindings: vec!["_".into()],
                },
                body: vec![ret(SorobanExpr::U32Literal(1))],
            },
            MatchArm {
                pattern: MatchPattern::EnumVariant {
                    type_name: "DataKey".into(),
                    variant: "Temp".into(),
                    bindings: vec!["_".into()],
                },
                body: vec![ret(SorobanExpr::U32Literal(2))],
            },
            MatchArm {
                pattern: MatchPattern::Wildcard,
                body: vec![ret(SorobanExpr::U32Literal(99))],
            },
        ];
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::I32Literal(0),
            arms,
        }];
        let out = optimize_stmts(stmts);
        // Match must survive with all three arms intact.
        match &out[0] {
            SorobanStmt::Match { arms, .. } => {
                assert_eq!(
                    arms.len(),
                    3,
                    "expected match to survive intact; got: {arms:?}"
                );
            }
            other => panic!("expected match to survive; got: {other:?}"),
        }
    }

    #[test]
    fn fold_constant_matches_still_folds_real_literal_dispatch() {
        // Regression-protect the happy path: `match 1 { 0 => .., 1 => ok, _ => .. }`
        // should still fold to `ok`. Use literal patterns only (no enum arms)
        // so the sentinel guard doesn't trigger.
        let arms = vec![
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::I32Literal(0)),
                body: vec![ret(SorobanExpr::U32Literal(999))],
            },
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::I32Literal(1)),
                body: vec![ret(SorobanExpr::U32Literal(7))],
            },
        ];
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::I32Literal(1),
            arms,
        }];
        let out = optimize_stmts(stmts);
        // The match should have been inlined to just the return-7 body.
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)))
            ),
            "expected literal-1 arm to fold; got: {out:?}"
        );
    }

    #[test]
    fn fold_constant_matches_folds_mixed_type_arithmetic_scrutinee() {
        // The aquarius/blend inlined `br_table` key-builders arrive with a
        // *constant* discriminant of mixed literal types, e.g. `i64(2) - i32(1)`,
        // which `fold_expr`'s same-type-only arithmetic arms leave intact as
        // `match 2 - 1 { ... }`. `const_eval_i128` evaluates the selector so the
        // dispatch collapses to its single live arm — discarding the dozens of
        // dead `vec![&env, todo!()]` arms that dominated the todo count.
        let arms = vec![
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                body: vec![ret(SorobanExpr::U32Literal(999))],
            },
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(1)),
                body: vec![ret(SorobanExpr::U32Literal(7))],
            },
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(2)),
                body: vec![ret(SorobanExpr::U32Literal(8))],
            },
        ];
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::Sub(
                Box::new(SorobanExpr::I64Literal(2)),
                Box::new(SorobanExpr::I32Literal(1)),
            ),
            arms,
        }];
        let out = optimize_stmts(stmts);
        assert!(
            matches!(
                &out[0],
                SorobanStmt::Return(Some(SorobanExpr::U32Literal(7)))
            ),
            "expected `2 - 1` to select arm 1; got: {out:?}"
        );
    }

    #[test]
    fn fold_constant_matches_keeps_runtime_unknown_scrutinee() {
        // A genuine runtime selector — `UnknownVal - 1`, the lifter's marker for a
        // discriminant it could not track — must NEVER be folded: picking an
        // arbitrary arm would fabricate wrong code. `const_eval_i128` returns
        // `None` the instant it hits a non-literal leaf, so the match survives.
        let arms = vec![
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(0)),
                body: vec![ret(SorobanExpr::U32Literal(999))],
            },
            MatchArm {
                pattern: MatchPattern::Literal(SorobanExpr::U32Literal(1)),
                body: vec![ret(SorobanExpr::U32Literal(7))],
            },
        ];
        let stmts = vec![SorobanStmt::Match {
            scrutinee: SorobanExpr::Sub(
                Box::new(SorobanExpr::UnknownVal),
                Box::new(SorobanExpr::I32Literal(1)),
            ),
            arms,
        }];
        let out = optimize_stmts(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Match { arms, .. } if arms.len() == 2),
            "expected runtime-unknown match to survive intact; got: {out:?}"
        );
    }

    #[test]
    fn void_guard_drops_unknown_value_return_husk() {
        // `if todo!() == 1114112 { return 0 }` in a void fn: an inlined Symbol→index
        // decoder husk. The value-return is dropped by codegen and the condition is
        // an `UnknownVal` (unrepresentable), so the whole guard is a pure artifact.
        let stmts = vec![SorobanStmt::If {
            condition: SorobanExpr::Eq(
                Box::new(SorobanExpr::UnknownVal),
                Box::new(SorobanExpr::I32Literal(1114112)),
            ),
            then_body: vec![SorobanStmt::Return(Some(SorobanExpr::I32Literal(0)))],
            else_body: Vec::new(),
        }];
        let out = drop_void_unknown_value_return_guards(stmts);
        assert!(
            out.is_empty(),
            "expected void decode husk to be dropped; got: {out:?}"
        );
    }

    #[test]
    fn void_guard_keeps_real_guards_and_void_early_returns() {
        // Must NOT fire on: (a) a representable condition (real control flow), or
        // (b) a bare `return;` (`Return(None)` — a legitimate void early-return).
        let real_guard = SorobanStmt::If {
            condition: SorobanExpr::Gt(
                Box::new(SorobanExpr::Param("x".into())),
                Box::new(SorobanExpr::U32Literal(5)),
            ),
            then_body: vec![SorobanStmt::Return(Some(SorobanExpr::U32Literal(0)))],
            else_body: Vec::new(),
        };
        let void_early_return = SorobanStmt::If {
            condition: SorobanExpr::Eq(
                Box::new(SorobanExpr::UnknownVal),
                Box::new(SorobanExpr::I32Literal(1114112)),
            ),
            then_body: vec![SorobanStmt::Return(None)],
            else_body: Vec::new(),
        };
        let stmts = vec![real_guard, void_early_return];
        let out = drop_void_unknown_value_return_guards(stmts.clone());
        assert_eq!(
            format!("{out:?}"),
            format!("{stmts:?}"),
            "real guard / bare early-return must be preserved"
        );
    }

    #[test]
    fn recover_discarded_len_fills_next_condition() {
        // `Expr(tokens.len()); if UnknownVal != 0 { .. }` — the lifter lost the
        // len result across a block boundary. Recover it into the lone UnknownVal
        // → `if tokens.len() != 0 { .. }`, dropping the now-consumed Expr.
        let len_call = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("tokens".into())),
            method: "len".into(),
            args: vec![],
        };
        let stmts = vec![
            SorobanStmt::Expr(len_call.clone()),
            SorobanStmt::If {
                condition: SorobanExpr::Ne(
                    Box::new(SorobanExpr::UnknownVal),
                    Box::new(SorobanExpr::I32Literal(0)),
                ),
                then_body: vec![SorobanStmt::Break],
                else_body: vec![],
            },
        ];
        let out = recover_discarded_len_into_consumer(stmts);
        assert_eq!(out.len(), 1, "the discarded Expr(len) should be consumed");
        match &out[0] {
            SorobanStmt::If { condition, .. } => assert_eq!(
                condition,
                &SorobanExpr::Ne(Box::new(len_call), Box::new(SorobanExpr::I32Literal(0))),
                "len should fill the lone UnknownVal"
            ),
            other => panic!("expected If; got {other:?}"),
        }
    }

    #[test]
    fn recover_discarded_get_threads_into_require_auth() {
        cov_mark::check!(discarded_get_into_require_auth);
        // `get(&k).unwrap(); todo!().require_auth();` — the admin/owner gate. The
        // loaded Address was flushed as a discarded Expr and the auth's target
        // underflowed to UnknownVal. Thread the get into the auth target and drop
        // the now-consumed Expr.
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::UnknownVal),
            unwrap: true,
            on_missing: None,
        };
        let stmts = vec![
            SorobanStmt::Expr(get.clone()),
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::UnknownVal))),
        ];
        let out = recover_discarded_storage_get_into_consumer(stmts);
        assert_eq!(out.len(), 1, "the discarded Expr(get) should be consumed");
        match &out[0] {
            SorobanStmt::Expr(SorobanExpr::RequireAuth(target)) => assert_eq!(
                **target, get,
                "the loaded storage value should become the require_auth target"
            ),
            other => panic!("expected Expr(RequireAuth(..)); got {other:?}"),
        }
    }

    #[test]
    fn recover_discarded_get_skips_non_auth_and_valued_target() {
        // (a) Consumer is not a require_auth → never threaded (a discarded get
        // before an arbitrary statement is left intact; only the auth-target
        // position is recovered).
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::UnknownVal),
            unwrap: true,
            on_missing: None,
        };
        let non_auth = vec![
            SorobanStmt::Expr(get.clone()),
            SorobanStmt::If {
                condition: SorobanExpr::Ne(
                    Box::new(SorobanExpr::UnknownVal),
                    Box::new(SorobanExpr::I32Literal(0)),
                ),
                then_body: vec![SorobanStmt::Break],
                else_body: vec![],
            },
        ];
        assert_eq!(
            recover_discarded_storage_get_into_consumer(non_auth).len(),
            2,
            "a discarded get before a non-auth consumer must be left intact"
        );

        // (b) The auth target already carries a value → never overwritten.
        let valued = vec![
            SorobanStmt::Expr(get),
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(SorobanExpr::Param(
                "admin".into(),
            )))),
        ];
        assert_eq!(
            recover_discarded_storage_get_into_consumer(valued).len(),
            2,
            "a require_auth whose target is already a value must not be touched"
        );
    }

    #[test]
    fn discarded_get_replaces_stale_key_return() {
        cov_mark::check!(discarded_get_into_stale_key_return);
        // The guard-arm getter idiom: `k = key(); if has(k) { k = get(k); br } trap`.
        // The key register is not phi-merged out of the terminating arm, so the
        // lift emits `Expr(get(&K)); Return(K)` — returning the storage KEY. The
        // adjacency + key equality is the evidence the register was overwritten
        // on the only live path: fold to `Return(get(&K))`.
        let key = SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("Admin".into())]);
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key.clone()),
            unwrap: true,
            on_missing: None,
        };
        // The stale local may surface vec-wrapped or as the bare inner symbol.
        for ret in [key, SorobanExpr::SymbolLiteral("Admin".into())] {
            let stmts = vec![
                SorobanStmt::Expr(get.clone()),
                SorobanStmt::Return(Some(ret)),
            ];
            let out = recover_discarded_storage_get_into_consumer(stmts);
            assert_eq!(out.len(), 1, "Expr(get) + Return(key) should fold into one");
            match &out[0] {
                SorobanStmt::Return(Some(v)) => {
                    assert_eq!(v, &get, "the keyed load becomes the return value");
                }
                other => panic!("expected Return(get); got {other:?}"),
            }
        }
    }

    #[test]
    fn discarded_get_replaces_stale_key_auth_target() {
        cov_mark::check!(discarded_get_into_stale_key_auth);
        // The admin-auth idiom with a recovered key: `get(&Admin).unwrap()` is
        // discarded and the auth target received the stale key symbol.
        let key = SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("Admin".into())]);
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(key),
            unwrap: true,
            on_missing: None,
        };
        let stmts = vec![
            SorobanStmt::Expr(get.clone()),
            SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(
                SorobanExpr::SymbolLiteral("Admin".into()),
            ))),
        ];
        let out = recover_discarded_storage_get_into_consumer(stmts);
        assert_eq!(out.len(), 1);
        match &out[0] {
            SorobanStmt::Expr(SorobanExpr::RequireAuth(target)) => assert_eq!(
                **target, get,
                "the keyed load becomes the require_auth target"
            ),
            other => panic!("expected Expr(RequireAuth(..)); got {other:?}"),
        }
    }

    #[test]
    fn discarded_get_stale_key_requires_evidence() {
        // (a) A DIFFERENT key in return position is not evidence — left intact.
        let get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral(
                "Admin".into(),
            )])),
            unwrap: true,
            on_missing: None,
        };
        let different = vec![
            SorobanStmt::Expr(get.clone()),
            SorobanStmt::Return(Some(SorobanExpr::SymbolLiteral("Other".into()))),
        ];
        assert_eq!(
            recover_discarded_storage_get_into_consumer(different).len(),
            2,
            "a return of a different value must not be rewritten"
        );

        // (b) Two UnknownVals are NOT evidence of identity — a get with an
        // unknown key never matches an unknown return.
        let unknown_get = SorobanExpr::StorageGet {
            storage_type: StorageType::Instance,
            key: Box::new(SorobanExpr::UnknownVal),
            unwrap: true,
            on_missing: None,
        };
        let unknowns = vec![
            SorobanStmt::Expr(unknown_get),
            SorobanStmt::Return(Some(SorobanExpr::UnknownVal)),
        ];
        assert_eq!(
            recover_discarded_storage_get_into_consumer(unknowns).len(),
            2,
            "unknown == unknown is not value-identity evidence"
        );
    }

    #[test]
    fn recover_discarded_len_skips_ambiguous_and_impure() {
        // (a) Two UnknownVals in the consumer → ambiguous → no recovery.
        let len_call = SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param("tokens".into())),
            method: "len".into(),
            args: vec![],
        };
        let two_unknowns = vec![
            SorobanStmt::Expr(len_call.clone()),
            SorobanStmt::If {
                condition: SorobanExpr::Lt(
                    Box::new(SorobanExpr::UnknownVal),
                    Box::new(SorobanExpr::UnknownVal),
                ),
                then_body: vec![SorobanStmt::Break],
                else_body: vec![],
            },
        ];
        assert_eq!(
            recover_discarded_len_into_consumer(two_unknowns.clone()).len(),
            2,
            "ambiguous (2 UnknownVals) consumer must be left intact"
        );

        // (b) Impure len object (a host call) → never moved.
        let impure = vec![
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::RawHostCall {
                    module: "x".into(),
                    function: "y".into(),
                    args: vec![],
                }),
                method: "len".into(),
                args: vec![],
            }),
            SorobanStmt::If {
                condition: SorobanExpr::Ne(
                    Box::new(SorobanExpr::UnknownVal),
                    Box::new(SorobanExpr::I32Literal(0)),
                ),
                then_body: vec![SorobanStmt::Break],
                else_body: vec![],
            },
        ];
        assert_eq!(
            recover_discarded_len_into_consumer(impure).len(),
            2,
            "impure .len() object must not be moved into the consumer"
        );
    }

    #[test]
    fn cse_storage_get_invalidates_after_storage_set_same_key() {
        // `let a = get(k); set(k, v); let b = get(k);` must NOT fold the
        // second get to `a` — the StorageSet between them invalidates the
        // cached value.
        let key = || SorobanExpr::SymbolLiteral("k".into());
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_0".into(),
                mutable: false,
                value: SorobanExpr::StorageGet {
                    storage_type: StorageType::Persistent,
                    key: Box::new(key()),
                    unwrap: true,
                    on_missing: None,
                },
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Persistent,
                key: Box::new(key()),
                value: Box::new(SorobanExpr::U64Literal(42)),
            }),
            SorobanStmt::Let {
                name: "var_1".into(),
                mutable: false,
                value: SorobanExpr::StorageGet {
                    storage_type: StorageType::Persistent,
                    key: Box::new(key()),
                    unwrap: true,
                    on_missing: None,
                },
            },
        ];
        let out = optimize_stmts(stmts);
        // Both gets must survive (CSE must not collapse them).
        let get_count = out
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    SorobanStmt::Let {
                        value: SorobanExpr::StorageGet { .. },
                        ..
                    } | SorobanStmt::Expr(SorobanExpr::StorageGet { .. })
                )
            })
            .count();
        assert_eq!(
            get_count, 2,
            "expected both gets to survive CSE around an intervening set; got: {out:?}"
        );
    }

    #[test]
    fn cse_storage_get_still_folds_without_intervening_set() {
        // Regression-protect the happy path: two reads of the same key with
        // no intervening write should still be CSE'd.
        let key = || SorobanExpr::SymbolLiteral("k".into());
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_0".into(),
                mutable: false,
                value: SorobanExpr::StorageGet {
                    storage_type: StorageType::Persistent,
                    key: Box::new(key()),
                    unwrap: true,
                    on_missing: None,
                },
            },
            SorobanStmt::Let {
                name: "var_1".into(),
                mutable: false,
                value: SorobanExpr::StorageGet {
                    storage_type: StorageType::Persistent,
                    key: Box::new(key()),
                    unwrap: true,
                    on_missing: None,
                },
            },
            // Use both so dead-store removal doesn't strip them.
            SorobanStmt::Return(Some(SorobanExpr::Add(
                Box::new(SorobanExpr::Local(0)),
                Box::new(SorobanExpr::Local(1)),
            ))),
        ];
        let out = optimize_stmts(stmts);
        let get_count = out
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    SorobanStmt::Let {
                        value: SorobanExpr::StorageGet { .. },
                        ..
                    }
                )
            })
            .count();
        assert_eq!(
            get_count, 1,
            "expected CSE to fold duplicate gets; got: {out:?}"
        );
    }

    #[test]
    fn remove_orphan_host_calls_keeps_raw_host_call() {
        // RawHostCall has side effects per `expr_has_side_effects`; the orphan
        // remover must agree and keep it, otherwise host calls the lifter
        // failed to recognize would be silently deleted.
        let stmts = vec![SorobanStmt::Expr(SorobanExpr::RawHostCall {
            module: "x".to_string(),
            function: "unknown_op".to_string(),
            args: Vec::new(),
        })];
        let out = optimize_stmts(stmts);
        let kept_a_raw_host_call = out.iter().any(|s| {
            matches!(
                s,
                SorobanStmt::Expr(SorobanExpr::RawHostCall { function, .. })
                    if function == "unknown_op"
            )
        });
        assert!(
            kept_a_raw_host_call,
            "orphan RawHostCall must survive DCE; got: {out:?}"
        );
    }

    /// A marshalling unpack dropped as an artifact keeps the cross-contract
    /// call it decodes (issue #80): the pair's `withdraw` in soroswap's
    /// router reached the unpack as its only use and vanished with it.
    #[test]
    fn remove_orphan_host_calls_keeps_the_call_an_unpack_decodes() {
        let call = SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pair".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("withdraw".into())),
            args: Vec::new(),
            return_type: None,
            site: crate::ir::CallSite::NONE,
        };
        let unpack = |arg: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::RawHostCall {
                module: "Vec".into(),
                function: "vec_unpack_to_linear_memory".into(),
                args: vec![arg, SorobanExpr::UnknownVal],
            })
        };
        cov_mark::check!(orphan_marshalling_keeps_contract_call);
        let out = remove_orphan_host_calls(vec![unpack(call.clone())]);
        assert!(
            matches!(&out[..], [SorobanStmt::Expr(e)] if *e == call),
            "{out:?}"
        );
        // An unpack of anything else still goes.
        let out = remove_orphan_host_calls(vec![unpack(SorobanExpr::Param("v".into()))]);
        assert!(out.is_empty(), "{out:?}");
    }

    // ----- Val tag expression walkers (issue #4) ----------------------

    #[test]
    fn expr_contains_recurses_into_val_tag() {
        let needle = SorobanExpr::Param("x".to_string());
        let tag = SorobanExpr::ValTag(Box::new(SorobanExpr::Param("x".to_string())));
        assert!(expr_contains(&tag, &needle));
        // ValTagName is a leaf and never contains another expr.
        assert!(!expr_contains(
            &SorobanExpr::ValTagName("VecObject".to_string()),
            &needle
        ));
    }

    #[test]
    fn invalidate_seen_gets_for_expr_walks_val_tag() {
        let mut seen = Vec::new();
        // Both variants must be handled without panicking.
        invalidate_seen_gets_for_expr(
            &SorobanExpr::ValTag(Box::new(SorobanExpr::Param("v".to_string()))),
            &mut seen,
        );
        invalidate_seen_gets_for_expr(&SorobanExpr::ValTagName("Void".to_string()), &mut seen);
        assert!(seen.is_empty());
    }

    #[test]
    fn expr_mentions_other_params_sees_through_val_tag() {
        // ValTag wraps another param → mentions it.
        let tag = SorobanExpr::ValTag(Box::new(SorobanExpr::Param("other".to_string())));
        assert!(expr_mentions_other_params(&tag, "self"));
        // ValTagName is a leaf with no params.
        assert!(!expr_mentions_other_params(
            &SorobanExpr::ValTagName("VecObject".to_string()),
            "self"
        ));
    }

    // ----- for-loop recovery (issue #6, Step 2) -----------------------

    fn contract_err(variant: &str, code: u32) -> SorobanExpr {
        SorobanExpr::PanicWithError(Box::new(SorobanExpr::ContractError {
            error_code: code,
            error_type: Some("RouterError".into()),
            variant_name: Some(variant.into()),
        }))
    }

    fn vec_get(p: &str, idx: SorobanExpr) -> SorobanExpr {
        SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Param(p.into())),
            method: "get".into(),
            args: vec![idx],
        }
    }

    /// A mangled validation block carrying BOTH `TokensNotSorted` and
    /// `DuplicatesNotAllowed` over `tokens.get(..)` lifts to a clean
    /// `for i in 0..tokens.len() - 1` with no `todo!`.
    #[test]
    fn recover_tokens_sorted_validation_fires_on_both_error_codes() {
        cov_mark::check!(tokens_sorted_validation_recovered);
        let mangled = SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::UnknownVal),
                Box::new(SorobanExpr::I32Literal(0)),
            ),
            then_body: vec![
                SorobanStmt::Loop {
                    body: vec![
                        SorobanStmt::Expr(vec_get("tokens", SorobanExpr::U32Literal(1))),
                        SorobanStmt::If {
                            condition: SorobanExpr::Gt(
                                Box::new(SorobanExpr::Local(3)),
                                Box::new(vec_get("tokens", SorobanExpr::U32Literal(1))),
                            ),
                            then_body: vec![SorobanStmt::Expr(contract_err(
                                "TokensNotSorted",
                                2002,
                            ))],
                            else_body: vec![],
                        },
                    ],
                },
                SorobanStmt::Expr(contract_err("DuplicatesNotAllowed", 315)),
            ],
            else_body: vec![],
        };
        let out =
            recover_tokens_sorted_validation(vec![mangled.clone()], &["tokens".into()], &|_, _| {
                true
            });
        assert!(
            matches!(out.first(), Some(SorobanStmt::For { var, .. }) if var == "i"),
            "expected a recovered for-loop, got {out:?}"
        );
        if let Some(SorobanStmt::For { start, end, .. }) = out.first() {
            assert!(matches!(start, SorobanExpr::U32Literal(0)));
            assert!(matches!(end, SorobanExpr::Sub(len, one)
                if matches!(&**len, SorobanExpr::MethodCall { method, .. } if method == "len")
                    && matches!(**one, SorobanExpr::U32Literal(1))));
        }
        // What an empty list does is not known.
        let out = recover_tokens_sorted_validation(
            vec![mangled.clone()],
            &["tokens".into()],
            &|sorted, duplicate| {
                assert_eq!((sorted, duplicate), (2002, 315));
                false
            },
        );
        assert!(matches!(out[0], SorobanStmt::If { .. }), "{out:?}");
        // Not a list of addresses, or not all the statement does.
        let kept = |stmt: SorobanStmt, lists: &[String]| {
            let was = format!("{stmt:?}");
            let out = recover_tokens_sorted_validation(vec![stmt], lists, &|_, _| true);
            assert_eq!(format!("{:?}", out[0]), was);
        };
        kept(mangled.clone(), &[]);
        let SorobanStmt::If {
            condition,
            mut then_body,
            else_body,
        } = mangled
        else {
            unreachable!()
        };
        then_body.push(SorobanStmt::Expr(SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pool".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("swap".into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        }));
        kept(
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            },
            &["tokens".into()],
        );
    }

    /// Gating: a loop with only ONE of the two error codes is NOT a token-sort
    /// validation and must be left untouched (never fabricate a sorted+unique check).
    #[test]
    fn recover_tokens_sorted_validation_skips_single_error_code() {
        let only_sorted = SorobanStmt::Loop {
            body: vec![
                SorobanStmt::Expr(vec_get("tokens", SorobanExpr::U32Literal(0))),
                SorobanStmt::Expr(contract_err("TokensNotSorted", 2002)),
            ],
        };
        let out = recover_tokens_sorted_validation(
            vec![only_sorted.clone()],
            &["tokens".into()],
            &|_, _| true,
        );
        assert!(
            matches!(out.first(), Some(SorobanStmt::Loop { .. })),
            "must not rewrite a loop missing DuplicatesNotAllowed, got {out:?}"
        );
    }

    /// `let mut var_0 = 0; loop { if var_0 == 5 { break } acc; var_0 += 1 }`
    /// with the counter dead afterward becomes `for var_0 in 0..5 { acc }`,
    /// dropping the counter's `let` and its increment.
    #[test]
    fn recover_for_loops_rewrites_dead_counter() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_0".into(),
                mutable: true,
                value: SorobanExpr::I64Literal(0),
            },
            SorobanStmt::Loop {
                body: vec![
                    SorobanStmt::If {
                        condition: SorobanExpr::Eq(
                            Box::new(SorobanExpr::Local(0)),
                            Box::new(SorobanExpr::I64Literal(5)),
                        ),
                        then_body: vec![SorobanStmt::Break],
                        else_body: Vec::new(),
                    },
                    SorobanStmt::Assign {
                        target: "var_2".into(),
                        value: SorobanExpr::Add(
                            Box::new(SorobanExpr::Local(2)),
                            Box::new(SorobanExpr::Local(0)),
                        ),
                    },
                    SorobanStmt::Assign {
                        target: "var_0".into(),
                        value: SorobanExpr::Add(
                            Box::new(SorobanExpr::Local(0)),
                            Box::new(SorobanExpr::I64Literal(1)),
                        ),
                    },
                ],
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(2))), // counter unused here
        ];
        let out = recover_for_loops(stmts);
        // The `let mut var_0` is gone; the loop is a `for` with a single-stmt body.
        assert_eq!(out.len(), 2, "expected For + Return; got: {out:?}");
        match &out[0] {
            SorobanStmt::For {
                var, step, body, ..
            } => {
                assert_eq!(var, "var_0");
                assert_eq!(*step, 1);
                assert_eq!(body.len(), 1, "increment/guard not stripped: {body:?}");
                assert!(matches!(
                    &body[0],
                    SorobanStmt::Assign { target, .. } if target == "var_2"
                ));
            }
            other => panic!("expected For; got: {other:?}"),
        }
    }

    /// When the counter is read after the loop, `for` (which scopes the counter)
    /// is unsafe, so the loop must stay a `Loop`.
    #[test]
    fn recover_for_loops_keeps_loop_when_counter_live_out() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_0".into(),
                mutable: true,
                value: SorobanExpr::I64Literal(0),
            },
            SorobanStmt::Loop {
                body: vec![
                    SorobanStmt::If {
                        condition: SorobanExpr::Eq(
                            Box::new(SorobanExpr::Local(0)),
                            Box::new(SorobanExpr::I64Literal(5)),
                        ),
                        then_body: vec![SorobanStmt::Break],
                        else_body: Vec::new(),
                    },
                    SorobanStmt::Assign {
                        target: "var_0".into(),
                        value: SorobanExpr::Add(
                            Box::new(SorobanExpr::Local(0)),
                            Box::new(SorobanExpr::I64Literal(1)),
                        ),
                    },
                ],
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(0))), // counter live-out
        ];
        let out = recover_for_loops(stmts);
        assert!(
            matches!(&out[0], SorobanStmt::Let { .. })
                && matches!(&out[1], SorobanStmt::Loop { .. }),
            "loop with live-out counter must not become a `for`; got: {out:?}"
        );
    }

    // ----- ValTag argument-guard removal (compile-fidelity) -----

    #[test]
    fn val_tag_guard_stripped() {
        // `if v.get_tag() != Tag::AddressObject { panic!() } return v;`
        // The SDK arg-validation guard must be removed (it renders as non-public
        // `Val::get_tag()`/`Tag` API), leaving the real body intact.
        let guard = SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::ValTag(Box::new(param("v")))),
                Box::new(SorobanExpr::ValTagName("AddressObject".to_string())),
            ),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        };
        let out = remove_val_tag_guards(vec![guard, ret(param("v"))]);
        assert_eq!(out.len(), 1, "guard not removed: {out:?}");
        assert!(matches!(&out[0], SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "v"));
    }

    #[test]
    fn val_tag_guard_with_the_rest_in_its_else_keeps_both_paths() {
        // `if v.get_tag() != Tag::MapObject { panic!() } else { return v; }`:
        // nothing proves the check redundant, so it stays, with a hole for
        // its condition.
        let guard = SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::ValTag(Box::new(param("v")))),
                Box::new(SorobanExpr::ValTagName("MapObject".to_string())),
            ),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![ret(param("v"))],
        };
        let out = remove_val_tag_guards(vec![guard]);
        assert_eq!(out.len(), 1, "{out:?}");
        let SorobanStmt::If {
            condition,
            then_body,
            else_body,
        } = &out[0]
        else {
            panic!("{out:?}")
        };
        assert!(matches!(condition, SorobanExpr::UnknownVal), "{out:?}");
        assert!(matches!(
            then_body.as_slice(),
            [SorobanStmt::Expr(SorobanExpr::Panic)]
        ));
        assert!(
            matches!(else_body.as_slice(), [SorobanStmt::Return(Some(SorobanExpr::Param(n)))] if n == "v")
        );
    }

    #[test]
    fn val_tag_guard_kept_when_body_is_real_logic() {
        // A ValTag comparison whose body is NOT a panic is left untouched —
        // only the panic-guard marshalling shape is stripped.
        let cond = SorobanExpr::Ne(
            Box::new(SorobanExpr::ValTag(Box::new(param("v")))),
            Box::new(SorobanExpr::ValTagName("U32Val".to_string())),
        );
        let stmt = SorobanStmt::If {
            condition: cond,
            then_body: vec![ret(u64_lit(1))],
            else_body: vec![],
        };
        let out = remove_val_tag_guards(vec![stmt]);
        assert_eq!(out.len(), 1);
        assert!(matches!(&out[0], SorobanStmt::If { .. }));
    }

    // ----- Orphan linear-memory marshalling removal (compile-fidelity) -----

    #[test]
    fn orphan_linear_memory_marshalling_stripped() {
        // A standalone `map_unpack_to_linear_memory(..)` host call (result
        // discarded) renders as non-public `env.map()…` API and must be dropped.
        let marshalling = SorobanStmt::Expr(SorobanExpr::RawHostCall {
            module: "m".to_string(),
            function: "map_unpack_to_linear_memory".to_string(),
            args: vec![param("proof"), u64_lit(1048588)],
        });
        let out = remove_orphan_host_calls(vec![marshalling, ret(param("proof"))]);
        assert_eq!(out.len(), 1, "marshalling not removed: {out:?}");
        assert!(
            matches!(&out[0], SorobanStmt::Return(Some(SorobanExpr::Param(n))) if n == "proof")
        );
    }

    // ----- Storage-dispatch empty-arm recovery (compile-fidelity, constructor #16) -----

    #[test]
    fn empty_storage_dispatch_arms_filled() {
        // `get_data` shape: WASM LTO merged the three per-tier reads so the lifter only
        // recovered the `Temp` arm; `Persistent`/`Instance` came back empty.
        fn get(st: StorageType) -> SorobanStmt {
            SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: st,
                key: Box::new(param("key")),
                unwrap: false,
                on_missing: None,
            })
        }
        fn arm(variant: &str, body: Vec<SorobanStmt>) -> MatchArm {
            MatchArm {
                pattern: MatchPattern::EnumVariant {
                    type_name: "DataKey".to_string(),
                    variant: variant.to_string(),
                    bindings: vec!["_".to_string()],
                },
                body,
            }
        }
        let stmts = vec![SorobanStmt::Match {
            scrutinee: param("key"),
            arms: vec![
                arm("Persistent", vec![]),
                arm("Temp", vec![get(StorageType::Temporary)]),
                arm("Instance", vec![]),
            ],
        }];

        let out = recover_match_arm_storage_keys(stmts);
        let SorobanStmt::Match { arms, .. } = &out[0] else {
            panic!("expected match, got {out:?}");
        };
        // Every arm now reads storage at its own tier, derived from the variant name.
        let tier = |a: &MatchArm| match a.body.as_slice() {
            [SorobanStmt::Expr(SorobanExpr::StorageGet { storage_type, .. })] => *storage_type,
            other => panic!("arm body is not a single StorageGet: {other:?}"),
        };
        assert_eq!(tier(&arms[0]), StorageType::Persistent);
        assert_eq!(tier(&arms[1]), StorageType::Temporary);
        assert_eq!(tier(&arms[2]), StorageType::Instance);
    }

    #[test]
    fn storage_dispatch_fill_skips_non_storage_match() {
        // A match whose non-empty arms aren't single StorageGets must be left alone.
        let stmts = vec![SorobanStmt::Match {
            scrutinee: param("key"),
            arms: vec![
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "E".to_string(),
                        variant: "A".to_string(),
                        bindings: vec!["_".to_string()],
                    },
                    body: vec![],
                },
                MatchArm {
                    pattern: MatchPattern::EnumVariant {
                        type_name: "E".to_string(),
                        variant: "B".to_string(),
                        bindings: vec!["_".to_string()],
                    },
                    body: vec![ret(i64_lit(7))],
                },
            ],
        }];
        let out = recover_match_arm_storage_keys(stmts);
        let SorobanStmt::Match { arms, .. } = &out[0] else {
            panic!("expected match");
        };
        assert!(arms[0].body.is_empty(), "empty arm should stay empty");
    }

    // ----- Invoke return-type recovery + Val type-tag assertion husk drop -----

    fn unknown_tag_husk(op_eq: bool, tag: u32, error: bool) -> SorobanStmt {
        let cond = Box::new(SorobanExpr::UnknownVal);
        let lit = Box::new(SorobanExpr::U32Literal(tag));
        let condition = if op_eq {
            SorobanExpr::Eq(cond, lit)
        } else {
            SorobanExpr::Ne(cond, lit)
        };
        let panic = if error {
            SorobanExpr::PanicWithError(Box::new(SorobanExpr::U32Literal(7)))
        } else {
            SorobanExpr::Panic
        };
        SorobanStmt::If {
            condition,
            then_body: vec![SorobanStmt::Expr(panic)],
            else_body: vec![],
        }
    }

    fn bare_invoke() -> SorobanExpr {
        SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::UnknownVal),
            function: Box::new(SorobanExpr::SymbolLiteral("get_x".to_string())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite::NONE,
        }
    }

    #[test]
    fn invoke_return_type_recovered_from_i128_tag_husk() {
        // `invoke(...); if todo!() != 69 { panic!() }` → `invoke::<i128>(...)`,
        // and the type-assertion husk is then stripped.
        let stmts = vec![
            SorobanStmt::Expr(bare_invoke()),
            unknown_tag_husk(false, 69, false),
        ];
        let typed = recover_invoke_return_types(stmts);
        match &typed[0] {
            SorobanStmt::Expr(SorobanExpr::InvokeContract { return_type, .. }) => {
                assert_eq!(return_type.as_deref(), Some("i128"));
            }
            other => panic!("expected typed invoke, got {other:?}"),
        }
        let dropped = remove_val_tag_guards(typed);
        assert_eq!(
            dropped.len(),
            1,
            "type-assert husk not dropped: {dropped:?}"
        );
    }

    #[test]
    fn invoke_return_type_recovered_through_let_binding() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "balance".to_string(),
                mutable: true,
                value: bare_invoke(),
            },
            unknown_tag_husk(false, 6, false),
        ];
        let typed = recover_invoke_return_types(stmts);
        match &typed[0] {
            SorobanStmt::Let {
                value: SorobanExpr::InvokeContract { return_type, .. },
                ..
            } => assert_eq!(return_type.as_deref(), Some("u64")),
            other => panic!("expected typed let-invoke, got {other:?}"),
        }
    }

    /// `pool.pop()` as the call instruction `site`.
    fn numbered_call(site: u32) -> SorobanExpr {
        SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pool".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("pop".into())),
            args: vec![],
            return_type: None,
            site: crate::ir::CallSite(site),
        }
    }

    /// `value` stored under the key `key`.
    fn stored_under(key: &str, value: SorobanExpr) -> SorobanStmt {
        SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: Box::new(SorobanExpr::SymbolLiteral(key.into())),
            value: Box::new(value),
        })
    }

    /// The calls written in `stmts`, and the locals read.
    fn calls_and_reads(stmts: &[SorobanStmt]) -> (usize, usize) {
        let text = format!("{stmts:?}");
        (
            text.matches("InvokeContract").count(),
            text.matches("Local(").count(),
        )
    }

    /// The copies of a call read the binding made where the call is; two
    /// calls with the same arguments stay two.
    #[test]
    fn a_copied_call_is_bound_where_it_is_made() {
        let call = numbered_call;
        // A bare statement and two copies: one `let`, two reads.
        let out = {
            cov_mark::check!(call_copy_reads_its_binding);
            bind_call_sites(vec![
                SorobanStmt::Expr(call(1)),
                stored_under("k", call(1)),
                stored_under("j", call(1)),
            ])
        };
        assert!(
            matches!(&out[0], SorobanStmt::Let { mutable: false, value, .. }
            if *value == call(1)),
            "{out:?}"
        );
        assert_eq!(calls_and_reads(&out), (1, 2), "{out:?}");
        // Two call instructions, each written once: nothing to bind.
        let two = vec![stored_under("j", call(1)), stored_under("j", call(2))];
        let out = bind_call_sites(two.clone());
        assert_eq!(format!("{out:?}"), format!("{two:?}"));
        assert_eq!(remove_duplicate_exprs(out).len(), 2);
        // Equal statements of two numbered calls are two calls for the pass
        // that takes an equal statement for a repeat.
        let out = remove_duplicate_exprs(vec![
            SorobanStmt::Expr(call(1)),
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: false,
                value: call(2),
            },
        ]);
        assert_eq!(out.len(), 2, "{out:?}");
    }

    /// The name a call is bound under: the local its value is put in, where
    /// that name still reads it at every copy.
    #[test]
    fn a_bound_call_takes_its_locals_name() {
        let call = numbered_call;
        let local = |name: &str, value| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value,
        };
        let name_of = |s: &SorobanStmt| match s {
            SorobanStmt::Let { name, .. } => name.clone(),
            s => panic!("{s:?}"),
        };
        // Bound by its own `let`.
        let out = bind_call_sites(vec![local("var_3", call(1)), stored_under("k", call(1))]);
        assert_eq!(name_of(&out[0]), "var_3");
        assert_eq!(
            format!("{:?}", out[1]),
            format!("{:?}", stored_under("k", SorobanExpr::Local(3)))
        );
        // A bare statement, its value put in a local right after.
        let out = {
            cov_mark::check!(call_bound_under_its_locals_name);
            bind_call_sites(vec![
                SorobanStmt::Expr(call(1)),
                local("var_3", call(1)),
                stored_under("k", call(1)),
            ])
        };
        assert_eq!(out.len(), 2, "{out:?}");
        assert_eq!(name_of(&out[0]), "var_3");
        assert_eq!(
            format!("{:?}", out[1]),
            format!("{:?}", stored_under("k", SorobanExpr::Local(3)))
        );
        // The name is bound again before the last copy: a fresh name, which
        // the local reads too.
        let out = {
            cov_mark::check!(call_bound_under_a_fresh_name);
            bind_call_sites(vec![
                local("var_3", call(1)),
                local("var_3", SorobanExpr::Param("pool".into())),
                stored_under("k", call(1)),
            ])
        };
        assert_eq!(out.len(), 4, "{out:?}");
        let fresh = name_of(&out[0]);
        assert_ne!(fresh, "var_3");
        assert_eq!(calls_and_reads(&out), (1, 2), "{out:?}");
        assert!(format!("{:?}", out[3]).contains("Local("), "{out:?}");
    }

    /// A bound call read once, in the next statement, is written there; but
    /// not in a condition, which a later pass may take for a hole.
    #[test]
    fn a_numbered_call_is_not_inlined_into_a_condition() {
        let bound = || SorobanStmt::Let {
            name: "var_3".into(),
            mutable: false,
            value: numbered_call(1),
        };
        let compared = || {
            SorobanExpr::Eq(
                Box::new(SorobanExpr::Local(3)),
                Box::new(SorobanExpr::Param("pool".into())),
            )
        };
        let test = SorobanStmt::If {
            condition: compared(),
            then_body: vec![SorobanStmt::Return(None)],
            else_body: vec![],
        };
        let out = {
            cov_mark::check!(numbered_call_kept_out_of_a_condition);
            remove_redundant_lets(vec![bound(), test])
        };
        assert_eq!(out.len(), 2, "{out:?}");
        assert!(matches!(&out[0], SorobanStmt::Let { .. }), "{out:?}");
        let scrutinee = SorobanStmt::Match {
            scrutinee: compared(),
            arms: vec![],
        };
        let out = remove_redundant_lets(vec![bound(), scrutinee]);
        assert!(matches!(&out[0], SorobanStmt::Let { .. }), "{out:?}");
        // Any other statement takes it.
        let out = remove_redundant_lets(vec![bound(), stored_under("k", SorobanExpr::Local(3))]);
        assert_eq!(out.len(), 1, "{out:?}");
        assert_eq!(calls_and_reads(&out), (1, 0), "{out:?}");
    }

    /// A call with no statement of its own is bound before the statement
    /// that first writes it; a copy outside the block the call is made in is
    /// a hole.
    #[test]
    fn a_call_copy_reads_only_a_binding_in_scope() {
        let call = numbered_call;
        let out = {
            cov_mark::check!(call_bound_before_its_statement);
            bind_call_sites(vec![stored_under("k", call(1)), stored_under("j", call(1))])
        };
        assert_eq!(out.len(), 3, "{out:?}");
        assert!(matches!(&out[0], SorobanStmt::Let { value, .. } if *value == call(1)));
        assert_eq!(calls_and_reads(&out), (1, 2), "{out:?}");
        // Made in one arm, read after the `if`.
        let out = {
            cov_mark::check!(call_copy_out_of_scope_is_a_hole);
            bind_call_sites(vec![
                SorobanStmt::If {
                    condition: SorobanExpr::Param("f".into()),
                    then_body: vec![SorobanStmt::Expr(call(1))],
                    else_body: vec![],
                },
                stored_under("k", call(1)),
            ])
        };
        assert_eq!(
            format!("{:?}", out[1]),
            format!("{:?}", stored_under("k", SorobanExpr::UnknownVal))
        );
        assert_eq!(calls_and_reads(&out), (1, 0), "{out:?}");
        // Written before the call's own statement: not its value.
        let out = {
            cov_mark::check!(call_copy_before_its_statement_is_a_hole);
            bind_call_sites(vec![SorobanStmt::Loop {
                body: vec![stored_under("k", call(1)), SorobanStmt::Expr(call(1))],
            }])
        };
        assert_eq!(calls_and_reads(&out), (1, 0), "{out:?}");
        assert!(format!("{out:?}").contains("UnknownVal"), "{out:?}");
        // An unnumbered call is left as it was.
        let plain = vec![SorobanStmt::Expr(call(0)), stored_under("k", call(0))];
        assert_eq!(
            format!("{:?}", bind_call_sites(plain.clone())),
            format!("{plain:?}")
        );
    }

    /// The lift copies a call where its value is used. The copies of a call
    /// made once read its binding; a call made more than once is left as the
    /// lift wrote it, untyped (PR #270 review).
    #[test]
    fn a_collection_call_made_once_is_bound() {
        let made = || SorobanStmt::Expr(bare_invoke());
        let first = || {
            SorobanStmt::Expr(SorobanExpr::MethodCall {
                object: Box::new(bare_invoke()),
                method: "get_unchecked".into(),
                args: vec![SorobanExpr::U32Literal(0)],
            })
        };
        let husk = || unknown_tag_husk(false, 75, false);
        let run = |rest: Vec<SorobanStmt>| {
            let mut stmts = vec![made(), husk()];
            stmts.extend(rest);
            recover_invoke_return_types(bind_collection_calls(stmts))
        };
        let calls = |stmts: &[SorobanStmt]| format!("{stmts:?}").matches("get_x").count();
        let typed = |stmts: &[SorobanStmt]| format!("{stmts:?}").matches("Vec<Val>").count();
        let arm = |then_body| SorobanStmt::If {
            condition: SorobanExpr::Param("f".into()),
            then_body,
            else_body: vec![],
        };
        let ret = || SorobanStmt::Return(Some(bare_invoke()));
        let out = {
            cov_mark::check!(collection_call_bound);
            run(vec![first(), arm(vec![first()]), ret()])
        };
        assert_eq!((calls(&out), typed(&out)), (1, 1), "{out:?}");
        assert!(matches!(&out[0], SorobanStmt::Let { .. }), "{out:?}");
        // Nothing reads it: no binding.
        let out = run(vec![]);
        assert!(matches!(&out[0], SorobanStmt::Expr(_)), "{out:?}");
        assert_eq!(typed(&out), 1);
        // Made again, anywhere: every occurrence stays, untyped.
        for rest in [
            vec![made(), first()],
            vec![first(), arm(vec![made(), ret()]), ret()],
        ] {
            cov_mark::check!(collection_call_made_again_is_left);
            let before = calls(&rest) + 1;
            let out = run(rest);
            assert_eq!((calls(&out), typed(&out)), (before, 0), "{out:?}");
        }
        // So does one with a copy before it.
        let mut stmts = vec![ret(), made(), husk(), first()];
        stmts = recover_invoke_return_types(bind_collection_calls(stmts));
        assert_eq!((calls(&stmts), typed(&stmts)), (3, 0), "{stmts:?}");
        // A call in each arm is the only one of its own arm's list, not of
        // the function.
        let out = bind_collection_calls(vec![
            arm(vec![made(), husk(), first()]),
            arm(vec![made(), husk(), first()]),
        ]);
        assert_eq!((calls(&out), typed(&out)), (4, 0), "{out:?}");
    }

    /// The checked value put in a local is a copy, and its `let` the binding.
    /// A name bound again later reads the binding up to there.
    #[test]
    fn a_collection_call_keeps_the_lifts_name() {
        let call = || SorobanStmt::Expr(bare_invoke());
        let bind = |name: &str, value| SorobanStmt::Let {
            name: name.into(),
            mutable: false,
            value,
        };
        let husk = || unknown_tag_husk(false, 75, false);
        let ret = |e| SorobanStmt::Return(Some(e));
        let calls = |stmts: &[SorobanStmt]| format!("{stmts:?}").matches("get_x").count();
        let out = {
            cov_mark::check!(checked_call_bound_by_its_let);
            bind_collection_calls(vec![
                call(),
                husk(),
                bind("var_4", bare_invoke()),
                ret(bare_invoke()),
            ])
        };
        assert_eq!(calls(&out), 1, "{out:?}");
        assert!(
            matches!(&out[0], SorobanStmt::Let { name, .. } if name == "var_4"),
            "{out:?}"
        );
        // Also where the value is read only by that name.
        let by_name = bind_collection_calls(vec![
            call(),
            husk(),
            bind("var_4", bare_invoke()),
            ret(SorobanExpr::Local(4)),
        ]);
        assert!(
            matches!(&by_name[0], SorobanStmt::Let { name, .. } if name == "var_4"),
            "{by_name:?}"
        );
        assert_eq!(
            format!("{:?}", out[2]),
            format!("{:?}", ret(SorobanExpr::Local(4)))
        );
        // `var_4` is another value later, after the last copy.
        let out = bind_collection_calls(vec![
            bind("var_4", bare_invoke()),
            husk(),
            ret(bare_invoke()),
            bind("var_4", SorobanExpr::U32Literal(1)),
        ]);
        assert_eq!(
            format!("{:?}", out[2]),
            format!("{:?}", ret(SorobanExpr::Local(4)))
        );
        // With a copy after that, which is not `var_4`.
        let out = {
            cov_mark::check!(rebound_name_reads_the_binding);
            bind_collection_calls(vec![
                bind("var_4", bare_invoke()),
                husk(),
                ret(SorobanExpr::Local(4)),
                bind("var_4", SorobanExpr::U32Literal(1)),
                ret(bare_invoke()),
            ])
        };
        assert_eq!(calls(&out), 1, "{out:?}");
        let fresh = match &out[0] {
            SorobanStmt::Let { name, .. } => name.clone(),
            other => panic!("{other:?}"),
        };
        assert_ne!(fresh, "var_4");
        let fresh = SorobanExpr::Local(fresh["var_".len()..].parse().unwrap());
        assert_eq!(
            format!("{:?}", out[2]),
            format!("{:?}", bind("var_4", fresh.clone()))
        );
        assert_eq!(
            format!("{:?}", out[3]),
            format!("{:?}", ret(SorobanExpr::Local(4)))
        );
        assert_eq!(format!("{:?}", out[5]), format!("{:?}", ret(fresh)));
    }

    /// The number of a name, failing for an unknown one, is a check even
    /// when nothing reads the number (PR #273 review).
    #[test]
    fn an_unread_choice_that_can_fail_is_kept() {
        let choice = |last: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(SorobanExpr::Eq(
                Box::new(SorobanExpr::Param("name".into())),
                Box::new(SorobanExpr::SymbolLiteral("Admin".into())),
            )),
            then_val: Box::new(SorobanExpr::I32Literal(0)),
            else_val: Box::new(SorobanExpr::Select {
                cond: Box::new(SorobanExpr::Eq(
                    Box::new(SorobanExpr::Param("name".into())),
                    Box::new(SorobanExpr::SymbolLiteral("Other".into())),
                )),
                then_val: Box::new(SorobanExpr::I32Literal(1)),
                else_val: Box::new(last),
            }),
        };
        let failing = choice(SorobanExpr::PanicWithError(Box::new(
            SorobanExpr::I32Literal(3),
        )));
        assert!(expr_has_side_effects(&failing));
        assert!(!expr_has_side_effects(&choice(SorobanExpr::I32Literal(2))));
        let run = |value| {
            optimize_stmts(vec![
                SorobanStmt::Let {
                    name: "var_9".into(),
                    mutable: false,
                    value,
                },
                SorobanStmt::Expr(SorobanExpr::StorageSet {
                    storage_type: StorageType::Instance,
                    key: Box::new(SorobanExpr::SymbolLiteral("k".into())),
                    value: Box::new(SorobanExpr::U32Literal(1)),
                }),
            ])
        };
        let kept = format!("{:?}", run(failing));
        assert!(kept.contains("PanicWithError"), "{kept}");
        let dropped = run(choice(SorobanExpr::I32Literal(2)));
        assert_eq!(dropped.len(), 1, "{dropped:?}");
    }

    #[test]
    fn aggregate_tag_drops_husk_and_leaves_the_type_to_the_binding_pass() {
        // VecObject (75) names the collection, not its elements: the husk is
        // dropped, and the call is typed where it is bound.
        let stmts = vec![
            SorobanStmt::Expr(bare_invoke()),
            unknown_tag_husk(false, 75, false),
        ];
        let typed = recover_invoke_return_types(stmts.clone());
        match &typed[0] {
            SorobanStmt::Expr(SorobanExpr::InvokeContract { return_type, .. }) => {
                assert!(return_type.is_none(), "{typed:?}");
            }
            other => panic!("expected invoke, got {other:?}"),
        }
        let typed = bind_collection_calls(stmts);
        match &typed[0] {
            SorobanStmt::Expr(SorobanExpr::InvokeContract { return_type, .. }) => {
                assert_eq!(return_type.as_deref(), Some("Vec<Val>"));
            }
            other => panic!("expected invoke, got {other:?}"),
        }
        let dropped = remove_val_tag_guards(typed);
        assert_eq!(
            dropped.len(),
            1,
            "aggregate-tag husk not dropped: {dropped:?}"
        );
    }

    #[test]
    fn type_tag_husk_dropped_without_preceding_invoke() {
        // The husk is droppable on its own (e.g. after `ledger().timestamp()`).
        let out = remove_val_tag_guards(vec![unknown_tag_husk(false, 69, false)]);
        assert!(
            out.is_empty(),
            "standalone type-tag husk not dropped: {out:?}"
        );
    }

    #[test]
    fn ambiguous_and_nontag_husks_are_kept() {
        // Tag::True (1), Tag::Void (2), Tag::False (0) and non-tag 24 are NOT
        // dropped — dropping them would be a wrong recovery, not noise removal.
        for (op_eq, tag) in [(true, 1u32), (false, 2), (true, 0), (true, 24)] {
            let out = remove_val_tag_guards(vec![unknown_tag_husk(op_eq, tag, false)]);
            assert_eq!(out.len(), 1, "husk for tag {tag} was wrongly dropped");
        }
    }

    #[test]
    fn type_tag_guard_with_error_body_is_kept() {
        // A `panic_with_error!` body is user logic, never the SDK type check —
        // keep it even though the constant is a genuine type tag.
        let out = remove_val_tag_guards(vec![unknown_tag_husk(false, 69, true)]);
        assert_eq!(out.len(), 1, "error guard must not be dropped: {out:?}");
    }

    #[test]
    fn val_tag_guard_with_break_body_holes_condition_keeps_exit() {
        // `if x.get_tag() != Tag::VecObject { break }` — a `Val`-tag guard whose body
        // is a loop-exit `break`. The `break` may be a genuine recovered loop exit, so
        // it must NOT be dropped (that would erase the exit and fabricate continued
        // iteration). `Tag`/`get_tag()` are non-public residue, so only the condition
        // is holed to `todo!()`, preserving the exit: `if todo!() { break }`.
        let guard = SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::ValTag(Box::new(SorobanExpr::Param(
                    "x".into(),
                )))),
                Box::new(SorobanExpr::ValTagName("VecObject".into())),
            ),
            then_body: vec![SorobanStmt::Break],
            else_body: vec![],
        };
        let out = remove_val_tag_guards(vec![guard]);
        assert_eq!(
            out.len(),
            1,
            "break-bodied val-tag guard must be kept (holed), not dropped: {out:?}"
        );
        match &out[0] {
            SorobanStmt::If {
                condition,
                then_body,
                else_body,
            } => {
                assert!(
                    matches!(condition, SorobanExpr::UnknownVal),
                    "condition must be holed to todo!(): {condition:?}"
                );
                assert!(
                    matches!(then_body.as_slice(), [SorobanStmt::Break]),
                    "the loop exit (break) must be preserved: {then_body:?}"
                );
                assert!(else_body.is_empty());
            }
            other => panic!("expected an `if todo!() {{ break }}`, got {other:?}"),
        }
    }

    #[test]
    fn val_tag_guard_with_value_body_is_kept() {
        // A value/effect body is not a control-only husk — keep it (only panic and
        // bare break/continue bodies are the droppable SDK type-assertion shapes).
        let guard = SorobanStmt::If {
            condition: SorobanExpr::Ne(
                Box::new(SorobanExpr::ValTag(Box::new(SorobanExpr::Param(
                    "x".into(),
                )))),
                Box::new(SorobanExpr::ValTagName("VecObject".into())),
            ),
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Param("y".into()))],
            else_body: vec![],
        };
        let out = remove_val_tag_guards(vec![guard]);
        assert_eq!(
            out.len(),
            1,
            "guard with a value body must be kept: {out:?}"
        );
    }

    /// Issue #80: a `.len()` compared against a raw `U32Val`-space constant
    /// (`N << 32`) decodes to the comparison against `N`, for the ORDER
    /// operators where the masked and unmasked raw forms agree.
    #[test]
    fn raw_val_len_compare_decodes_to_the_u32_length() {
        let len = || {
            Box::new(SorobanExpr::MethodCall {
                object: Box::new(SorobanExpr::Param("hash".to_string())),
                method: "len".to_string(),
                args: Vec::new(),
            })
        };
        let k = |v: i64| Box::new(SorobanExpr::I64Literal(v));
        assert_eq!(
            fold_expr(SorobanExpr::Lt(len(), k(1 << 32))),
            SorobanExpr::Lt(len(), k(1))
        );
        assert_eq!(
            fold_expr(SorobanExpr::Ge(len(), k(2 << 32))),
            SorobanExpr::Ge(len(), k(2))
        );
        // `==` / `!=`: constant unless the tag bits were masked off, which
        // only the lifter can prove — never decoded here (PR #84 review).
        assert_eq!(
            fold_expr(SorobanExpr::Ne(len(), k(32 << 32))),
            SorobanExpr::Ne(len(), k(32 << 32))
        );
        assert_eq!(
            fold_expr(SorobanExpr::Eq(len(), k(32 << 32))),
            SorobanExpr::Eq(len(), k(32 << 32))
        );
        // `<=` / `>`: the two raw readings disagree — left untouched.
        assert_eq!(
            fold_expr(SorobanExpr::Le(len(), k(2 << 32))),
            SorobanExpr::Le(len(), k(2 << 32))
        );
        // Tag bits present, an in-range constant, a non-len operand: untouched.
        assert_eq!(
            fold_expr(SorobanExpr::Ne(len(), k((32 << 32) | 4))),
            SorobanExpr::Ne(len(), k((32 << 32) | 4))
        );
        assert_eq!(
            fold_expr(SorobanExpr::Ne(len(), k(32))),
            SorobanExpr::Ne(len(), k(32))
        );
    }

    /// PR #83 review: `let s = <trapping read>; if flag { use(s) }` must keep
    /// the read OUTSIDE the branch — inlining it into the arm would skip the
    /// trap whenever the branch is not taken. A use the next statement
    /// always evaluates (its `if` condition) still inlines.
    #[test]
    fn side_effecting_let_is_not_inlined_into_a_branch_arm() {
        let read = || SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: Box::new(SorobanExpr::SymbolLiteral("K".to_string())),
                unwrap: true,
                on_missing: None,
            }),
            target_type: "Address".to_string(),
        };
        let binding = || SorobanStmt::Let {
            name: "var_3".to_string(),
            mutable: false,
            value: read(),
        };
        let out = remove_redundant_lets(vec![
            binding(),
            SorobanStmt::If {
                condition: SorobanExpr::Param("flag".to_string()),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::RequireAuth(Box::new(
                    SorobanExpr::Local(3),
                )))],
                else_body: Vec::new(),
            },
        ]);
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Let { .. }, SorobanStmt::If { .. }]
            ),
            "the read must stay unconditional: {out:?}"
        );
        let out = remove_redundant_lets(vec![
            binding(),
            SorobanStmt::If {
                condition: SorobanExpr::Local(3),
                then_body: vec![SorobanStmt::Break],
                else_body: Vec::new(),
            },
        ]);
        assert!(
            matches!(out.as_slice(), [SorobanStmt::If { condition, .. }] if *condition == read()),
            "a use in the condition is unconditional and still inlines: {out:?}"
        );
    }

    /// Issue #67: a fallible-getter read (`CastAs { StorageGet { on_missing:
    /// panic_with_error!(..) } }`) traps on a missing key, so it is NOT a
    /// pure expression — an unused binding of it must survive as a statement
    /// (not be deleted), and a single use must not pull it past a later
    /// storage write. The defaulting form cannot trap and stays droppable.
    #[test]
    fn trapping_getter_binding_is_not_treated_as_pure() {
        let key = || Box::new(SorobanExpr::SymbolLiteral("K".to_string()));
        let read = |on_missing: SorobanExpr| SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: key(),
                unwrap: false,
                on_missing: Some(Box::new(on_missing)),
            }),
            target_type: "Address".to_string(),
        };
        let trapping = || {
            read(SorobanExpr::PanicWithError(Box::new(
                SorobanExpr::ContractError {
                    error_code: 501,
                    error_type: None,
                    variant_name: None,
                },
            )))
        };
        assert!(expr_has_side_effects(&trapping()));
        assert!(!expr_has_side_effects(&read(SorobanExpr::U32Literal(0))));

        // Unused: the read (and its panic) stays, as an expression statement.
        let out = remove_redundant_lets(vec![SorobanStmt::Let {
            name: "var_3".to_string(),
            mutable: false,
            value: trapping(),
        }]);
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Expr(SorobanExpr::CastAs { .. })]
            ),
            "an unused trapping read must not be deleted: {out:?}"
        );

        // read; set(K); use — the read must stay BEFORE the write.
        let out = remove_redundant_lets(vec![
            SorobanStmt::Let {
                name: "var_3".to_string(),
                mutable: false,
                value: trapping(),
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Instance,
                key: key(),
                value: Box::new(SorobanExpr::U32Literal(1)),
            }),
            SorobanStmt::Return(Some(SorobanExpr::Local(3))),
        ]);
        assert!(
            matches!(
                out.as_slice(),
                [
                    SorobanStmt::Let { .. },
                    SorobanStmt::Expr(SorobanExpr::StorageSet { .. }),
                    SorobanStmt::Return(Some(SorobanExpr::Local(3))),
                ]
            ),
            "the read must not move past the storage write: {out:?}"
        );
    }

    /// PR #94 review: a plain typed read (`get::<_, Address>(&K)`, from the
    /// storage try-get lowering) is a storage read like the bare one. Two of
    /// them with a `set(K)` in between read different values, so the second
    /// must not be merged into the first, and neither may move past the
    /// write.
    #[test]
    fn typed_reads_around_a_write_are_not_merged() {
        let key = || Box::new(SorobanExpr::SymbolLiteral("K".to_string()));
        let read = || SorobanExpr::CastAs {
            value: Box::new(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: key(),
                unwrap: false,
                on_missing: None,
            }),
            target_type: "Address".to_string(),
        };
        assert!(expr_has_side_effects(&read()));

        let use_of = |idx| SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(idx)),
            method: "is_some".to_string(),
            args: vec![],
        };
        let out = remove_redundant_lets(vec![
            SorobanStmt::Let {
                name: "var_3".to_string(),
                mutable: false,
                value: read(),
            },
            SorobanStmt::Expr(SorobanExpr::StorageSet {
                storage_type: StorageType::Instance,
                key: key(),
                value: Box::new(SorobanExpr::Param("new".to_string())),
            }),
            SorobanStmt::Let {
                name: "var_4".to_string(),
                mutable: false,
                value: read(),
            },
            SorobanStmt::Return(Some(SorobanExpr::Eq(
                Box::new(use_of(3)),
                Box::new(use_of(4)),
            ))),
        ]);
        // The first read stays before the write; the second stays after it
        // (it may be inlined into its single use, the next statement).
        assert!(
            matches!(
                out.as_slice(),
                [SorobanStmt::Let { value, .. }, SorobanStmt::Expr(SorobanExpr::StorageSet { .. }), ..]
                    if *value == read()
            ),
            "the first read stays before the write: {out:?}"
        );
        assert!(
            format!("{:?}", &out[2..]).contains("StorageGet"),
            "the read after the write is not merged into the one before it: {out:?}"
        );
    }

    #[test]
    fn let_reading_a_shadowed_variable_is_not_inlined_past_the_shadowing_let() {
        cov_mark::check!(let_reading_shadowed_var_not_inlined);
        let get = |f: &str| SorobanExpr::FieldAccess {
            object: Box::new(SorobanExpr::Param("pool".into())),
            field: f.into(),
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_7".into(),
                mutable: true,
                value: get("deposits"),
            },
            SorobanStmt::Let {
                name: "var_6".into(),
                mutable: false,
                value: SorobanExpr::Local(7),
            },
            SorobanStmt::Let {
                name: "var_7".into(),
                mutable: false,
                value: get("factor"),
            },
            SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(vec![
                SorobanExpr::Local(6),
                SorobanExpr::Local(7),
            ]))),
        ];
        let out = remove_redundant_lets_public(stmts);
        let Some(SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(v)))) = out.last() else {
            panic!("{out:?}");
        };
        assert_ne!(
            v[0], v[1],
            "`deposits` must not read the later `factor`: {out:?}"
        );
        assert!(
            !matches!(&v[0], SorobanExpr::Local(7)),
            "inlined past the shadowing let: {out:?}"
        );
    }

    /// `let t = a; a = b; b = t;` — the binding holds `a`'s OLD value, so
    /// its read must not be inlined past `a = b` (PR #87 review).
    #[test]
    fn let_reading_a_reassigned_variable_is_not_inlined_past_the_assignment() {
        cov_mark::check!(let_reading_reassigned_var_not_inlined);
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_1".to_string(),
                mutable: true,
                value: SorobanExpr::Param("x".to_string()),
            },
            SorobanStmt::Let {
                name: "var_2".to_string(),
                mutable: true,
                value: SorobanExpr::Param("y".to_string()),
            },
            SorobanStmt::Let {
                name: "var_3".to_string(),
                mutable: false,
                value: SorobanExpr::Local(1),
            },
            SorobanStmt::Assign {
                target: "var_1".to_string(),
                value: SorobanExpr::Local(2),
            },
            SorobanStmt::Assign {
                target: "var_2".to_string(),
                value: SorobanExpr::Local(3),
            },
            SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(vec![
                SorobanExpr::Local(1),
                SorobanExpr::Local(2),
            ]))),
        ];
        let out = remove_redundant_lets_public(stmts);
        assert!(
            out.iter()
                .any(|s| matches!(s, SorobanStmt::Let { name, value, .. }
                if name == "var_3" && *value == SorobanExpr::Local(1))),
            "the copy of the old value is kept: {out:?}"
        );
        assert!(
            !out.iter()
                .any(|s| matches!(s, SorobanStmt::Assign { target, value }
                if target == "var_2" && *value == SorobanExpr::Local(1))),
            "`var_2` must not read the reassigned `var_1`: {out:?}"
        );
    }

    /// `let t = a; a = y; let u = a;` — `u` reads the NEW `a`; it must not
    /// be merged into `t`, which holds the old one (PR #87 review).
    #[test]
    fn cse_does_not_merge_reads_across_a_reassignment() {
        cov_mark::check!(cse_value_forgotten_after_reassignment);
        let local = SorobanExpr::Local;
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_1".to_string(),
                mutable: true,
                value: SorobanExpr::Param("x".to_string()),
            },
            SorobanStmt::Let {
                name: "var_2".to_string(),
                mutable: false,
                value: local(1),
            },
            SorobanStmt::Assign {
                target: "var_1".to_string(),
                value: SorobanExpr::Param("y".to_string()),
            },
            SorobanStmt::Let {
                name: "var_3".to_string(),
                mutable: false,
                value: local(1),
            },
            SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(vec![
                local(2),
                local(3),
                local(3),
            ]))),
        ];
        let out = remove_redundant_lets_public(stmts);
        let Some(SorobanStmt::Return(Some(SorobanExpr::TupleConstruct(t)))) = out.last() else {
            panic!("{out:?}");
        };
        assert_eq!(t[0], local(2), "the old value: {out:?}");
        assert_ne!(t[1], local(2), "the new value is not the old one: {out:?}");
        assert_eq!(t[1], t[2]);
    }

    // ----- Phase 5d: one name per binding (stage 3c) -----

    /// soroban-domains `init`: slot 3 carries the storage key, then the struct
    /// read under it, then one field of that struct. The inner `Let` gets its
    /// own name, the reads inside the block follow it, and the `Assign` keeps
    /// writing the slot's home binding — the one a reader after the block sees.
    #[test]
    fn shadowed_binding_gets_its_own_name() {
        cov_mark::check!(shadowed_binding_split);
        let key = SorobanExpr::EnumConstruct {
            type_name: "CoreDataKeys".into(),
            variant: "CoreData".into(),
            fields: vec![],
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: key.clone(),
            },
            SorobanStmt::If {
                condition: SorobanExpr::StorageHas {
                    storage_type: StorageType::Instance,
                    key: Box::new(key.clone()),
                },
                then_body: vec![
                    SorobanStmt::Let {
                        name: "var_3".into(),
                        mutable: false,
                        value: SorobanExpr::StorageGet {
                            storage_type: StorageType::Instance,
                            key: Box::new(key.clone()),
                            unwrap: true,
                            on_missing: None,
                        },
                    },
                    SorobanStmt::Assign {
                        target: "var_3".into(),
                        value: SorobanExpr::FieldAccess {
                            object: Box::new(SorobanExpr::Local(3)),
                            field: "adm".into(),
                        },
                    },
                ],
                else_body: vec![],
            },
            SorobanStmt::Return(Some(SorobanExpr::Local(3))),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}");
        };
        // The inner binding is a name of its own.
        let SorobanStmt::Let { name: inner, .. } = &then_body[0] else {
            panic!("{out:?}");
        };
        assert_eq!(inner, "var_3_2");
        // The write stays on the home binding, and reads it from the shadow.
        let SorobanStmt::Assign { target, value } = &then_body[1] else {
            panic!("{out:?}");
        };
        assert_eq!(target, "var_3");
        assert_eq!(
            value,
            &SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::NamedLocal("var_3_2".into())),
                field: "adm".into(),
            }
        );
        // A read after the block sees the home binding, which the write filled.
        let SorobanStmt::Return(Some(tail)) = &out[2] else {
            panic!("{out:?}");
        };
        assert_eq!(tail, &SorobanExpr::Local(3));
    }

    /// Reads inside the shadow's region see the shadow; the write at the end of
    /// its life goes to the home binding, which a reader after the block sees.
    #[test]
    fn reads_in_the_region_see_the_shadow_and_the_write_leaves_it() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![
                    SorobanStmt::Let {
                        name: "var_3".into(),
                        mutable: false,
                        value: SorobanExpr::Param("p".into()),
                    },
                    SorobanStmt::Expr(SorobanExpr::Local(3)),
                    SorobanStmt::Assign {
                        target: "var_3".into(),
                        value: SorobanExpr::FieldAccess {
                            object: Box::new(SorobanExpr::Local(3)),
                            field: "f".into(),
                        },
                    },
                ],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Local(3)),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::If { then_body, .. } = &out[1] else {
            panic!("{out:?}");
        };
        let SorobanStmt::Expr(read) = &then_body[1] else {
            panic!("{out:?}");
        };
        assert_eq!(
            read,
            &SorobanExpr::NamedLocal("var_3_2".into()),
            "a read in the region: the shadow"
        );
        let SorobanStmt::Assign { target, value } = &then_body[2] else {
            panic!("{out:?}");
        };
        assert_eq!(target, "var_3", "the write: the home binding");
        assert_eq!(
            value,
            &SorobanExpr::FieldAccess {
                object: Box::new(SorobanExpr::NamedLocal("var_3_2".into())),
                field: "f".into(),
            }
        );
        let SorobanStmt::Expr(after) = &out[2] else {
            panic!("{out:?}");
        };
        assert_eq!(after, &SorobanExpr::Local(3), "after the block: the home");
    }

    /// A `select` whose condition folds to a constant is the arm that
    /// constant picks; any other condition keeps all three operands.
    #[test]
    fn a_select_folds_only_on_a_constant_condition() {
        let sel = |cond: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(cond),
            then_val: Box::new(SorobanExpr::I64Literal(1)),
            else_val: Box::new(SorobanExpr::I64Literal(2)),
        };
        assert!(matches!(
            fold_expr(sel(SorobanExpr::BoolLiteral(true))),
            SorobanExpr::I64Literal(1)
        ));
        assert!(matches!(
            fold_expr(sel(SorobanExpr::BoolLiteral(false))),
            SorobanExpr::I64Literal(2)
        ));
        assert!(matches!(
            fold_expr(sel(SorobanExpr::Param("flag".into()))),
            SorobanExpr::Select { .. }
        ));
    }

    /// A read in an arm of a `Select` runs only on that arm's path, so it is
    /// not an unconditional use: a trapping value must not move into it.
    #[test]
    fn a_read_in_a_select_arm_is_not_unconditional() {
        let sel = SorobanExpr::Select {
            cond: Box::new(SorobanExpr::Local(1)),
            then_val: Box::new(SorobanExpr::Local(2)),
            else_val: Box::new(SorobanExpr::Add(
                Box::new(SorobanExpr::Local(3)),
                Box::new(SorobanExpr::I64Literal(1)),
            )),
        };
        let stmt = SorobanStmt::Return(Some(SorobanExpr::Add(
            Box::new(sel),
            Box::new(SorobanExpr::Local(4)),
        )));
        assert_eq!(count_unconditional_uses(&stmt, 1), 1);
        assert_eq!(count_unconditional_uses(&stmt, 2), 0);
        assert_eq!(count_unconditional_uses(&stmt, 3), 0);
        assert_eq!(count_unconditional_uses(&stmt, 4), 1);
    }

    /// A code picked by a check and compared with one of its two values is
    /// the check, its negation, or a constant.
    #[test]
    fn a_compare_of_a_two_constant_select_is_its_condition() {
        let has = || {
            SorobanExpr::Lt(
                Box::new(SorobanExpr::Param("a".into())),
                Box::new(SorobanExpr::Param("b".into())),
            )
        };
        let code = |cond: SorobanExpr| SorobanExpr::Select {
            cond: Box::new(cond),
            then_val: Box::new(SorobanExpr::I32Literal(500)),
            else_val: Box::new(SorobanExpr::I32Literal(501)),
        };
        let lit = |v: i32| Box::new(SorobanExpr::I32Literal(v));
        assert!(matches!(
            fold_expr(SorobanExpr::Eq(Box::new(code(has())), lit(500))),
            SorobanExpr::Lt(..)
        ));
        assert!(matches!(
            fold_expr(SorobanExpr::Eq(Box::new(code(has())), lit(501))),
            SorobanExpr::Ge(..)
        ));
        assert!(matches!(
            fold_expr(SorobanExpr::Ne(Box::new(code(has())), lit(500))),
            SorobanExpr::Ge(..)
        ));
        assert!(matches!(
            fold_expr(SorobanExpr::Eq(Box::new(code(has())), lit(7))),
            SorobanExpr::BoolLiteral(false)
        ));
        // A condition that is not a `bool` cannot stand as the result.
        assert!(matches!(
            fold_expr(SorobanExpr::Eq(
                Box::new(code(SorobanExpr::Param("n".into()))),
                lit(500)
            )),
            SorobanExpr::Eq(..)
        ));
    }

    /// A test is taken where its value is not zero, so one of two integer
    /// constants picked by a `bool`, standing as an `if`'s test, is a test
    /// of that `bool` (issue #68: `if if found { 1 } else { 0 } {` did not
    /// compile).
    #[test]
    fn a_two_constant_select_as_an_if_test_is_its_condition() {
        let has = || {
            SorobanExpr::Lt(
                Box::new(SorobanExpr::Param("a".into())),
                Box::new(SorobanExpr::Param("b".into())),
            )
        };
        let test_of = |cond: SorobanExpr, then_val: i32, else_val: i32| {
            let stmt = fold_stmt(SorobanStmt::If {
                condition: SorobanExpr::Select {
                    cond: Box::new(cond),
                    then_val: Box::new(SorobanExpr::I32Literal(then_val)),
                    else_val: Box::new(SorobanExpr::I32Literal(else_val)),
                },
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            });
            match stmt {
                SorobanStmt::If { condition, .. } => condition,
                other => panic!("{other:?}"),
            }
        };
        {
            cov_mark::check_count!(select_of_constants_as_a_test_folded, 3);
            assert!(matches!(test_of(has(), 1, 0), SorobanExpr::Lt(..)));
            assert!(matches!(test_of(has(), 0, 1), SorobanExpr::Ge(..)));
            // Neither constant is zero: the test always holds.
            assert!(matches!(
                test_of(has(), 1, 2),
                SorobanExpr::BoolLiteral(true)
            ));
        }
        // A condition that is not a `bool` cannot stand as the test.
        {
            cov_mark::check_count!(select_of_constants_as_a_test_folded, 0);
            assert!(matches!(
                test_of(SorobanExpr::Param("n".into()), 1, 0),
                SorobanExpr::Select { .. }
            ));
        }
        // Through `!`, `&&` and `||` (PR #308 review).
        let pick = |then_val: i32, else_val: i32| SorobanExpr::Select {
            cond: Box::new(has()),
            then_val: Box::new(SorobanExpr::I32Literal(then_val)),
            else_val: Box::new(SorobanExpr::I32Literal(else_val)),
        };
        let folded = |condition: SorobanExpr| match fold_stmt(SorobanStmt::If {
            condition,
            then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
            else_body: vec![],
        }) {
            SorobanStmt::If { condition, .. } => condition,
            other => panic!("{other:?}"),
        };
        let flag = || Box::new(SorobanExpr::Param("flag".into()));
        {
            cov_mark::check_count!(select_of_constants_as_a_test_folded, 4);
            // `!(a < b ? 1 : 0)` is `a >= b`.
            assert!(matches!(
                folded(SorobanExpr::Not(Box::new(pick(1, 0)))),
                SorobanExpr::Ge(..)
            ));
            assert!(matches!(
                folded(SorobanExpr::And(Box::new(pick(1, 0)), flag())),
                SorobanExpr::And(a, _) if matches!(*a, SorobanExpr::Lt(..))
            ));
            assert!(matches!(
                folded(SorobanExpr::Or(flag(), Box::new(pick(0, 1)))),
                SorobanExpr::Or(_, b) if matches!(*b, SorobanExpr::Ge(..))
            ));
            assert!(matches!(
                folded(SorobanExpr::Not(Box::new(SorobanExpr::And(
                    Box::new(pick(1, 0)),
                    flag()
                )))),
                SorobanExpr::Not(inner)
                    if matches!(&*inner, SorobanExpr::And(a, _) if matches!(**a, SorobanExpr::Lt(..)))
            ));
        }
        // An operand of `&&` may have been a bitwise `&`: constants other
        // than 0 and 1 are not the same under the two.
        cov_mark::check_count!(select_of_constants_as_a_test_folded, 0);
        assert!(matches!(
            folded(SorobanExpr::And(Box::new(pick(1, 2)), flag())),
            SorobanExpr::And(a, _) if matches!(*a, SorobanExpr::Select { .. })
        ));
    }

    /// `S { a: v.unwrap().a, b: v.unwrap().b }` is `v.unwrap()`; a field
    /// from elsewhere, a misnamed field, or a computed source keeps the
    /// literal.
    #[test]
    fn struct_rebuilt_from_its_own_fields_is_the_value() {
        use crate::ir::soroban_ir::StorageType;
        let unwrap = |n: u32| SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(n)),
            method: "unwrap".into(),
            args: Vec::new(),
        };
        let field = |src: SorobanExpr, f: &str| SorobanExpr::FieldAccess {
            object: Box::new(src),
            field: f.into(),
        };
        let lit = |ty: &str, fields: Vec<(&str, SorobanExpr)>| SorobanExpr::StructConstruct {
            type_name: ty.into(),
            fields: fields
                .into_iter()
                .map(|(n, e)| (n.to_string(), e))
                .collect(),
        };
        // `let var_N = get::<_, ty>(&k)` (`unwrap` false) or `.unwrap()`.
        let bind = |n: u32, ty: Option<&str>, unwrapped: bool| {
            let get = SorobanExpr::StorageGet {
                storage_type: StorageType::Temporary,
                key: Box::new(SorobanExpr::U32Literal(1)),
                unwrap: unwrapped,
                on_missing: None,
            };
            SorobanStmt::Let {
                name: format!("var_{n}"),
                mutable: false,
                value: match ty {
                    Some(t) => SorobanExpr::CastAs {
                        value: Box::new(get),
                        target_type: t.into(),
                    },
                    None => get,
                },
            }
        };
        let price = |src: fn(u32) -> SorobanExpr, n: u32| {
            lit(
                "PriceData",
                vec![
                    ("price", field(src(n), "price")),
                    (
                        "timestamp",
                        SorobanExpr::ValConvert {
                            value: Box::new(field(src(n), "timestamp")),
                            target_type: "u64".into(),
                        },
                    ),
                ],
            )
        };
        let run = |binding: SorobanStmt, e: SorobanExpr| {
            let out = fold_struct_rebuilds(vec![binding, SorobanStmt::Expr(e)]);
            match out.into_iter().nth(1) {
                Some(SorobanStmt::Expr(e)) => e,
                other => panic!("{other:?}"),
            }
        };
        let unwrap_fn: fn(u32) -> SorobanExpr = |n| SorobanExpr::MethodCall {
            object: Box::new(SorobanExpr::Local(n)),
            method: "unwrap".into(),
            args: Vec::new(),
        };
        let local_fn: fn(u32) -> SorobanExpr = SorobanExpr::Local;

        // An Option read typed `PriceData`, rebuilt from its `unwrap()`.
        assert_eq!(
            run(bind(7, Some("PriceData"), false), price(unwrap_fn, 7)),
            unwrap(7)
        );
        // An unwrapped read typed `PriceData`, rebuilt from the variable.
        assert_eq!(
            run(bind(7, Some("PriceData"), true), price(local_fn, 7)),
            SorobanExpr::Local(7)
        );
        let kept = [
            // The binding is another type with the same field names: a
            // `Small { a: large.a }` is not `large`.
            (bind(7, Some("Large"), false), price(unwrap_fn, 7)),
            // The binding's type is unknown.
            (bind(7, None, false), price(unwrap_fn, 7)),
            // `v` is an Option, not a `PriceData`.
            (bind(7, Some("PriceData"), false), price(local_fn, 7)),
            // Fields from two sources, or swapped.
            (
                bind(7, Some("PriceData"), false),
                lit(
                    "PriceData",
                    vec![
                        ("price", field(unwrap(7), "price")),
                        ("timestamp", field(unwrap(8), "timestamp")),
                    ],
                ),
            ),
            (
                bind(7, Some("PriceData"), false),
                lit(
                    "PriceData",
                    vec![
                        ("price", field(unwrap(7), "timestamp")),
                        ("timestamp", field(unwrap(7), "price")),
                    ],
                ),
            ),
        ];
        for (binding, e) in kept {
            assert!(
                matches!(run(binding, e.clone()), SorobanExpr::StructConstruct { .. }),
                "{e:?}"
            );
        }
        // Two bindings of the name with different types prove nothing.
        let out = fold_struct_rebuilds(vec![
            bind(7, Some("PriceData"), false),
            bind(7, Some("Large"), false),
            SorobanStmt::Expr(price(unwrap_fn, 7)),
        ]);
        assert!(matches!(
            out.last(),
            Some(SorobanStmt::Expr(SorobanExpr::StructConstruct { .. }))
        ));
    }

    /// A read inside a `Shl`, a `Some`, a `Try` or a `VecTryIterFold` follows
    /// the rename like any other. `rename_in_expr` used to end in a catch-all
    /// that returned those variants unvisited, so the split renamed the binding
    /// and left the read on the old name — a wrong value, not a hole.
    #[test]
    fn a_read_in_every_expression_follows_the_rename() {
        let renames: std::collections::HashMap<String, String> =
            [("var_3".to_string(), "fresh".to_string())]
                .into_iter()
                .collect();
        let read = || SorobanExpr::NamedLocal("var_3".into());
        let renamed = SorobanExpr::NamedLocal("fresh".into());
        let cases = vec![
            SorobanExpr::Shl(Box::new(read()), Box::new(SorobanExpr::I32Literal(2))),
            SorobanExpr::Some(Box::new(read())),
            SorobanExpr::Try(Box::new(read())),
            SorobanExpr::SretResult(Box::new(read())),
            SorobanExpr::ValTag(Box::new(read())),
            SorobanExpr::VecTryIterFold {
                vec: Box::new(read()),
                init: Box::new(SorobanExpr::I64Literal(0)),
            },
            SorobanExpr::Select {
                cond: Box::new(read()),
                then_val: Box::new(SorobanExpr::I64Literal(1)),
                else_val: Box::new(SorobanExpr::I64Literal(0)),
            },
            SorobanExpr::Select {
                cond: Box::new(SorobanExpr::BoolLiteral(true)),
                then_val: Box::new(SorobanExpr::I64Literal(1)),
                else_val: Box::new(read()),
            },
        ];
        for case in cases {
            let out = rename_in_expr(case.clone(), &renames);
            let text = format!("{out:?}");
            assert!(
                !text.contains("var_3"),
                "a read survived the rename in {case:?}: {text}"
            );
            assert!(
                text.contains("fresh"),
                "the rename did not reach into {case:?}: {text}"
            );
        }
        assert_eq!(
            rename_in_expr(read(), &renames),
            renamed,
            "the leaf itself still renames"
        );
    }

    /// A merge whose two incoming values are BOTH holes: the home binding
    /// offers a hole in place of the shadow's hole, which is exact, so the
    /// shadow is split even though the region writes the slot from inside a
    /// block and then reads it.
    #[test]
    fn shadow_splits_through_a_merge_when_both_sides_are_holes() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_3".into(),
                    value: SorobanExpr::I32Literal(7),
                }],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Local(3)),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::Let { name, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(
            name, "var_3_2",
            "both sides are holes, so the shadow splits"
        );
    }

    /// The same shape, but the home binding holds a real value. Splitting would
    /// put that value on the path where the truth is unknown, so the merge
    /// guard stands.
    #[test]
    fn shadow_refused_through_a_merge_when_the_home_holds_a_value() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::VecConstruct(vec![SorobanExpr::I32Literal(1)]),
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_3".into(),
                    value: SorobanExpr::I32Literal(7),
                }],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Local(3)),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::Let { name, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(name, "var_3", "a real home value keeps the merge guard");
    }

    /// A write inside a nested block lands in the home binding, so it is the
    /// home's value from then on: a later shadow must not be split through a
    /// merge on the strength of the home's (hole) initializer.
    #[test]
    fn a_nested_write_makes_the_home_hold_a_value() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_3".into(),
                    value: SorobanExpr::I32Literal(5),
                }],
                else_body: vec![],
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::UnknownVal,
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_3".into(),
                    value: SorobanExpr::I32Literal(7),
                }],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::Local(3)),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::Let { name, .. } = &out[2] else {
            panic!("{out:?}");
        };
        assert_eq!(name, "var_3", "the nested write is remembered");
    }

    /// A loop that assigns the slot reads the previous iteration's value, which
    /// lives in the home binding. A shadow would be right on the first
    /// iteration and wrong on every later one, so it is refused.
    #[test]
    fn shadow_refused_when_a_loop_assigns_the_slot() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(1),
            },
            SorobanStmt::Loop {
                body: vec![SorobanStmt::Assign {
                    target: "var_3".into(),
                    value: SorobanExpr::Local(3),
                }],
            },
        ];
        let out = split_shadowed_bindings(stmts.clone());
        let SorobanStmt::Let { name, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(name, "var_3", "the shadow is left alone");
    }

    /// soroswap `create_pair` builds the `PairWasmHash` key in slot 6, writes an
    /// error sentinel over it when the key is absent, and then reads the slot as
    /// the key of its read. That read wants the merge of the two values, which
    /// only one mutable variable carries, so the shadow is refused.
    #[test]
    fn shadow_refused_when_the_region_writes_then_reads() {
        let key =
            || SorobanExpr::VecConstruct(vec![SorobanExpr::SymbolLiteral("PairWasmHash".into())]);
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_6".into(),
                mutable: true,
                value: SorobanExpr::I64Literal(201),
            },
            SorobanStmt::Let {
                name: "var_6".into(),
                mutable: true,
                value: key(),
            },
            SorobanStmt::If {
                condition: SorobanExpr::BoolLiteral(true),
                then_body: vec![SorobanStmt::Assign {
                    target: "var_6".into(),
                    value: SorobanExpr::I64Literal(201),
                }],
                else_body: vec![],
            },
            SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: StorageType::Persistent,
                key: Box::new(SorobanExpr::Local(6)),
                unwrap: true,
                on_missing: None,
            }),
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::Let { name, .. } = &out[1] else {
            panic!("{out:?}");
        };
        assert_eq!(name, "var_6", "the shadow is left alone");
    }

    /// A minted name never collides with one the lifter already uses, and a
    /// second run changes nothing.
    #[test]
    fn split_is_idempotent_and_collision_free() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Let {
                name: "var_3_2".into(),
                mutable: false,
                value: SorobanExpr::I32Literal(1),
            },
            SorobanStmt::Block(vec![
                SorobanStmt::Let {
                    name: "var_3".into(),
                    mutable: false,
                    value: SorobanExpr::I32Literal(2),
                },
                SorobanStmt::Expr(SorobanExpr::Local(3)),
            ]),
        ];
        let once = split_shadowed_bindings(stmts);
        let SorobanStmt::Block(body) = &once[2] else {
            panic!("{once:?}");
        };
        let SorobanStmt::Let { name, .. } = &body[0] else {
            panic!("{once:?}");
        };
        assert_eq!(name, "var_3_3", "var_3_2 is taken");
        let SorobanStmt::Expr(read) = &body[1] else {
            panic!("{once:?}");
        };
        assert_eq!(read, &SorobanExpr::NamedLocal("var_3_3".into()));
        let twice = split_shadowed_bindings(once.clone());
        assert_eq!(format!("{once:?}"), format!("{twice:?}"));
    }

    /// A match arm's payload binding is not a slot: a read of that name inside
    /// the arm is the payload, and no shadow is minted for it.
    #[test]
    fn match_arm_bindings_are_not_slots() {
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: true,
                value: SorobanExpr::I32Literal(0),
            },
            SorobanStmt::Match {
                scrutinee: SorobanExpr::Param("p".into()),
                arms: vec![MatchArm {
                    pattern: crate::ir::soroban_ir::MatchPattern::EnumVariant {
                        type_name: "E".into(),
                        variant: "V".into(),
                        bindings: vec!["var_3".into()],
                    },
                    body: vec![SorobanStmt::Expr(SorobanExpr::NamedLocal("var_3".into()))],
                }],
            },
        ];
        let out = split_shadowed_bindings(stmts);
        let SorobanStmt::Match { arms, .. } = &out[1] else {
            panic!("{out:?}");
        };
        let SorobanStmt::Expr(read) = &arms[0].body[0] else {
            panic!("{out:?}");
        };
        assert_eq!(read, &SorobanExpr::NamedLocal("var_3".into()));
    }
}

#[cfg(test)]
mod typed_call_dedup_tests {
    use super::*;

    fn call(ty: Option<&str>) -> SorobanExpr {
        SorobanExpr::InvokeContract {
            address: Box::new(SorobanExpr::Param("pool".into())),
            function: Box::new(SorobanExpr::SymbolLiteral("get_balance".into())),
            args: vec![],
            return_type: ty.map(str::to_string),
            site: crate::ir::CallSite::NONE,
        }
    }

    /// Issue #66 (PR #176 review): a typed call is kept whatever reads the
    /// identical call after it.
    #[test]
    fn a_typed_call_survives_its_twin() {
        let typed = call(Some("i128"));
        for next in [
            SorobanStmt::Expr(typed.clone()),
            SorobanStmt::Return(Some(typed.clone())),
            SorobanStmt::Let {
                name: "b".into(),
                mutable: false,
                value: typed.clone(),
            },
        ] {
            let out = remove_duplicate_exprs(vec![SorobanStmt::Expr(typed.clone()), next]);
            assert_eq!(out.len(), 2, "{out:?}");
        }
        // An untyped copy before its use is still the lifter's artifact.
        let untyped = call(None);
        let out = remove_duplicate_exprs(vec![
            SorobanStmt::Expr(untyped.clone()),
            SorobanStmt::Return(Some(untyped)),
        ]);
        assert_eq!(out.len(), 1);
    }

    /// A contract call bound to a variable that only a dead variable reads
    /// is still made (issue #66: the Blend pools' `gulp` lost its `balance`
    /// call). The binding is inlined into its one reader first, so the call
    /// sits inside a value whose own kind is arithmetic; what is left of
    /// that value is the call.
    #[test]
    fn dead_binding_keeps_the_call_inside_its_value() {
        let b = Box::new;
        let call = SorobanExpr::InvokeContract {
            address: b(SorobanExpr::Param("asset".into())),
            function: b(SorobanExpr::SymbolLiteral("balance".into())),
            args: vec![SorobanExpr::UnknownVal],
            return_type: Some("i128".into()),
            site: crate::ir::CallSite::NONE,
        };
        let balance = || SorobanExpr::ValConvert {
            value: b(SorobanExpr::Local(1048624)),
            target_type: "i128".into(),
        };
        let store = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: b(SorobanExpr::SymbolLiteral("K".into())),
            value: b(SorobanExpr::UnknownVal),
        });
        let text = |stmts: &[SorobanStmt]| format!("{stmts:?}");
        let expected = text(&[SorobanStmt::Expr(call.clone()), store.clone()]);
        for mutable in [false, true] {
            let mut stmts = vec![
                SorobanStmt::Let {
                    name: "var_1048624".into(),
                    mutable: false,
                    value: call.clone(),
                },
                SorobanStmt::Let {
                    name: "var_3".into(),
                    mutable,
                    value: SorobanExpr::Sub(b(balance()), b(SorobanExpr::UnknownVal)),
                },
            ];
            if mutable {
                // A dead variable's later assignment goes with it.
                stmts.push(SorobanStmt::If {
                    condition: SorobanExpr::Param("flag".into()),
                    then_body: vec![SorobanStmt::Assign {
                        target: "var_3".into(),
                        value: SorobanExpr::I64Literal(0),
                    }],
                    else_body: vec![],
                });
            }
            stmts.push(store.clone());
            cov_mark::check!(dead_let_with_a_call_inside_kept);
            cov_mark::check!(unread_value_left_its_effects);
            assert_eq!(text(&optimize_stmts(stmts)), expected, "mutable={mutable}");
        }
        // A dead value with nothing but reads and arithmetic in it goes.
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_3".into(),
                mutable: false,
                value: SorobanExpr::Sub(
                    b(SorobanExpr::Param("a".into())),
                    b(SorobanExpr::UnknownVal),
                ),
            },
            store.clone(),
        ];
        assert_eq!(
            text(&optimize_stmts(stmts)),
            text(std::slice::from_ref(&store))
        );
    }

    /// A list nobody reads still makes each of its items: a storage read
    /// that fails where the key is missing stays, as a statement (issue
    /// #68: aqua's `deposit` built `[token_a, <read of TokenB>]` for a
    /// consumer the walk lost, and the read of `TokenB` went with the
    /// list). A list of plain values goes; a list that is read is a value
    /// like any other.
    #[test]
    fn unread_list_leaves_the_reads_among_its_items() {
        let b = Box::new;
        let read = SorobanExpr::CastAs {
            value: b(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: b(SorobanExpr::SymbolLiteral("TokenB".into())),
                unwrap: false,
                on_missing: Some(b(SorobanExpr::PanicWithError(b(SorobanExpr::U32Literal(
                    1,
                ))))),
            }),
            target_type: "Address".into(),
        };
        let store = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: b(SorobanExpr::SymbolLiteral("K".into())),
            value: b(SorobanExpr::UnknownVal),
        });
        let text = |stmts: &[SorobanStmt]| format!("{stmts:?}");
        let list = |second: SorobanExpr| SorobanStmt::Let {
            name: "var_5".into(),
            mutable: false,
            value: SorobanExpr::VecConstruct(vec![SorobanExpr::Param("token_a".into()), second]),
        };
        {
            cov_mark::check!(unread_list_left_its_items_effects);
            assert_eq!(
                text(&optimize_stmts(vec![list(read.clone()), store.clone()])),
                text(&[SorobanStmt::Expr(read.clone()), store.clone()])
            );
        }
        // Converted to a `Val` for the list, it is the same read.
        let converted = SorobanExpr::ValConvert {
            value: b(read.clone()),
            target_type: "Val".into(),
        };
        assert_eq!(
            text(&optimize_stmts(vec![list(converted), store.clone()])),
            text(&[SorobanStmt::Expr(read.clone()), store.clone()])
        );
        // Nothing but values: the list goes whole.
        assert_eq!(
            text(&optimize_stmts(vec![
                list(SorobanExpr::Param("token_b".into())),
                store.clone()
            ])),
            text(std::slice::from_ref(&store))
        );
        assert!(is_a_list_with_an_effect_for_an_item(
            &SorobanExpr::VecConstruct(vec![read.clone()])
        ));
        // A field of what was read is not the read itself, and neither is
        // a value that is not a list.
        let field = SorobanExpr::FieldAccess {
            object: b(read.clone()),
            field: "total".into(),
        };
        assert!(!is_a_list_with_an_effect_for_an_item(
            &SorobanExpr::VecConstruct(vec![field])
        ));
        assert!(!is_a_list_with_an_effect_for_an_item(&read));
    }

    /// A list with a storage read for an item is made where it is built:
    /// it does not go to a reader behind a write (PR #292 review: aqua's
    /// `deposit` read `TokenB` after it had stored the reserves, so with
    /// the key missing the stores ran first). It does go to a reader in
    /// the next statement, and past bindings of constants, where nothing
    /// runs in between.
    #[test]
    fn a_list_with_a_read_is_not_carried_past_a_write() {
        let b = Box::new;
        let read = SorobanExpr::CastAs {
            value: b(SorobanExpr::StorageGet {
                storage_type: StorageType::Instance,
                key: b(SorobanExpr::SymbolLiteral("TokenB".into())),
                unwrap: false,
                on_missing: Some(b(SorobanExpr::PanicWithError(b(SorobanExpr::U32Literal(
                    1,
                ))))),
            }),
            target_type: "Address".into(),
        };
        let list = SorobanStmt::Let {
            name: "var_5".into(),
            mutable: false,
            value: SorobanExpr::VecConstruct(vec![SorobanExpr::Param("token_a".into()), read]),
        };
        let store = SorobanStmt::Expr(SorobanExpr::StorageSet {
            storage_type: StorageType::Persistent,
            key: b(SorobanExpr::SymbolLiteral("Reserve".into())),
            value: b(SorobanExpr::Param("amount".into())),
        });
        let publish = |topic: SorobanExpr| {
            SorobanStmt::Expr(SorobanExpr::PublishEvent {
                event_name: None,
                topics: vec![topic],
                data: b(SorobanExpr::Local(5)),
            })
        };
        let topic = || SorobanExpr::SymbolLiteral("sync".into());
        let at =
            |text: &str, what: &str| text.find(what).unwrap_or_else(|| panic!("{what}: {text}"));

        // Behind a write: the list stays in front of it.
        let out = format!(
            "{:?}",
            optimize_stmts(vec![list.clone(), store.clone(), publish(topic())])
        );
        assert!(at(&out, "TokenB") < at(&out, "StorageSet"), "{out}");
        assert!(at(&out, "StorageSet") < at(&out, "PublishEvent"), "{out}");

        // The next statement reads it: no binding is left.
        let out = format!(
            "{:?}",
            optimize_stmts(vec![list.clone(), publish(topic()), store.clone()])
        );
        assert!(!out.contains("Let"), "{out}");
        assert!(at(&out, "PublishEvent") < at(&out, "TokenB"), "{out}");
        assert!(at(&out, "TokenB") < at(&out, "StorageSet"), "{out}");

        // So does the statement after a constant's binding.
        cov_mark::check!(list_inlined_past_bindings_of_constants);
        let bound_topic = SorobanStmt::Let {
            name: "var_6".into(),
            mutable: false,
            value: topic(),
        };
        let out = format!(
            "{:?}",
            optimize_stmts(vec![
                list.clone(),
                bound_topic,
                publish(SorobanExpr::Local(6)),
                store.clone()
            ])
        );
        assert!(!out.contains("Let"), "{out}");
        assert!(at(&out, "PublishEvent") < at(&out, "TokenB"), "{out}");
        assert!(at(&out, "TokenB") < at(&out, "StorageSet"), "{out}");

        // Not past a constant that takes the name of a variable the list
        // reads: the item would read the constant (PR #292 review).
        let reads_a_local = SorobanStmt::Let {
            name: "var_5".into(),
            mutable: false,
            value: SorobanExpr::VecConstruct(vec![
                SorobanExpr::Local(1),
                SorobanExpr::StorageGet {
                    storage_type: StorageType::Instance,
                    key: b(SorobanExpr::SymbolLiteral("TokenB".into())),
                    unwrap: true,
                    on_missing: None,
                },
            ]),
        };
        let renamed_topic = SorobanStmt::Let {
            name: "var_1".into(),
            mutable: false,
            value: SorobanExpr::SymbolLiteral("reserves_synced".into()),
        };
        let out = format!(
            "{:?}",
            optimize_stmts(vec![
                reads_a_local,
                renamed_topic,
                publish(SorobanExpr::Local(1)),
                store.clone()
            ])
        );
        assert!(
            !out.contains("VecConstruct([SymbolLiteral(\"reserves_synced\")"),
            "the list's first item is not the topic: {out}"
        );
        // The item still names the variable, and no binding of the
        // constant under that name is left in front of it.
        assert!(out.contains("VecConstruct([Local(1), "), "{out}");
        assert!(!out.contains("Let { name: \"var_1\""), "{out}");
    }

    /// What an unread value leaves behind: its calls, in order, when they
    /// always run; all of it when one sits in a choice's arm.
    #[test]
    fn unread_value_leaves_the_calls_it_always_makes() {
        let b = Box::new;
        let call = |name: &str| SorobanExpr::InvokeContract {
            address: b(SorobanExpr::Param("asset".into())),
            function: b(SorobanExpr::SymbolLiteral(name.into())),
            args: vec![],
            return_type: Some("i128".into()),
            site: crate::ir::CallSite::NONE,
        };
        let text = |stmts: &[SorobanStmt]| format!("{stmts:?}");
        let value = SorobanExpr::Lt(
            b(SorobanExpr::Sub(
                b(call("first")),
                b(SorobanExpr::UnknownVal),
            )),
            b(SorobanExpr::CastAs {
                value: b(call("second")),
                target_type: "i128".into(),
            }),
        );
        assert_eq!(
            text(&remains_of_unread_value(value)),
            text(&[
                SorobanStmt::Expr(call("first")),
                SorobanStmt::Expr(call("second"))
            ])
        );
        let choice = SorobanExpr::Select {
            cond: b(SorobanExpr::Param("flag".into())),
            then_val: b(call("first")),
            else_val: b(SorobanExpr::I64Literal(0)),
        };
        assert_eq!(
            text(&remains_of_unread_value(choice.clone())),
            text(&[SorobanStmt::Expr(choice)])
        );
        // A call that is the value stays as it is; arithmetic goes.
        assert_eq!(
            text(&remains_of_unread_value(call("first"))),
            text(&[SorobanStmt::Expr(call("first"))])
        );
        let sum = SorobanExpr::Add(
            b(SorobanExpr::Param("a".into())),
            b(SorobanExpr::UnknownVal),
        );
        assert!(remains_of_unread_value(sum).is_empty());
    }

    /// A call under a shift or a `?`, and a deployment or an upgrade, are
    /// kept like any other call when nothing reads the value around them
    /// (PR #279 review). The binding is inlined into its one reader first.
    #[test]
    fn unread_value_keeps_a_call_under_a_shift_and_a_deployment() {
        let b = Box::new;
        let call = SorobanExpr::InvokeContract {
            address: b(SorobanExpr::Param("asset".into())),
            function: b(SorobanExpr::SymbolLiteral("balance".into())),
            args: vec![],
            return_type: Some("i128".into()),
            site: crate::ir::CallSite::NONE,
        };
        let deployer = || SorobanExpr::MethodCall {
            object: b(SorobanExpr::Env),
            method: "deployer".into(),
            args: vec![],
        };
        let with_address = SorobanExpr::MethodCall {
            object: b(deployer()),
            method: "with_address".into(),
            args: vec![
                SorobanExpr::Param("owner".into()),
                SorobanExpr::Param("salt".into()),
            ],
        };
        let deploy = SorobanExpr::MethodCall {
            object: b(with_address.clone()),
            method: "deploy".into(),
            args: vec![SorobanExpr::Param("hash".into())],
        };
        let deploy_v2 = SorobanExpr::MethodCall {
            object: b(with_address),
            method: "deploy_v2".into(),
            args: vec![
                SorobanExpr::Param("hash".into()),
                SorobanExpr::Param("args".into()),
            ],
        };
        let upgrade = SorobanExpr::MethodCall {
            object: b(deployer()),
            method: "update_current_contract_wasm".into(),
            args: vec![SorobanExpr::Param("hash".into())],
        };
        let text = |stmts: &[SorobanStmt]| format!("{stmts:?}");
        let local = || b(SorobanExpr::Local(5));
        type Around = fn(Box<SorobanExpr>) -> SorobanExpr;
        let shifted: Around = |v| SorobanExpr::Shl(v, Box::new(SorobanExpr::U32Literal(2)));
        let compared: Around = |v| SorobanExpr::Eq(v, Box::new(SorobanExpr::Param("x".into())));
        for (effect, around) in [
            (call.clone(), shifted),
            (deploy.clone(), compared),
            (deploy_v2, compared),
            (upgrade, compared),
        ] {
            assert!(is_call_or_change(&effect), "{effect:?}");
            assert!(makes_a_call_or_change(&around(b(effect.clone()))));
            let stmts = vec![
                SorobanStmt::Let {
                    name: "var_5".into(),
                    mutable: false,
                    value: effect.clone(),
                },
                SorobanStmt::Let {
                    name: "var_6".into(),
                    mutable: false,
                    value: around(local()),
                },
            ];
            assert_eq!(
                text(&optimize_stmts(stmts)),
                text(&[SorobanStmt::Expr(effect.clone())]),
                "{effect:?}"
            );
        }
        // Under a `?` the value is kept whole: the `?` may leave early.
        let tried = SorobanExpr::Sub(
            b(SorobanExpr::Try(b(call.clone()))),
            b(SorobanExpr::Param("a".into())),
        );
        assert!(makes_a_call_or_change(&tried));
        assert_eq!(
            text(&remains_of_unread_value(tried.clone())),
            text(&[SorobanStmt::Expr(tried)])
        );
        // Two bindings of one deployment are two deployments.
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_5".into(),
                mutable: false,
                value: compared(b(deploy.clone())),
            },
            SorobanStmt::Let {
                name: "var_6".into(),
                mutable: false,
                value: compared(b(deploy)),
            },
            SorobanStmt::Return(Some(SorobanExpr::And(
                b(SorobanExpr::Local(5)),
                b(SorobanExpr::Local(6)),
            ))),
        ];
        let out = format!("{:?}", remove_redundant_lets(stmts));
        assert_eq!(out.matches("\"deploy\"").count(), 2, "{out}");
        // Another method of that name on another object is no deployment.
        let other = SorobanExpr::MethodCall {
            object: b(SorobanExpr::Param("v".into())),
            method: "deploy".into(),
            args: vec![],
        };
        assert!(!is_call_or_change(&other));
    }

    /// Two bindings of one value with a call inside are two calls.
    #[test]
    fn bindings_of_a_value_with_a_call_inside_are_not_merged() {
        let b = Box::new;
        let value = || {
            SorobanExpr::Sub(
                b(SorobanExpr::InvokeContract {
                    address: b(SorobanExpr::Param("asset".into())),
                    function: b(SorobanExpr::SymbolLiteral("balance".into())),
                    args: vec![],
                    return_type: Some("i128".into()),
                    site: crate::ir::CallSite::NONE,
                }),
                b(SorobanExpr::Param("a".into())),
            )
        };
        let stmts = vec![
            SorobanStmt::Let {
                name: "var_5".into(),
                mutable: false,
                value: value(),
            },
            SorobanStmt::Let {
                name: "var_6".into(),
                mutable: false,
                value: value(),
            },
            SorobanStmt::Return(Some(SorobanExpr::Add(
                b(SorobanExpr::Local(5)),
                b(SorobanExpr::Local(6)),
            ))),
        ];
        let out = format!("{:?}", remove_redundant_lets(stmts));
        assert_eq!(out.matches("balance").count(), 2, "{out}");
    }

    /// `if !has(k) { return todo!() }` is told from other guards, a read
    /// that traps without its key from other reads, and the pair goes
    /// through the passes as it is (issue #68, comet's allowance).
    #[test]
    fn a_missing_key_hole_goes_through_the_passes() {
        let key = || Box::new(SorobanExpr::Param("k".into()));
        let st = StorageType::Temporary;
        let has = || SorobanExpr::StorageHas {
            storage_type: st,
            key: key(),
        };
        let hole_stmt = || SorobanStmt::Return(Some(SorobanExpr::UnknownVal));
        let hole = missing_key_hole(st, key());
        assert!(matches!(
            missing_key_hole_of(&hole),
            Some((StorageType::Temporary, SorobanExpr::Param(k))) if k == "k"
        ));
        for other in [
            // The key is present.
            SorobanStmt::If {
                condition: has(),
                then_body: vec![hole_stmt()],
                else_body: vec![],
            },
            // A trap, an `else`, another statement.
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(has())),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::Panic)],
                else_body: vec![],
            },
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(has())),
                then_body: vec![hole_stmt()],
                else_body: vec![hole_stmt()],
            },
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(has())),
                then_body: vec![SorobanStmt::Expr(SorobanExpr::LedgerSequence), hole_stmt()],
                else_body: vec![],
            },
            // A test of something else.
            SorobanStmt::If {
                condition: SorobanExpr::Not(Box::new(SorobanExpr::Param("flag".into()))),
                then_body: vec![hole_stmt()],
                else_body: vec![],
            },
        ] {
            assert!(missing_key_hole_of(&other).is_none(), "{other:?}");
        }

        let get = |unwrap| SorobanExpr::StorageGet {
            storage_type: st,
            key: key(),
            unwrap,
            on_missing: None,
        };
        let bind = |value| SorobanStmt::Let {
            name: "v".into(),
            mutable: false,
            value,
        };
        let at_once = |s: &SorobanStmt| stmt_unwraps_matching_get_at_once(s, &st, &key());
        assert!(at_once(&bind(get(true))));
        assert!(at_once(&SorobanStmt::Expr(SorobanExpr::RequireAuth(
            Box::new(get(true))
        ))));
        assert!(at_once(&SorobanStmt::Return(Some(get(true)))));
        // Before the `if`'s own branch, not under it.
        assert!(at_once(&SorobanStmt::If {
            condition: SorobanExpr::Eq(Box::new(get(true)), Box::new(SorobanExpr::I64Literal(0))),
            then_body: vec![],
            else_body: vec![],
        }));
        assert!(!at_once(&SorobanStmt::If {
            condition: SorobanExpr::Param("flag".into()),
            then_body: vec![bind(get(true))],
            else_body: vec![],
        }));
        // An `Option`, a default, another key or kind of storage.
        assert!(!at_once(&bind(get(false))));
        assert!(!at_once(&bind(SorobanExpr::StorageGet {
            storage_type: st,
            key: key(),
            unwrap: true,
            on_missing: Some(Box::new(SorobanExpr::I64Literal(0))),
        })));
        assert!(!stmt_unwraps_matching_get_at_once(
            &bind(get(true)),
            &StorageType::Persistent,
            &key()
        ));
        assert!(!stmt_unwraps_matching_get_at_once(
            &bind(get(true)),
            &st,
            &SorobanExpr::Param("other".into())
        ));

        let out = optimize_stmts(vec![
            hole.clone(),
            bind(get(true)),
            SorobanStmt::Return(Some(SorobanExpr::NamedLocal("v".into()))),
        ]);
        assert_eq!(format!("{:?}", out[0]), format!("{hole:?}"), "{out:?}");
        assert!(
            format!("{:?}", &out[1..]).contains("unwrap: true"),
            "{out:?}"
        );
    }

    /// The hole stays only right before a read of its key that traps
    /// without it.
    #[test]
    fn a_missing_key_hole_stays_only_before_its_read() {
        let key = || Box::new(SorobanExpr::Param("k".into()));
        let st = StorageType::Temporary;
        let hole = || missing_key_hole(st, key());
        let get = |st, key, unwrap| {
            SorobanStmt::Expr(SorobanExpr::StorageGet {
                storage_type: st,
                key,
                unwrap,
                on_missing: None,
            })
        };
        let kept = vec![
            hole(),
            SorobanStmt::Let {
                name: "v".into(),
                mutable: false,
                value: SorobanExpr::CastAs {
                    value: Box::new(SorobanExpr::StorageGet {
                        storage_type: st,
                        key: key(),
                        unwrap: true,
                        on_missing: None,
                    }),
                    target_type: "Val".into(),
                },
            },
        ];
        let want = format!("{kept:?}");
        let kept = {
            cov_mark::check_count!(missing_key_hole_with_no_read_after_dropped, 0);
            drop_missing_key_holes_with_no_read(kept)
        };
        assert_eq!(format!("{kept:?}"), want);
        // In a nested sequence too.
        let nested = |body: Vec<SorobanStmt>| {
            vec![SorobanStmt::Loop {
                body: vec![SorobanStmt::If {
                    condition: SorobanExpr::Param("flag".into()),
                    then_body: body,
                    else_body: vec![],
                }],
            }]
        };
        let inner = vec![hole(), get(st, key(), true)];
        assert_eq!(
            format!(
                "{:?}",
                drop_missing_key_holes_with_no_read(nested(inner.clone()))
            ),
            format!("{:?}", nested(inner))
        );
        {
            cov_mark::check!(missing_key_hole_with_no_read_after_dropped);
            assert_eq!(
                format!(
                    "{:?}",
                    drop_missing_key_holes_with_no_read(nested(vec![hole()]))
                ),
                format!("{:?}", nested(vec![]))
            );
        }
        let other_key = || Box::new(SorobanExpr::Param("other".into()));
        for after in [
            // Read as an `Option`.
            vec![get(st, key(), false)],
            // Another key, another kind of storage.
            vec![get(st, other_key(), true)],
            vec![get(StorageType::Persistent, key(), true)],
            // Not at once.
            vec![
                SorobanStmt::Expr(SorobanExpr::LedgerSequence),
                get(st, key(), true),
            ],
            // Under a test of its own.
            vec![SorobanStmt::If {
                condition: SorobanExpr::Param("flag".into()),
                then_body: vec![get(st, key(), true)],
                else_body: vec![],
            }],
            vec![],
        ] {
            let mut stmts = vec![hole()];
            stmts.extend(after.clone());
            cov_mark::check!(missing_key_hole_with_no_read_after_dropped);
            let stmts = drop_missing_key_holes_with_no_read(stmts);
            assert_eq!(format!("{stmts:?}"), format!("{after:?}"));
        }
    }
}
