//! Exact re-structuring of multi-level forward branches (issue #74).
//!
//! The lifter walks a structured body in order. A `br`/`br_if` it has no
//! special handler for is consumed as a no-op (`lift_instruction`), so the
//! branch's condition, the exit it takes and the code it skips all vanish —
//! and the code after an unconditional `br` runs as if it followed on the same
//! path. The handlers it does have cover a `br_if 0` at the top of a block
//! body; a branch out of a NESTED construct (`br k`, `k >= 1`) — what LLVM
//! emits for nested `if`s whose paths join, and for a guard deep in a body —
//! has none. `test_liquidity_pool`'s `deposit` rendered one straight path
//! through code that has six, transferring `desired_a * reserve_b /
//! reserve_a` on every path, with all four of its `panic!` guards gone and no
//! `todo!()` anywhere.
//!
//! This pass rewrites the joins such branches make into a shape the lifter
//! handles. A `block` that a multi-level branch reaches, and whose
//! continuation does not just trap, is a join of several paths. Its body is
//! rewritten into an equivalent branch-free tree of straight-line runs and
//! `IfElse` nodes (marked [`EXACT_IF`]), which the lifter lifts per arm and
//! merges exactly (`reconcile_exact_branch_locals`). Inside it, a branch to an
//! outer label whose continuation only traps becomes `if c { <that trap tail>
//! }`; a branch to any other outer label makes the region refuse.
//!
//! The caller chooses which regions to rewrite (`user_call`); the lifter
//! passes "calls an `i128` soft-arith helper", because every other
//! multi-level join in the corpus is an SDK idiom its recognizers read off
//! the original shape. A guard (a multi-level branch to a trapping label)
//! outside a rewritten region is rewritten only in a function that calls such
//! user code, for the same reason: the SDK's own overflow and marshalling
//! checks take that shape too. A function can have guards and no join at all
//! (the liquidity pool's `withdraw`: every multi-level branch goes to a
//! panic); its guards are rewritten all the same. The lifter also keeps a
//! rewrite only when the lift of the rewritten body passes its acceptance
//! checks (see `lift_function_body`).
//!
//! The region rewrite is a pure control-flow transformation: the body becomes
//! a CFG of straight-line runs, and each conditional branch is emitted as
//! `if c { taken-arm } else { fall-arm }` followed by the code from the
//! branch's immediate post-dominator onwards. Paths that can only end in a
//! trap are left out of the post-dominator computation, so a guard becomes
//! `if c { …; unreachable }` and the code after it stays at the same level. A
//! node reached on more than one path that is not a join point is copied into
//! each arm — still exact, since exactly one path runs. Anything that cannot
//! be modelled exactly (a loop a branch leaves, `br_table`, a value-typed
//! block, a copy budget overrun) refuses, and the body is left as it was.

use std::collections::HashMap;

use super::structurize::StructuredBlock;
use crate::wasm::ir::{BlockType, WasmInstr};

/// The block type every `IfElse` this pass creates carries, so the lifter can
/// tell its arms are exact paths (see `reconcile_exact_branch_locals`).
/// `FuncType(u32::MAX)` names no real type and reads as "no result" to every
/// check that looks for `Value(_)`.
pub const EXACT_IF: BlockType = BlockType::FuncType(u32::MAX);

/// True when `bt` is [`EXACT_IF`] or [`EXACT_GUARD`].
pub fn is_exact_if(bt: &BlockType) -> bool {
    matches!(bt, BlockType::FuncType(u32::MAX | GUARD_TYPE))
}

const GUARD_TYPE: u32 = u32::MAX - 1;

/// The block type of a standalone guard outside a rewritten region: a
/// multi-level `br_if` to a label that only traps, rewritten to `if c {
/// <trap tail> }`. The lifter renders it only when it can read the condition
/// as the contract's own check (see `exact_guard_condition`).
pub const EXACT_GUARD: BlockType = BlockType::FuncType(GUARD_TYPE);

const LOOP_TYPE: u32 = u32::MAX - 2;

/// The block type of the `block` a rewritten region wraps around a loop
/// that branches out of itself (`block { loop { .. br_if 1 .. br 0 } }`):
/// every such branch goes to the code after this block, and the loop never
/// falls off its end. The lifter walks the loop body as exact paths (see
/// `try_lift_exact_loop`).
pub const EXACT_LOOP: BlockType = BlockType::FuncType(LOOP_TYPE);

/// True when `bt` is [`EXACT_LOOP`].
pub fn is_exact_loop(bt: &BlockType) -> bool {
    matches!(bt, BlockType::FuncType(LOOP_TYPE))
}

/// True when `bt` is [`EXACT_GUARD`].
pub fn is_exact_guard(bt: &BlockType) -> bool {
    matches!(bt, BlockType::FuncType(GUARD_TYPE))
}

const FUNCTION_END_TYPE: u32 = u32::MAX - 3;

/// The block type of a copy of the code at the function's end, placed where
/// a branch to it was (the lifter's `end_loops_that_leave_for_the_tail`):
/// the function returns when this block ends, with the value it leaves on
/// the stack. The walk writes that `return` wherever the block sits; a bare
/// `return` instruction is given a statement only at the end of some arms.
pub const FUNCTION_END: BlockType = BlockType::FuncType(FUNCTION_END_TYPE);

/// True when `bt` is [`FUNCTION_END`].
pub fn is_function_end(bt: &BlockType) -> bool {
    matches!(bt, BlockType::FuncType(FUNCTION_END_TYPE))
}

/// True when an arm this pass emitted cannot fall through: it ends in a
/// `return` or a trap (every arm ends at a join, an exit, or one of those).
pub fn arm_terminates(arm: &[StructuredBlock]) -> bool {
    match arm.last() {
        Some(StructuredBlock::Instruction(WasmInstr::Return | WasmInstr::Unreachable))
        | Some(StructuredBlock::SafetyNetUnreachable) => true,
        Some(StructuredBlock::IfElse {
            block_type,
            then_body,
            else_body,
        }) if is_exact_if(block_type) => arm_terminates(then_body) && arm_terminates(else_body),
        _ => false,
    }
}

/// Most fill iterations [`unroll_fill_loops`] writes out.
const MAX_FILL_ITERATIONS: i64 = 64;

/// Unroll the rotated fill loop rustc emits for `[CONST; N]` when the code
/// after it is moved into the loop's exit arm (issue #73: the `[Val; 4]`
/// buffer of xycloans's `exec_op` arguments, with `borrow_erc`'s remaining
/// code inside the loop):
///
/// ```text
/// i32.const C0; local.set c
/// loop
///   block
///     local.get c; i32.const L; i32.ne; br_if 0   ;; not done: fill
///     REST                                        ;; never falls through
///   end
///   local.get b; i32.const off; i32.add; local.get c; i32.add
///   i64.const K; i64.store o                      ;; buf[c] = K
///   local.get c; i32.const step; i32.add; local.set c
///   br 0
/// end
/// ```
///
/// The counter starts at the constant `C0` and only the fill path changes
/// it, so the loop stores `K` at `b + off + j + o` for `j` in
/// `C0, C0 + step, .., L - step`, then runs `REST` once with `c == L`. That
/// is what it becomes, with `REST`'s branches out of the loop retargeted
/// past the two labels it no longer sits in. Refused when `REST` can fall
/// through or branch to the fill or to the loop head, or when the trip
/// count is not exact. Runs before [`restructure_regions`]. Returns how
/// many it unrolled.
///
/// The counter may also be a local nothing has written yet, which wasm starts
/// at `0` (issue #66: aqua's `withdraw`): one past the function's `params`,
/// not written anywhere before the loop, and not inside another loop, whose
/// earlier pass may have written it.
pub fn unroll_fill_loops(seq: &mut Vec<StructuredBlock>, params: u32) -> usize {
    unroll_fill_loops_in(seq, params, &mut std::collections::HashSet::new(), false)
}

/// [`unroll_fill_loops`] for code that runs after other code of the function,
/// which wrote the locals `written`: a counter among them is not the `0` a
/// local starts at.
pub fn unroll_fill_loops_after(
    seq: &mut Vec<StructuredBlock>,
    params: u32,
    written: &mut std::collections::HashSet<u32>,
) -> usize {
    unroll_fill_loops_in(seq, params, written, false)
}

/// Adds the locals `seq` writes, at any depth, to `written`.
fn written_locals(seq: &[StructuredBlock], written: &mut std::collections::HashSet<u32>) {
    for b in seq {
        match b {
            StructuredBlock::Instruction(WasmInstr::LocalSet(l) | WasmInstr::LocalTee(l)) => {
                written.insert(*l);
            }
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                written_locals(body, written)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                written_locals(then_body, written);
                written_locals(else_body, written);
            }
            _ => {}
        }
    }
}

/// [`unroll_fill_loops`] for `seq`, before which the locals `written` may have
/// been written.
fn unroll_fill_loops_in(
    seq: &mut Vec<StructuredBlock>,
    params: u32,
    written: &mut std::collections::HashSet<u32>,
    in_loop: bool,
) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < seq.len() {
        let counter = match (
            i.checked_sub(2).map(|k| &seq[k]),
            i.checked_sub(1).map(|k| &seq[k]),
        ) {
            (
                Some(StructuredBlock::Instruction(WasmInstr::I32Const(c0))),
                Some(StructuredBlock::Instruction(WasmInstr::LocalSet(c))),
            ) => Some((*c0 as i64, *c)),
            _ => match &seq[i] {
                StructuredBlock::Loop { body, .. } if !in_loop => match body.first() {
                    Some(StructuredBlock::Instruction(WasmInstr::LocalGet(c)))
                        if *c >= params && !written.contains(c) =>
                    {
                        Some((0, *c))
                    }
                    _ => None,
                },
                _ => None,
            },
        };
        if let Some((c0, c)) = counter
            && let StructuredBlock::Loop { block_type, body } = &seq[i]
            // A loop that leaves a value holds the rest of the function. After
            // a block with ways out of its own that code would read as run
            // whichever was taken (aqua's `apply_upgrade` ends in
            // `NoActionActive` before it).
            && (matches!(block_type, BlockType::Empty)
                || seq[..i]
                    .iter()
                    .all(|b| matches!(b, StructuredBlock::Instruction(_))))
            && let Some(flat) = (matches!(block_type, BlockType::Empty))
                .then(|| unroll_fill(body, c0, c))
                .flatten()
                .or_else(|| unroll_fill_if_else(block_type, body, c0, c))
        {
            cov_mark::hit!(fill_loop_unrolled);
            n += 1;
            // Scan the spliced code too: the code after a fill can hold
            // the next one.
            let end = i + flat.len();
            let leaves = matches!(
                flat.last(),
                Some(StructuredBlock::Instruction(
                    WasmInstr::Br(_) | WasmInstr::Return
                ))
            );
            seq.splice(i..=i, flat);
            // The rest of the function, spliced in, always leaves: a trap
            // after it is dead, and an arm that ends in one reads as never
            // reaching what follows (issue #68).
            while leaves
                && matches!(
                    seq.get(end),
                    Some(
                        StructuredBlock::Instruction(WasmInstr::Unreachable)
                            | StructuredBlock::SafetyNetUnreachable
                    )
                )
            {
                cov_mark::hit!(dead_trap_after_spliced_rest_dropped);
                seq.remove(end);
            }
            continue;
        }
        match &mut seq[i] {
            StructuredBlock::Block { body, .. } => {
                n += unroll_fill_loops_in(body, params, written, in_loop)
            }
            StructuredBlock::Loop { body, .. } => {
                n += unroll_fill_loops_in(body, params, written, true)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                n += unroll_fill_loops_in(then_body, params, written, in_loop);
                n += unroll_fill_loops_in(else_body, params, written, in_loop);
            }
            _ => {}
        }
        written_locals(&seq[i..=i], written);
        i += 1;
    }
    n
}

/// Most passes [`unroll_flag_loops`] writes out.
const MAX_FLAG_PASSES: usize = 8;

/// The locals whose value is a constant at a point of the walk.
#[derive(Clone, Default)]
struct Constants {
    /// Written since the function started, at any point the walk may have
    /// come through.
    written: std::collections::HashSet<u32>,
    known: std::collections::HashMap<u32, i64>,
}

impl Constants {
    fn get(&self, l: u32, params: u32) -> Option<i64> {
        match self.known.get(&l) {
            Some(v) => Some(*v),
            // A local starts at zero.
            None => (l >= params && !self.written.contains(&l)).then_some(0),
        }
    }
    fn set(&mut self, l: u32, v: Option<i64>) {
        self.written.insert(l);
        match v {
            Some(v) => self.known.insert(l, v),
            None => self.known.remove(&l),
        };
    }
    fn forget_writes_of(&mut self, seq: &[StructuredBlock]) {
        let mut w = std::collections::HashSet::new();
        written_locals(seq, &mut w);
        for l in w {
            self.set(l, None);
        }
    }
}

/// Write out a loop that only moves locals and constants about and whose
/// exit test is a constant on every pass: rustc's fill of a one-element
/// `[Void; 1]` with its element (issue #66: the argument of aqua's calls to a
/// pool),
///
/// ```text
/// i64.const 2; local.set v            ;; the element, void at first
/// loop
///   local.get v; local.set out
///   local.get flag                    ;; 0, then 1
///   local.get x; local.set v; i32.const 1; local.set flag
///   i32.eqz; br_if 0
/// end
/// ```
///
/// The passes are run on the constants known before the loop (a local
/// nothing has written is `0`), and the loop becomes its body once per pass.
/// Refused when a pass's test is not known, or after [`MAX_FLAG_PASSES`].
///
/// Also a counted loop that stores what a call gives on each pass, up to
/// [`MAX_FLAG_PASSES`] of them: the encode of a short list of numbers (aqua's
/// `get_protocol_fees`),
///
/// ```text
/// i32.const 0; local.set c
/// loop
///   local.get c; i32.const 16; i32.ne
///   if  .. call encode; i64.store ..; local.get c; i32.const 8; i32.add; local.set c; br 1  end
/// end
/// ```
///
/// A copy loop has no call, and is known by its shape elsewhere.
/// `call_arity` gives a call's operands and results. Returns how many it
/// unrolled.
pub fn unroll_flag_loops(
    seq: &mut Vec<StructuredBlock>,
    params: u32,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> usize {
    unroll_flag_loops_in(seq, params, &mut Constants::default(), call_arity)
}

fn unroll_flag_loops_in(
    seq: &mut Vec<StructuredBlock>,
    params: u32,
    at: &mut Constants,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> usize {
    use StructuredBlock as SB;
    let mut n = 0;
    let mut i = 0;
    while i < seq.len() {
        if let SB::Loop {
            block_type: BlockType::Empty,
            body,
        } = &seq[i]
            && let Some(flat) = flag_loop_passes(body, params, at)
                .or_else(|| counted_call_passes(body, params, at, call_arity))
        {
            cov_mark::hit!(flag_loop_unrolled);
            n += 1;
            seq.splice(i..=i, flat);
            continue;
        }
        let constant = match i.checked_sub(1).map(|k| &seq[k]) {
            Some(SB::Instruction(WasmInstr::I32Const(v))) => Some(*v as i64),
            Some(SB::Instruction(WasmInstr::I64Const(v))) => Some(*v),
            _ => None,
        };
        match &mut seq[i] {
            SB::Instruction(WasmInstr::LocalSet(l) | WasmInstr::LocalTee(l)) => {
                at.set(*l, constant)
            }
            SB::Block { body, .. } => {
                n += unroll_flag_loops_in(body, params, &mut at.clone(), call_arity);
                at.forget_writes_of(body);
            }
            SB::Loop { body, .. } => {
                at.forget_writes_of(body);
                n += unroll_flag_loops_in(body, params, &mut at.clone(), call_arity);
            }
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                n += unroll_flag_loops_in(then_body, params, &mut at.clone(), call_arity);
                n += unroll_flag_loops_in(else_body, params, &mut at.clone(), call_arity);
                at.forget_writes_of(then_body);
                at.forget_writes_of(else_body);
            }
            _ => {}
        }
        i += 1;
    }
    n
}

/// Longest body [`counted_call_passes`] writes out again on each pass.
const MAX_COUNTED_BODY: usize = 32;

/// The passes of a counted loop with a call in it (see
/// [`unroll_flag_loops`]). The constants are followed through each pass; what
/// a call or a load gives is not one.
fn counted_call_passes(
    body: &[StructuredBlock],
    params: u32,
    before: &Constants,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let [
        test @ ..,
        SB::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body,
        },
    ] = body
    else {
        return None;
    };
    let [pass @ .., SB::Instruction(WasmInstr::Br(1))] = then_body.as_slice() else {
        return None;
    };
    let straight = |part: &[SB]| {
        part.iter().all(|b| {
            matches!(b, SB::Instruction(w)
                if !matches!(w, WasmInstr::Br(_) | WasmInstr::BrIf(_)
                    | WasmInstr::BrTable { .. } | WasmInstr::Return | WasmInstr::Unreachable))
        })
    };
    // Each pass stores what its one call gives: an encode.
    let calls = pass
        .iter()
        .filter(|b| matches!(b, SB::Instruction(WasmInstr::Call(_))))
        .count()
        == 1
        && pass.windows(2).any(|w| {
            matches!(
                w,
                [
                    SB::Instruction(WasmInstr::Call(_)),
                    SB::Instruction(WasmInstr::I64Store(_))
                ]
            )
        });
    if !else_body.is_empty()
        || !calls
        || pass.len() > MAX_COUNTED_BODY
        || !straight(test)
        || !straight(pass)
    {
        return None;
    }
    let mut at = before.clone();
    let mut run = |part: &[SB]| -> Option<Vec<Option<i64>>> {
        let mut stack: Vec<Option<i64>> = Vec::new();
        for b in part {
            let SB::Instruction(w) = b else {
                return None;
            };
            match w {
                WasmInstr::LocalGet(l) => stack.push(at.get(*l, params)),
                WasmInstr::LocalSet(l) => {
                    let v = stack.pop()?;
                    at.set(*l, v);
                }
                WasmInstr::LocalTee(l) => {
                    let v = *stack.last()?;
                    at.set(*l, v);
                }
                WasmInstr::I32Const(v) => stack.push(Some(*v as i64)),
                WasmInstr::I32Add | WasmInstr::I32Eq | WasmInstr::I32Ne => {
                    let (b, a) = (stack.pop()?, stack.pop()?);
                    stack.push(a.zip(b).map(|(a, b)| match w {
                        WasmInstr::I32Add => (a as i32).wrapping_add(b as i32) as i64,
                        WasmInstr::I32Eq => (a as i32 == b as i32) as i64,
                        _ => (a as i32 != b as i32) as i64,
                    }));
                }
                w => {
                    let (pops, pushes) = stack_effect(w, call_arity)?;
                    let left = stack.len().checked_sub(pops as usize)?;
                    stack.truncate(left);
                    stack.extend((0..pushes).map(|_| None));
                }
            }
        }
        Some(stack)
    };
    // The test is run before each pass and once more to leave: what it
    // writes (a `local.tee`, a store, a call) is kept, its result dropped.
    let mut out = Vec::new();
    for passes in 0..=MAX_FLAG_PASSES {
        let [Some(again)] = run(test)?[..] else {
            return None;
        };
        out.extend(test.iter().cloned());
        out.push(SB::Instruction(WasmInstr::Drop));
        if again == 0 {
            return (passes > 0).then_some(out);
        }
        if !run(pass)?.is_empty() {
            return None;
        }
        out.extend(pass.iter().cloned());
    }
    None
}

/// The passes of one loop (see [`unroll_flag_loops`]), its test dropped.
fn flag_loop_passes(
    body: &[StructuredBlock],
    params: u32,
    before: &Constants,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let (SB::Instruction(WasmInstr::BrIf(0)), moves) = body.split_last()? else {
        return None;
    };
    let mut at = before.clone();
    let mut out = Vec::new();
    for _ in 0..MAX_FLAG_PASSES {
        let mut stack: Vec<Option<i64>> = Vec::new();
        for b in moves {
            let SB::Instruction(w) = b else {
                return None;
            };
            match w {
                WasmInstr::LocalGet(l) => stack.push(at.get(*l, params)),
                WasmInstr::LocalSet(l) => {
                    let v = stack.pop()?;
                    at.set(*l, v);
                }
                WasmInstr::LocalTee(l) => {
                    let v = *stack.last()?;
                    at.set(*l, v);
                }
                WasmInstr::I32Const(v) => stack.push(Some(*v as i64)),
                WasmInstr::I64Const(v) => stack.push(Some(*v)),
                WasmInstr::I32Eqz | WasmInstr::I64Eqz => {
                    let v = stack.pop()?;
                    stack.push(v.map(|v| (v == 0) as i64));
                }
                _ => return None,
            }
        }
        let [Some(again)] = stack.as_slice() else {
            return None;
        };
        out.extend(moves.iter().cloned());
        out.push(SB::Instruction(WasmInstr::Drop));
        if *again == 0 {
            return Some(out);
        }
    }
    None
}

/// The straight-line form of one fill loop's body (see [`unroll_fill_loops`]).
fn unroll_fill(body: &[StructuredBlock], c0: i64, c: u32) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock::Instruction as I;
    use WasmInstr as W;
    let [
        StructuredBlock::Block {
            block_type,
            body: inner,
        },
        fill @ ..,
        I(W::Br(0)),
    ] = body
    else {
        return None;
    };
    if !matches!(block_type, BlockType::Empty) {
        return None;
    }
    let [
        I(W::LocalGet(g)),
        I(W::I32Const(limit)),
        I(W::I32Ne),
        I(W::BrIf(0)),
        rest @ ..,
    ] = inner.as_slice()
    else {
        return None;
    };
    let [
        I(W::LocalGet(b)),
        I(W::I32Const(off)),
        I(W::I32Add),
        I(W::LocalGet(g1)),
        I(W::I32Add),
        I(W::I64Const(k)),
        I(W::I64Store(o)),
        I(W::LocalGet(g2)),
        I(W::I32Const(step)),
        I(W::I32Add),
        I(W::LocalSet(g3)),
    ] = fill
    else {
        return None;
    };
    if [*g, *g1, *g2, *g3].iter().any(|l| *l != c) || *b == c {
        return None;
    }
    let (limit, step) = (*limit as i64, *step as i64);
    if step <= 0
        || limit < c0
        || (limit - c0) % step != 0
        || (limit - c0) / step > MAX_FILL_ITERATIONS
    {
        return None;
    }
    // REST runs once and leaves: it may not fall through into the fill.
    if !matches!(
        rest.last(),
        Some(I(W::Br(_) | W::Return | W::Unreachable) | StructuredBlock::SafetyNetUnreachable)
    ) {
        return None;
    }
    // Only when REST reuses the counter to carry a value out (xycloans's
    // `borrow_erc` keeps the result code in it): a loop model that runs the
    // body once leaves the counter's first value there, and the result read
    // after the loop is that stale value. Elsewhere the loop models already read REST, and
    // the code they recover from it is kept as it is.
    fn writes_local(seq: &[StructuredBlock], l: u32) -> bool {
        seq.iter().any(|blk| match blk {
            I(W::LocalSet(x) | W::LocalTee(x)) => *x == l,
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                writes_local(body, l)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => writes_local(then_body, l) || writes_local(else_body, l),
            _ => false,
        })
    }
    // ...and carries it to a join after the loop: REST leaves by a branch,
    // not by returning (a `return` leaves nothing behind to read it).
    if !writes_local(rest, c) || !matches!(rest.last(), Some(I(W::Br(_)))) {
        return None;
    }
    // Branches out of REST past the block and the loop lose those two
    // labels; one to either of them is refused.
    fn lift_out(seq: &[StructuredBlock], depth: u32) -> Option<Vec<StructuredBlock>> {
        let k2 = |k: u32| -> Option<u32> {
            if k < depth {
                Some(k)
            } else if k < depth + 2 {
                None
            } else {
                Some(k - 2)
            }
        };
        seq.iter()
            .map(|blk| {
                Some(match blk {
                    I(W::Br(k)) => I(W::Br(k2(*k)?)),
                    I(W::BrIf(k)) => I(W::BrIf(k2(*k)?)),
                    I(W::BrTable { targets, default }) => I(W::BrTable {
                        targets: targets.iter().map(|k| k2(*k)).collect::<Option<_>>()?,
                        default: k2(*default)?,
                    }),
                    StructuredBlock::Block { block_type, body } => StructuredBlock::Block {
                        block_type: block_type.clone(),
                        body: lift_out(body, depth + 1)?,
                    },
                    StructuredBlock::Loop { block_type, body } => StructuredBlock::Loop {
                        block_type: block_type.clone(),
                        body: lift_out(body, depth + 1)?,
                    },
                    StructuredBlock::IfElse {
                        block_type,
                        then_body,
                        else_body,
                    } => StructuredBlock::IfElse {
                        block_type: block_type.clone(),
                        then_body: lift_out(then_body, depth + 1)?,
                        else_body: lift_out(else_body, depth + 1)?,
                    },
                    other => other.clone(),
                })
            })
            .collect()
    }
    let rest = lift_out(rest, 0)?;
    let mut flat = Vec::new();
    let mut j = c0;
    while j < limit {
        flat.extend([
            I(W::LocalGet(*b)),
            I(W::I32Const(off.wrapping_add(j as i32))),
            I(W::I32Add),
            I(W::I64Const(*k)),
            I(W::I64Store(*o)),
        ]);
        j += step;
    }
    flat.extend([I(W::I32Const(limit as i32)), I(W::LocalSet(c))]);
    flat.extend(rest);
    Some(flat)
}

/// The fill store and counter step of a fill loop, `buf[c] = K; c += step`:
/// `(b, off, K, o, step)` (see [`unroll_fill_loops`]).
fn fill_step(fill: &[StructuredBlock], c: u32) -> Option<(u32, i32, i64, u32, i32)> {
    use StructuredBlock::Instruction as I;
    use WasmInstr as W;
    // `buf` may be the frame's base itself, added to the counter in either
    // order.
    if let [
        I(W::LocalGet(x)),
        I(W::LocalGet(y)),
        I(W::I32Add),
        I(W::I64Const(k)),
        I(W::I64Store(o)),
        I(W::LocalGet(g2)),
        I(W::I32Const(step)),
        I(W::I32Add),
        I(W::LocalSet(g3)),
    ] = fill
    {
        let (b, g1) = if *y == c { (x, y) } else { (y, x) };
        return ([*g1, *g2, *g3].iter().all(|l| *l == c) && *b != c)
            .then_some((*b, 0, *k, *o, *step));
    }
    let [
        I(W::LocalGet(b)),
        I(W::I32Const(off)),
        I(W::I32Add),
        I(W::LocalGet(g1)),
        I(W::I32Add),
        I(W::I64Const(k)),
        I(W::I64Store(o)),
        I(W::LocalGet(g2)),
        I(W::I32Const(step)),
        I(W::I32Add),
        I(W::LocalSet(g3)),
    ] = fill
    else {
        return None;
    };
    if [*g1, *g2, *g3].iter().any(|l| *l != c) || *b == c {
        return None;
    }
    Some((*b, *off, *k, *o, *step))
}

/// The other rotation rustc emits for a `[CONST; N]` fill whose following
/// code sits in the loop's exit arm (issue #239: the Soroswap router's
/// `[Val; 2]` arguments of `create_pair`):
///
/// ```text
/// i32.const C0; local.set c
/// loop
///   local.get c; i32.const L; i32.eq
///   if
///     REST                                        ;; runs once, with c == L
///   else
///     local.get b; i32.const off; i32.add; local.get c; i32.add
///     i64.const K; i64.store o                    ;; buf[c] = K
///     local.get c; i32.const step; i32.add; local.set c
///     br 1                                        ;; next fill
///   end
/// end
/// ```
///
/// REST falling off its end leaves the `if` and then the loop (nothing
/// branches back), so it becomes a block: the stores, `c = L`, then
/// `block { REST }`, with REST's branches to the `if` kept on that block and
/// its branches past the loop moved in by one. Refused when REST branches to
/// the loop head, or when the trip count is not exact. A loop that leaves a
/// value (the encoded vector, issue #66: aqua's `get_protocol_fees`) is REST
/// itself where nothing branches to its end. The loop models lift
/// the body once with the counter's entry value, which folds the exit test
/// to the fill arm and loses REST.
///
/// rustc may leave a trap after the `if`, which neither arm reaches by
/// falling through unless REST does (issue #68: a `vec![&env, a, b]` at
/// `opt-level = "z"`, the store and the event after it in REST). REST
/// falling off its end, or branching to the `if`, traps as it did: the
/// trap stays after it. Where nothing branches to REST's end it is written
/// with no block of its own, and where it also always leaves (a `return`,
/// a branch out) the trap is dead and is dropped: the walk reads an arm
/// that ends in a trap as never reaching what follows it, and one that
/// ends in the function's `return` as returning.
fn unroll_fill_if_else(
    loop_type: &BlockType,
    body: &[StructuredBlock],
    c0: i64,
    c: u32,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock::Instruction as I;
    use WasmInstr as W;
    let (body, trap_after) = match body {
        [
            head @ ..,
            trap @ (I(W::Unreachable) | StructuredBlock::SafetyNetUnreachable),
        ] if matches!(loop_type, BlockType::Empty) => (head, Some(trap.clone())),
        _ => (body, None),
    };
    let [
        I(W::LocalGet(g)),
        I(W::I32Const(limit)),
        I(W::I32Eq),
        StructuredBlock::IfElse {
            block_type,
            then_body: rest,
            else_body,
        },
    ] = body
    else {
        return None;
    };
    let same = match (loop_type, block_type) {
        (BlockType::Empty, BlockType::Empty) => true,
        (BlockType::Value(a), BlockType::Value(b)) => a == b,
        _ => false,
    };
    if *g != c || !same {
        return None;
    }
    let [fill @ .., I(W::Br(1))] = else_body.as_slice() else {
        return None;
    };
    let (b, off, k, o, step) = fill_step(fill, c)?;
    let (limit, step) = (*limit as i64, step as i64);
    if step <= 0
        || limit < c0
        || (limit - c0) % step != 0
        || (limit - c0) / step > MAX_FILL_ITERATIONS
    {
        return None;
    }
    // Branches out of REST: to the `if` stay on the new block, to the loop
    // are refused, past it lose the loop's label.
    fn retarget(seq: &[StructuredBlock], depth: u32) -> Option<Vec<StructuredBlock>> {
        let k2 = |k: u32| -> Option<u32> {
            if k <= depth {
                Some(k)
            } else if k == depth + 1 {
                None
            } else {
                Some(k - 1)
            }
        };
        seq.iter()
            .map(|blk| {
                Some(match blk {
                    I(W::Br(k)) => I(W::Br(k2(*k)?)),
                    I(W::BrIf(k)) => I(W::BrIf(k2(*k)?)),
                    I(W::BrTable { targets, default }) => I(W::BrTable {
                        targets: targets.iter().map(|k| k2(*k)).collect::<Option<_>>()?,
                        default: k2(*default)?,
                    }),
                    StructuredBlock::Block { block_type, body } => StructuredBlock::Block {
                        block_type: block_type.clone(),
                        body: retarget(body, depth + 1)?,
                    },
                    StructuredBlock::Loop { block_type, body } => StructuredBlock::Loop {
                        block_type: block_type.clone(),
                        body: retarget(body, depth + 1)?,
                    },
                    StructuredBlock::IfElse {
                        block_type,
                        then_body,
                        else_body,
                    } => StructuredBlock::IfElse {
                        block_type: block_type.clone(),
                        then_body: retarget(then_body, depth + 1)?,
                        else_body: retarget(else_body, depth + 1)?,
                    },
                    other => other.clone(),
                })
            })
            .collect()
    }
    let rest = retarget(rest, 0)?;
    cov_mark::hit!(fill_loop_if_else_unrolled);
    let mut flat = Vec::new();
    let mut j = c0;
    while j < limit {
        flat.extend([
            I(W::LocalGet(b)),
            I(W::I32Const(off.wrapping_add(j as i32))),
            I(W::I32Add),
            I(W::I64Const(k)),
            I(W::I64Store(o)),
        ]);
        j += step;
    }
    flat.extend([I(W::I32Const(limit as i32)), I(W::LocalSet(c))]);
    let leaves = |seq: &[StructuredBlock]| {
        matches!(
            seq.last(),
            Some(I(W::Br(_) | W::Return | W::Unreachable) | StructuredBlock::SafetyNetUnreachable)
        )
    };
    match (unshift_branches(&rest, 0), trap_after) {
        (Some(rest), None) if matches!(loop_type, BlockType::Value(_)) => {
            cov_mark::hit!(value_fill_loop_unrolled);
            flat.extend(rest);
        }
        // Nothing branches to REST's end, so REST needs no block of its
        // own, and where it always leaves the trap after it is dead. The
        // walk reads an arm that ends in `return` or in a branch out; it
        // reads one that ends in a trap as never joining what follows.
        (Some(rest), Some(trap)) => {
            cov_mark::hit!(fill_loop_before_a_trap_unrolled);
            let leaves = leaves(&rest);
            flat.extend(rest);
            if leaves {
                cov_mark::hit!(dead_trap_after_a_fill_dropped);
            } else {
                flat.push(trap);
            }
        }
        (_, trap_after) => {
            flat.push(StructuredBlock::Block {
                block_type: loop_type.clone(),
                body: rest,
            });
            if let Some(trap) = trap_after {
                cov_mark::hit!(fill_loop_before_a_trap_unrolled);
                flat.push(trap);
            }
        }
    }
    Some(flat)
}

/// How a straight-line run ends.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    /// Falls through / jumps to another node.
    Goto(usize),
    /// `br_if`/`if`: pops a condition; non-zero → `taken`, zero → `fall`.
    Cond { taken: usize, fall: usize },
    /// `br_table` (analysis only).
    Multi(Vec<usize>),
    /// A loop kept whole, with the labels it can leave to (analysis only).
    Opaque(Vec<usize>),
    /// `return`, or the end of the function body.
    Return,
    /// Falls out of the region being rewritten.
    Exit,
    /// `unreachable` (or a safety-net trap).
    Trap,
    /// An outer label a rewritten region may not branch to.
    Refuse,
    /// A branch out of the region to the outer label `k` labels above the
    /// region's own position (see [`rewrite_loop_block`]).
    Jump(u32),
}

impl Term {
    fn succs(&self) -> Vec<usize> {
        match self {
            Term::Goto(s) => vec![*s],
            Term::Cond { taken, fall } => vec![*taken, *fall],
            Term::Multi(v) | Term::Opaque(v) => v.clone(),
            Term::Return | Term::Exit | Term::Trap | Term::Refuse | Term::Jump(_) => Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
struct Node {
    instrs: Vec<StructuredBlock>,
    term: Term,
}

/// Why a region rewrite refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    BrTable,
    ValueBlock,
    EscapingLoop,
    OuterJoin,
    CopyBudget,
}

/// A label on the builder's stack: the node a branch to it reaches, and the
/// `block` it belongs to (`None` for the function end, an `if` or a loop).
#[derive(Clone, Copy)]
struct Label {
    node: usize,
    block: Option<*const StructuredBlock>,
}

/// A multi-level branch found while building.
#[derive(Clone, Copy)]
struct Far {
    target: Label,
}

struct Builder {
    nodes: Vec<Node>,
    /// Analysis mode tolerates everything (it only feeds the must-trap and
    /// label maps); exact mode refuses what it cannot rewrite.
    analysis: bool,
    far: Vec<Far>,
    /// A local no code reads, for the selector of a `br_table` exact mode
    /// writes as a chain of tests (`None`: refuse a `br_table`).
    selector: Option<u32>,
    /// A `br_table` saved its selector to `selector`.
    selector_used: bool,
}

impl Builder {
    fn push(&mut self, instrs: Vec<StructuredBlock>, term: Term) -> usize {
        self.nodes.push(Node { instrs, term });
        self.nodes.len() - 1
    }

    /// Build the nodes for `seq`, continuing at node `next` when it falls off
    /// its end. `labels[labels.len() - 1 - k]` is what a `br k` reaches.
    /// Returns the entry node of `seq`. Nodes are created successors-first,
    /// so ascending index order is a reverse topological order.
    fn build(
        &mut self,
        seq: &[StructuredBlock],
        next: usize,
        labels: &mut Vec<Label>,
    ) -> Result<usize, Refusal> {
        // Walk backwards, so every successor exists before its predecessor.
        let mut instrs: Vec<StructuredBlock> = Vec::new();
        let mut term = Term::Goto(next);
        let at = |labels: &Vec<Label>, k: u32| -> Label { labels[labels.len() - 1 - k as usize] };
        for item in seq.iter().rev() {
            match item {
                StructuredBlock::Instruction(WasmInstr::Return) => {
                    // Whatever followed is dead.
                    instrs = vec![item.clone()];
                    term = Term::Return;
                }
                StructuredBlock::Instruction(WasmInstr::Unreachable)
                | StructuredBlock::SafetyNetUnreachable => {
                    instrs = vec![item.clone()];
                    term = Term::Trap;
                }
                StructuredBlock::Instruction(WasmInstr::Br(k)) => {
                    let target = at(labels, *k);
                    if *k >= 1 {
                        self.far.push(Far { target });
                    }
                    instrs = Vec::new();
                    term = Term::Goto(target.node);
                }
                StructuredBlock::Instruction(WasmInstr::BrIf(k)) => {
                    let target = at(labels, *k);
                    if *k >= 1 {
                        self.far.push(Far { target });
                    }
                    instrs.reverse();
                    let fall = self.push(std::mem::take(&mut instrs), term);
                    term = Term::Cond {
                        taken: target.node,
                        fall,
                    };
                }
                StructuredBlock::Instruction(WasmInstr::BrTable { targets, default })
                    if !self.analysis =>
                {
                    // As the tests it makes: the selector is saved to a local
                    // of its own, then `if s == 0 { br t0 } else if s == 1 {
                    // br t1 } .. else { br default }` (issue #140).
                    let Some(s) = self.selector else {
                        return Err(Refusal::BrTable);
                    };
                    self.selector_used = true;
                    for k in targets.iter().chain(std::iter::once(default)) {
                        if *k >= 1 {
                            self.far.push(Far {
                                target: at(labels, *k),
                            });
                        }
                    }
                    let mut fall = at(labels, *default).node;
                    for (i, k) in targets.iter().enumerate().rev() {
                        let test = vec![
                            StructuredBlock::Instruction(WasmInstr::LocalGet(s)),
                            StructuredBlock::Instruction(WasmInstr::I32Const(i as i32)),
                            StructuredBlock::Instruction(WasmInstr::I32Eq),
                        ];
                        fall = self.push(
                            test,
                            Term::Cond {
                                taken: at(labels, *k).node,
                                fall,
                            },
                        );
                    }
                    instrs = vec![StructuredBlock::Instruction(WasmInstr::LocalSet(s))];
                    term = Term::Goto(fall);
                }
                StructuredBlock::Instruction(WasmInstr::BrTable { targets, default }) => {
                    instrs = Vec::new();
                    term = Term::Multi(
                        targets
                            .iter()
                            .chain(std::iter::once(default))
                            .map(|k| at(labels, *k).node)
                            .collect(),
                    );
                }
                StructuredBlock::Instruction(_) => instrs.push(item.clone()),
                // rustc's counted copy, `block { loop }` (issue #73): it
                // only copies memory and leaves only to the end of its
                // block, so it is one instruction, like a loop that does
                // not leave at all.
                StructuredBlock::Block {
                    block_type: BlockType::Empty,
                    body,
                } if is_counted_copy(body) => {
                    cov_mark::hit!(block_loop_kept_whole);
                    instrs.push(item.clone());
                }
                StructuredBlock::Block { block_type, body } => {
                    if !self.analysis && !matches!(block_type, BlockType::Empty) {
                        return Err(Refusal::ValueBlock);
                    }
                    instrs.reverse();
                    let after = self.push(std::mem::take(&mut instrs), term);
                    labels.push(Label {
                        node: after,
                        block: Some(item),
                    });
                    let entry = self.build(body, after, labels);
                    labels.pop();
                    term = Term::Goto(entry?);
                }
                StructuredBlock::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => {
                    if !self.analysis && !matches!(block_type, BlockType::Empty) {
                        return Err(Refusal::ValueBlock);
                    }
                    instrs.reverse();
                    let after = self.push(std::mem::take(&mut instrs), term);
                    labels.push(Label {
                        node: after,
                        block: None,
                    });
                    let taken = self.build(then_body, after, labels);
                    let fall = self.build(else_body, after, labels);
                    labels.pop();
                    term = Term::Cond {
                        taken: taken?,
                        fall: fall?,
                    };
                }
                StructuredBlock::Loop { body, .. } => {
                    // A loop is kept whole, as an opaque instruction. That is
                    // exact only when nothing inside it leaves it by branch.
                    let mut escapes = Vec::new();
                    loop_escapes(body, 0, &mut escapes);
                    if escapes.is_empty() {
                        instrs.push(item.clone());
                    } else if !self.analysis
                        && let Some(wrapped) = single_exit_loop(item)
                    {
                        // Every branch out of the loop goes to the same
                        // node, and it never falls off its end: the loop is
                        // one node whose only successor is that target, kept
                        // as `block { loop }` with those branches retargeted
                        // to the new block (see `EXACT_LOOP`). Whatever
                        // followed it in this sequence is dead.
                        let targets: Vec<usize> = escapes
                            .iter()
                            .map(|j| labels[labels.len() - 1 - *j as usize].node)
                            .collect();
                        if targets.iter().any(|t| *t != targets[0]) {
                            return Err(Refusal::EscapingLoop);
                        }
                        instrs = vec![wrapped];
                        term = Term::Goto(targets[0]);
                    } else if self.analysis {
                        instrs.reverse();
                        let after = self.push(std::mem::take(&mut instrs), term);
                        let mut succs = vec![after];
                        succs.extend(
                            escapes
                                .iter()
                                .map(|j| labels[labels.len() - 1 - *j as usize].node),
                        );
                        instrs = vec![item.clone()];
                        term = Term::Opaque(succs);
                        let id = self.push(std::mem::take(&mut instrs), term);
                        term = Term::Goto(id);
                    } else {
                        return Err(Refusal::EscapingLoop);
                    }
                }
            }
        }
        instrs.reverse();
        Ok(self.push(instrs, term))
    }
}

/// `loop` as `block (EXACT_LOOP) { loop }`, every branch out of the loop
/// retargeted to the new block, when the loop body cannot fall off its end
/// (its last item is `br 0`). `None` otherwise, or for a `br_table` leaving
/// the loop.
fn single_exit_loop(item: &StructuredBlock) -> Option<StructuredBlock> {
    let StructuredBlock::Loop { block_type, body } = item else {
        return None;
    };
    if !matches!(block_type, BlockType::Empty)
        || !matches!(
            body.last(),
            Some(StructuredBlock::Instruction(WasmInstr::Br(0)))
        )
    {
        return None;
    }
    fn retarget(seq: &[StructuredBlock], depth: u32) -> Option<Vec<StructuredBlock>> {
        seq.iter()
            .map(|b| {
                Some(match b {
                    StructuredBlock::Instruction(WasmInstr::Br(k)) if *k > depth => {
                        StructuredBlock::Instruction(WasmInstr::Br(depth + 1))
                    }
                    StructuredBlock::Instruction(WasmInstr::BrIf(k)) if *k > depth => {
                        StructuredBlock::Instruction(WasmInstr::BrIf(depth + 1))
                    }
                    StructuredBlock::Instruction(WasmInstr::BrTable { targets, default })
                        if targets
                            .iter()
                            .chain(std::iter::once(default))
                            .any(|k| *k > depth) =>
                    {
                        return None;
                    }
                    StructuredBlock::Block { block_type, body } => StructuredBlock::Block {
                        block_type: block_type.clone(),
                        body: retarget(body, depth + 1)?,
                    },
                    StructuredBlock::Loop { block_type, body } => StructuredBlock::Loop {
                        block_type: block_type.clone(),
                        body: retarget(body, depth + 1)?,
                    },
                    StructuredBlock::IfElse {
                        block_type,
                        then_body,
                        else_body,
                    } => StructuredBlock::IfElse {
                        block_type: block_type.clone(),
                        then_body: retarget(then_body, depth + 1)?,
                        else_body: retarget(else_body, depth + 1)?,
                    },
                    other => other.clone(),
                })
            })
            .collect()
    }
    Some(StructuredBlock::Block {
        block_type: EXACT_LOOP,
        body: vec![StructuredBlock::Loop {
            block_type: block_type.clone(),
            body: retarget(body, 0)?,
        }],
    })
}

/// `block { loop }` that is rustc's counted copy, and nothing else:
///
/// ```text
/// block
///   loop
///     local.get c; i32.const L; i32.eq; br_if 1   ;; the only exit
///     S                                           ;; loads and stores only
///     local.get c; i32.const step; i32.add; local.set c
///     br 0
///   end
/// end
/// ```
///
/// `S` has no control flow, calls or local writes, so the loop leaves only
/// to the end of the block and its only effects are the memory it copies.
/// A loop that calls the host, or that branches, stays on the exact path.
fn is_counted_copy(block_body: &[StructuredBlock]) -> bool {
    counted_copy_counter(block_body).is_some()
}

/// The counter local of a counted copy ([`is_counted_copy`]).
pub(super) fn counted_copy_counter(block_body: &[StructuredBlock]) -> Option<u32> {
    use StructuredBlock::Instruction as I;
    use WasmInstr as W;
    let [StructuredBlock::Loop { body, .. }] = block_body else {
        return None;
    };
    let [
        I(W::LocalGet(c)),
        I(W::I32Const(_)),
        I(W::I32Eq),
        I(W::BrIf(1)),
        straight @ ..,
        I(W::LocalGet(c2)),
        I(W::I32Const(step)),
        I(W::I32Add),
        I(W::LocalSet(c3)),
        I(W::Br(0)),
    ] = body.as_slice()
    else {
        return None;
    };
    if c != c2 || c != c3 || *step <= 0 {
        return None;
    }
    let mut loads = false;
    let mut stores = false;
    for blk in straight {
        let I(ins) = blk else {
            return None;
        };
        match ins {
            W::LocalGet(_) | W::I32Const(_) | W::I32Add => {}
            W::I64Load(_) | W::I32Load(_) => loads = true,
            W::I64Store(_) | W::I32Store(_) => stores = true,
            _ => return None,
        }
    }
    (loads && stores).then_some(*c)
}

/// Outer labels (0 = innermost outside the loop) that a branch inside a loop
/// body leaves to. `depth` counts labels between the branch and the loop's own
/// label (which is depth 0 at the loop body's top level).
fn loop_escapes(body: &[StructuredBlock], depth: u32, out: &mut Vec<u32>) {
    fn note(k: u32, depth: u32, out: &mut Vec<u32>) {
        if k > depth {
            let j = k - depth - 1;
            if !out.contains(&j) {
                out.push(j);
            }
        }
    }
    for b in body {
        match b {
            StructuredBlock::Instruction(WasmInstr::Br(k) | WasmInstr::BrIf(k)) => {
                note(*k, depth, out)
            }
            StructuredBlock::Instruction(WasmInstr::BrTable { targets, default }) => {
                for k in targets.iter().chain(std::iter::once(default)) {
                    note(*k, depth, out);
                }
            }
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                loop_escapes(body, depth + 1, out)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                loop_escapes(then_body, depth + 1, out);
                loop_escapes(else_body, depth + 1, out);
            }
            _ => {}
        }
    }
}

/// How many branch instructions in a loop body leave the loop (a
/// `br_table` with any target outside counts once).
pub fn loop_exit_branches(body: &[StructuredBlock]) -> usize {
    fn count(body: &[StructuredBlock], depth: u32) -> usize {
        body.iter()
            .map(|b| match b {
                StructuredBlock::Instruction(WasmInstr::Br(k) | WasmInstr::BrIf(k)) => {
                    usize::from(*k > depth)
                }
                StructuredBlock::Instruction(WasmInstr::BrTable { targets, default }) => {
                    usize::from(
                        targets
                            .iter()
                            .chain(std::iter::once(default))
                            .any(|k| *k > depth),
                    )
                }
                StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                    count(body, depth + 1)
                }
                StructuredBlock::IfElse {
                    then_body,
                    else_body,
                    ..
                } => count(then_body, depth + 1) + count(else_body, depth + 1),
                _ => 0,
            })
            .sum()
    }
    count(body, 0)
}

/// True when a branch nested in one of `seq`'s `block`s, `if`s or loops
/// leaves to `seq`'s own end (its label 0), skipping what follows it in
/// `seq`. A branch at `seq`'s top level does not count.
pub fn nested_branch_reaches_end(seq: &[StructuredBlock]) -> bool {
    let reaches = |body: &[StructuredBlock]| {
        let mut out = Vec::new();
        loop_escapes(body, 0, &mut out);
        out.contains(&0)
    };
    seq.iter().any(|b| match b {
        StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => reaches(body),
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => reaches(then_body) || reaches(else_body),
        _ => false,
    })
}

/// `must_trap[i]`: every path from node `i` ends in a trap.
fn must_trap(nodes: &[Node]) -> Vec<bool> {
    let mut mt = vec![false; nodes.len()];
    for i in 0..nodes.len() {
        mt[i] = match &nodes[i].term {
            Term::Trap => true,
            Term::Return | Term::Exit | Term::Refuse | Term::Opaque(_) | Term::Jump(_) => false,
            t => t.succs().iter().all(|&s| mt[s]),
        };
    }
    mt
}

/// The straight-line instructions from `node` to the trap that ends them, if
/// that is all there is (no branch on the way).
fn trap_tail(nodes: &[Node], mut node: usize) -> Option<Vec<StructuredBlock>> {
    let mut out = Vec::new();
    loop {
        out.extend(nodes[node].instrs.iter().cloned());
        match nodes[node].term {
            Term::Goto(s) => node = s,
            Term::Trap => return Some(out),
            _ => return None,
        }
    }
}

/// Emit the branch-free tree for the nodes reachable from `entry`, as
/// described in the module docs.
fn emit_tree(nodes: &[Node], entry: usize) -> Result<Vec<StructuredBlock>, Refusal> {
    let n = nodes.len();
    let mt = must_trap(nodes);
    if (0..n).any(|i| {
        nodes[i]
            .term
            .succs()
            .iter()
            .any(|&s| nodes[s].term == Term::Refuse)
    }) {
        // Only reachable nodes matter, but an unreachable predecessor of a
        // refused label is rare enough to refuse on as well.
        return Err(Refusal::OuterJoin);
    }

    // Post-dominator sets over the graph with every edge into a must-trap
    // node removed (a guard's trap arm is not a path the join waits for).
    const EXIT: usize = usize::MAX;
    let mut pdom: Vec<Option<Vec<bool>>> = vec![None; n];
    for i in 0..n {
        if mt[i] {
            continue;
        }
        let live: Vec<usize> = nodes[i]
            .term
            .succs()
            .into_iter()
            .filter(|&s| !mt[s])
            .collect();
        let mut set = if live.is_empty() {
            vec![false; n]
        } else {
            let mut acc = pdom[live[0]].clone().expect("live successor has pdom");
            for &s in &live[1..] {
                let other = pdom[s].as_ref().expect("live successor has pdom");
                for (a, o) in acc.iter_mut().zip(other) {
                    *a &= *o;
                }
            }
            acc
        };
        set[i] = true;
        pdom[i] = Some(set);
    }
    let sizes: Vec<usize> = pdom
        .iter()
        .map(|s| s.as_ref().map_or(0, |s| s.iter().filter(|x| **x).count()))
        .collect();
    // Immediate post-dominator: the strict post-dominator with the largest
    // post-dominator set (they form a chain).
    let ipdom = |i: usize| -> usize {
        let Some(set) = &pdom[i] else { return EXIT };
        let mut best = EXIT;
        for (j, &in_set) in set.iter().enumerate() {
            if j != i && in_set && (best == EXIT || sizes[j] > sizes[best]) {
                best = j;
            }
        }
        best
    };

    let original: usize = nodes.iter().map(|nd| nd.instrs.len()).sum();
    let mut budget = original.saturating_mul(4).max(256);
    fn emit(
        nodes: &[Node],
        ipdom: &dyn Fn(usize) -> usize,
        mut at: usize,
        stop: usize,
        budget: &mut usize,
        nest: u32,
    ) -> Result<Vec<StructuredBlock>, Refusal> {
        let mut out = Vec::new();
        loop {
            if at == stop {
                return Ok(out);
            }
            let node = &nodes[at];
            *budget = budget
                .checked_sub(node.instrs.len() + 1)
                .ok_or(Refusal::CopyBudget)?;
            out.extend(node.instrs.iter().cloned());
            match &node.term {
                Term::Return | Term::Trap | Term::Exit => return Ok(out),
                // Each `if` the tree opens is one more label to cross.
                Term::Jump(k) => {
                    out.push(StructuredBlock::Instruction(WasmInstr::Br(k + nest)));
                    return Ok(out);
                }
                Term::Goto(s) => at = *s,
                Term::Cond { taken, fall } => {
                    let join = ipdom(at);
                    let then_body = emit(nodes, ipdom, *taken, join, budget, nest + 1)?;
                    let else_body = emit(nodes, ipdom, *fall, join, budget, nest + 1)?;
                    out.push(StructuredBlock::IfElse {
                        block_type: EXACT_IF,
                        then_body,
                        else_body,
                    });
                    if join == usize::MAX {
                        return Ok(out);
                    }
                    at = join;
                }
                Term::Multi(_) | Term::Opaque(_) | Term::Refuse => {
                    unreachable!("exact mode never builds these")
                }
            }
        }
    }
    emit(nodes, &ipdom, entry, EXIT, &mut budget, 0)
}

/// What an outer label means inside a region being rewritten.
#[derive(Clone)]
enum Outer {
    /// Its continuation only traps; a branch to it runs this tail.
    Trap(Vec<StructuredBlock>),
    /// A real join outside the region.
    Refuse,
    /// Left by a branch: `br k` from the region's own position, where the
    /// region's body takes the place of its `block`.
    Jump(u32),
}

/// Rewrite one region (a `block`'s body) into a branch-free tree. `outer`
/// describes the labels outside the region, outermost first.
fn rewrite_region(
    body: &[StructuredBlock],
    outer: &[Outer],
) -> Result<Vec<StructuredBlock>, Refusal> {
    rewrite_region_with_selector(body, outer, None).map(|(tree, _)| tree)
}

/// [`rewrite_region`], writing a `br_table` as a chain of tests on
/// `selector` when there is one. Also says whether it did.
fn rewrite_region_with_selector(
    body: &[StructuredBlock],
    outer: &[Outer],
    selector: Option<u32>,
) -> Result<(Vec<StructuredBlock>, bool), Refusal> {
    let mut b = Builder {
        nodes: Vec::new(),
        analysis: false,
        far: Vec::new(),
        selector,
        selector_used: false,
    };
    let mut labels: Vec<Label> = outer
        .iter()
        .map(|o| {
            let node = match o {
                Outer::Trap(tail) => b.push(tail.clone(), Term::Trap),
                Outer::Refuse => b.push(Vec::new(), Term::Refuse),
                Outer::Jump(k) => b.push(Vec::new(), Term::Jump(*k)),
            };
            Label { node, block: None }
        })
        .collect();
    let exit = b.push(Vec::new(), Term::Exit);
    labels.push(Label {
        node: exit,
        block: None,
    });
    let entry = b.build(body, exit, &mut labels)?;
    Ok((emit_tree(&b.nodes, entry)?, b.selector_used))
}

/// Rewrite a plain `block` in a loop body that a branch leaves into an exact
/// branch-free tree to put in its place (issue #139). The loop lifter maps
/// a branch by how many labels it crosses to the loop header: inside a
/// `block` that count is off by one, so a `continue` read as a `break`.
/// `arm_depth` is the number of `if` arms between the block and the loop
/// header. In the tree, the loop header is `br arm_depth` (plus the `if`s
/// the tree opens) and a label past the loop one more for each step out; a
/// branch to an enclosing arm's end refuses.
///
/// A `br_table` in the block becomes a chain of tests on `selector`, a local
/// no code reads; the `bool` says the tree uses it.
pub fn rewrite_loop_block(
    body: &[StructuredBlock],
    arm_depth: u32,
    selector: Option<u32>,
) -> Result<(Vec<StructuredBlock>, bool), Refusal> {
    // As many labels past the loop as the block's branches name (PR #141
    // review: a fixed count let a farther branch index past the stack).
    let mut escapes = Vec::new();
    loop_escapes(body, 0, &mut escapes);
    let past_loop = escapes
        .iter()
        .max()
        .map_or(0, |&j| j.saturating_sub(arm_depth));
    let mut outer: Vec<Outer> = (0..past_loop)
        .rev()
        .map(|j| Outer::Jump(arm_depth + 1 + j))
        .collect();
    outer.push(Outer::Jump(arm_depth));
    outer.extend((0..arm_depth).map(|_| Outer::Refuse));
    let (tree, selector_used) = rewrite_region_with_selector(body, &outer, selector)?;
    // The loop lifter takes the tree's `if`s and instructions, and a
    // `block { loop }` the build kept whole (`single_exit_loop`). The
    // function-level lifter lifts that one, and knows nothing of the tree's
    // labels: it is exact there only when no branch leaves it, which the
    // retargeting gives (issue #80: fxdao-oracle `set_records`, whose
    // per-asset block holds the SDK's `[Val; N]` fill loop, lost its loop
    // exit and its `continue`, so the loop rendered as one pass). Its
    // `EXACT_LOOP` mark becomes a plain `block`: a marked one reaching the
    // loop lifter re-lifts the whole function without join regions.
    fn flat(seq: &mut [StructuredBlock]) -> bool {
        seq.iter_mut().all(|b| match b {
            StructuredBlock::Instruction(_) | StructuredBlock::SafetyNetUnreachable => true,
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => flat(then_body) && flat(else_body),
            StructuredBlock::Block { block_type, body }
                if is_exact_loop(block_type)
                    && matches!(body.as_slice(), [StructuredBlock::Loop { .. }]) =>
            {
                let mut out = Vec::new();
                loop_escapes(body, 0, &mut out);
                let closed = out.is_empty();
                if closed {
                    cov_mark::hit!(loop_block_kept_loop_is_closed);
                    *block_type = BlockType::Empty;
                }
                closed
            }
            StructuredBlock::Block { .. } | StructuredBlock::Loop { .. } => false,
        })
    }
    let mut tree = tree;
    if flat(&mut tree) {
        Ok((tree, selector_used))
    } else {
        Err(Refusal::EscapingLoop)
    }
}

/// True when a branch in `body` (a `block`'s body, `arm_depth` `if` arms
/// inside a loop body) returns to the loop header: the loop repeats through
/// this block.
pub fn block_continues_loop(body: &[StructuredBlock], arm_depth: u32) -> bool {
    let mut out = Vec::new();
    loop_escapes(body, 0, &mut out);
    out.contains(&arm_depth)
}

/// True when `body` holds the function's `return` or a `br_table`, nested
/// constructs included. In a loop body the lifter's own block handling
/// splices a `return`'s path into every pass and runs a `br_table`'s arms
/// one after another, so such a block is lifted as its exact tree instead
/// (issue #140: lightecho `remove_assets` saved its result on every pass).
pub fn block_needs_exact_tree(body: &[StructuredBlock]) -> bool {
    body.iter().any(|b| match b {
        StructuredBlock::Instruction(WasmInstr::Return | WasmInstr::BrTable { .. }) => true,
        StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
            block_needs_exact_tree(body)
        }
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => block_needs_exact_tree(then_body) || block_needs_exact_tree(else_body),
        _ => false,
    })
}

/// What [`restructure_regions`] did.
#[derive(Debug, Default)]
pub struct Outcome {
    /// Join regions rewritten.
    pub regions: usize,
    /// Of them, those taken only for their branch on a `u32` parameter
    /// (see [`reads_only_proven_tests`]).
    pub u32_regions: usize,
    /// Join regions left alone, and why.
    pub refused: Vec<Refusal>,
    /// Standalone guards outside the regions rewritten to `if c { trap }`.
    pub guards: usize,
    /// Locals past the function's own that rewritten value blocks hold
    /// their results in (see [`restructure_regions_with_locals`]).
    pub synthetic_locals: u32,
}

/// True when `seq` calls a function `user_call` accepts.
fn calls_user_code(seq: &[StructuredBlock], user_call: &dyn Fn(u32) -> bool) -> bool {
    seq.iter().any(|b| match b {
        StructuredBlock::Instruction(WasmInstr::Call(f)) => user_call(*f),
        StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
            calls_user_code(body, user_call)
        }
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => calls_user_code(then_body, user_call) || calls_user_code(else_body, user_call),
        _ => false,
    })
}

/// True when `seq` holds a loop that a branch leaves (other than by falling
/// off its end).
fn has_escaping_loop(seq: &[StructuredBlock]) -> bool {
    seq.iter().any(|b| match b {
        StructuredBlock::Loop { body, .. } => {
            let mut escapes = Vec::new();
            loop_escapes(body, 0, &mut escapes);
            !escapes.is_empty() || has_escaping_loop(body)
        }
        StructuredBlock::Block { body, .. } => has_escaping_loop(body),
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => has_escaping_loop(then_body) || has_escaping_loop(else_body),
        _ => false,
    })
}

/// True when `seq` branches on one of `bool_locals` (`local.get L;
/// i32.const 1; i32.and; br_if`): a `bool` parameter the SDK decoded into
/// `L`, so the branch is the contract's own `if` on it.
fn branches_on_user_bool(seq: &[StructuredBlock], bool_locals: &[u32]) -> bool {
    if bool_locals.is_empty() {
        return false;
    }
    let here = seq.windows(4).any(|w| {
        matches!(
            w,
            [
                StructuredBlock::Instruction(WasmInstr::LocalGet(l)),
                StructuredBlock::Instruction(WasmInstr::I32Const(1)),
                StructuredBlock::Instruction(WasmInstr::I32And),
                StructuredBlock::Instruction(WasmInstr::BrIf(_)),
            ] if bool_locals.contains(l)
        )
    });
    here || seq.iter().any(|b| match b {
        StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
            branches_on_user_bool(body, bool_locals)
        }
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => {
            branches_on_user_bool(then_body, bool_locals)
                || branches_on_user_bool(else_body, bool_locals)
        }
        _ => false,
    })
}

/// The payload of a `u32` `Val`: what is left with the tag masked off.
const U32_PAYLOAD_MASK: u64 = 0xFFFF_FFFF_0000_0000;

/// Whether `seq` branches on a `u32` parameter compared with a constant,
/// and holds nothing whose reading is not proven.
///
/// A region taken for the contract's own `if` on a `u32` parameter (issue
/// #66: `if n > 3 { if items.len() != 5 { panic!() } }` at `opt-level = 3`
/// read as the inner check on every call, the branch around it passed over)
/// is lifted exactly, and so is the rest of its function. That brings every
/// other test in it into the output, and most are not read exactly: a list
/// length against a parameter is a `xor` of two `Val`s, read as a length
/// test that is wrong; an equality on an `i32` parameter or a list element
/// comes out against the raw constant; a length narrowed to a byte loses
/// its mask; an overflow check prints `u == -1`; a `u64` encode read off
/// its original shape becomes a hole (PR #282 review). So nothing is
/// refused by name. The 64-bit operations allowed are listed, and anything
/// else gives `None`:
///
/// - `local.get L; i64.const N << 32; i64.lt_u` (`n < N`, whatever the
///   tag) and `local.get L; i64.const (N << 32) - 1; i64.gt_u` (`n >= N`),
///   with `L` one of `t.locals`;
/// - `v; i64.const 0xFFFF_FFFF_0000_0000; i64.and; i64.const N << 32;
///   i64.eq` or `i64.ne`, with `v` one of `t.locals` or the result of
///   `vec_len`: `n == N`, `items.len() != N`;
/// - `i64.const 255; i64.and; i64.const T; i64.eq` or `i64.ne`: a tag
///   check;
/// - constants, and stores to the frame.
///
/// Of the rest: locals and globals, the 32-bit operations a tag check and
/// the frame pointer are made of, branches, and calls of host functions
/// and of functions that only panic. No load, no shift, no arithmetic.
///
/// `Some(true)` when, besides, a `br_if` is on one of the first two forms
/// with a parameter.
fn reads_only_proven_tests(seq: &[StructuredBlock], t: &U32Tests<'_>) -> Option<bool> {
    use StructuredBlock::Instruction as I;
    use WasmInstr as W;
    let at = |j: usize, back: usize| j.checked_sub(back).and_then(|k| seq.get(k));
    let high_only = |k: i64| k as u64 & 0xFFFF_FFFF == 0;
    let param =
        |b: Option<&StructuredBlock>| matches!(b, Some(I(W::LocalGet(l))) if t.locals.contains(l));
    // For equality, an `i32` parameter reads the same way.
    let eq_param = |b: Option<&StructuredBlock>| {
        param(b) || matches!(b, Some(I(W::LocalGet(l))) if t.i32_locals.contains(l))
    };
    let length = |b: Option<&StructuredBlock>| matches!(b, Some(I(W::Call(f))) if (t.len_call)(*f));
    let vec_param = |b: Option<&StructuredBlock>| matches!(b, Some(I(W::LocalGet(l))) if t.vec_locals.contains(l));
    // `seq[j]` is the compare of a masked payload with `N << 32`, and what
    // is masked.
    let payload_test = |j: usize| match (at(j, 3), at(j, 2), at(j, 1)) {
        (Some(I(W::I64Const(m))), Some(I(W::I64And)), Some(I(W::I64Const(k))))
            if *m as u64 == U32_PAYLOAD_MASK && high_only(*k) =>
        {
            at(j, 4)
        }
        _ => None,
    };
    let tag_test = |j: usize| {
        matches!(
            (at(j, 3), at(j, 2), at(j, 1)),
            (
                Some(I(W::I64Const(255))),
                Some(I(W::I64And)),
                Some(I(W::I64Const(_)))
            )
        )
    };
    // `seq[j]` is an order compare, decided by the high half, of a `u32`
    // parameter as it arrived or of the length of a `Vec` parameter as the
    // host returned it.
    let order_test = |j: usize| {
        let by_the_high_half = match (&seq[j], at(j, 1)) {
            (I(W::I64LtU | W::I64GeU), Some(I(W::I64Const(k)))) => high_only(*k),
            (I(W::I64GtU | W::I64LeU), Some(I(W::I64Const(k)))) => {
                *k as u64 & 0xFFFF_FFFF == 0xFFFF_FFFF
            }
            _ => false,
        };
        by_the_high_half && (param(at(j, 2)) || (length(at(j, 2)) && vec_param(at(j, 3))))
    };
    let mut found = false;
    for (j, b) in seq.iter().enumerate() {
        match b {
            I(ins) => match ins {
                W::I64Const(_)
                | W::I32Const(_)
                | W::LocalGet(_)
                | W::LocalSet(_)
                | W::LocalTee(_)
                | W::GlobalGet(_)
                | W::GlobalSet(_)
                | W::I32Add
                | W::I32Sub
                | W::I32And
                | W::I32Or
                | W::I32Eq
                | W::I32Ne
                | W::I32Eqz
                | W::I32WrapI64
                | W::I32Store(_)
                | W::I32Store8(_)
                | W::I32Store16(_)
                | W::I64Store(_)
                | W::Br(_)
                | W::Return
                | W::Unreachable
                | W::Drop
                | W::Select
                | W::Nop => {}
                W::BrIf(_) => {
                    // The payload tested for equality is a parameter's, or
                    // the length of a `Vec` parameter.
                    let equality = |j: usize| {
                        let operand = payload_test(j);
                        eq_param(operand) || (length(operand) && vec_param(at(j, 5)))
                    };
                    found |= j > 0
                        && (order_test(j - 1)
                            || (matches!(seq[j - 1], I(W::I64Eq | W::I64Ne)) && equality(j - 1)));
                }
                W::Call(f) => {
                    if !(t.plain_call)(*f) {
                        return None;
                    }
                }
                W::I64And => match at(j, 1) {
                    Some(I(W::I64Const(255))) => {}
                    // Only as the mask of a payload test.
                    Some(I(W::I64Const(m))) if *m as u64 == U32_PAYLOAD_MASK => {
                        let operand = at(j, 2);
                        let tested = matches!(seq.get(j + 2), Some(I(W::I64Eq | W::I64Ne)))
                            && payload_test(j + 2).is_some();
                        if !tested || !(eq_param(operand) || length(operand)) {
                            return None;
                        }
                    }
                    _ => return None,
                },
                W::I64Eq | W::I64Ne => {
                    let operand = payload_test(j);
                    if !(tag_test(j) || eq_param(operand) || length(operand)) {
                        return None;
                    }
                }
                W::I64LtU | W::I64GtU | W::I64LeU | W::I64GeU => {
                    if !order_test(j) {
                        return None;
                    }
                }
                _ => return None,
            },
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                found |= reads_only_proven_tests(body, t)?;
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                found |= reads_only_proven_tests(then_body, t)?;
                found |= reads_only_proven_tests(else_body, t)?;
            }
            StructuredBlock::SafetyNetUnreachable => {}
        }
    }
    Some(found)
}

/// True when `seq` reads one of `locals` anywhere, nested constructs included.
fn reads_local(seq: &[StructuredBlock], locals: &[u32]) -> bool {
    !locals.is_empty()
        && seq.iter().any(|b| match b {
            StructuredBlock::Instruction(WasmInstr::LocalGet(l)) => locals.contains(l),
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                reads_local(body, locals)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => reads_local(then_body, locals) || reads_local(else_body, locals),
            _ => false,
        })
}

/// Rewrite the multi-level branches of a function body (see the module docs).
///
/// Only join regions that call a function `user_call` accepts, that branch
/// on a decoded `bool` parameter held in one of `bool_locals`, or that read
/// a limb of a decoded `i128` parameter held in one of `i128_locals` (the
/// contract's own checks and arithmetic on that argument), are rewritten (the caller passes "a local function that is not a bare trap
/// helper"): that is user code. The SDK's own inline joins — the small/object split
/// of a `Val` encode or decode, an integer overflow check — call host
/// functions or nothing, and the lifter has dedicated handling for them.
///
/// The standalone guards outside the rewritten regions are rewritten when a
/// region was, or when the body calls a function `user_call` accepts.
pub fn restructure_regions(
    body: &mut Vec<StructuredBlock>,
    user_call: &dyn Fn(u32) -> bool,
    bool_locals: &[u32],
    i128_locals: &[u32],
    loop_call: &dyn Fn(u32) -> bool,
) -> Outcome {
    restructure_regions_with_locals(
        body,
        user_call,
        &ParamLocals {
            bools: bool_locals,
            i128s: i128_locals,
            u32s: None,
            acting_arms: None,
        },
        loop_call,
        None,
        &|_| None,
    )
}

/// The locals holding the contract's parameters whose tests are its own
/// logic: a region that tests one is rewritten.
#[derive(Clone, Copy, Default)]
pub struct ParamLocals<'a> {
    /// Decoded `bool` parameters (a region that branches on one).
    pub bools: &'a [u32],
    /// Limbs of decoded `i128` parameters (a region that reads one).
    pub i128s: &'a [u32],
    /// `u32` parameters in the local they arrived in (a region that
    /// branches on one compared with a constant, in a function made only of
    /// tests read exactly; see [`reads_only_proven_tests`]).
    pub u32s: Option<U32Tests<'a>>,
    /// Whether two pieces of code are the arms of an `if` of the contract's
    /// own, each doing something the output must show. Given, a region laid
    /// out as `if c { A } else { B }` is rewritten where its arms are (see
    /// [`is_two_acting_arms`]).
    pub acting_arms: Option<ActingArms<'a>>,
}

/// Whether two pieces of code are the arms of a contract's own `if`.
pub type ActingArms<'a> = &'a dyn Fn(&[StructuredBlock], &[StructuredBlock]) -> bool;

/// Whether the body of a block is an `if` with two arms as a compiler lays
/// it out, `block { ..; A; br 1 } B`, and they are `arms`. However `c` is
/// made: a test of several parts leaves the inner block by branches from
/// inside another (`get(&k).unwrap_or(0) > 7`). And however deep `A` is: at
/// `opt-level = 3` a block for the checks of the arguments is around it, and
/// it leaves by `br 2`.
fn is_two_acting_arms(body: &[StructuredBlock], arms: ActingArms<'_>) -> bool {
    use StructuredBlock as SB;
    fn jumps_to(seq: &[StructuredBlock], label: u32) -> bool {
        seq.iter().any(|b| match b {
            SB::Instruction(WasmInstr::Br(k)) => *k == label,
            SB::Block { body, .. } | SB::Loop { body, .. } => jumps_to(body, label + 1),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => jumps_to(then_body, label + 1) || jumps_to(else_body, label + 1),
            _ => false,
        })
    }
    body.iter().enumerate().any(|(at, b)| {
        matches!(b, SB::Block { block_type: BlockType::Empty, body: inner }
            if (jumps_to(inner, 1) || has_return(inner)) && arms(inner, &body[at + 1..]))
    })
}

/// Whether a block inside a region's body, `depth` blocks deep, has the two
/// arms of an `if` ([`is_two_acting_arms`]) and a branch to the region's own
/// end. That block alone cannot be rewritten, as the branch joins outside
/// it: the region with both can (issue #66: `if c { A; v } else { B; if d {
/// Err } else { w } }`, whose error path skips the encoding of a value).
fn holds_arms_that_leave_for_its_end(
    body: &[StructuredBlock],
    depth: u32,
    arms: ActingArms<'_>,
) -> bool {
    use StructuredBlock as SB;
    fn branches_to(seq: &[StructuredBlock], label: u32) -> bool {
        seq.iter().any(|b| match b {
            SB::Instruction(WasmInstr::Br(k) | WasmInstr::BrIf(k)) => *k == label,
            SB::Block { body, .. } | SB::Loop { body, .. } => branches_to(body, label + 1),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => branches_to(then_body, label + 1) || branches_to(else_body, label + 1),
            _ => false,
        })
    }
    body.iter().any(|b| {
        matches!(b, SB::Block { block_type: BlockType::Empty, body: inner }
            if (is_two_acting_arms(inner, arms) && branches_to(inner, depth + 1))
                || holds_arms_that_leave_for_its_end(inner, depth + 1, arms))
    })
}

/// Whether `seq` has a `return`, at any depth: an arm that leaves the
/// function where another jumps past the other arm.
fn has_return(seq: &[StructuredBlock]) -> bool {
    use StructuredBlock as SB;
    seq.iter().any(|b| match b {
        SB::Instruction(WasmInstr::Return) => true,
        SB::Block { body, .. } | SB::Loop { body, .. } => has_return(body),
        SB::IfElse {
            then_body,
            else_body,
            ..
        } => has_return(then_body) || has_return(else_body),
        _ => false,
    })
}

/// What [`reads_only_proven_tests`] needs to know of the module.
#[derive(Clone, Copy)]
pub struct U32Tests<'a> {
    /// The locals of the `u32` parameters the function never writes.
    pub locals: &'a [u32],
    /// The locals of the `i32` parameters it never writes: compared for
    /// equality only.
    pub i32_locals: &'a [u32],
    /// The locals of the `Vec` parameters it never writes: their length,
    /// compared by order.
    pub vec_locals: &'a [u32],
    /// Whether a function is the host's `vec_len`.
    pub len_call: &'a dyn Fn(u32) -> bool,
    /// Whether a function is a host function, or one that only panics.
    pub plain_call: &'a dyn Fn(u32) -> bool,
}

/// [`restructure_regions`], also rewriting a region that branches on one of
/// `locals.u32s` compared with a constant, in a function made only of tests
/// read exactly (see [`reads_only_proven_tests`]): the contract's own `if`
/// on a `u32` parameter, read from the local it arrived in.
pub fn restructure_regions_with_u32(
    body: &mut Vec<StructuredBlock>,
    user_call: &dyn Fn(u32) -> bool,
    locals: &ParamLocals<'_>,
    loop_call: &dyn Fn(u32) -> bool,
) -> Outcome {
    restructure_regions_with_locals(body, user_call, locals, loop_call, None, &|_| None)
}

/// [`restructure_regions`], also rewriting a region that is a value block
/// (`block (result T)`) when `first_free_local` names the first local index
/// past the function's own. Each way out of the block (an unconditional `br`
/// to it, or falling off its end) stores the value into a fresh local, and
/// the rewritten body ends by reading it back, so the block still yields it.
/// A block a `br_if` or `br_table` leaves with its value keeps its shape.
pub fn restructure_regions_with_locals(
    body: &mut Vec<StructuredBlock>,
    user_call: &dyn Fn(u32) -> bool,
    locals: &ParamLocals<'_>,
    loop_call: &dyn Fn(u32) -> bool,
    first_free_local: Option<u32>,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> Outcome {
    let mut out = Outcome::default();

    // Whole-body analysis: which labels only trap, and where every
    // multi-level branch goes.
    let mut a = Builder {
        nodes: Vec::new(),
        analysis: true,
        far: Vec::new(),
        selector: None,
        selector_used: false,
    };
    let end = a.push(Vec::new(), Term::Return);
    let mut labels = vec![Label {
        node: end,
        block: None,
    }];
    if a.build(body, end, &mut labels).is_err() {
        return out;
    }
    let mt = must_trap(&a.nodes);
    if a.far.is_empty() {
        return out;
    }

    // Every `block`: where it sits, the labels outside it, the blocks around
    // it. Blocks are identified by address while `body` is borrowed
    // immutably; nothing is dereferenced through an address.
    let rewritten = {
        let mut blocks: HashMap<*const StructuredBlock, BlockInfo<'_>> = HashMap::new();
        collect_block_contexts(body, &mut vec![labels[0]], &mut Vec::new(), &a, &mut blocks);

        // Join regions: blocks a multi-level branch reaches, whose
        // continuation does not only trap. Outermost first.
        let mut regions: Vec<*const StructuredBlock> = Vec::new();
        for f in &a.far {
            if let Some(bp) = f.target.block
                && !mt[f.target.node]
                && !regions.contains(&bp)
            {
                regions.push(bp);
            }
        }
        regions.sort_by_key(|bp| blocks.get(bp).map_or(usize::MAX, |b| b.labels.len()));

        let outer_of = |labels: &[Label]| -> Vec<Outer> {
            labels
                .iter()
                .map(|l| {
                    // A label no multi-level branch reaches has no node here;
                    // no branch inside the region reaches it either.
                    if l.node != usize::MAX
                        && mt[l.node]
                        && let Some(tail) = trap_tail(&a.nodes, l.node)
                    {
                        Outer::Trap(tail)
                    } else {
                        Outer::Refuse
                    }
                })
                .collect()
        };

        // Rewriting a region lifts the whole function exactly, so all of it
        // has to be made of what is read exactly, not the region alone.
        let plain_function = locals
            .u32s
            .is_some_and(|t| reads_only_proven_tests(body, &t).is_some());
        let mut rewritten: HashMap<*const StructuredBlock, Vec<StructuredBlock>> = HashMap::new();
        for bp in &regions {
            let Some(info) = blocks.get(bp) else {
                continue;
            };
            // Inside a region already rewritten: covered by it.
            if info.ancestors.iter().any(|a| rewritten.contains_key(a)) {
                continue;
            }
            let StructuredBlock::Block {
                body: rbody,
                block_type,
            } = info.item
            else {
                continue;
            };
            let on_u32 = plain_function
                && locals
                    .u32s
                    .is_some_and(|t| reads_only_proven_tests(rbody, &t) == Some(true));
            let otherwise = locals.acting_arms.is_some_and(|arms| {
                is_two_acting_arms(rbody, arms)
                    || holds_arms_that_leave_for_its_end(rbody, 0, arms)
                    || (has_return(rbody) && arms(rbody, info.after))
            }) || calls_user_code(rbody, user_call)
                || branches_on_user_bool(rbody, locals.bools)
                || reads_local(rbody, locals.i128s)
                || (has_escaping_loop(rbody) && calls_user_code(rbody, loop_call));
            if !on_u32 && !otherwise {
                continue;
            }
            // The rewritten arms merge locals, not values left on the stack:
            // a block that yields a result goes through a local, or keeps its
            // shape.
            let (lowered, syn) = match block_type {
                BlockType::Empty => (None, None),
                BlockType::Value(_) => {
                    let syn = first_free_local.map(|f| f + out.synthetic_locals);
                    match syn.and_then(|syn| lower_value_block(rbody, syn, call_arity)) {
                        Some(b) => (Some(b), syn),
                        None => {
                            out.refused.push(Refusal::ValueBlock);
                            continue;
                        }
                    }
                }
                _ => {
                    out.refused.push(Refusal::ValueBlock);
                    continue;
                }
            };
            match rewrite_region(lowered.as_deref().unwrap_or(rbody), &outer_of(&info.labels)) {
                Ok(mut new_body) => {
                    if let Some(syn) = syn {
                        new_body.push(StructuredBlock::Instruction(WasmInstr::LocalGet(syn)));
                        out.synthetic_locals += 1;
                    }
                    rewritten.insert(*bp, new_body);
                    out.regions += 1;
                    out.u32_regions += usize::from(!otherwise);
                }
                Err(e) => out.refused.push(e),
            }
        }
        rewritten
    };

    // A body with no join to rewrite can still have the contract's guards:
    // rewrite them where the body calls user code.
    if !rewritten.is_empty() || calls_user_code(body, user_call) {
        out.guards = rewrite_guards(body, &mut vec![labels[0]], &a, &mt, &rewritten);
        apply(body, &rewritten);
    }
    out
}

/// Every `br_table` of at most four cases in `seq` written as what it
/// means: its selector kept in the local `tmp`, one `br_if` per case on
/// `selector == k`, and a `br` to the default. Only where `on` accepts the
/// code before it in its sequence, which makes the selector. Whether there
/// was one.
pub fn switches_to_tests(
    seq: &mut Vec<StructuredBlock>,
    tmp: u32,
    on: &dyn Fn(&[StructuredBlock]) -> bool,
) -> bool {
    const MOST_CASES: usize = 4;
    let mut any = false;
    let mut out = Vec::with_capacity(seq.len());
    for mut b in std::mem::take(seq) {
        match &mut b {
            StructuredBlock::Instruction(WasmInstr::BrTable { targets, default })
                if targets.len() <= MOST_CASES && on(&out) =>
            {
                any = true;
                out.push(StructuredBlock::Instruction(WasmInstr::LocalSet(tmp)));
                for (k, target) in targets.iter().enumerate() {
                    out.extend(
                        [
                            WasmInstr::LocalGet(tmp),
                            WasmInstr::I32Const(k as i32),
                            WasmInstr::I32Eq,
                            WasmInstr::BrIf(*target),
                        ]
                        .map(StructuredBlock::Instruction),
                    );
                }
                out.push(StructuredBlock::Instruction(WasmInstr::Br(*default)));
                continue;
            }
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                any |= switches_to_tests(body, tmp, on);
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                any |= switches_to_tests(then_body, tmp, on);
                any |= switches_to_tests(else_body, tmp, on);
            }
            _ => {}
        }
        out.push(b);
    }
    *seq = out;
    any
}

/// The operands `ins` pops and pushes, when it falls through and its effect
/// is known (`call_arity` gives a call's). None for a branch that never falls
/// through and for anything not modelled.
pub(super) fn stack_effect(
    ins: &WasmInstr,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> Option<(u32, u32)> {
    use WasmInstr as W;
    Some(match ins {
        W::I32Const(_) | W::I64Const(_) | W::LocalGet(_) | W::GlobalGet(_) | W::MemorySize => {
            (0, 1)
        }
        W::LocalSet(_) | W::GlobalSet(_) | W::Drop | W::BrIf(_) => (1, 0),
        W::Nop => (0, 0),
        W::LocalTee(_)
        | W::I32Eqz
        | W::I64Eqz
        | W::I32WrapI64
        | W::I64ExtendI32S
        | W::I64ExtendI32U
        | W::MemoryGrow
        | W::I32Load(_)
        | W::I64Load(_)
        | W::I32Load8S(_)
        | W::I32Load8U(_)
        | W::I32Load16S(_)
        | W::I32Load16U(_)
        | W::I64Load8S(_)
        | W::I64Load8U(_)
        | W::I64Load16S(_)
        | W::I64Load16U(_)
        | W::I64Load32S(_)
        | W::I64Load32U(_) => (1, 1),
        W::I32Store(_)
        | W::I64Store(_)
        | W::I32Store8(_)
        | W::I32Store16(_)
        | W::I64Store8(_)
        | W::I64Store16(_)
        | W::I64Store32(_) => (2, 0),
        W::Select => (3, 1),
        W::Call(f) => call_arity(*f)?,
        W::I32Add
        | W::I32Sub
        | W::I32Mul
        | W::I32DivS
        | W::I32DivU
        | W::I32RemS
        | W::I32RemU
        | W::I64Add
        | W::I64Sub
        | W::I64Mul
        | W::I64DivS
        | W::I64DivU
        | W::I64RemS
        | W::I64RemU
        | W::I32Eq
        | W::I32Ne
        | W::I32LtS
        | W::I32LtU
        | W::I32GtS
        | W::I32GtU
        | W::I32LeS
        | W::I32LeU
        | W::I32GeS
        | W::I32GeU
        | W::I64Eq
        | W::I64Ne
        | W::I64LtS
        | W::I64LtU
        | W::I64GtS
        | W::I64GtU
        | W::I64LeS
        | W::I64LeU
        | W::I64GeS
        | W::I64GeU
        | W::I32And
        | W::I32Or
        | W::I32Xor
        | W::I32Shl
        | W::I32ShrS
        | W::I32ShrU
        | W::I64And
        | W::I64Or
        | W::I64Xor
        | W::I64Shl
        | W::I64ShrS
        | W::I64ShrU => (2, 1),
        _ => return None,
    })
}

/// A value block's body with its result moved into local `syn`: `local.set
/// syn` before each unconditional `br` to the block and at its end when it
/// falls off it. None when a `br_if` or `br_table` leaves the block (its value
/// would stay on the stack on the other path), and when a `br` to it leaves
/// more than its one result on the stack: the branch discards those operands,
/// the rewrite could not (issue #193 review). Stack heights are counted from
/// the block's entry, with `call_arity` giving each call's effect; anything
/// not modelled refuses.
fn lower_value_block(
    body: &[StructuredBlock],
    syn: u32,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> Option<Vec<StructuredBlock>> {
    struct W<'a> {
        syn: u32,
        arity: &'a dyn Fn(u32) -> Option<(u32, u32)>,
    }
    /// Lower `seq` at nesting `nest` below the value block, entered with
    /// `h` operands above the block's entry. Returns the lowered sequence
    /// and the height it falls off its end with (None when it never does).
    fn walk(
        w: &W<'_>,
        seq: &[StructuredBlock],
        nest: u32,
        mut h: u32,
    ) -> Option<(Vec<StructuredBlock>, Option<u32>)> {
        let mut out = Vec::with_capacity(seq.len() + 1);
        let mut live = true;
        let nested_height = |bt: &BlockType| match bt {
            BlockType::Empty => Some(0),
            BlockType::Value(_) => Some(1),
            BlockType::FuncType(_) => None,
        };
        for b in seq {
            match b {
                StructuredBlock::Instruction(WasmInstr::Br(d)) if *d == nest => {
                    if live && h != 1 {
                        return None;
                    }
                    out.push(StructuredBlock::Instruction(WasmInstr::LocalSet(w.syn)));
                    out.push(b.clone());
                    live = false;
                }
                StructuredBlock::Instruction(WasmInstr::BrIf(d)) if *d == nest => return None,
                StructuredBlock::Instruction(WasmInstr::BrTable { targets, default })
                    if targets.contains(&nest) || *default == nest =>
                {
                    return None;
                }
                StructuredBlock::Instruction(
                    WasmInstr::Br(_)
                    | WasmInstr::BrTable { .. }
                    | WasmInstr::Return
                    | WasmInstr::Unreachable,
                )
                | StructuredBlock::SafetyNetUnreachable => {
                    out.push(b.clone());
                    live = false;
                }
                StructuredBlock::Instruction(ins) => {
                    if live {
                        let (pop, push) = stack_effect(ins, w.arity)?;
                        h = h.checked_sub(pop)? + push;
                    }
                    out.push(b.clone());
                }
                StructuredBlock::Block { block_type, body } => {
                    let r = nested_height(block_type)?;
                    let (body, _) = walk(w, body, nest + 1, h)?;
                    h += r;
                    out.push(StructuredBlock::Block {
                        block_type: block_type.clone(),
                        body,
                    });
                }
                StructuredBlock::Loop { block_type, body } => {
                    let r = nested_height(block_type)?;
                    let (body, _) = walk(w, body, nest + 1, h)?;
                    h += r;
                    out.push(StructuredBlock::Loop {
                        block_type: block_type.clone(),
                        body,
                    });
                }
                StructuredBlock::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => {
                    let r = nested_height(block_type)?;
                    if live {
                        h = h.checked_sub(1)?;
                    }
                    let (then_body, _) = walk(w, then_body, nest + 1, h)?;
                    let (else_body, _) = walk(w, else_body, nest + 1, h)?;
                    h += r;
                    out.push(StructuredBlock::IfElse {
                        block_type: block_type.clone(),
                        then_body,
                        else_body,
                    });
                }
            }
        }
        Some((out, live.then_some(h)))
    }
    let w = W {
        syn,
        arity: call_arity,
    };
    let (mut out, end) = walk(&w, body, 0, 0)?;
    match end {
        Some(1) => out.push(StructuredBlock::Instruction(WasmInstr::LocalSet(syn))),
        Some(_) => return None,
        None => {}
    }
    Some(out)
}

/// Rewrite each multi-level `br_if` outside the rewritten regions whose label
/// only runs a straight trap tail into `if c { <tail> }` (an exact guard).
fn rewrite_guards(
    seq: &mut [StructuredBlock],
    labels: &mut Vec<Label>,
    a: &Builder,
    mt: &[bool],
    regions: &HashMap<*const StructuredBlock, Vec<StructuredBlock>>,
) -> usize {
    let mut n = 0;
    for item in seq.iter_mut() {
        let p: *const StructuredBlock = item;
        if regions.contains_key(&p) {
            continue;
        }
        match item {
            StructuredBlock::Block { body, .. } => {
                let node = a
                    .far
                    .iter()
                    .find(|f| f.target.block == Some(p))
                    .map_or(usize::MAX, |f| f.target.node);
                labels.push(Label {
                    node,
                    block: Some(p),
                });
                n += rewrite_guards(body, labels, a, mt, regions);
                labels.pop();
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                labels.push(Label {
                    node: usize::MAX,
                    block: None,
                });
                n += rewrite_guards(then_body, labels, a, mt, regions);
                n += rewrite_guards(else_body, labels, a, mt, regions);
                labels.pop();
            }
            StructuredBlock::Instruction(WasmInstr::BrIf(k)) if *k >= 1 => {
                let Some(l) = labels.len().checked_sub(1 + *k as usize).map(|i| labels[i]) else {
                    continue;
                };
                if l.node != usize::MAX
                    && mt[l.node]
                    && let Some(tail) = trap_tail(&a.nodes, l.node)
                {
                    *item = StructuredBlock::IfElse {
                        block_type: EXACT_GUARD,
                        then_body: tail,
                        else_body: Vec::new(),
                    };
                    n += 1;
                }
            }
            _ => {}
        }
    }
    n
}

/// What [`restructure_regions`] knows about one `block`.
struct BlockInfo<'a> {
    item: &'a StructuredBlock,
    /// What follows it in its sequence.
    after: &'a [StructuredBlock],
    /// The labels outside it, outermost first (as [`Builder::build`] sees
    /// them).
    labels: Vec<Label>,
    /// The `block`s it is nested in.
    ancestors: Vec<*const StructuredBlock>,
}

/// Record every `block` in `seq` (see [`BlockInfo`]), mirroring
/// [`Builder::build`]'s label stack.
fn collect_block_contexts<'a>(
    seq: &'a [StructuredBlock],
    labels: &mut Vec<Label>,
    ancestors: &mut Vec<*const StructuredBlock>,
    a: &Builder,
    out: &mut HashMap<*const StructuredBlock, BlockInfo<'a>>,
) {
    for (at, item) in seq.iter().enumerate() {
        match item {
            StructuredBlock::Block { body, .. } => {
                let p: *const StructuredBlock = item;
                out.insert(
                    p,
                    BlockInfo {
                        item,
                        after: &seq[at + 1..],
                        labels: labels.clone(),
                        ancestors: ancestors.clone(),
                    },
                );
                // The block's own label: the node its `br 0` reaches. Find it
                // from a recorded far branch, or leave a placeholder that is
                // never must-trap (a `br 0` to it is not a far branch).
                let node = a
                    .far
                    .iter()
                    .find(|f| f.target.block == Some(p))
                    .map_or(usize::MAX, |f| f.target.node);
                labels.push(Label {
                    node,
                    block: Some(p),
                });
                ancestors.push(p);
                collect_block_contexts(body, labels, ancestors, a, out);
                ancestors.pop();
                labels.pop();
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                labels.push(Label {
                    node: usize::MAX,
                    block: None,
                });
                collect_block_contexts(then_body, labels, ancestors, a, out);
                collect_block_contexts(else_body, labels, ancestors, a, out);
                labels.pop();
            }
            // Loops are opaque to the rewrite.
            _ => {}
        }
    }
}

/// Splice the rewritten regions into `seq`: a rewritten region has no branch
/// left to its label, so its body replaces the `block`. Items are matched by
/// the address they had when the regions were computed; moving a `Vec` does
/// not move its elements, so the addresses of nested items still match.
fn apply(
    seq: &mut Vec<StructuredBlock>,
    regions: &HashMap<*const StructuredBlock, Vec<StructuredBlock>>,
) {
    let old = std::mem::take(seq);
    let addrs: Vec<*const StructuredBlock> = old.iter().map(|b| b as *const _).collect();
    for (item, addr) in old.into_iter().zip(addrs) {
        if let Some(r) = regions.get(&addr) {
            seq.extend(r.iter().cloned());
            continue;
        }
        seq.push(match item {
            StructuredBlock::Block {
                block_type,
                mut body,
            } => {
                apply(&mut body, regions);
                StructuredBlock::Block { block_type, body }
            }
            StructuredBlock::IfElse {
                block_type,
                mut then_body,
                mut else_body,
            } => {
                apply(&mut then_body, regions);
                apply(&mut else_body, regions);
                StructuredBlock::IfElse {
                    block_type,
                    then_body,
                    else_body,
                }
            }
            other => other,
        });
    }
}

/// True when `seq` contains a `br`/`br_if` (outside loops).
/// Put the code after an `if` whose arm cannot fall through into the
/// `if`'s `else` arm (issue #66):
///
/// ```text
/// block                          block
///   if C                           if C
///     X                              X
///   end                  ==>       else
///   Y                                Y
/// end                              end
///                                end
/// ```
///
/// Every path through `X` ends in a trap or in a branch to the end of the
/// enclosing `block`, so `Y` runs exactly when `C` is false. The walk reads
/// a branch as a no-op, so it ran `Y` after `X` as well. When `Y` is the
/// guard's trap, the guard's passing path trapped too: aqua-rewards's
/// `set_privileged_addrs` checks each role with
/// `if role != 5 { ..; if ok { br 2 } panic } panic` and panicked on every
/// path. Elsewhere the trap was dropped instead, and the guard with it:
/// blend's pool constructor lost its `bstop_rate` check.
///
/// After the rewrite the walk's reading is exact. `X`'s branches sit at its
/// tail and go to the code after the `else` (directly, or through labels
/// that end at the same point), so reading them as no-ops falls through to
/// the right place. Anything else is refused:
/// - a branch out of `X` before its tail, or to a further label: the walk
///   would run the code after the `else` on a path that skips it;
/// - a `return`;
/// - an arm with no trap, unless `Y` itself is only a trap: a getter's or
///   decode's early exit before real code, which the walk's recognizers
///   read off that shape;
/// - a loop body, whose end is the loop's next iteration.
///
/// When `Y` is only a trap, `X` may also end in a `br_if` out: falling
/// through it reaches `Y` too, so it becomes the guard `if !c { Y }`
/// (`close_tail_br_ifs`). This is the storage getter's unwrap,
/// `if has { v = get(k); br_if 1 (v's tag) } unreachable`, and the SDK
/// iterator's `if idx + 1 != 0 { ..; br 1 } unreachable`. Read as
/// unconditional, their traps cut blend's reserve loops and comet's pool
/// reads off at the first element. An `X` that tees a value (the getter's
/// `v`) moves out of the `if` instead, as `if !C { Y } X` with its branches
/// one label nearer, so the binding stays in scope for the code after
/// (`untee`); comet's `gulp` updates its record map in place.
///
/// When `Y` is only a trap, `X` may also be a check that walks its input:
/// `..; loop { ..; br_if out; .. } trap`, passed when the loop leaves for
/// the end (soroban-domains' name check, `if len <= 15 { loop { if len == 0
/// { return }; .. } fail } fail`, issue #66). Read as falling out of the
/// loop, the accepted name ran into the failure ([`accepting_loop_arm`]).
///
/// `X` may also end in a check of its own, `..; br_if out; unreachable`: out
/// when it holds, else its own trap. That is `if !c { unreachable }`, then
/// out ([`close_trapped_br_ifs`]). comet's share transfers do it: `if
/// enough { ..; br_if 1 (no overflow) } fail(ErrInsufficientBalance)`. With
/// the `br_if` a no-op, a holder with enough shares trapped and one without
/// passed (issue #66).
///
/// `Y`'s branches past it are retargeted for the new label. Applied in
/// every nested sequence; returns how many it rewrote.
pub fn else_the_rest(seq: &mut Vec<StructuredBlock>) -> usize {
    // The function's end may take its result.
    else_the_rest_in(seq, false, 0, true)
}

/// `seq` is a loop body when `loop_body`; `same` labels past its own end at
/// the same point as it (each construct between is the last item of a
/// sequence that is not a loop body). `value_end`: the construct `seq` is
/// in, or one of those `same` labels, has a result, so a branch to it
/// carries a value.
fn else_the_rest_in(
    seq: &mut Vec<StructuredBlock>,
    loop_body: bool,
    same: u32,
    value_end: bool,
) -> usize {
    let mut n = 0;
    let len = seq.len();
    for (i, b) in seq.iter_mut().enumerate() {
        // A construct ending `seq` ends where `seq` does.
        let inner = if i + 1 == len && !loop_body {
            same + 1
        } else {
            0
        };
        let value = |own: &BlockType| !matches!(own, BlockType::Empty) || (inner > 0 && value_end);
        match b {
            StructuredBlock::Block { body, block_type } => {
                n += else_the_rest_in(body, false, inner, value(block_type));
            }
            StructuredBlock::Loop { body, .. } => n += else_the_rest_in(body, true, 0, false),
            StructuredBlock::IfElse {
                then_body,
                else_body,
                block_type,
            } => {
                let value = value(block_type);
                n += else_the_rest_in(then_body, false, inner, value);
                n += else_the_rest_in(else_body, false, inner, value);
            }
            _ => {}
        }
    }
    if loop_body {
        return n;
    }
    let mut i = 0;
    while i + 1 < seq.len() {
        let StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body,
        } = &seq[i]
        else {
            i += 1;
            continue;
        };
        if else_body.is_empty()
            && only_traps(&seq[i + 1..])
            && let Some(arm) = accepting_loop_arm(then_body, same)
        {
            cov_mark::hit!(accepting_loop_gets_its_trap_as_else);
            let trap = seq.split_off(i + 1);
            if let StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } = &mut seq[i]
            {
                *then_body = arm;
                *else_body = trap;
            }
            n += 1;
            break;
        }
        // `if C { X; br k } trap`, with `X` straight-line code leaving for
        // two places: an optimized build's check before a value's
        // small/object encode (`br_if` to the small form, `br` out with the
        // object). The arm never reaches the trap, so this is
        // `if !C { trap } X; br k` with the arm's branches one label nearer.
        if else_body.is_empty()
            && only_traps(&seq[i + 1..])
            && !leaves_to_the_end(then_body, same, true)
            && is_two_exit_encode_arm(then_body)
            && let Some(x) = unshift_branches(then_body, 0)
        {
            cov_mark::hit!(guard_before_an_arm_with_two_exits);
            let trap = seq.split_off(i + 1);
            seq.pop();
            seq.push(StructuredBlock::Instruction(WasmInstr::I32Eqz));
            seq.push(StructuredBlock::IfElse {
                block_type: BlockType::Empty,
                then_body: trap,
                else_body: Vec::new(),
            });
            let from = seq.len();
            seq.extend(x);
            let mut tail = seq.split_off(from);
            n += 1 + else_the_rest_in(&mut tail, false, same, value_end);
            seq.extend(tail);
            break;
        }
        // `if A { ..; if B { X; br k } trap } Y`, with `X` a checked arm
        // that leaves for the end of this sequence: `X` never reaches the
        // trap and never runs `Y`. That is `if A { ..; if !B { trap } X }
        // else { Y }`, both at once: with the trap made the guard alone,
        // `X` would run on into `Y` (PR #298 review).
        // Not where that end takes a value: the branch carries it, and
        // without the branch the operands under it shift (PR #298 review).
        if else_body.is_empty()
            && !value_end
            && let Some(arm) = guarded_arm_leaving_for_the_end(then_body, same)
            && let Some(rest) = shift_free_branches(&seq[i + 1..], 0)
        {
            cov_mark::hit!(guard_before_an_arm_leaving_for_the_end);
            seq.truncate(i + 1);
            let StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } = &mut seq[i]
            else {
                unreachable!("matched above")
            };
            *then_body = arm;
            *else_body = rest;
            n += 1 + else_the_rest_in(else_body, false, same + 1, value_end);
            break;
        }
        if !else_body.is_empty() || !leaves_to_the_end(then_body, same, only_traps(&seq[i + 1..])) {
            i += 1;
            continue;
        }
        close_trapped_br_ifs(then_body_mut(&mut seq[i]));
        let StructuredBlock::IfElse { then_body, .. } = &seq[i] else {
            unreachable!("matched above")
        };
        let rest_traps = only_traps(&seq[i + 1..]);
        // `if C { X } trap` is `if !C { trap } X` when `X` binds a value it
        // tees: `X` stays at this level, where the walk keeps the binding
        // for the code after (the getter's `v = get(k)`). Other arms keep
        // their `if`, which the SDK's decode recognizers read (a `Val`'s
        // tag check, then its length).
        if rest_traps
            && then_body
                .iter()
                .any(|b| matches!(b, StructuredBlock::Instruction(WasmInstr::LocalTee(_))))
            && let Some(mut x) = unshift_branches(then_body, 0)
        {
            let trap = seq.split_off(i + 1);
            close_tail_br_ifs(&mut x, &trap);
            untee(&mut x);
            seq.pop();
            seq.push(StructuredBlock::Instruction(WasmInstr::I32Eqz));
            seq.push(StructuredBlock::IfElse {
                block_type: BlockType::Empty,
                then_body: trap,
                else_body: Vec::new(),
            });
            let from = seq.len();
            seq.extend(x);
            let mut tail = seq.split_off(from);
            n += 1 + else_the_rest_in(&mut tail, false, same, value_end);
            seq.extend(tail);
            break;
        }
        let Some(rest) = shift_free_branches(&seq[i + 1..], 0) else {
            i += 1;
            continue;
        };
        seq.truncate(i + 1);
        if rest_traps {
            close_tail_br_ifs(then_body_mut(&mut seq[i]), &rest);
        }
        let StructuredBlock::IfElse { else_body, .. } = &mut seq[i] else {
            unreachable!("matched above")
        };
        *else_body = rest;
        n += 1 + else_the_rest_in(else_body, false, same + 1, value_end);
        break;
    }
    n
}

/// `outer` is an `if`'s arm `..; if B { X; br k } trap`, all of it
/// straight-line code but for that `if`, where `X` has a check of its own
/// (`if c { trap }`) and its last instruction, the one branch in it, leaves
/// for the end of the sequence the outer `if` is in (`k` is 2, or one of the
/// `same` labels past that end at the same point). Gives the arm with the
/// trap as `X`'s guard and without the branch: `..; if !B { trap } X`.
///
/// aqua's `set_rewards_config` is `if tps != 0 { if expired_at != stored { if
/// now > expired_at { fail }; expired_at' = expired_at; br 2 }
/// fail(SameRewardsConfig) } ..`: with the `br 2` not followed, a new
/// configuration ran into the failure (issue #68).
///
/// Kept this narrow because `X` moves out of its `if`. An `X` without a
/// check that carries a value out on the stack is a decode's small form
/// (`x >> 63; ..; x >> 8; br 2`), and one with a call decodes its result;
/// both are read off their original shape.
fn guarded_arm_leaving_for_the_end(
    outer: &[StructuredBlock],
    same: u32,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let straight = |seq: &[SB], calls: bool| {
        seq.iter().all(|b| match b {
            SB::Instruction(i) => {
                !matches!(
                    i,
                    WasmInstr::Br(_)
                        | WasmInstr::BrIf(_)
                        | WasmInstr::BrTable { .. }
                        | WasmInstr::Return
                        | WasmInstr::Unreachable
                ) && (calls || !matches!(i, WasmInstr::Call(_) | WasmInstr::CallIndirect { .. }))
            }
            _ => false,
        })
    };
    let at = outer.iter().position(|b| matches!(b, SB::IfElse { .. }))?;
    let (pre, rest) = outer.split_at(at);
    let (
        SB::IfElse {
            block_type: BlockType::Empty,
            then_body: x,
            else_body,
        },
        trap,
    ) = rest.split_first()?
    else {
        return None;
    };
    // The trap: straight-line code and then `unreachable`.
    let (SB::Instruction(WasmInstr::Unreachable), fail) = trap.split_last()? else {
        return None;
    };
    let (SB::Instruction(WasmInstr::Br(k)), init) = x.split_last()? else {
        return None;
    };
    let checked = init.iter().any(|b| matches!(b, SB::IfElse { .. }))
        && init.iter().all(|b| match b {
            SB::IfElse {
                block_type: BlockType::Empty,
                then_body,
                else_body,
            } => {
                else_body.is_empty() && only_traps(then_body) && {
                    let (_, fail) = then_body.split_last().expect("ends in a trap");
                    straight(fail, true)
                }
            }
            b => straight(std::slice::from_ref(b), false),
        });
    if !else_body.is_empty()
        || !straight(pre, false)
        || !straight(fail, true)
        || !checked
        || !(2..=2 + same).contains(k)
    {
        return None;
    }
    let mut arm = pre.to_vec();
    arm.push(SB::Instruction(WasmInstr::I32Eqz));
    arm.push(SB::IfElse {
        block_type: BlockType::Empty,
        then_body: trap.to_vec(),
        else_body: Vec::new(),
    });
    arm.extend(init.iter().cloned());
    Some(arm)
}

/// `arm` is straight-line code `..; br_if k; ..; call f; br k + 1`: a value's
/// small/object encode split, the small form built after the block `k` ends
/// and the object `f` makes carried out of the value block around it. Or
/// the other way round, `..; br_if k; x; i64.const 8; i64.shl; i64.const t;
/// i64.or; br k + 1`: the small form carried out, the object built after the
/// block `k` ends. The arm always leaves. Kept this narrow because the
/// rewrite moves the arm out of its `if`, and other arms of that outline (a
/// call result's decode) are read off their original shape.
fn is_two_exit_encode_arm(arm: &[StructuredBlock]) -> bool {
    use StructuredBlock as SB;
    let (init, out) = match arm {
        [
            init @ ..,
            SB::Instruction(WasmInstr::Call(_)),
            SB::Instruction(WasmInstr::Br(out)),
        ] => (init, out),
        [
            init @ ..,
            SB::Instruction(WasmInstr::LocalGet(_)),
            SB::Instruction(WasmInstr::I64Const(8)),
            SB::Instruction(WasmInstr::I64Shl),
            SB::Instruction(WasmInstr::I64Const(0..=0x3f)),
            SB::Instruction(WasmInstr::I64Or),
            SB::Instruction(WasmInstr::Br(out)),
        ] => {
            cov_mark::hit!(two_exit_encode_arm_small_form_carried_out);
            (init, out)
        }
        _ => return false,
    };
    let mut small = None;
    for b in init {
        match b {
            SB::Instruction(WasmInstr::BrIf(k)) if small.is_none() => small = Some(*k),
            SB::Instruction(
                WasmInstr::Br(_)
                | WasmInstr::BrIf(_)
                | WasmInstr::BrTable { .. }
                | WasmInstr::Return
                | WasmInstr::Unreachable,
            ) => return false,
            SB::Instruction(_) => {}
            _ => return false,
        }
    }
    small.is_some_and(|k| k >= 1 && *out == k + 1)
}

/// `arm`, an `if` arm `pre; loop { .. } trap` that only its loop leaves, and
/// only for the end of the sequence holding the `if` (or one of the `same`
/// labels past it that end there): with those branches sent to the arm's
/// own end, the same place once nothing follows the `if`. `None` for any
/// other arm, or a loop nothing leaves.
fn accepting_loop_arm(arm: &[StructuredBlock], same: u32) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    // Whether a branch in `seq`, `depth` labels below the arm, leaves it.
    fn stays(seq: &[SB], depth: u32) -> bool {
        seq.iter().all(|b| match b {
            SB::Instruction(WasmInstr::Br(k) | WasmInstr::BrIf(k)) => *k < depth,
            SB::Instruction(WasmInstr::BrTable { targets, default }) => targets
                .iter()
                .chain(std::iter::once(default))
                .all(|k| *k < depth),
            SB::Instruction(WasmInstr::Return) => false,
            SB::Block { body, .. } | SB::Loop { body, .. } => stays(body, depth + 1),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => stays(then_body, depth + 1) && stays(else_body, depth + 1),
            _ => true,
        })
    }
    fn to_arm_end(
        seq: &[SB],
        depth: u32,
        same: u32,
        left: &std::cell::Cell<bool>,
    ) -> Option<Vec<SB>> {
        let to = |k: u32| -> Option<u32> {
            if k < depth {
                return Some(k);
            }
            // `depth` is the arm's own end, where the trap follows the loop.
            (depth + 1..=depth + 1 + same).contains(&k).then(|| {
                left.set(true);
                depth
            })
        };
        let mut out = Vec::with_capacity(seq.len());
        for b in seq {
            out.push(match b {
                SB::Instruction(WasmInstr::Br(k)) => SB::Instruction(WasmInstr::Br(to(*k)?)),
                SB::Instruction(WasmInstr::BrIf(k)) => SB::Instruction(WasmInstr::BrIf(to(*k)?)),
                SB::Instruction(WasmInstr::Return) => return None,
                SB::Instruction(WasmInstr::BrTable { .. })
                    if !stays(std::slice::from_ref(b), depth) =>
                {
                    return None;
                }
                SB::Block { block_type, body } => SB::Block {
                    block_type: block_type.clone(),
                    body: to_arm_end(body, depth + 1, same, left)?,
                },
                SB::Loop { block_type, body } => SB::Loop {
                    block_type: block_type.clone(),
                    body: to_arm_end(body, depth + 1, same, left)?,
                },
                SB::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => SB::IfElse {
                    block_type: block_type.clone(),
                    then_body: to_arm_end(then_body, depth + 1, same, left)?,
                    else_body: to_arm_end(else_body, depth + 1, same, left)?,
                },
                other => other.clone(),
            });
        }
        Some(out)
    }
    let at = arm.iter().position(|b| matches!(b, SB::Loop { .. }))?;
    let (pre, rest) = arm.split_at(at);
    let (lp, trap) = rest.split_first()?;
    if !stays(pre, 0) || !only_traps(trap) {
        return None;
    }
    let left = std::cell::Cell::new(false);
    let lp = to_arm_end(std::slice::from_ref(lp), 0, same, &left)?;
    left.get().then(|| [pre, &lp, trap].concat())
}

/// Every path through `arm` (an `if` arm) ends in a trap or in a branch to
/// the end of the sequence holding the `if` (or to one of the `same` labels
/// past it that end at the same point), with both kinds present; no branch
/// leaves the arm anywhere else. The arm's tail is a nest of `if`s whose
/// arms end so.
fn leaves_to_the_end(arm: &[StructuredBlock], same: u32, rest_traps: bool) -> bool {
    use StructuredBlock as SB;
    // Some branch in `seq`, `depth` labels below the `if`, leaves the arm.
    fn leaves(seq: &[SB], depth: u32) -> bool {
        seq.iter().any(|b| match b {
            SB::Instruction(WasmInstr::Br(k) | WasmInstr::BrIf(k)) => *k >= depth,
            SB::Instruction(WasmInstr::BrTable { targets, default }) => targets
                .iter()
                .chain(std::iter::once(default))
                .any(|k| *k >= depth),
            SB::Instruction(WasmInstr::Return) => true,
            SB::Block { body, .. } | SB::Loop { body, .. } => leaves(body, depth + 1),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => leaves(then_body, depth + 1) || leaves(else_body, depth + 1),
            _ => false,
        })
    }
    // `(traps, branches)` over the paths through `seq`, which sits `depth`
    // labels below the `if`; `None` when one can end any other way.
    fn ends(seq: &[SB], depth: u32, same: u32, rest_traps: bool) -> Option<(bool, bool)> {
        // Out when a check holds, its own trap when not (see
        // `close_trapped_br_ifs`).
        if let [
            init @ ..,
            SB::Instruction(WasmInstr::BrIf(k)),
            SB::Instruction(WasmInstr::Unreachable),
        ] = seq
        {
            return ((depth + 1..=depth + 1 + same).contains(k) && !leaves(init, depth))
                .then_some((true, true));
        }
        let (last, init) = seq.split_last()?;
        if leaves(init, depth) {
            return None;
        }
        match last {
            SB::Instruction(WasmInstr::Unreachable) | SB::SafetyNetUnreachable => {
                Some((true, false))
            }
            SB::Instruction(WasmInstr::Br(k)) if (depth + 1..=depth + 1 + same).contains(k) => {
                Some((false, true))
            }
            // Falling through it reaches the trap after the `if` (see
            // `close_tail_br_ifs`).
            SB::Instruction(WasmInstr::BrIf(k))
                if rest_traps && (depth + 1..=depth + 1 + same).contains(k) =>
            {
                Some((true, true))
            }
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                let (t1, b1) = ends(then_body, depth + 1, same, rest_traps)?;
                let (t2, b2) = ends(else_body, depth + 1, same, rest_traps)?;
                Some((t1 || t2, b1 || b2))
            }
            _ => None,
        }
    }
    match ends(arm, 0, same, rest_traps) {
        Some((traps, true)) => traps || rest_traps,
        _ => false,
    }
}
fn then_body_mut(b: &mut StructuredBlock) -> &mut Vec<StructuredBlock> {
    match b {
        StructuredBlock::IfElse { then_body, .. } => then_body,
        _ => unreachable!("an if"),
    }
}

/// `local.tee` in `seq`, the arm moved out of its `if`, becomes `local.set`
/// then `local.get`, the same in wasm. The getter tees the value it read
/// into its type check; set, it is a binding (`let v = get(k)`) the code
/// after reads, where a tee left the read inlined, repeated at every use,
/// and a map updated in place a temporary (comet's `gulp`). Inside the
/// `if`, the join after it made the binding.
fn untee(seq: &mut Vec<StructuredBlock>) {
    let mut i = 0;
    while i < seq.len() {
        match &mut seq[i] {
            StructuredBlock::Instruction(WasmInstr::LocalTee(l)) => {
                let l = *l;
                seq[i] = StructuredBlock::Instruction(WasmInstr::LocalSet(l));
                seq.insert(i + 1, StructuredBlock::Instruction(WasmInstr::LocalGet(l)));
                i += 1;
            }
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => untee(body),
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => {
                untee(then_body);
                untee(else_body);
            }
            _ => {}
        }
        i += 1;
    }
}

/// `seq`, an `if` arm, moved out of its `if`: every branch past the `if`
/// (a target `> depth` labels below the arm's top) goes one label less
/// far. `None` for a branch to the `if`'s own end, or a `br_table` leaving.
fn unshift_branches(seq: &[StructuredBlock], depth: u32) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let k_of = |k: u32| -> Option<u32> {
        match k.cmp(&depth) {
            std::cmp::Ordering::Less => Some(k),
            std::cmp::Ordering::Equal => None,
            std::cmp::Ordering::Greater => Some(k - 1),
        }
    };
    seq.iter()
        .map(|b| {
            Some(match b {
                SB::Instruction(WasmInstr::Br(k)) => SB::Instruction(WasmInstr::Br(k_of(*k)?)),
                SB::Instruction(WasmInstr::BrIf(k)) => SB::Instruction(WasmInstr::BrIf(k_of(*k)?)),
                SB::Instruction(WasmInstr::BrTable { targets, default })
                    if targets
                        .iter()
                        .chain(std::iter::once(default))
                        .any(|k| *k >= depth) =>
                {
                    return None;
                }
                SB::Block { block_type, body } => SB::Block {
                    block_type: block_type.clone(),
                    body: unshift_branches(body, depth + 1)?,
                },
                SB::Loop { block_type, body } => SB::Loop {
                    block_type: block_type.clone(),
                    body: unshift_branches(body, depth + 1)?,
                },
                SB::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => SB::IfElse {
                    block_type: block_type.clone(),
                    then_body: unshift_branches(then_body, depth + 1)?,
                    else_body: unshift_branches(else_body, depth + 1)?,
                },
                other => other.clone(),
            })
        })
        .collect()
}

/// A `br_if` at the tail of `arm` (an arm [`leaves_to_the_end`] accepted)
/// falls through to the end of the arm, and from there to `trap`, the code
/// after the `if`. Once `trap` is the `else`, falling off the arm reaches
/// where the branch goes, so the branch is the guard `if !c { trap }`: the
/// getter's `if has { v = get(k); br_if 1 (v is a map) } unreachable`. A
/// guard keeps `v` for the code after; `if c { br } else { trap }` would
/// end the arm on two diverging paths, and the walk would lose it (comet's
/// record map, which `gulp` updates in place).
fn close_tail_br_ifs(arm: &mut Vec<StructuredBlock>, trap: &[StructuredBlock]) {
    match arm.last_mut() {
        Some(StructuredBlock::Instruction(WasmInstr::BrIf(_))) => {
            arm.pop();
            arm.push(StructuredBlock::Instruction(WasmInstr::I32Eqz));
            arm.push(StructuredBlock::IfElse {
                block_type: BlockType::Empty,
                then_body: trap.to_vec(),
                else_body: Vec::new(),
            });
        }
        Some(StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        }) => {
            close_tail_br_ifs(then_body, trap);
            close_tail_br_ifs(else_body, trap);
        }
        _ => {}
    }
}

/// `..; c; br_if out; unreachable` at the tail of `arm` (an arm
/// [`leaves_to_the_end`] accepted) becomes `..; if !c { unreachable }`:
/// falling off the arm goes where the branch did, once the code after the
/// `if` is its `else`.
fn close_trapped_br_ifs(arm: &mut Vec<StructuredBlock>) {
    use StructuredBlock as SB;
    if let [
        ..,
        SB::Instruction(WasmInstr::BrIf(_)),
        SB::Instruction(WasmInstr::Unreachable),
    ] = arm.as_slice()
    {
        cov_mark::hit!(trapped_br_if_closed);
        let trap = arm.split_off(arm.len() - 1);
        arm.pop();
        arm.push(SB::Instruction(WasmInstr::I32Eqz));
        arm.push(SB::IfElse {
            block_type: BlockType::Empty,
            then_body: trap,
            else_body: Vec::new(),
        });
    } else if let Some(SB::IfElse {
        then_body,
        else_body,
        ..
    }) = arm.last_mut()
    {
        close_trapped_br_ifs(then_body);
        close_trapped_br_ifs(else_body);
    }
}

/// A helper that returns its value from inside an `if` and fails after it,
///
/// ```text
/// block
///   P  if c { A  return }  R      ;; `R` straight-line: `panic_with_error!`
/// end
/// unreachable
/// ```
///
/// is `P  if !c { R  unreachable }  A`: every path that reaches `R`, or
/// leaves the block, traps. Inlined as it stands, the walk reads `A`'s
/// `return` as the caller's, which then returns the helper's value and never
/// reaches its own code (issue #66: aqua's `get_pool` lookup, in its `swap`,
/// `deposit` and `claim`). A branch out of the block is a trap; one that ends
/// the `if` or the function, or a `br_table` leaving the block, is not taken
/// on. Also the same shape without the block.
pub fn return_after_the_guard(seq: &mut Vec<StructuredBlock>) -> bool {
    use StructuredBlock as SB;
    fn rewrite(body: &[SB], block: bool) -> Option<Vec<SB>> {
        let at = body.iter().position(|b| {
            matches!(b, SB::IfElse { then_body, else_body, .. }
                if else_body.is_empty()
                    && matches!(then_body.last(), Some(SB::Instruction(WasmInstr::Return))))
        })?;
        let (pre, rest) = (&body[..at], &body[at + 1..]);
        let SB::IfElse { then_body, .. } = &body[at] else {
            return None;
        };
        let straight = rest.iter().all(|b| {
            matches!(b, SB::Instruction(w)
                if !matches!(w, WasmInstr::Br(_) | WasmInstr::BrIf(_)
                    | WasmInstr::BrTable { .. } | WasmInstr::Return))
        });
        // The block's label, seen from its body and from the `if` in it.
        let label = |depth: u32| block.then_some(depth);
        let mut out = trap_branches(pre, 0, label(0))?;
        let taken = trap_branches(&then_body[..then_body.len() - 1], 0, label(1))?;
        if !straight || rest.is_empty() || holds_return(pre) || holds_return(&taken) {
            return None;
        }
        let mut fails = rest.to_vec();
        if !matches!(fails.last(), Some(SB::Instruction(WasmInstr::Unreachable))) {
            fails.push(SB::Instruction(WasmInstr::Unreachable));
        }
        if matches!(out.last(), Some(SB::Instruction(WasmInstr::I32Eqz))) {
            out.pop();
        } else {
            out.push(SB::Instruction(WasmInstr::I32Eqz));
        }
        out.push(SB::IfElse {
            block_type: BlockType::Empty,
            then_body: fails,
            else_body: Vec::new(),
        });
        out.extend(taken);
        Some(out)
    }
    let traps = |b: Option<&SB>| {
        matches!(
            b,
            Some(SB::Instruction(WasmInstr::Unreachable) | SB::SafetyNetUnreachable)
        )
    };
    if !traps(seq.last()) {
        return false;
    }
    let n = seq.len() - 1;
    let new = if let Some(SB::Block {
        block_type: BlockType::Empty,
        body,
    }) = n.checked_sub(1).and_then(|k| seq.get(k))
    {
        // Nothing before the block leaves the function.
        if holds_return(&seq[..n - 1]) {
            return false;
        }
        rewrite(body, true).map(|tail| {
            let mut out = seq[..n - 1].to_vec();
            out.extend(tail);
            out
        })
    } else {
        rewrite(&seq[..n], false)
    };
    let Some(new) = new else {
        return false;
    };
    cov_mark::hit!(helper_return_moved_after_its_guard);
    *seq = new;
    true
}

/// `A  c  br_if k  T`, `k` past the block it is in, where every path of `T`
/// ends in a trap or at that same label, is
///
/// ```text
/// A  if !c { T }  br k
/// ```
///
/// The walk passes over a branch out of more than one block, so `T` ran
/// whatever `c` was (issue #66: aqua's `apply_transfer_ownership` fails with
/// `ActionNotReadyYet` only for a role that has an address). `T` is
/// straight-line code ending in one `if` or in its own way out. Returns how
/// many it rewrote.
pub fn guard_the_rest_of_a_block(seq: &mut Vec<StructuredBlock>) -> usize {
    guard_the_rest_in(seq, &mut Vec::new(), false)
}

/// [`guard_the_rest_of_a_block`] for `seq` inside `labels`, innermost last:
/// whether a branch to each lands on a trap. `falls`: whether the end of
/// `seq` does.
///
/// A branch that lands on a trap is left as it is: the walk reads `c  br_if k`
/// to a trap as `if c { panic }`, and would pass over the `br k` this writes,
/// so the trap was lost and the function carried on (PR #273 review).
fn guard_the_rest_in(seq: &mut Vec<StructuredBlock>, labels: &mut Vec<bool>, falls: bool) -> usize {
    use StructuredBlock as SB;
    // `part`, `depth` labels inside the branch, ends at label `k` or traps.
    fn leaves(part: &[SB], k: u32) -> bool {
        let Some((last, before)) = part.split_last() else {
            return false;
        };
        // A guard on the way (`if c { fail }`) falls through or traps.
        let straight = before.iter().all(|b| match b {
            SB::Instruction(w) => !matches!(
                w,
                WasmInstr::Br(_)
                    | WasmInstr::BrIf(_)
                    | WasmInstr::BrTable { .. }
                    | WasmInstr::Return
                    | WasmInstr::Unreachable
            ),
            SB::IfElse {
                block_type: BlockType::Empty,
                then_body,
                else_body,
            } => only_traps(then_body) && else_body.is_empty(),
            _ => false,
        });
        straight
            && match last {
                SB::Instruction(WasmInstr::Br(t)) => *t == k,
                SB::Instruction(WasmInstr::Unreachable) => true,
                SB::IfElse {
                    block_type: BlockType::Empty,
                    then_body,
                    else_body,
                } => leaves(then_body, k + 1) && leaves(else_body, k + 1),
                _ => false,
            }
    }
    let mut n = 0;
    for j in 0..seq.len() {
        // Where the code after `seq[j]` leads.
        let after = &seq[j + 1..];
        let lands = if after.is_empty() {
            falls
        } else {
            lands_on_a_trap(after)
        };
        let mut inside = |body: &mut Vec<SB>, label: bool| {
            labels.push(label);
            let n = guard_the_rest_in(body, labels, lands);
            labels.pop();
            n
        };
        match &mut seq[j] {
            SB::Block { body, .. } => n += inside(body, lands),
            // A branch to a loop goes round again.
            SB::Loop { body, .. } => n += inside(body, false),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                n += inside(then_body, lands);
                n += inside(else_body, lands);
            }
            _ => {}
        }
    }
    // From the last: the rest of an earlier branch then ends in the later one.
    for i in (0..seq.len()).rev() {
        let SB::Instruction(WasmInstr::BrIf(k)) = seq[i] else {
            continue;
        };
        let to_a_trap = labels
            .len()
            .checked_sub(1 + k as usize)
            .is_some_and(|at| labels[at]);
        if to_a_trap {
            cov_mark::hit!(branch_to_a_trap_is_left);
            continue;
        }
        if k == 0 || !leaves(&seq[i + 1..], k) {
            continue;
        }
        let Some(rest) = shift_free_branches(&seq[i + 1..], 0) else {
            continue;
        };
        cov_mark::hit!(rest_of_block_guarded);
        seq.truncate(i);
        seq.push(SB::Instruction(WasmInstr::I32Eqz));
        seq.push(SB::IfElse {
            block_type: BlockType::Empty,
            then_body: rest,
            else_body: Vec::new(),
        });
        seq.push(SB::Instruction(WasmInstr::Br(k)));
        n += 1;
    }
    n
}

/// A block whose first branch skips the rest of it, the rest being checks
/// that trap,
///
/// ```text
/// block  A  c  br_if 0  B  t  br_if k  end
/// ```
///
/// with `k` a label that lands on a trap, is `block  A  if !c { B  t  br_if
/// k+1 }  end`: the contract's `if !c { if t { panic!() } }` as a build not
/// passed through `wasm-opt` has it (issue #66). The walk passed over both
/// branches, so the check and its `if` were lost. As an `if`, the arm's
/// check is written under it where the test is read exactly.
///
/// `A` and `B` are straight-line code, and `B` ends in a branch; every
/// branch of `B` is a `br_if` to a label that lands on a trap. `A` leaves
/// the condition and nothing else (`call_arity` gives a call's operands
/// and results): `B` then starts from an empty stack, as an `if` arm does.
///
/// The rewrite gives the walk an `if` to read, with all that is in it. So,
/// as for a region on a `u32` parameter, it is taken only where that is
/// read exactly: the skip's own test is one of a parameter the walk reads
/// from the local it arrived in, and the whole function is made of what
/// [`reads_only_proven_tests`] lists. Elsewhere the `if` came out with a
/// hole for its test and an unconditional `panic!()` under it, a raw
/// `n >= 8589934592`, or a constant for a value set under it (PR #285
/// review). Returns how many it rewrote.
pub fn nest_checks_behind_a_skip(
    seq: &mut [StructuredBlock],
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
    tests: &U32Tests<'_>,
) -> usize {
    if reads_only_proven_tests(seq, tests).is_none() {
        cov_mark::hit!(skip_left_in_a_function_not_read_exactly);
        return 0;
    }
    nest_checks_in(seq, &mut Vec::new(), false, call_arity, tests)
}

/// [`nest_checks_behind_a_skip`] for `seq` inside `labels`, innermost last:
/// whether a branch to each lands on a trap. `falls`: whether the end of
/// `seq` does.
fn nest_checks_in(
    seq: &mut [StructuredBlock],
    labels: &mut Vec<bool>,
    falls: bool,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
    tests: &U32Tests<'_>,
) -> usize {
    use StructuredBlock as SB;
    // Straight-line code that leaves one value on an empty stack.
    let leaves_one = |part: &[SB]| {
        let mut depth = 0u32;
        for b in part {
            let SB::Instruction(w) = b else {
                return false;
            };
            let Some((pops, pushes)) = stack_effect(w, call_arity) else {
                return false;
            };
            let Some(d) = depth.checked_sub(pops) else {
                return false;
            };
            depth = d + pushes;
        }
        depth == 1
    };
    let straight = |b: &SB| {
        matches!(b, SB::Instruction(w) if !matches!(
            w,
            WasmInstr::Br(_)
                | WasmInstr::BrIf(_)
                | WasmInstr::BrTable { .. }
                | WasmInstr::Return
                | WasmInstr::Unreachable
        ))
    };
    let mut n = 0;
    for j in 0..seq.len() {
        let after = &seq[j + 1..];
        let lands = if after.is_empty() {
            falls
        } else {
            lands_on_a_trap(after)
        };
        match &mut seq[j] {
            SB::Block { block_type, body } => {
                labels.push(lands);
                n += nest_checks_in(body, labels, lands, call_arity, tests);
                // `labels` as the body sees them: its own block last.
                let to_a_trap = |k: u32| {
                    k >= 1
                        && labels
                            .len()
                            .checked_sub(1 + k as usize)
                            .is_some_and(|at| labels[at])
                };
                let skip = body
                    .iter()
                    .position(|b| !straight(b))
                    .filter(|&at| matches!(body[at], SB::Instruction(WasmInstr::BrIf(0))));
                if let Some(at) = skip
                    && matches!(block_type, BlockType::Empty)
                    && leaves_one(&body[..at])
                    // The skip is on a test of a parameter read exactly.
                    && reads_only_proven_tests(&body[..=at], tests) == Some(true)
                    && body[at + 1..].iter().all(|b| {
                        straight(b)
                            || matches!(b, SB::Instruction(WasmInstr::BrIf(k)) if to_a_trap(*k))
                    })
                    && matches!(body.last(), Some(SB::Instruction(WasmInstr::BrIf(_))))
                    && let Some(rest) = shift_free_branches(&body[at + 1..], 0)
                {
                    cov_mark::hit!(checks_behind_a_skip_nested);
                    body.truncate(at);
                    body.push(SB::Instruction(WasmInstr::I32Eqz));
                    body.push(SB::IfElse {
                        block_type: BlockType::Empty,
                        then_body: rest,
                        else_body: Vec::new(),
                    });
                    n += 1;
                }
                labels.pop();
            }
            SB::Loop { body, .. } => {
                labels.push(false);
                n += nest_checks_in(body, labels, false, call_arity, tests);
                labels.pop();
            }
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                labels.push(lands);
                n += nest_checks_in(then_body, labels, lands, call_arity, tests);
                n += nest_checks_in(else_body, labels, lands, call_arity, tests);
                labels.pop();
            }
            _ => {}
        }
    }
    n
}

/// A helper that is one block with several ways out,
///
/// ```text
/// block  A  c1  br_if 0  B  c2  br_if 0  C  end
/// ```
///
/// is `A  if !c1 { B  if !c2 { C } }`. The walk reads the first `br_if` so and
/// passes over the others, so `C` ran whatever `c2` was (issue #66: aqua's
/// `kill_claim` lets in the pause admin, the emergency pause admins and the
/// admin, and lost the second). Only for a block that is the helper's whole
/// body, each way out after the first behind a call of its own: an argument
/// check has none.
pub fn nest_block_exits(seq: &mut [StructuredBlock]) -> bool {
    use StructuredBlock as SB;
    fn nest(body: &[SB]) -> Option<Vec<SB>> {
        let Some(at) = body
            .iter()
            .position(|b| matches!(b, SB::Instruction(WasmInstr::BrIf(0))))
        else {
            return Some(body.to_vec());
        };
        let mut out = body[..at].to_vec();
        out.push(SB::Instruction(WasmInstr::I32Eqz));
        out.push(SB::IfElse {
            block_type: BlockType::Empty,
            then_body: shift_free_branches(&nest(&body[at + 1..])?, 0)?,
            else_body: Vec::new(),
        });
        Some(out)
    }
    let [
        SB::Block {
            block_type: BlockType::Empty,
            body,
        },
    ] = seq
    else {
        return false;
    };
    let mut segments = body.split(|b| matches!(b, SB::Instruction(WasmInstr::BrIf(0))));
    segments.next();
    let calls = |part: &[SB]| {
        part.iter()
            .any(|b| matches!(b, SB::Instruction(WasmInstr::Call(_))))
    };
    let segments: Vec<&[SB]> = segments.collect();
    if segments.len() < 2 || !segments.iter().all(|s| calls(s)) {
        return false;
    }
    let Some(nested) = nest(body) else {
        return false;
    };
    cov_mark::hit!(block_exits_nested);
    *body = nested;
    true
}

/// Specialize a helper to the constants it is called with (`constants`, by
/// parameter): an `if` on one of them is the arm it takes (issue #66: aqua's
/// `has_role(addr, role)` reads the emergency pause admins' list for role 5
/// and the role's one address for any other, and the walk ran both, taking
/// the list for the admin). A parameter the helper writes is not known.
/// Returns how many `if`s it resolved.
///
/// Code after an arm that leaves is dead and goes. A block left with one
/// constant way out becomes the value `if` it is ([`value_exit_as_if`]).
pub fn specialize_constant_params(
    seq: &mut Vec<StructuredBlock>,
    constants: &std::collections::HashMap<u32, i32>,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> usize {
    let mut written = std::collections::HashSet::new();
    written_locals(seq, &mut written);
    let constants: std::collections::HashMap<u32, i32> = constants
        .iter()
        .filter(|(l, _)| !written.contains(l))
        .map(|(l, v)| (*l, *v))
        .collect();
    if constants.is_empty() {
        return 0;
    }
    specialize_in(seq, &constants, call_arity)
}

fn specialize_in(
    seq: &mut Vec<StructuredBlock>,
    constants: &std::collections::HashMap<u32, i32>,
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> usize {
    use StructuredBlock as SB;
    let mut n = 0;
    let mut i = 0;
    while i < seq.len() {
        if let SB::IfElse {
            block_type,
            then_body,
            else_body,
        } = &seq[i]
            && let Some((start, taken)) = constant_condition(&seq[..i], constants)
        {
            let arm = if taken { then_body } else { else_body };
            let flat = unshift_branches(arm, 0).unwrap_or_else(|| {
                vec![SB::Block {
                    block_type: block_type.clone(),
                    body: arm.clone(),
                }]
            });
            let leaves = matches!(
                flat.last(),
                Some(SB::Instruction(
                    WasmInstr::Br(_) | WasmInstr::Return | WasmInstr::Unreachable
                ))
            );
            cov_mark::hit!(constant_param_if_resolved);
            n += 1;
            let after = start + flat.len();
            seq.splice(start..=i, flat);
            if leaves {
                seq.truncate(after);
            }
            i = start;
            continue;
        }
        let mut as_if = None;
        match &mut seq[i] {
            SB::Block { block_type, body } => {
                let k = specialize_in(body, constants, call_arity);
                n += k;
                if k > 0 {
                    // A block nothing branches to any more is its body.
                    as_if = unshift_branches(body, 0).or_else(|| {
                        matches!(block_type, BlockType::Value(_))
                            .then(|| value_exit_as_if(block_type, body, call_arity))
                            .flatten()
                    });
                }
            }
            SB::Loop { body, .. } => n += specialize_in(body, constants, call_arity),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                n += specialize_in(then_body, constants, call_arity);
                n += specialize_in(else_body, constants, call_arity);
            }
            _ => {}
        }
        if let Some(flat) = as_if {
            let k = flat.len();
            seq.splice(i..=i, flat);
            i += k;
        } else {
            i += 1;
        }
    }
    n
}

/// The instructions ending `before` that push one constant, the condition of
/// the `if` after them: where they start, and whether it holds.
fn constant_condition(
    before: &[StructuredBlock],
    constants: &std::collections::HashMap<u32, i32>,
) -> Option<(usize, bool)> {
    const LONGEST: usize = 8;
    (1..=before.len().min(LONGEST)).find_map(|k| {
        let start = before.len() - k;
        let mut stack: Vec<i32> = Vec::new();
        let mut read = false;
        for b in &before[start..] {
            let StructuredBlock::Instruction(w) = b else {
                return None;
            };
            match w {
                WasmInstr::I32Const(v) => stack.push(*v),
                WasmInstr::LocalGet(l) => {
                    stack.push(*constants.get(l)?);
                    read = true;
                }
                WasmInstr::I32Eqz => {
                    let v = stack.pop()?;
                    stack.push((v == 0) as i32);
                }
                w => {
                    let b = stack.pop()?;
                    let a = stack.pop()?;
                    stack.push(match w {
                        WasmInstr::I32And => a & b,
                        WasmInstr::I32Eq => (a == b) as i32,
                        WasmInstr::I32Ne => (a != b) as i32,
                        WasmInstr::I32LtU => ((a as u32) < b as u32) as i32,
                        WasmInstr::I32GtU => (a as u32 > b as u32) as i32,
                        WasmInstr::I32LeU => (a as u32 <= b as u32) as i32,
                        WasmInstr::I32GeU => (a as u32 >= b as u32) as i32,
                        _ => return None,
                    });
                }
            }
        }
        match stack.as_slice() {
            [v] if read => Some((start, *v != 0)),
            _ => None,
        }
    })
}

/// A value block with one early way out, carrying a constant:
///
/// ```text
/// block (result t)  P  t.const v  C  br_if 0  drop  X  [br 0]  end
/// ```
///
/// is `P  C  if (result t) { t.const v } else { X }`. `P`, `C` and `X` are
/// straight-line, and leave nothing, the condition and the value on the
/// stack.
fn value_exit_as_if(
    block_type: &BlockType,
    body: &[StructuredBlock],
    call_arity: &dyn Fn(u32) -> Option<(u32, u32)>,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let body = match body {
        [rest @ .., SB::Instruction(WasmInstr::Br(0))] => rest,
        body => body,
    };
    // Operands `part` leaves, never reaching below where it starts.
    let height = |part: &[SB]| -> Option<u32> {
        part.iter().try_fold(0u32, |h, b| match b {
            SB::Instruction(WasmInstr::BrIf(_)) => None,
            SB::Instruction(w) => {
                let (pop, push) = stack_effect(w, call_arity)?;
                Some(h.checked_sub(pop)? + push)
            }
            _ => None,
        })
    };
    let exit = body
        .iter()
        .position(|b| matches!(b, SB::Instruction(WasmInstr::BrIf(0))))?;
    let (before, after) = (&body[..exit], &body[exit + 1..]);
    let [SB::Instruction(WasmInstr::Drop), value @ ..] = after else {
        return None;
    };
    if height(value) != Some(1) {
        return None;
    }
    let at = before.iter().enumerate().find_map(|(k, b)| {
        (matches!(
            b,
            SB::Instruction(WasmInstr::I32Const(_) | WasmInstr::I64Const(_))
        ) && height(&before[..k]) == Some(0)
            && height(&before[k + 1..]) == Some(1))
        .then_some(k)
    })?;
    cov_mark::hit!(value_exit_became_an_if);
    let mut out = before[..at].to_vec();
    out.extend_from_slice(&before[at + 1..]);
    out.push(SB::IfElse {
        block_type: block_type.clone(),
        then_body: vec![before[at].clone()],
        else_body: value.to_vec(),
    });
    Some(out)
}

/// `seq` holds a `return`, at any depth.
fn holds_return(seq: &[StructuredBlock]) -> bool {
    seq.iter().any(|b| match b {
        StructuredBlock::Instruction(w) => matches!(w, WasmInstr::Return),
        StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
            holds_return(body)
        }
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => holds_return(then_body) || holds_return(else_body),
        _ => false,
    })
}

/// `seq`, `depth` labels inside itself, with each branch to `trap` (a label
/// counted from `seq`'s own level) a trap. `None` when any other branch
/// leaves `seq`.
fn trap_branches(
    seq: &[StructuredBlock],
    depth: u32,
    trap: Option<u32>,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let unreachable = || SB::Instruction(WasmInstr::Unreachable);
    seq.iter()
        .map(|b| {
            Some(match b {
                SB::Instruction(WasmInstr::Br(k)) if *k >= depth => {
                    (Some(k - depth) == trap).then(unreachable)?
                }
                SB::Instruction(WasmInstr::BrIf(k)) if *k >= depth => (Some(k - depth) == trap)
                    .then(|| SB::IfElse {
                        block_type: BlockType::Empty,
                        then_body: vec![unreachable()],
                        else_body: Vec::new(),
                    })?,
                SB::Instruction(WasmInstr::BrTable { targets, default })
                    if targets
                        .iter()
                        .chain(std::iter::once(default))
                        .any(|k| *k >= depth) =>
                {
                    return None;
                }
                SB::Block { block_type, body } => SB::Block {
                    block_type: block_type.clone(),
                    body: trap_branches(body, depth + 1, trap)?,
                },
                SB::Loop { block_type, body } => SB::Loop {
                    block_type: block_type.clone(),
                    body: trap_branches(body, depth + 1, trap)?,
                },
                SB::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => SB::IfElse {
                    block_type: block_type.clone(),
                    then_body: trap_branches(then_body, depth + 1, trap)?,
                    else_body: trap_branches(else_body, depth + 1, trap)?,
                },
                other => other.clone(),
            })
        })
        .collect()
}

/// `seq` is straight-line code ending in a trap: the failing path of a
/// guard (`i64.const e; call fail; unreachable`, or a bare `unreachable`).
fn only_traps(seq: &[StructuredBlock]) -> bool {
    matches!(
        seq.last(),
        Some(StructuredBlock::Instruction(WasmInstr::Unreachable))
    ) && seq.iter().all(|b| match b {
        StructuredBlock::Instruction(w) => !matches!(
            w,
            WasmInstr::Br(_)
                | WasmInstr::BrIf(_)
                | WasmInstr::BrTable { .. }
                | WasmInstr::Return
                | WasmInstr::LocalSet(_)
                | WasmInstr::LocalTee(_)
                | WasmInstr::GlobalSet(_)
        ),
        _ => false,
    })
}

/// `seq`, where a branch lands, is straight-line code that ends in a trap:
/// a contract error, a `panic!("msg")`, a bare `unreachable`, or the one the
/// compiler puts after a call that does not return.
fn lands_on_a_trap(seq: &[StructuredBlock]) -> bool {
    use StructuredBlock as SB;
    let Some((last, before)) = seq.split_last() else {
        return false;
    };
    matches!(
        last,
        SB::Instruction(WasmInstr::Unreachable) | SB::SafetyNetUnreachable
    ) && before.iter().all(|b| {
        matches!(b, SB::Instruction(w)
            if !matches!(w, WasmInstr::Br(_) | WasmInstr::BrIf(_)
                | WasmInstr::BrTable { .. } | WasmInstr::Return))
    })
}

/// In a helper that returns nothing, `if c { A } else { B }` as a compiler
/// lays it out, one block in another, or one block at the helper's top:
///
/// ```text
/// block                                     block
///   block  pre; br_if 0 (not c); A; br 1  end    pre; br_if 0 (not c); A; return
///   B                                       end
/// end                                       B
/// ```
///
/// The walk reads neither the `br 1` nor the `return` as an exit, so `B`
/// ran after `A` on every path (issue #66: both stores of `if has(&k) {
/// set(w) } else { set(x) }`, in every build not passed through `wasm-opt`,
/// which writes the `if` itself). Written as the `if` it is, innermost
/// first. Only where `arms` says that both do something the output must
/// show: an `if` that only picks a value is read off its own shape by the
/// recognizers of the SDK's conversions. And only where the one branch to
/// `B` is that `br_if`. Returns how many it rewrote.
///
/// A function of its own is rebuilt by [`restructure_regions`] instead.
pub fn helper_blocks_as_if_else(body: &mut Vec<StructuredBlock>, arms: ActingArms<'_>) -> usize {
    let mut n = nested_blocks_as_if_else(body, arms);
    if let Some(new_body) = two_arms(body, &WasmInstr::Return, arms) {
        *body = new_body;
        n += 1;
    }
    n
}

/// The blocks in `seq` laid out as [`helper_blocks_as_if_else`] says.
fn nested_blocks_as_if_else(seq: &mut [StructuredBlock], arms: ActingArms<'_>) -> usize {
    use StructuredBlock as SB;
    let mut n = 0;
    for b in seq.iter_mut() {
        match b {
            SB::Block { block_type, body } => {
                n += nested_blocks_as_if_else(body, arms);
                if matches!(block_type, BlockType::Empty)
                    && let Some(new_body) = two_arms(body, &WasmInstr::Br(1), arms)
                {
                    *body = new_body;
                    n += 1;
                }
            }
            SB::Loop { body, .. } => n += nested_blocks_as_if_else(body, arms),
            SB::IfElse {
                then_body,
                else_body,
                ..
            } => {
                n += nested_blocks_as_if_else(then_body, arms);
                n += nested_blocks_as_if_else(else_body, arms);
            }
            _ => {}
        }
    }
    n
}

/// `body`, a block in it ending in `exit`, with that block's code and what
/// follows it as the two arms of an `if`.
fn two_arms(
    body: &[StructuredBlock],
    exit: &WasmInstr,
    arms: ActingArms<'_>,
) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    let leaves = |b: Option<&SB>| match (b, exit) {
        (Some(SB::Instruction(WasmInstr::Br(k))), WasmInstr::Br(to)) => k == to,
        (Some(SB::Instruction(WasmInstr::Return)), WasmInstr::Return) => true,
        _ => false,
    };
    let at = body.iter().position(
        |b| matches!(b, SB::Block { block_type: BlockType::Empty, body } if leaves(body.last())),
    )?;
    let SB::Block { body: inner, .. } = &body[at] else {
        return None;
    };
    let test = inner
        .iter()
        .position(|b| matches!(b, SB::Instruction(WasmInstr::BrIf(0))))?;
    let (pre, arm) = (&inner[..test], &inner[test + 1..inner.len() - 1]);
    let rest = &body[at + 1..];
    if !arms(arm, rest) {
        return None;
    }
    // `pre` moves out of the inner block; the arm changes that block for
    // the `if`. Neither may branch to where the block ended, `B`.
    let pre = unshift_branches(pre, 0)?;
    unshift_branches(arm, 0)?;
    let mut out = body[..at].to_vec();
    out.extend(pre);
    out.push(SB::IfElse {
        block_type: BlockType::Empty,
        then_body: shift_free_branches(rest, 0)?,
        else_body: arm.to_vec(),
    });
    Some(out)
}

/// `seq` with every branch past its own labels (a target `>= depth`)
/// moved one label further out; `None` for a `br_table` with such a
/// target.
fn shift_free_branches(seq: &[StructuredBlock], depth: u32) -> Option<Vec<StructuredBlock>> {
    use StructuredBlock as SB;
    seq.iter()
        .map(|b| {
            Some(match b {
                SB::Instruction(WasmInstr::Br(k)) if *k >= depth => {
                    SB::Instruction(WasmInstr::Br(k + 1))
                }
                SB::Instruction(WasmInstr::BrIf(k)) if *k >= depth => {
                    SB::Instruction(WasmInstr::BrIf(k + 1))
                }
                SB::Instruction(WasmInstr::BrTable { targets, default })
                    if targets
                        .iter()
                        .chain(std::iter::once(default))
                        .any(|k| *k >= depth) =>
                {
                    return None;
                }
                SB::Block { block_type, body } => SB::Block {
                    block_type: block_type.clone(),
                    body: shift_free_branches(body, depth + 1)?,
                },
                SB::Loop { block_type, body } => SB::Loop {
                    block_type: block_type.clone(),
                    body: shift_free_branches(body, depth + 1)?,
                },
                SB::IfElse {
                    block_type,
                    then_body,
                    else_body,
                } => SB::IfElse {
                    block_type: block_type.clone(),
                    then_body: shift_free_branches(then_body, depth + 1)?,
                    else_body: shift_free_branches(else_body, depth + 1)?,
                },
                other => other.clone(),
            })
        })
        .collect()
}

#[cfg(test)]
fn has_forward_branch(seq: &[StructuredBlock]) -> bool {
    seq.iter().any(|b| match b {
        StructuredBlock::Instruction(WasmInstr::Br(_) | WasmInstr::BrIf(_)) => true,
        StructuredBlock::Block { body, .. } => has_forward_branch(body),
        StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } => has_forward_branch(then_body) || has_forward_branch(else_body),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pattern::structurize::structurize;
    use WasmInstr::*;

    fn blk() -> WasmInstr {
        Block {
            block_type: BlockType::Empty,
        }
    }

    /// Two arms laid out as blocks are an `if`: the arm the `br_if` skips
    /// to is its `then`, one label deeper, and the code before the test
    /// moves out of the block it was in.
    #[test]
    fn two_arms_laid_out_as_blocks_are_an_if() {
        use WasmInstr as W;
        let i = StructuredBlock::Instruction;
        let block = |body: Vec<StructuredBlock>| StructuredBlock::Block {
            block_type: BlockType::Empty,
            body,
        };
        let acts = |a: &[StructuredBlock], b: &[StructuredBlock]| {
            let calls = |s: &[StructuredBlock]| {
                s.iter()
                    .any(|b| matches!(b, StructuredBlock::Instruction(W::Call(_))))
            };
            calls(a) && calls(b)
        };
        let laid_out = |exit: W, arm: W| {
            vec![
                block(vec![
                    i(W::BrIf(2)),
                    i(W::LocalGet(0)),
                    i(W::BrIf(0)),
                    i(arm),
                    i(exit),
                ]),
                i(W::Call(2)),
                i(W::BrIf(1)),
            ]
        };
        let want = vec![
            i(W::BrIf(1)),
            i(W::LocalGet(0)),
            StructuredBlock::IfElse {
                block_type: BlockType::Empty,
                then_body: vec![i(W::Call(2)), i(W::BrIf(2))],
                else_body: vec![i(W::Call(1))],
            },
        ];
        // In a block, left by `br 1`.
        let mut seq = vec![block(laid_out(W::Br(1), W::Call(1)))];
        assert_eq!(helper_blocks_as_if_else(&mut seq, &acts), 1);
        assert_eq!(
            format!("{seq:?}"),
            format!("{:?}", vec![block(want.clone())])
        );
        // At the helper's top, left by `return`.
        let mut seq = laid_out(W::Return, W::Call(1));
        assert_eq!(helper_blocks_as_if_else(&mut seq, &acts), 1);
        assert_eq!(format!("{seq:?}"), format!("{want:?}"));
        // An arm that does nothing, a `br 1` at the top, and a second way
        // to the other arm are left as they are.
        for mut seq in [
            laid_out(W::Return, W::Nop),
            laid_out(W::Br(1), W::Call(1)),
            {
                let mut seq = laid_out(W::Return, W::Call(1));
                if let StructuredBlock::Block { body, .. } = &mut seq[0] {
                    body.insert(4, i(W::BrIf(0)));
                }
                seq
            },
        ] {
            let before = format!("{seq:?}");
            assert_eq!(helper_blocks_as_if_else(&mut seq, &acts), 0);
            assert_eq!(format!("{seq:?}"), before);
        }
    }

    /// A `br_table` is its tests: a case branches where the table has it,
    /// and everything else goes to the default.
    #[test]
    fn a_switch_is_written_as_its_tests() {
        use WasmInstr as W;
        let i = StructuredBlock::Instruction;
        let switch = |targets: Vec<u32>| {
            vec![StructuredBlock::Block {
                block_type: BlockType::Empty,
                body: vec![
                    i(W::LocalGet(0)),
                    i(W::BrTable {
                        targets,
                        default: 2,
                    }),
                ],
            }]
        };
        let mut seq = switch(vec![1, 0]);
        assert!(switches_to_tests(&mut seq, 7, &|_| true));
        let want = [
            W::LocalGet(0),
            W::LocalSet(7),
            W::LocalGet(7),
            W::I32Const(0),
            W::I32Eq,
            W::BrIf(1),
            W::LocalGet(7),
            W::I32Const(1),
            W::I32Eq,
            W::BrIf(0),
            W::Br(2),
        ];
        let StructuredBlock::Block { body, .. } = &seq[0] else {
            panic!("a block");
        };
        assert_eq!(format!("{body:?}"), format!("{:?}", want.map(i).to_vec()));
        // A wide table, and no table, are left as they are.
        for mut seq in [switch(vec![0, 1, 0, 1, 0]), vec![i(W::Nop)]] {
            let before = format!("{seq:?}");
            assert!(!switches_to_tests(&mut seq, 7, &|_| true));
            assert_eq!(format!("{seq:?}"), before);
        }
    }

    /// A value block's `br` stores its one result in the synthetic local; a
    /// `br` that leaves an extra operand under it (which the branch would
    /// discard) refuses.
    #[test]
    fn value_block_lowering_refuses_operands_a_branch_discards() {
        let i = |w| StructuredBlock::Instruction(w);
        let clean = vec![
            StructuredBlock::Block {
                block_type: BlockType::Empty,
                body: vec![i(I32Const(1)), i(Br(1))],
            },
            i(I32Const(0)),
        ];
        let out = lower_value_block(&clean, 9, &|_| None).expect("lowered");
        let StructuredBlock::Block { body, .. } = &out[0] else {
            panic!("{out:?}")
        };
        assert!(matches!(
            body[..],
            [_, StructuredBlock::Instruction(LocalSet(9)), _]
        ));
        assert!(matches!(
            out.last(),
            Some(StructuredBlock::Instruction(LocalSet(9)))
        ));

        let leftover = vec![
            StructuredBlock::Block {
                block_type: BlockType::Empty,
                body: vec![i(I32Const(99)), i(I32Const(1)), i(Br(1))],
            },
            i(I32Const(0)),
        ];
        assert!(lower_value_block(&leftover, 9, &|_| None).is_none());
        // A call whose effect is unknown refuses too.
        let call = vec![i(Call(3)), i(I32Const(0))];
        assert!(lower_value_block(&call, 9, &|_| None).is_none());
        assert!(lower_value_block(&call, 9, &|_| Some((0, 0))).is_some());
    }

    /// `block { block { c; br_if 0; A; br 1 } B } C` — the inner `br 1`
    /// joins the two paths at the outer block's end.
    #[test]
    fn diamond_joins_after_both_arms() {
        let mut body = structurize(&[
            blk(),
            blk(),
            LocalGet(0),
            BrIf(0),
            Call(1),
            LocalSet(1),
            Br(1),
            End,
            I32Const(2),
            LocalSet(1),
            End,
            LocalGet(1),
            Drop,
        ]);
        let o = restructure_regions(&mut body, &|_| true, &[], &[], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        assert!(!has_forward_branch(&body), "{body:#?}");
        assert!(
            matches!(body[0], StructuredBlock::Instruction(LocalGet(0))),
            "{body:#?}"
        );
        let StructuredBlock::IfElse {
            then_body,
            else_body,
            ..
        } = &body[1]
        else {
            panic!("{body:#?}")
        };
        assert!(matches!(
            then_body[..],
            [StructuredBlock::Instruction(I32Const(2)), _]
        ));
        assert!(matches!(
            else_body[..],
            [StructuredBlock::Instruction(Call(1)), _]
        ));
        assert!(matches!(body[2], StructuredBlock::Instruction(LocalGet(1))));
    }

    /// A join region that calls nothing the caller accepts is rewritten when
    /// it branches on a decoded `bool` parameter's local, and only then.
    #[test]
    fn region_branching_on_a_user_bool_is_rewritten() {
        let diamond = || {
            structurize(&[
                blk(),
                blk(),
                LocalGet(5),
                I32Const(1),
                I32And,
                BrIf(0),
                Call(1),
                LocalSet(6),
                Br(1),
                End,
                Call(2),
                LocalSet(6),
                End,
                LocalGet(6),
                Drop,
            ])
        };
        let mut body = diamond();
        let o = restructure_regions(&mut body, &|_| false, &[5], &[], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        assert!(!has_forward_branch(&body), "{body:#?}");
        let mut body = diamond();
        let o = restructure_regions(&mut body, &|_| false, &[7], &[], &|_| false);
        assert_eq!(o.regions, 0, "{o:?}");
        let mut body = diamond();
        let o = restructure_regions(&mut body, &|_| false, &[], &[], &|_| false);
        assert_eq!(o.regions, 0, "{o:?}");
    }

    /// A join region that calls nothing the caller accepts is rewritten when
    /// it branches on a `u32` parameter's local compared with a constant in
    /// one of the forms read exactly, and only then.
    #[test]
    fn region_branching_on_a_u32_parameter_is_rewritten() {
        let region = |test: &[WasmInstr]| {
            let mut code = vec![blk(), blk()];
            code.extend_from_slice(test);
            code.extend_from_slice(&[
                BrIf(0),
                Call(1),
                LocalSet(6),
                Br(1),
                End,
                Call(2),
                LocalSet(6),
                End,
                LocalGet(6),
                Drop,
            ]);
            structurize(&code)
        };
        let regions = |test: &[WasmInstr], locals: &[u32]| {
            let mut body = region(test);
            let o = restructure_regions_with_u32(
                &mut body,
                &|_| false,
                &ParamLocals {
                    u32s: Some(U32Tests {
                        locals,
                        i32_locals: &[],
                        vec_locals: &[],
                        len_call: &|f| f == 9,
                        plain_call: &|f| f < 10,
                    }),
                    ..Default::default()
                },
                &|_| false,
            );
            assert_eq!(o.regions == 1, !has_forward_branch(&body), "{body:#?}");
            o.regions
        };
        let mask = I64Const(U32_PAYLOAD_MASK as i64);
        // `n < 4`, `n >= 3`, `n == 3`, `n != 3`.
        let lt = [LocalGet(0), I64Const(4 << 32), I64LtU];
        let ge = [LocalGet(0), I64Const((3 << 32) - 1), I64GtU];
        let eq = [LocalGet(0), mask.clone(), I64And, I64Const(3 << 32), I64Eq];
        let ne = [LocalGet(0), mask.clone(), I64And, I64Const(3 << 32), I64Ne];
        for test in [&lt[..], &ge[..], &eq[..], &ne[..]] {
            assert_eq!(regions(test, &[0]), 1, "{test:?}");
            // Not a `u32` parameter's local.
            assert_eq!(regions(test, &[1]), 0, "{test:?}");
            assert_eq!(regions(test, &[]), 0, "{test:?}");
        }
        // `n >= 4` and `n <= 3` written with the other two compares.
        let ge2 = [LocalGet(0), I64Const(4 << 32), I64GeU];
        let le = [LocalGet(0), I64Const((3 << 32) | 0xFFFF_FFFF), I64LeU];
        for test in [&ge2[..], &le[..]] {
            assert_eq!(regions(test, &[0]), 1, "{test:?}");
            assert_eq!(regions(test, &[1]), 0, "{test:?}");
        }
        // A constant of another shape: at the same payload the tag decides.
        assert_eq!(regions(&[LocalGet(0), I64Const(4 << 32), I64GtU], &[0]), 0);
        assert_eq!(regions(&[LocalGet(0), I64Const(4 << 32), I64LeU], &[0]), 0);
        assert_eq!(
            regions(
                &[LocalGet(0), I64Const((3 << 32) | 0xFFFF_FFFF), I64GeU],
                &[0]
            ),
            0
        );
        assert_eq!(
            regions(&[LocalGet(0), I64Const((4 << 32) | 4), I64LtU], &[0]),
            0
        );
        // A signed compare: a payload of `2^31` or more is a negative `Val`.
        assert_eq!(regions(&[LocalGet(0), I64Const(4 << 32), I64LtS], &[0]), 0);
        // Unmasked, an equality with `N << 32` never holds.
        assert_eq!(regions(&[LocalGet(0), I64Const(3 << 32), I64Eq], &[0]), 0);
        // Another mask (`n as u8 != 4`).
        let byte = [
            LocalGet(0),
            I64Const(0xFF << 32),
            I64And,
            I64Const(4 << 32),
            I64Ne,
        ];
        assert_eq!(regions(&byte, &[0]), 0);
    }

    /// A join region that branches on the length of a `Vec` parameter,
    /// compared with a constant as the host returned it, is rewritten: by
    /// order in the four directions the high half decides, and for equality
    /// under the payload mask. The length of anything else is not.
    #[test]
    fn region_branching_on_the_length_of_a_vec_parameter_is_rewritten() {
        let regions = |test: &[WasmInstr], vec_locals: &[u32]| {
            let mut code = vec![blk(), blk()];
            code.extend_from_slice(test);
            code.extend_from_slice(&[
                BrIf(0),
                Call(1),
                LocalSet(6),
                Br(1),
                End,
                Call(2),
                LocalSet(6),
                End,
                LocalGet(6),
                Drop,
            ]);
            let mut body = structurize(&code);
            let o = restructure_regions_with_u32(
                &mut body,
                &|_| false,
                &ParamLocals {
                    u32s: Some(U32Tests {
                        locals: &[],
                        i32_locals: &[],
                        vec_locals,
                        len_call: &|f| f == 9,
                        plain_call: &|f| f < 10,
                    }),
                    ..Default::default()
                },
                &|_| false,
            );
            assert_eq!(o.regions == 1, !has_forward_branch(&body), "{body:#?}");
            assert_eq!(o.u32_regions, o.regions);
            o.regions
        };
        let mask = I64Const(U32_PAYLOAD_MASK as i64);
        let (low, top) = (2_i64 << 32, (2_i64 << 32) | 0xFFFF_FFFF);
        let order = |k: i64, op: WasmInstr| vec![LocalGet(0), Call(9), I64Const(k), op];
        let equality = |op: WasmInstr| {
            vec![
                LocalGet(0),
                Call(9),
                mask.clone(),
                I64And,
                I64Const(low),
                op,
            ]
        };
        // `len < 2`, `len >= 2`, `len > 2`, `len <= 2`, `len == 2`, `len != 2`.
        for test in [
            order(low, I64LtU),
            order(low, I64GeU),
            order(top, I64GtU),
            order(top, I64LeU),
            equality(I64Eq),
            equality(I64Ne),
        ] {
            assert_eq!(regions(&test, &[0]), 1, "{test:?}");
            // Not a `Vec` parameter's local.
            assert_eq!(regions(&test, &[1]), 0, "{test:?}");
            assert_eq!(regions(&test, &[]), 0, "{test:?}");
        }
        // At the same length the tag decides these.
        for test in [
            order(low, I64GtU),
            order(low, I64LeU),
            order(top, I64LtU),
            order(top, I64GeU),
            order(low | 4, I64LtU),
            order(low, I64LtS),
        ] {
            assert_eq!(regions(&test, &[0]), 0, "{test:?}");
        }
        // Another call's result.
        assert_eq!(
            regions(&[LocalGet(0), Call(8), I64Const(low), I64LtU], &[0]),
            0
        );
        // The length of a value that is not read from the parameter's
        // local right before the call.
        assert_eq!(
            regions(
                &[LocalGet(0), Call(8), Call(9), I64Const(low), I64LtU],
                &[0]
            ),
            0
        );
    }

    /// One thing in the function whose reading is not proven keeps its
    /// regions out, whatever they branch on (PR #282 review).
    #[test]
    fn a_function_with_an_unproven_test_is_not_taken_for_its_u32_branch() {
        use StructuredBlock::Instruction as I;
        let t = U32Tests {
            locals: &[0],
            i32_locals: &[],
            vec_locals: &[],
            len_call: &|f| f == 9,
            plain_call: &|f| f < 10,
        };
        let seq = |parts: &[&[WasmInstr]]| -> Vec<StructuredBlock> {
            parts.concat().into_iter().map(I).collect()
        };
        let mask = I64Const(U32_PAYLOAD_MASK as i64);
        let proven = [LocalGet(0), I64Const(4 << 32), I64LtU, BrIf(1)];
        let tag_check = [
            LocalGet(0),
            I64Const(255),
            I64And,
            I64Const(4),
            I64Ne,
            BrIf(0),
        ];
        let len_is_5 = [
            LocalGet(1),
            Call(9),
            mask.clone(),
            I64And,
            I64Const(5 << 32),
            I64Eq,
            BrIf(1),
        ];
        let ok = |parts: &[&[WasmInstr]]| reads_only_proven_tests(&seq(parts), &t);

        assert_eq!(ok(&[&proven]), Some(true));
        assert_eq!(ok(&[&tag_check, &proven, &len_is_5]), Some(true));
        // Nothing unproven, and no branch on the parameter either.
        assert_eq!(ok(&[&proven[..3]]), Some(false));
        assert_eq!(ok(&[&tag_check, &len_is_5]), Some(false));

        let refused: [&[WasmInstr]; 8] = [
            // A length against a parameter: a `xor` of two `Val`s.
            &[
                LocalGet(1),
                Call(9),
                LocalGet(2),
                I64Xor,
                I64Const(1 << 32),
                I64LtU,
            ],
            // An equality on another parameter (an `i32`), or on what
            // another host call returned (a list element).
            &[LocalGet(2), mask.clone(), I64And, I64Const(-2 << 32), I64Eq],
            &[Call(8), mask.clone(), I64And, I64Const(3 << 32), I64Eq],
            // A length narrowed to a byte.
            &[
                Call(9),
                I64Const(0xFF << 32),
                I64And,
                I64Const(4 << 32),
                I64Ne,
            ],
            // Arithmetic and its overflow check.
            &[LocalGet(3), I64Const(-1), I64Eq],
            &[LocalGet(3), I64Const(1), I64Add],
            // A `u64` encode.
            &[LocalGet(3), I64Const(8), I64Shl, I64Const(6), I64Or],
            // A call that is neither the host's nor a plain panic.
            &[Call(11)],
        ];
        for bad in refused {
            assert_eq!(ok(&[&proven, bad]), None, "{bad:?}");
        }
        // A payload mask that nothing compares.
        assert_eq!(ok(&[&proven, &[LocalGet(0), mask.clone(), I64And]]), None);
        // In a nested block too.
        let nested = [
            seq(&[&proven]),
            vec![StructuredBlock::Block {
                block_type: BlockType::Empty,
                body: seq(&[&[LocalGet(3), I64Const(1), I64Add]]),
            }],
        ]
        .concat();
        assert_eq!(reads_only_proven_tests(&nested, &t), None);
    }

    /// An `i32` parameter is admitted for the masked equality only: by
    /// order its `Val` does not compare as its number does.
    #[test]
    fn an_i32_parameter_is_taken_for_equality_only() {
        use StructuredBlock::Instruction as I;
        let t = U32Tests {
            locals: &[],
            i32_locals: &[0],
            vec_locals: &[],
            len_call: &|f| f == 9,
            plain_call: &|f| f < 10,
        };
        let ok = |code: &[WasmInstr]| {
            let seq: Vec<StructuredBlock> = code.iter().cloned().map(I).collect();
            reads_only_proven_tests(&seq, &t)
        };
        let mask = I64Const(U32_PAYLOAD_MASK as i64);
        let minus_two = I64Const((0xFFFF_FFFEu64 << 32) as i64);
        assert_eq!(
            ok(&[
                LocalGet(0),
                mask.clone(),
                I64And,
                minus_two.clone(),
                I64Eq,
                BrIf(1)
            ]),
            Some(true)
        );
        assert_eq!(
            ok(&[LocalGet(0), mask.clone(), I64And, minus_two, I64Ne, BrIf(1)]),
            Some(true)
        );
        // By order, as a `u32` parameter is taken.
        assert_eq!(ok(&[LocalGet(0), I64Const(4 << 32), I64LtU, BrIf(1)]), None);
        assert_eq!(
            ok(&[LocalGet(0), I64Const((3 << 32) - 1), I64GtU, BrIf(1)]),
            None
        );
        // Another local.
        assert_eq!(
            ok(&[LocalGet(1), mask, I64And, I64Const(1 << 32), I64Eq, BrIf(1)]),
            None
        );
    }

    /// The whole function has to be read exactly, not the region alone: a
    /// `u64` encode after the region keeps it out (PR #282 review: the
    /// store it feeds, read before, came out behind a hole).
    #[test]
    fn region_on_a_u32_parameter_in_a_function_with_more_is_not_rewritten() {
        let code = |tail: &[WasmInstr]| {
            let mut code = vec![
                blk(),
                blk(),
                LocalGet(0),
                I64Const(4 << 32),
                I64LtU,
                BrIf(0),
                Call(1),
                LocalSet(6),
                Br(1),
                End,
                Call(2),
                LocalSet(6),
                End,
            ];
            code.extend_from_slice(tail);
            structurize(&code)
        };
        let regions = |tail: &[WasmInstr]| {
            let mut body = code(tail);
            restructure_regions_with_u32(
                &mut body,
                &|_| false,
                &ParamLocals {
                    u32s: Some(U32Tests {
                        locals: &[0],
                        i32_locals: &[],
                        vec_locals: &[],
                        len_call: &|_| false,
                        plain_call: &|f| f < 10,
                    }),
                    ..Default::default()
                },
                &|_| false,
            )
            .regions
        };
        assert_eq!(regions(&[LocalGet(6), Drop]), 1);
        assert_eq!(
            regions(&[LocalGet(3), I64Const(8), I64Shl, I64Const(6), I64Or, Drop]),
            0
        );
    }

    /// xycloans's `borrow_erc` shape: a `[Void; 2]` fill whose exit arm
    /// runs the rest of the function, keeps its result code in the counter,
    /// and leaves to the join that reads it.
    fn rotated_fill(rest: &[WasmInstr], c0: i32) -> Vec<StructuredBlock> {
        let lp = WasmInstr::Loop {
            block_type: BlockType::Empty,
        };
        let mut code = vec![blk(), I32Const(c0), LocalSet(5), lp, blk()];
        code.extend([LocalGet(5), I32Const(16), I32Ne, BrIf(0)]);
        code.extend_from_slice(rest);
        code.extend([End]);
        code.extend([LocalGet(3), I32Const(48), I32Add, LocalGet(5), I32Add]);
        code.extend([I64Const(2), I64Store(0)]);
        code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(0)]);
        code.extend([End, End, LocalGet(5), Drop]);
        structurize(&code)
    }

    #[test]
    fn rotated_fill_carrying_a_result_is_unrolled() {
        let mut body = rotated_fill(&[Call(9), LocalSet(5), Br(2)], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 1);
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}");
        };
        let flat: Vec<WasmInstr> = outer
            .iter()
            .map(|b| match b {
                StructuredBlock::Instruction(i) => i.clone(),
                other => panic!("not straight-line: {other:#?}"),
            })
            .collect();
        let store = |at: i32| [LocalGet(3), I32Const(at), I32Add, I64Const(2), I64Store(0)];
        let mut want = vec![I32Const(0), LocalSet(5)];
        want.extend(store(48));
        want.extend(store(56));
        // The counter ends at the limit; the rest leaves the outer block.
        want.extend([I32Const(16), LocalSet(5), Call(9), LocalSet(5), Br(0)]);
        // `WasmInstr` has no `PartialEq`; its `Debug` form is exact.
        assert_eq!(format!("{flat:?}"), format!("{want:?}"));
    }

    #[test]
    fn fill_loops_the_loop_models_read_are_kept() {
        // The rest returns: nothing after the loop reads the counter.
        let mut body = rotated_fill(&[Call(9), LocalSet(5), Return], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
        // The rest does not reuse the counter.
        let mut body = rotated_fill(&[Call(9), LocalSet(6), Br(2)], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
        // The counter never reaches the limit exactly.
        let mut body = rotated_fill(&[Call(9), LocalSet(5), Br(2)], 4);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
        // The rest goes back to the loop head.
        let mut body = rotated_fill(&[Call(9), LocalSet(5), Br(1)], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
    }

    /// The Soroswap router's `create_pair` shape (issue #239): the fill's
    /// exit test is an `if` whose then-arm runs the rest once and whose
    /// else-arm stores the next word and goes round.
    fn if_else_fill(rest: &[WasmInstr], c0: i32) -> Vec<StructuredBlock> {
        let lp = WasmInstr::Loop {
            block_type: BlockType::Empty,
        };
        let iff = WasmInstr::If {
            block_type: BlockType::Empty,
        };
        let mut code = vec![blk(), I32Const(c0), LocalSet(5), lp];
        code.extend([LocalGet(5), I32Const(16), I32Eq, iff]);
        code.extend_from_slice(rest);
        code.extend([Else]);
        code.extend([LocalGet(3), I32Const(48), I32Add, LocalGet(5), I32Add]);
        code.extend([I64Const(2), I64Store(0)]);
        code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(1)]);
        code.extend([End, End, End]);
        structurize(&code)
    }

    /// aqua's `withdraw`: the counter is a local nothing has written, and the
    /// buffer the frame's base. A counter written before, a parameter, or one
    /// in another loop may not start at `0`.
    #[test]
    fn a_fill_may_start_from_an_unwritten_counter() {
        let fill = |before: Vec<WasmInstr>| {
            let lp = WasmInstr::Loop {
                block_type: BlockType::Empty,
            };
            let iff = WasmInstr::If {
                block_type: BlockType::Empty,
            };
            let mut code = before;
            code.extend([lp, LocalGet(5), I32Const(16), I32Eq, iff, Call(9), Else]);
            code.extend([LocalGet(3), LocalGet(5), I32Add, I64Const(2), I64Store(0)]);
            code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(1)]);
            code.extend([End, End]);
            structurize(&code)
        };
        let mut body = fill(vec![]);
        assert_eq!(unroll_fill_loops(&mut body, 3), 1);
        assert!(
            format!("{body:?}").contains("I32Const(8)"),
            "the second store: {body:?}"
        );
        assert_eq!(unroll_fill_loops(&mut fill(vec![]), 6), 0);
        let written = vec![Call(1), LocalSet(5), Call(2)];
        assert_eq!(unroll_fill_loops(&mut fill(written), 3), 0);
        let mut looped = vec![StructuredBlock::Loop {
            block_type: BlockType::Empty,
            body: fill(vec![]),
        }];
        assert_eq!(unroll_fill_loops(&mut looped, 3), 0);
    }

    /// aqua's `update_plane`: the store's address adds the buffer to the
    /// counter, `c + b`, where the other builds add the counter to the
    /// buffer. The same fill; unread, the code in its exit arm (the call
    /// to the pools plane) was lost with the loop.
    #[test]
    fn a_fill_s_counter_may_come_before_its_buffer() {
        let lp = || WasmInstr::Loop {
            block_type: BlockType::Empty,
        };
        let iff = || WasmInstr::If {
            block_type: BlockType::Empty,
        };
        let mut code = vec![I32Const(0), LocalSet(5), lp()];
        code.extend([LocalGet(5), I32Const(16), I32Eq, iff(), Call(9), Else]);
        code.extend([LocalGet(5), LocalGet(3), I32Add, I64Const(2), I64Store(0)]);
        code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(1)]);
        code.extend([End, End]);
        let mut body = structurize(&code);
        assert_eq!(unroll_fill_loops(&mut body, 100), 1);
        let text = format!("{body:?}");
        assert!(text.contains("Call(9)"), "the rest: {body:?}");
        assert!(!text.contains("Loop"), "no loop left: {body:?}");
        // The counter is not its own buffer.
        let mut code = vec![I32Const(0), LocalSet(5), lp()];
        code.extend([LocalGet(5), I32Const(16), I32Eq, iff(), Call(9), Else]);
        code.extend([LocalGet(5), LocalGet(5), I32Add, I64Const(2), I64Store(0)]);
        code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(1)]);
        code.extend([End, End]);
        assert_eq!(unroll_fill_loops(&mut structurize(&code), 100), 0);
    }

    /// A `vec![&env, a, b]` at `opt-level = "z"` (issue #68): the loop's
    /// body ends in a trap after the `if`, reached where the rest falls off
    /// its arm. The loop was left as it was, and the lift dropped the rest:
    /// a store and an event.
    ///
    /// The rest stands where the loop was, with no block of its own unless
    /// something branches to its end. Where it always leaves, the trap
    /// after it is dead and goes, with any trap after the loop: an arm that
    /// ends in a trap reads as never reaching what follows it (PR #293
    /// review: aqua's `init_standard_pool` returned the payment token as
    /// its new pool's address).
    #[test]
    fn a_fill_with_a_trap_after_its_if_keeps_the_rest_and_a_live_trap() {
        let fill = |rest: &[WasmInstr], after: &[WasmInstr]| {
            let lp = WasmInstr::Loop {
                block_type: BlockType::Empty,
            };
            let iff = WasmInstr::If {
                block_type: BlockType::Empty,
            };
            let mut code = vec![blk(), I32Const(0), LocalSet(5), lp];
            code.extend([LocalGet(5), I32Const(16), I32Eq, iff]);
            code.extend_from_slice(rest);
            code.extend([Else]);
            code.extend([LocalGet(3), I32Const(48), I32Add, LocalGet(5), I32Add]);
            code.extend([I64Const(2), I64Store(0)]);
            code.extend([LocalGet(5), I32Const(8), I32Add, LocalSet(5), Br(1)]);
            code.extend([End]);
            code.extend_from_slice(after);
            code.extend([End, Unreachable, End]);
            structurize(&code)
        };
        let is_trap = |b: &StructuredBlock| {
            matches!(
                b,
                StructuredBlock::Instruction(Unreachable) | StructuredBlock::SafetyNetUnreachable
            )
        };
        let unrolled = |rest: &[WasmInstr]| {
            let mut body = fill(rest, &[Unreachable]);
            assert_eq!(unroll_fill_loops(&mut body, 100), 1);
            let StructuredBlock::Block { body: outer, .. } = body.remove(0) else {
                panic!("{body:#?}");
            };
            assert!(!format!("{outer:?}").contains("Loop"), "{outer:#?}");
            outer
        };
        // The rest always leaves: it ends the code, and both traps go.
        {
            cov_mark::check!(dead_trap_after_a_fill_dropped);
            cov_mark::check!(dead_trap_after_spliced_rest_dropped);
            let outer = unrolled(&[Call(9), Br(2)]);
            let [.., call, leave] = outer.as_slice() else {
                panic!("{outer:#?}");
            };
            let want = [Call(9), Br(0)].map(StructuredBlock::Instruction);
            assert_eq!(
                format!("{:?}", [call, leave]),
                format!("{:?}", want.each_ref())
            );
        }
        // The rest falls off its end: the trap it runs into stays.
        {
            cov_mark::check!(fill_loop_before_a_trap_unrolled);
            let outer = unrolled(&[Call(9)]);
            let [.., call, trap, after] = outer.as_slice() else {
                panic!("{outer:#?}");
            };
            assert_eq!(
                format!("{call:?}"),
                format!("{:?}", StructuredBlock::Instruction(Call(9)))
            );
            assert!(is_trap(trap) && is_trap(after), "{outer:#?}");
        }
        // A branch to the rest's end keeps the rest in a block, before the
        // trap that branch reaches.
        let outer = unrolled(&[Call(9), BrIf(0), Br(2)]);
        let [.., StructuredBlock::Block { body: rest, .. }, trap, _] = outer.as_slice() else {
            panic!("{outer:#?}");
        };
        let want = [Call(9), BrIf(0), Br(1)].map(StructuredBlock::Instruction);
        assert_eq!(format!("{rest:?}"), format!("{want:?}"));
        assert!(is_trap(trap), "{outer:#?}");
        // Anything else after the `if` is not this shape.
        let mut body = fill(&[Call(9), Br(2)], &[Call(7)]);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
    }

    #[test]
    fn if_else_fill_runs_its_rest_once_after_the_stores() {
        cov_mark::check!(fill_loop_if_else_unrolled);
        // The rest: a call, a branch to the `if` (its end), one past the loop.
        let mut body = if_else_fill(&[Call(9), BrIf(0), Br(2)], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 1);
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}");
        };
        let store = |at: i32| [LocalGet(3), I32Const(at), I32Add, I64Const(2), I64Store(0)];
        let mut want = vec![I32Const(0), LocalSet(5)];
        want.extend(store(48));
        want.extend(store(56));
        want.extend([I32Const(16), LocalSet(5)]);
        let (flat, rest) = outer.split_at(want.len());
        assert_eq!(
            format!("{flat:?}"),
            format!(
                "{:?}",
                want.iter()
                    .cloned()
                    .map(StructuredBlock::Instruction)
                    .collect::<Vec<_>>()
            )
        );
        // The rest in a block: `br_if 0` stays on it, `br 2` loses the loop.
        let [StructuredBlock::Block { body: rest, .. }] = rest else {
            panic!("{outer:#?}");
        };
        let want = [Call(9), BrIf(0), Br(1)].map(StructuredBlock::Instruction);
        assert_eq!(format!("{rest:?}"), format!("{want:?}"));
        // The rest going back to the loop head is refused.
        let mut body = if_else_fill(&[Call(9), Br(1)], 0);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
        // The counter never reaches the limit exactly.
        let mut body = if_else_fill(&[Call(9), Br(2)], 4);
        assert_eq!(unroll_fill_loops(&mut body, 100), 0);
    }

    /// rustc's counted copy, `block { loop { .. br_if 1 .. br 0 } }`, leaves
    /// only to the end of its own block: inside a rewritten region it is one
    /// instruction, not a loop to wrap (whose path-by-path lift read
    /// xycloans's copied `exec_op` arguments one slot off).
    #[test]
    fn counted_copy_in_a_region_is_kept_whole() {
        // `body`: what runs between the exit test and the counter step.
        let region = |body: &[WasmInstr]| {
            let lp = WasmInstr::Loop {
                block_type: BlockType::Empty,
            };
            let mut code = vec![blk(), blk(), LocalGet(3), I64Eqz, BrIf(0)];
            code.extend([I32Const(6), LocalSet(4), Br(1), End]);
            code.extend([I32Const(0), LocalSet(7), blk(), lp]);
            code.extend([LocalGet(7), I32Const(16), I32Eq, BrIf(1)]);
            code.extend_from_slice(body);
            code.extend([LocalGet(7), I32Const(8), I32Add, LocalSet(7), Br(0)]);
            code.extend([End, End, Call(2), I32Const(7), LocalSet(4), End]);
            code.extend([LocalGet(4), Drop]);
            structurize(&code)
        };
        fn has_exact_loop(seq: &[StructuredBlock]) -> bool {
            seq.iter().any(|b| match b {
                StructuredBlock::Block { block_type, body } => {
                    is_exact_loop(block_type) || has_exact_loop(body)
                }
                StructuredBlock::Loop { body, .. } => has_exact_loop(body),
                StructuredBlock::IfElse {
                    then_body,
                    else_body,
                    ..
                } => has_exact_loop(then_body) || has_exact_loop(else_body),
                _ => false,
            })
        }
        let copy = [
            LocalGet(5),
            I32Const(48),
            I32Add,
            LocalGet(7),
            I32Add,
            LocalGet(5),
            I32Const(16),
            I32Add,
            LocalGet(7),
            I32Add,
            I64Load(0),
            I64Store(0),
        ];
        let mut body = region(&copy);
        let o = restructure_regions(&mut body, &|_| false, &[], &[3], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        assert!(!has_exact_loop(&body), "{body:#?}");
        // A loop that calls the host each time round is no copy: it stays a
        // loop the exact path lifts, its counter carried (greptile P1).
        let mut body = region(&[Call(9), Drop]);
        let o = restructure_regions(&mut body, &|_| false, &[], &[3], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        assert!(has_exact_loop(&body), "{body:#?}");
    }

    /// A join region that reads a decoded `i128` argument's limb local is the
    /// contract's own code on that argument (issue #73: xycloans's `amount`
    /// guard); one that does not read it keeps its shape.
    #[test]
    fn region_reading_a_decoded_i128_argument_is_rewritten() {
        let diamond = || {
            structurize(&[
                blk(),
                blk(),
                LocalGet(3),
                I64Eqz,
                BrIf(0),
                I32Const(6),
                LocalSet(4),
                Br(1),
                End,
                Call(2),
                I32Const(7),
                LocalSet(4),
                End,
                LocalGet(4),
                Drop,
            ])
        };
        let mut body = diamond();
        let o = restructure_regions(&mut body, &|_| false, &[], &[3], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        assert!(!has_forward_branch(&body), "{body:#?}");
        let mut body = diamond();
        let o = restructure_regions(&mut body, &|_| false, &[], &[9], &|_| false);
        assert_eq!(o.regions, 0, "{o:?}");
    }

    /// `block { block { a; br_if 0; b; br_if 1; <user call> } 7; return }
    /// call 9; unreachable`: a nested guard to a trapping continuation, and
    /// no join.
    fn far_guard_without_a_join() -> Vec<StructuredBlock> {
        structurize(&[
            blk(),
            blk(),
            LocalGet(0),
            BrIf(0),
            LocalGet(1),
            BrIf(1),
            Call(5),
            End,
            I32Const(7),
            Return,
            End,
            Call(9),
            Unreachable,
        ])
    }

    /// In a function that calls no user code, a nested guard to a trapping
    /// continuation is left to the lifter: the SDK's own overflow and
    /// marshalling checks take that shape.
    #[test]
    fn far_guard_outside_user_code_is_left_alone() {
        let mut body = far_guard_without_a_join();
        let o = restructure_regions(&mut body, &|_| false, &[], &[], &|_| false);
        assert_eq!((o.regions, o.guards), (0, 0), "{o:?}");
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}")
        };
        let StructuredBlock::Block { body: inner, .. } = &outer[0] else {
            panic!("{body:#?}")
        };
        assert!(
            matches!(inner[3], StructuredBlock::Instruction(BrIf(1))),
            "{body:#?}"
        );
    }

    /// In a function that calls user code, the same guard becomes an exact
    /// guard running the trap tail, though no join region is rewritten (the
    /// liquidity pool's `withdraw`: every multi-level branch goes to a panic).
    /// The `br_if 0` to a label that does not trap stays.
    #[test]
    fn far_guard_in_user_code_without_a_join_runs_the_trap_tail() {
        let mut body = far_guard_without_a_join();
        let o = restructure_regions(&mut body, &|f| f == 5, &[], &[], &|_| false);
        assert_eq!((o.regions, o.guards), (0, 1), "{o:?}");
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}")
        };
        let StructuredBlock::Block { body: inner, .. } = &outer[0] else {
            panic!("{body:#?}")
        };
        assert!(
            matches!(inner[1], StructuredBlock::Instruction(BrIf(0))),
            "{body:#?}"
        );
        assert!(
            matches!(
                &inner[3],
                StructuredBlock::IfElse { block_type, then_body, else_body }
                    if is_exact_guard(block_type)
                        && else_body.is_empty()
                        && matches!(
                            then_body[..],
                            [
                                StructuredBlock::Instruction(Call(9)),
                                StructuredBlock::Instruction(Unreachable)
                            ]
                        )
            ),
            "{body:#?}"
        );
    }

    /// In a function with a rewritten region, a guard outside it becomes an
    /// exact guard running the trap tail; a branch to a label that does not
    /// trap stays.
    #[test]
    fn guard_outside_a_rewritten_region_runs_the_trap_tail() {
        let mut body = structurize(&[
            blk(),
            blk(),
            blk(),
            LocalGet(0),
            BrIf(0),
            Call(5),
            Br(1),
            End,
            Call(6),
            End,
            blk(),
            blk(),
            LocalGet(1),
            BrIf(2),
            LocalGet(3),
            BrIf(1),
            End,
            Call(7),
            End,
            LocalGet(2),
            Return,
            End,
            Call(9),
            Unreachable,
        ]);
        // The second join (`br_if 1`) calls no user code and is left alone.
        let o = restructure_regions(&mut body, &|f| f == 5, &[], &[], &|_| false);
        assert_eq!((o.regions, o.guards), (1, 1), "{o:?}");
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}")
        };
        let Some(StructuredBlock::Block { body: d, .. }) = outer
            .iter()
            .find(|b| matches!(b, StructuredBlock::Block { .. }))
        else {
            panic!("{body:#?}")
        };
        let StructuredBlock::Block { body: inner, .. } = &d[0] else {
            panic!("{body:#?}")
        };
        assert!(
            matches!(
                &inner[1],
                StructuredBlock::IfElse { block_type, then_body, else_body }
                    if is_exact_guard(block_type)
                        && else_body.is_empty()
                        && matches!(
                            then_body[..],
                            [
                                StructuredBlock::Instruction(Call(9)),
                                StructuredBlock::Instruction(Unreachable)
                            ]
                        )
            ),
            "{body:#?}"
        );
        assert!(
            matches!(inner[3], StructuredBlock::Instruction(BrIf(1))),
            "{body:#?}"
        );
    }

    /// Inside a join region, a branch to a trapping outer label runs the
    /// trap tail in place.
    #[test]
    fn guard_inside_a_region_runs_the_trap_tail() {
        let mut body = structurize(&[
            blk(),
            blk(),
            blk(),
            LocalGet(0),
            BrIf(2),
            LocalGet(1),
            BrIf(0),
            Call(5),
            Br(1),
            End,
            Call(6),
            End,
            LocalGet(2),
            Return,
            End,
            Call(9),
            Unreachable,
        ]);
        let o = restructure_regions(&mut body, &|_| true, &[], &[], &|_| false);
        assert_eq!(o.regions, 1, "{o:?}");
        let StructuredBlock::Block { body: outer, .. } = &body[0] else {
            panic!("{body:#?}")
        };
        assert!(!has_forward_branch(outer), "{body:#?}");
        let StructuredBlock::IfElse { then_body, .. } = &outer[1] else {
            panic!("{body:#?}")
        };
        assert!(
            matches!(
                then_body[..],
                [
                    StructuredBlock::Instruction(Call(9)),
                    StructuredBlock::Instruction(Unreachable)
                ]
            ),
            "{body:#?}"
        );
    }

    /// lightecho's `prices` helper, reduced: a guard to a trap, an early
    /// exit to the outer join, then a loop that leaves itself to the middle
    /// join from two places (`exit_b` = where the second exit goes, in
    /// labels counted from inside the loop body).
    fn loop_region(exit_b: u32, falls_through: bool) -> Vec<StructuredBlock> {
        let mut code = vec![
            blk(),
            blk(),
            blk(),
            LocalGet(0),
            BrIf(0),
            blk(),
            LocalGet(1),
            BrIf(0),
            I64Const(0),
            LocalSet(6),
            Br(3),
            End,
            Loop {
                block_type: BlockType::Empty,
            },
            LocalGet(4),
            I32Eqz,
            BrIf(2),
            Call(50),
            LocalGet(6),
            BrIf(exit_b),
            LocalGet(4),
            I32Const(-1),
            I32Add,
            LocalSet(4),
        ];
        if !falls_through {
            code.push(Br(0));
        }
        code.extend([
            End,
            End,
            Call(49),
            Unreachable,
            End,
            LocalGet(8),
            LocalSet(6),
            End,
            LocalGet(6),
            Drop,
        ]);
        structurize(&code)
    }

    /// The first `EXACT_LOOP` block in `seq`, at any depth.
    fn exact_loop(seq: &[StructuredBlock]) -> Option<&[StructuredBlock]> {
        seq.iter().find_map(|b| match b {
            StructuredBlock::Block { block_type, body } if is_exact_loop(block_type) => {
                match body.as_slice() {
                    [StructuredBlock::Loop { body, .. }] => Some(body.as_slice()),
                    _ => None,
                }
            }
            StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                exact_loop(body)
            }
            StructuredBlock::IfElse {
                then_body,
                else_body,
                ..
            } => exact_loop(then_body).or_else(|| exact_loop(else_body)),
            _ => None,
        })
    }

    /// A join region holding a loop whose every exit goes to one place is
    /// rewritten when it calls a function `loop_call` accepts: the loop is
    /// kept whole in an `EXACT_LOOP` block, its exits retargeted to it.
    #[test]
    fn loop_with_one_exit_is_kept_whole_in_a_rewritten_region() {
        let mut body = loop_region(2, false);
        let o = restructure_regions(&mut body, &|_| false, &[], &[], &|f| f == 50);
        assert_eq!(o.regions, 1, "{o:?}");
        let lb = exact_loop(&body).unwrap_or_else(|| panic!("{body:#?}"));
        let exits: Vec<u32> = lb
            .iter()
            .filter_map(|b| match b {
                StructuredBlock::Instruction(BrIf(k)) => Some(*k),
                _ => None,
            })
            .collect();
        assert_eq!(exits, [1, 1], "{lb:#?}");
        assert!(
            matches!(lb.last(), Some(StructuredBlock::Instruction(Br(0)))),
            "{lb:#?}"
        );
        // Not without a call `loop_call` accepts.
        let mut body = loop_region(2, false);
        let o = restructure_regions(&mut body, &|_| false, &[], &[], &|_| false);
        assert_eq!(o.regions, 0, "{o:?}");
        assert!(exact_loop(&body).is_none());
    }

    /// A loop that leaves itself to two different places, or that can fall
    /// off its end, is not one node: the region refuses.
    #[test]
    fn loop_with_two_exits_or_a_fall_through_refuses() {
        for (exit_b, falls) in [(3, false), (2, true)] {
            let mut body = loop_region(exit_b, falls);
            let o = restructure_regions(&mut body, &|_| false, &[], &[], &|f| f == 50);
            assert_eq!(o.regions, 0, "{exit_b} {falls}: {o:?}");
            assert!(o.refused.contains(&Refusal::EscapingLoop), "{o:?}");
            assert!(exact_loop(&body).is_none());
        }
    }

    /// A region that calls no user code is left to the lifter.
    #[test]
    fn region_without_user_calls_is_left_alone() {
        let mut body = structurize(&[
            blk(),
            blk(),
            LocalGet(0),
            BrIf(0),
            Call(3),
            Br(1),
            End,
            Call(4),
            End,
        ]);
        let o = restructure_regions(&mut body, &|f| f >= 10, &[], &[], &|_| false);
        assert_eq!(o.regions, 0, "{o:?}");
    }

    /// No multi-level branch: nothing changes.
    #[test]
    fn top_level_br_if_is_left_alone() {
        let mut body = structurize(&[blk(), LocalGet(0), BrIf(0), I32Const(1), Drop, End]);
        let o = restructure_regions(&mut body, &|_| true, &[], &[], &|_| false);
        assert_eq!(o.regions, 0);
        assert!(has_forward_branch(&body));
    }

    /// A join region that yields a value is not rewritten: its arms' stack
    /// results would not be merged.
    #[test]
    fn value_block_region_refuses() {
        let mut body = structurize(&[
            Block {
                block_type: BlockType::Value(crate::wasm::WasmType::I64),
            },
            blk(),
            Call(1),
            LocalGet(0),
            BrIf(0),
            I64Const(1),
            Br(1),
            End,
            I64Const(2),
            End,
            Drop,
        ]);
        let before = format!("{body:?}");
        let o = restructure_regions(&mut body, &|_| true, &[], &[], &|_| false);
        assert_eq!(
            (o.regions, o.refused.clone()),
            (0, vec![Refusal::ValueBlock]),
            "{o:?}"
        );
        assert_eq!(format!("{body:?}"), before);
    }

    #[test]
    fn br_table_in_a_region_refuses() {
        let mut body = structurize(&[
            blk(),
            blk(),
            Call(1),
            LocalGet(0),
            BrIf(1),
            LocalGet(0),
            BrTable {
                targets: vec![0],
                default: 0,
            },
            End,
            End,
            LocalGet(1),
            Drop,
        ]);
        let o = restructure_regions(&mut body, &|_| true, &[], &[], &|_| false);
        assert_eq!(o.refused, vec![Refusal::BrTable]);
    }

    /// The body of the first `block` inside the first `loop` of `code`.
    fn loop_block_body(code: &[WasmInstr]) -> Vec<StructuredBlock> {
        let body = structurize(code);
        let Some(StructuredBlock::Loop { body, .. }) = body.first() else {
            panic!("{body:#?}")
        };
        let Some(StructuredBlock::Block { body, .. }) = body.first() else {
            panic!("{body:#?}")
        };
        body.clone()
    }

    /// Every `br` in `seq` with the number of `if`s it sits in.
    fn branches(seq: &[StructuredBlock], nest: u32, out: &mut Vec<(u32, u32)>) {
        for b in seq {
            match b {
                StructuredBlock::Instruction(Br(k) | BrIf(k)) => out.push((*k, nest)),
                StructuredBlock::IfElse {
                    then_body,
                    else_body,
                    ..
                } => {
                    branches(then_body, nest + 1, out);
                    branches(else_body, nest + 1, out);
                }
                StructuredBlock::Block { body, .. } | StructuredBlock::Loop { body, .. } => {
                    branches(body, nest + 1, out)
                }
                _ => {}
            }
        }
    }

    /// band's relayer loop (issue #139): `loop { block { block { if i < len
    /// { x = get(i); br_if 2 (out of the loop); br_if 1 (to the work);
    /// trap } return } remove(x); br 1 (continue) } }`. The block is the
    /// loop's whole repeating path: rewritten, its continue is a `br` to
    /// the loop header from inside its `if`s, and nothing else branches.
    #[test]
    fn a_block_that_continues_its_loop_is_rewritten_exactly() {
        let lp = Loop {
            block_type: BlockType::Empty,
        };
        let code = [
            lp,
            blk(),
            blk(),
            LocalGet(0),
            If {
                block_type: BlockType::Empty,
            },
            Call(1),
            LocalSet(2),
            LocalGet(2),
            BrIf(2),
            LocalGet(3),
            BrIf(1),
            Unreachable,
            End,
            Return,
            End,
            LocalGet(2),
            Call(5),
            Br(1),
            End,
            End,
            Unreachable,
        ];
        let body = loop_block_body(&code);
        assert!(block_continues_loop(&body, 0));
        let (tree, _) = rewrite_loop_block(&body, 0, None).expect("rewritten");
        let mut brs = Vec::new();
        branches(&tree, 0, &mut brs);
        // Each `br` reaches the loop header: `k` labels up equals the
        // `if`s it sits in. The block's own end (`br_if 2`) is reached by
        // falling out of the tree, not by a branch.
        assert!(!brs.is_empty(), "{tree:#?}");
        assert!(brs.iter().all(|(k, nest)| k == nest), "{brs:?} {tree:#?}");
        fn calls(seq: &[StructuredBlock]) -> usize {
            seq.iter()
                .map(|b| match b {
                    StructuredBlock::Instruction(Call(5)) => 1,
                    StructuredBlock::IfElse {
                        then_body,
                        else_body,
                        ..
                    } => calls(then_body) + calls(else_body),
                    _ => 0,
                })
                .sum()
        }
        assert_eq!(calls(&tree), 1, "{tree:#?}");
    }

    /// A `br_table` in a loop-body block (issue #140: lightecho's `Asset`
    /// decode): with a selector local, the rewrite saves the selector and
    /// tests it in a chain; without one it refuses. `block { block {
    /// br_table [0 (work), 1 (skip)] default 2 (loop header) } call 5; br 1 }`.
    #[test]
    fn a_br_table_in_a_loop_block_becomes_a_chain_of_tests() {
        let code = [
            Loop {
                block_type: BlockType::Empty,
            },
            blk(),
            blk(),
            LocalGet(0),
            BrTable {
                targets: vec![0, 1],
                default: 2,
            },
            End,
            Call(5),
            Br(1),
            End,
            End,
            Unreachable,
        ];
        let body = loop_block_body(&code);
        assert!(block_needs_exact_tree(&body));
        assert_eq!(
            rewrite_loop_block(&body, 0, None).err(),
            Some(Refusal::BrTable)
        );
        let (tree, used) = rewrite_loop_block(&body, 0, Some(7)).expect("rewritten");
        assert!(used);
        let mut flat = Vec::new();
        fn walk(seq: &[StructuredBlock], out: &mut Vec<WasmInstr>) {
            for b in seq {
                match b {
                    StructuredBlock::Instruction(i) => out.push(i.clone()),
                    StructuredBlock::IfElse {
                        then_body,
                        else_body,
                        ..
                    } => {
                        walk(then_body, out);
                        walk(else_body, out);
                    }
                    _ => {}
                }
            }
        }
        walk(&tree, &mut flat);
        assert!(
            matches!(flat.as_slice(), [LocalGet(0), LocalSet(7), ..]),
            "{tree:#?}"
        );
        let tests = flat
            .windows(3)
            .filter(|w| matches!(w, [LocalGet(7), I32Const(_), I32Eq]))
            .count();
        assert_eq!(tests, 2, "{tree:#?}");
        assert_eq!(
            flat.iter().filter(|i| matches!(i, Call(5))).count(),
            1,
            "{tree:#?}"
        );
        // The default and the work's `br 1` both reach the loop header.
        let mut brs = Vec::new();
        branches(&tree, 0, &mut brs);
        assert_eq!(brs.len(), 2, "{tree:#?}");
        assert!(brs.iter().all(|(k, nest)| k == nest), "{brs:?} {tree:#?}");
    }

    /// The exits a loop body has, and whether a nested branch skips what
    /// follows in a sequence (issue #140).
    #[test]
    fn loop_exits_and_nested_branches_to_a_sequence_end_are_found() {
        let body = vec![
            StructuredBlock::IfElse {
                block_type: BlockType::Empty,
                then_body: vec![StructuredBlock::Instruction(BrIf(2))],
                else_body: vec![StructuredBlock::Instruction(Br(1))],
            },
            StructuredBlock::Instruction(BrIf(0)),
            StructuredBlock::Instruction(BrTable {
                targets: vec![0],
                default: 1,
            }),
        ];
        // `br_if 2` from the arm and the `br_table` leave; `br 1` from the arm
        // and `br_if 0` stay at the loop header.
        assert_eq!(loop_exit_branches(&body), 2);
        assert!(nested_branch_reaches_end(&body[..1]));
        let inner = vec![StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body: vec![StructuredBlock::Instruction(BrIf(0))],
            else_body: vec![],
        }];
        assert!(!nested_branch_reaches_end(&inner));
    }

    /// A branch past the loop by more labels than any fixed allowance is
    /// counted from the block's own branches (PR #141 review): the rewrite
    /// keeps it as a `br` that far out, and never indexes past the labels.
    #[test]
    fn a_far_branch_out_of_a_loop_block_is_kept() {
        let lp = Loop {
            block_type: BlockType::Empty,
        };
        let code = [
            lp,
            blk(),
            LocalGet(0),
            BrIf(40),
            LocalGet(1),
            BrIf(1),
            Call(5),
            End,
            End,
        ];
        let body = loop_block_body(&code);
        assert!(block_continues_loop(&body, 0));
        let (tree, _) = rewrite_loop_block(&body, 0, None).expect("rewritten");
        let mut brs = Vec::new();
        branches(&tree, 0, &mut brs);
        // `br_if 40` from the block is 39 labels past the loop's; from
        // inside the tree's `if`s, `k - nest` names the same label.
        assert!(
            brs.iter().any(|(k, nest)| k - nest == 39),
            "{brs:?} {tree:#?}"
        );
        assert!(brs.iter().any(|(k, nest)| k == nest), "{brs:?} {tree:#?}");
    }

    /// A block that only leaves forward (to its own end) is not a
    /// continue: [`block_continues_loop`] keeps the rewrite off it.
    #[test]
    fn a_block_that_only_leaves_forward_does_not_continue_its_loop() {
        let lp = Loop {
            block_type: BlockType::Empty,
        };
        let code = [lp, blk(), LocalGet(0), BrIf(0), Call(1), End, Br(0), End];
        let body = loop_block_body(&code);
        assert!(!block_continues_loop(&body, 0));
    }

    /// A block nested in a loop with a further loop inside it is left to
    /// the loop lifter: the tree must be flat.
    #[test]
    fn a_block_holding_a_loop_is_not_rewritten_for_the_loop_lifter() {
        let lp = || Loop {
            block_type: BlockType::Empty,
        };
        let code = [
            lp(),
            blk(),
            lp(),
            LocalGet(0),
            BrIf(0),
            End,
            LocalGet(1),
            BrIf(1),
            Br(1),
            End,
            End,
        ];
        let body = loop_block_body(&code);
        assert!(block_continues_loop(&body, 0));
        assert!(rewrite_loop_block(&body, 0, None).is_err());
    }

    /// A loop that leaves only to the end of the block around it (the
    /// SDK's `[Val; N]` fill loop) is kept whole in the tree as a plain
    /// `block { loop }`: no branch leaves it, so the function-level lifter
    /// lifts it exactly wherever it stands (issue #80: fxdao-oracle
    /// `set_records`).
    #[test]
    fn a_block_holding_a_closed_loop_is_rewritten_for_the_loop_lifter() {
        cov_mark::check!(loop_block_kept_loop_is_closed);
        let lp = || Loop {
            block_type: BlockType::Empty,
        };
        let code = [
            lp(),
            blk(),
            blk(),
            lp(),
            LocalGet(0),
            BrIf(1),
            Call(7),
            Br(0),
            End,
            End,
            LocalGet(1),
            BrIf(0),
            Call(9),
            Br(1),
            End,
            End,
        ];
        let body = loop_block_body(&code);
        assert!(block_continues_loop(&body, 0));
        let (tree, _) = rewrite_loop_block(&body, 0, None).expect("rewritten");
        fn kept(seq: &[StructuredBlock]) -> bool {
            seq.iter().any(|b| match b {
                StructuredBlock::Block { block_type, body } => {
                    matches!(block_type, BlockType::Empty)
                        && matches!(body.as_slice(), [StructuredBlock::Loop { .. }])
                }
                StructuredBlock::IfElse {
                    then_body,
                    else_body,
                    ..
                } => kept(then_body) || kept(else_body),
                _ => false,
            })
        }
        assert!(kept(&tree), "{tree:#?}");
        let mut out = Vec::new();
        loop_escapes(&tree_loops(&tree), 0, &mut out);
        assert!(out.is_empty(), "{tree:#?}");
        fn tree_loops(seq: &[StructuredBlock]) -> Vec<StructuredBlock> {
            seq.iter()
                .flat_map(|b| match b {
                    StructuredBlock::Block { .. } => vec![b.clone()],
                    StructuredBlock::IfElse {
                        then_body,
                        else_body,
                        ..
                    } => {
                        let mut v = tree_loops(then_body);
                        v.extend(tree_loops(else_body));
                        v
                    }
                    _ => vec![],
                })
                .collect()
        }
    }

    fn ins(w: WasmInstr) -> StructuredBlock {
        StructuredBlock::Instruction(w)
    }

    fn if_(then_body: Vec<StructuredBlock>, else_body: Vec<StructuredBlock>) -> StructuredBlock {
        StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body,
        }
    }

    fn block(body: Vec<StructuredBlock>) -> StructuredBlock {
        StructuredBlock::Block {
            block_type: BlockType::Empty,
            body,
        }
    }

    fn trap() -> Vec<StructuredBlock> {
        vec![ins(Call(79)), ins(Unreachable)]
    }

    /// comet's share check, `block { enough; if { ok; br_if 1; unreachable }
    /// fail } rest`: `fail` is the `else`, and the inner trap runs when `ok`
    /// does not hold. A `br_if` to another label is refused.
    #[test]
    fn a_check_with_its_own_trap_gets_the_failure_as_else() {
        let check = |out| {
            vec![
                block(
                    [
                        vec![
                            ins(LocalGet(0)),
                            if_(
                                vec![ins(LocalGet(1)), ins(BrIf(out)), ins(Unreachable)],
                                vec![],
                            ),
                        ],
                        trap(),
                    ]
                    .concat(),
                ),
                ins(Call(77)),
            ]
        };
        cov_mark::check!(trapped_br_if_closed);
        let mut body = check(1);
        assert_eq!(else_the_rest(&mut body), 1);
        let StructuredBlock::Block { body: b, .. } = &body[0] else {
            panic!("{body:?}")
        };
        let want = vec![
            ins(LocalGet(0)),
            if_(
                vec![
                    ins(LocalGet(1)),
                    ins(I32Eqz),
                    if_(vec![ins(Unreachable)], vec![]),
                ],
                trap(),
            ),
        ];
        assert_eq!(format!("{b:?}"), format!("{want:?}"));
        assert_eq!(else_the_rest(&mut check(2)), 0);
    }

    /// aqua's role check, `block { c; if { ..; if ok { br 2 } trap } trap }
    /// rest`: the trap after the `if` runs only when `c` is false, so it is
    /// the `else`; `rest` stays after the block, where `br 2` goes.
    #[test]
    fn a_guard_whose_passing_path_branches_out_gets_its_trap_as_else() {
        let guard = || {
            vec![
                ins(LocalGet(0)),
                if_(
                    vec![
                        ins(Call(96)),
                        ins(LocalGet(1)),
                        if_(trap(), vec![ins(Br(2))]),
                    ],
                    vec![],
                ),
            ]
        };
        let mut body = vec![
            block([guard(), trap(), vec![ins(BrIf(0))]].concat()),
            ins(Call(77)),
        ];
        assert_eq!(else_the_rest(&mut body), 1);
        let StructuredBlock::Block { body: b, .. } = &body[0] else {
            panic!("{body:?}")
        };
        // Nothing follows the `if` in the block any more; the trap and the
        // `br_if` after it (one label further in now) are its `else`.
        assert_eq!(b.len(), 2, "{b:?}");
        let StructuredBlock::IfElse { else_body, .. } = &b[1] else {
            panic!("{b:?}")
        };
        assert_eq!(
            format!("{else_body:?}"),
            format!("{:?}", [trap(), vec![ins(BrIf(1))]].concat())
        );
        assert_eq!(format!("{:?}", body[1]), format!("{:?}", ins(Call(77))));
    }

    /// soroban-domains' name check, `block { if c { loop { ..; br_if 2; ..;
    /// br_if 0 } trap } trap }`: the loop's exit accepts the name. Its trap
    /// for `!c` is the `else`, and the exit goes to the `if`'s end.
    #[test]
    fn a_check_that_loops_gets_its_trap_as_else() {
        let looping = |exit| StructuredBlock::Loop {
            block_type: BlockType::Empty,
            body: vec![
                ins(LocalGet(0)),
                ins(BrIf(exit)),
                ins(Call(12)),
                ins(LocalGet(1)),
                ins(BrIf(0)),
            ],
        };
        let check = |exit| {
            vec![block(
                [
                    vec![
                        ins(LocalGet(0)),
                        if_([vec![looping(exit)], trap()].concat(), vec![]),
                    ],
                    trap(),
                ]
                .concat(),
            )]
        };
        let mut body = check(2);
        assert_eq!(else_the_rest(&mut body), 1);
        let want = vec![block(vec![
            ins(LocalGet(0)),
            if_([vec![looping(1)], trap()].concat(), trap()),
        ])];
        assert_eq!(format!("{body:?}"), format!("{want:?}"));
        // An exit to the trap after the loop is no acceptance, and one past
        // the block may skip code after it: both are left as they are.
        for exit in [1, 3] {
            let mut other = check(exit);
            other.push(ins(Call(5)));
            let before = format!("{other:?}");
            assert_eq!(else_the_rest(&mut other), 0, "{exit}");
            assert_eq!(format!("{other:?}"), before);
        }
    }

    /// An optimized build's check before an `i128` is encoded:
    /// `block (result) { block { if ok { fits; br_if 1; pieces; br 2 } trap }
    /// small }`. The passing arm leaves for two places and never reaches the
    /// trap, so the trap becomes the guard and the arm moves out of the `if`
    /// with its branches one label nearer.
    #[test]
    fn a_check_before_a_two_exit_encode_becomes_a_guard() {
        cov_mark::check!(guard_before_an_arm_with_two_exits);
        let arm = |small, out| {
            vec![
                ins(LocalGet(0)),
                ins(BrIf(small)),
                ins(LocalGet(1)),
                ins(Call(7)),
                ins(Br(out)),
            ]
        };
        let encode = |inner: Vec<StructuredBlock>| {
            vec![StructuredBlock::Block {
                block_type: BlockType::Value(crate::wasm::ir::WasmType::I64),
                body: vec![block(inner), ins(LocalGet(0))],
            }]
        };
        let mut body = encode([vec![ins(LocalGet(2)), if_(arm(1, 2), vec![])], trap()].concat());
        assert_eq!(else_the_rest(&mut body), 1);
        let want = encode(
            [
                vec![ins(LocalGet(2)), ins(I32Eqz), if_(trap(), vec![])],
                arm(0, 1),
            ]
            .concat(),
        );
        assert_eq!(format!("{body:?}"), format!("{want:?}"));
        // Any other arm keeps its `if`: no `br_if`, the two exits not one
        // label apart, no call before the `br`, or a nested construct.
        let others: [Vec<StructuredBlock>; 4] = [
            vec![ins(LocalGet(1)), ins(Call(7)), ins(Br(2))],
            arm(1, 3),
            vec![ins(LocalGet(0)), ins(BrIf(1)), ins(LocalGet(1)), ins(Br(2))],
            [vec![block(vec![ins(Nop)])], arm(1, 2)].concat(),
        ];
        for other in others {
            assert!(!is_two_exit_encode_arm(&other), "{other:?}");
        }
        assert!(is_two_exit_encode_arm(&arm(1, 2)));
    }

    /// `block { if a { if b { x; if d { trap }; br 2 } trap } rest }`: the
    /// arm with a check of its own leaves for the end of the sequence the
    /// outer `if` is in. It never reaches the trap and never runs the rest,
    /// so the trap becomes its guard and the rest the outer `if`'s `else`.
    #[test]
    fn a_checked_arm_that_leaves_for_the_end_gets_its_trap_as_a_guard_and_the_rest_as_else() {
        cov_mark::check!(guard_before_an_arm_leaving_for_the_end);
        let x = || {
            vec![
                ins(LocalGet(1)),
                ins(LocalSet(0)),
                ins(LocalGet(2)),
                if_(trap(), vec![]),
            ]
        };
        let arm = |out| [x(), vec![ins(Br(out))]].concat();
        let rest = |out| vec![ins(LocalGet(4)), ins(BrIf(out))];
        let nested = |inner: Vec<StructuredBlock>| {
            [vec![ins(LocalGet(5)), if_(inner, vec![])], trap()].concat()
        };
        // More code follows the block: its end is not the function's.
        let mut body = vec![
            block([vec![ins(LocalGet(3)), if_(nested(arm(2)), vec![])], rest(1)].concat()),
            ins(Nop),
        ];
        assert_eq!(else_the_rest(&mut body), 1);
        let want = vec![
            block(vec![
                ins(LocalGet(3)),
                if_(
                    [
                        vec![ins(LocalGet(5)), ins(I32Eqz), if_(trap(), vec![])],
                        x(),
                    ]
                    .concat(),
                    rest(2),
                ),
            ]),
            ins(Nop),
        ];
        assert_eq!(format!("{body:?}"), format!("{want:?}"));
        // Left as it was (PR #298 review): the arm leaves for another place
        // than the end of the outer `if`'s sequence, so code would be shown
        // as running that the branch skips.
        for out in [1, 3] {
            assert!(guarded_arm_leaving_for_the_end(&nested(arm(out)), 0).is_none());
        }
        // A label that ends at the same point is that end.
        assert!(guarded_arm_leaving_for_the_end(&nested(arm(3)), 1).is_some());
        // Not where the end takes a value, which the branch carries (PR #298
        // review): in a block with a result, or at the function's end.
        let shape = || [vec![ins(LocalGet(3)), if_(nested(arm(2)), vec![])], rest(1)].concat();
        let value_block = |body: Vec<StructuredBlock>| {
            vec![StructuredBlock::Block {
                block_type: BlockType::Value(crate::wasm::ir::WasmType::I64),
                body,
            }]
        };
        for mut body in [
            value_block(shape()),
            shape(),
            // A plain block that ends where a block with a result does.
            value_block(vec![ins(Nop), block(shape())]),
        ] {
            let before = format!("{body:?}");
            assert_eq!(else_the_rest(&mut body), 0, "{before}");
            assert_eq!(format!("{body:?}"), before);
        }
        // Not an arm without a check (a decode's small form, which carries a
        // value out on the stack), one that makes a call, or one with
        // another branch.
        let others: [Vec<StructuredBlock>; 3] = [
            vec![ins(LocalGet(1)), ins(LocalSet(0)), ins(Br(2))],
            [vec![ins(Call(7))], arm(2)].concat(),
            [vec![ins(LocalGet(0)), ins(BrIf(1))], arm(2)].concat(),
        ];
        for other in others {
            assert!(
                guarded_arm_leaving_for_the_end(&nested(other.clone()), 0).is_none(),
                "{other:?}"
            );
        }
        assert!(guarded_arm_leaving_for_the_end(&nested(arm(2)), 0).is_some());
    }

    /// The same check with the encode the other way round (PR #280 review):
    /// `block (result) { block { if ok { fits; br_if 1; small; br 2 } trap }
    /// pieces }`. The small form leaves by the `br`, and the object is built
    /// after the inner block.
    #[test]
    fn a_check_before_a_small_form_carried_out_becomes_a_guard() {
        cov_mark::check!(two_exit_encode_arm_small_form_carried_out);
        let arm = |small, out, shift, tag| {
            vec![
                ins(LocalGet(0)),
                ins(BrIf(small)),
                ins(LocalGet(3)),
                ins(I64Const(shift)),
                ins(I64Shl),
                ins(I64Const(tag)),
                ins(I64Or),
                ins(Br(out)),
            ]
        };
        let encode = |inner: Vec<StructuredBlock>| {
            vec![StructuredBlock::Block {
                block_type: BlockType::Value(crate::wasm::ir::WasmType::I64),
                body: vec![
                    block(inner),
                    ins(LocalGet(0)),
                    ins(LocalGet(3)),
                    ins(Call(2)),
                ],
            }]
        };
        let mut body = encode(
            [
                vec![ins(LocalGet(2)), if_(arm(1, 2, 8, 10), vec![])],
                trap(),
            ]
            .concat(),
        );
        assert_eq!(else_the_rest(&mut body), 1);
        let want = encode(
            [
                vec![ins(LocalGet(2)), ins(I32Eqz), if_(trap(), vec![])],
                arm(0, 1, 8, 10),
            ]
            .concat(),
        );
        assert_eq!(format!("{body:?}"), format!("{want:?}"));
        // Not a small form: another shift, an object's tag, exits that are
        // not one label apart.
        for other in [arm(1, 2, 32, 10), arm(1, 2, 8, 0x45), arm(1, 3, 8, 10)] {
            assert!(!is_two_exit_encode_arm(&other), "{other:?}");
        }
    }

    /// A branch to a further label is the same exit when nothing runs
    /// between the two ends; with code between, it is refused.
    #[test]
    fn a_branch_to_a_further_label_counts_only_if_it_ends_at_the_same_point() {
        let inner = || {
            block(vec![
                ins(LocalGet(0)),
                if_(
                    vec![ins(LocalGet(1)), if_(trap(), vec![ins(Br(3))])],
                    vec![],
                ),
                ins(Call(79)),
                ins(Unreachable),
            ])
        };
        let mut same = vec![block(vec![inner()])];
        assert_eq!(else_the_rest(&mut same), 1);
        let mut between = vec![block(vec![inner(), ins(Call(5))])];
        let before = format!("{between:?}");
        assert_eq!(else_the_rest(&mut between), 0);
        assert_eq!(format!("{between:?}"), before);
    }

    /// Refused: a branch out before the arm's tail, a `return`, an arm that
    /// only branches out, and a loop body.
    #[test]
    fn an_arm_the_walk_would_misread_after_the_rewrite_is_left_alone() {
        let cases = [
            // `br_if 1` before the tail: the walk would fall into the
            // code after the `else` on the path that skips it.
            vec![
                ins(LocalGet(0)),
                if_(
                    vec![
                        ins(LocalGet(1)),
                        ins(BrIf(1)),
                        if_(trap(), vec![ins(Br(2))]),
                    ],
                    vec![],
                ),
                ins(Call(79)),
                ins(Unreachable),
            ],
            // A `return` on one path.
            vec![
                ins(LocalGet(0)),
                if_(vec![if_(trap(), vec![ins(Return)])], vec![]),
                ins(Call(79)),
                ins(Unreachable),
            ],
            // No trap: a getter's early exit.
            vec![
                ins(LocalGet(0)),
                if_(
                    vec![ins(Call(5)), if_(vec![ins(Br(2))], vec![ins(Br(2))])],
                    vec![],
                ),
                ins(Call(6)),
            ],
        ];
        for case in cases {
            let mut body = vec![block(case)];
            let before = format!("{body:?}");
            assert_eq!(else_the_rest(&mut body), 0, "{before:?}");
            assert_eq!(format!("{body:?}"), before);
        }
        // In a loop body the end of the sequence is the next iteration.
        let mut body = vec![StructuredBlock::Loop {
            block_type: BlockType::Empty,
            body: vec![
                ins(LocalGet(0)),
                if_(vec![if_(trap(), vec![ins(Br(2))])], vec![]),
                ins(Call(79)),
                ins(Unreachable),
            ],
        }];
        let before = format!("{body:?}");
        assert_eq!(else_the_rest(&mut body), 0);
        assert_eq!(format!("{body:?}"), before);
    }

    /// Before code that only traps, an arm that only branches out is a
    /// guard too: the SDK iterator's `if idx + 1 != 0 { ..; br 1 }
    /// unreachable` gets the trap as its `else`. The getter's unwrap tees
    /// the value it read, so its arm follows the guard `if !C { trap }` at
    /// the same level, its branches one label nearer, and its tail `br_if`,
    /// which falls through to the trap, is the guard `if !c { trap }`.
    #[test]
    fn a_branch_only_arm_before_a_lone_trap_is_guarded_by_it() {
        let mut next = vec![
            block(vec![
                ins(LocalGet(2)),
                if_(vec![ins(LocalSet(3)), ins(Br(1))], vec![]),
                ins(Unreachable),
            ]),
            ins(LocalGet(3)),
        ];
        assert_eq!(else_the_rest(&mut next), 1);
        let StructuredBlock::Block { body, .. } = &next[0] else {
            panic!("{next:?}")
        };
        assert_eq!(
            format!("{body:?}"),
            format!(
                "{:?}",
                vec![
                    ins(LocalGet(2)),
                    if_(vec![ins(LocalSet(3)), ins(Br(1))], vec![ins(Unreachable)]),
                ]
            )
        );

        // The value the getter read and teed into its check is set, so the
        // code after reads one binding.
        let mut unwrap = vec![block(vec![
            ins(LocalGet(0)),
            if_(vec![ins(Call(177)), ins(LocalTee(3)), ins(BrIf(1))], vec![]),
            ins(Unreachable),
        ])];
        assert_eq!(else_the_rest(&mut unwrap), 1);
        let StructuredBlock::Block { body, .. } = &unwrap[0] else {
            panic!("{unwrap:?}")
        };
        assert_eq!(
            format!("{body:?}"),
            format!(
                "{:?}",
                vec![
                    ins(LocalGet(0)),
                    ins(I32Eqz),
                    if_(vec![ins(Unreachable)], vec![]),
                    ins(Call(177)),
                    ins(LocalSet(3)),
                    ins(LocalGet(3)),
                    ins(I32Eqz),
                    if_(vec![ins(Unreachable)], vec![]),
                ]
            )
        );

        // Real code after the `if` (a getter's default): left alone.
        let mut getter = vec![block(vec![
            ins(LocalGet(0)),
            if_(vec![ins(Call(5)), ins(Br(1))], vec![]),
            ins(I64Const(0)),
            ins(LocalSet(1)),
        ])];
        let before = format!("{getter:?}");
        assert_eq!(else_the_rest(&mut getter), 0);
        assert_eq!(format!("{getter:?}"), before);
    }

    fn code(body: Vec<WasmInstr>) -> Vec<StructuredBlock> {
        structurize(&body)
    }

    /// aqua's pool lookup: `block { found; if { load; tag; br_if 1; .. return }
    /// fail } unreachable` is the failing guard, then the rest, with the
    /// branch out of the block a trap.
    #[test]
    fn a_helpers_return_moves_after_its_failing_guard() {
        let mut seq = code(vec![
            blk(),
            LocalGet(0),
            If {
                block_type: BlockType::Empty,
            },
            LocalGet(1),
            BrIf(1),
            LocalGet(2),
            Return,
            End,
            I64Const(7),
            Call(9),
            End,
            Unreachable,
            End,
        ]);
        cov_mark::check!(helper_return_moved_after_its_guard);
        assert!(return_after_the_guard(&mut seq));
        let i = StructuredBlock::Instruction;
        let guard = |then_body| StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body: vec![],
        };
        assert_eq!(
            format!("{seq:?}"),
            format!(
                "{:?}",
                vec![
                    i(LocalGet(0)),
                    i(I32Eqz),
                    guard(vec![i(I64Const(7)), i(Call(9)), i(Unreachable)]),
                    i(LocalGet(1)),
                    guard(vec![i(Unreachable)]),
                    i(LocalGet(2)),
                ]
            )
        );
    }

    /// Not where the code after the `if` can go on: it returns, branches, or
    /// nothing traps after the block; nor where a branch in the arm ends the
    /// `if` alone.
    #[test]
    fn a_helpers_return_stays_where_the_rest_does_not_fail() {
        let shape = |arm: WasmInstr, rest: WasmInstr, end: WasmInstr| {
            code(vec![
                blk(),
                LocalGet(0),
                If {
                    block_type: BlockType::Empty,
                },
                LocalGet(1),
                arm,
                LocalGet(2),
                Return,
                End,
                I64Const(7),
                rest,
                End,
                end,
                End,
            ])
        };
        for (arm, rest, end) in [
            (BrIf(1), Return, Unreachable),
            (BrIf(1), BrIf(0), Unreachable),
            (BrIf(1), Call(9), Drop),
            (BrIf(0), Call(9), Unreachable),
        ] {
            let mut seq = shape(arm.clone(), rest.clone(), end.clone());
            let before = format!("{seq:?}");
            assert!(
                !return_after_the_guard(&mut seq),
                "{arm:?} {rest:?} {end:?}"
            );
            assert_eq!(before, format!("{seq:?}"));
        }
    }

    /// The one-element fill: two passes, the second one the last. A flag the
    /// function may have set before, or a test read off a parameter, says
    /// nothing about the passes.
    #[test]
    fn a_flag_loop_is_its_passes() {
        let fill = |flag: u32| {
            vec![
                Loop {
                    block_type: BlockType::Empty,
                },
                LocalGet(5),
                LocalSet(6),
                LocalGet(flag),
                LocalGet(0),
                LocalSet(5),
                I32Const(1),
                LocalSet(flag),
                I32Eqz,
                BrIf(0),
                End,
            ]
        };
        let mut seq = code([fill(4), vec![End]].concat());
        {
            cov_mark::check!(flag_loop_unrolled);
            assert_eq!(unroll_flag_loops(&mut seq, 3, &|_| None), 1);
        }
        let sets = seq
            .iter()
            .filter(|b| matches!(b, StructuredBlock::Instruction(LocalSet(6))))
            .count();
        assert_eq!(sets, 2);
        // A parameter.
        assert_eq!(
            unroll_flag_loops(&mut code([fill(2), vec![End]].concat()), 3, &|_| None),
            0
        );
        // Set to something unknown before.
        let set = vec![LocalGet(0), LocalSet(4)];
        assert_eq!(
            unroll_flag_loops(&mut code([set, fill(4), vec![End]].concat()), 3, &|_| None),
            0
        );
        // The second fill of a function sets the flag back first.
        let again = vec![I32Const(0), LocalSet(4)];
        assert_eq!(
            unroll_flag_loops(
                &mut code([fill(4), again, fill(4), vec![End]].concat()),
                3,
                &|_| None
            ),
            2
        );
    }

    fn arity(f: u32) -> Option<(u32, u32)> {
        // 1: `(out, role)`; 2: `(a, b) -> eq`; 3: `() -> list`.
        [None, Some((2, 0)), Some((2, 1)), Some((0, 1))]
            .get(f as usize)
            .copied()
            .flatten()
    }

    /// aqua's `has_role(addr, role)`: role 5 is a list, any other one address.
    fn has_role() -> Vec<StructuredBlock> {
        let bt = |v| BlockType::Value(v);
        code(vec![
            Block {
                block_type: bt(crate::wasm::ir::WasmType::I32),
            },
            LocalGet(1),
            I32Const(255),
            I32And,
            I32Const(5),
            I32Ne,
            If {
                block_type: BlockType::Empty,
            },
            LocalGet(2),
            LocalGet(1),
            Call(1),
            I32Const(0),
            LocalGet(2),
            I32Load(0),
            I32Eqz,
            BrIf(1),
            Drop,
            LocalGet(0),
            LocalGet(2),
            Call(2),
            Br(1),
            End,
            Call(3),
            End,
            End,
        ])
    }

    /// Called with a constant role the helper is the arm it takes, and that
    /// arm's early way out an `if`.
    #[test]
    fn a_helper_is_the_arm_its_constant_takes() {
        let i = StructuredBlock::Instruction;
        let with = |role: i32| {
            let mut seq = has_role();
            let n = specialize_constant_params(&mut seq, &[(1, role)].into(), &arity);
            (n, format!("{seq:?}"))
        };
        {
            cov_mark::check!(value_exit_became_an_if);
            let want = vec![
                i(LocalGet(2)),
                i(LocalGet(1)),
                i(Call(1)),
                i(LocalGet(2)),
                i(I32Load(0)),
                i(I32Eqz),
                StructuredBlock::IfElse {
                    block_type: BlockType::Value(crate::wasm::ir::WasmType::I32),
                    then_body: vec![i(I32Const(0))],
                    else_body: vec![i(LocalGet(0)), i(LocalGet(2)), i(Call(2))],
                },
            ];
            assert_eq!(with(0), (1, format!("{want:?}")));
        }
        assert_eq!(with(5), (1, format!("{:?}", vec![i(Call(3))])));
        // A parameter the helper writes is not the constant it was given.
        let mut seq = has_role();
        seq.push(i(LocalSet(1)));
        let before = format!("{seq:?}");
        assert_eq!(
            specialize_constant_params(&mut seq, &[(1, 5)].into(), &arity),
            0
        );
        assert_eq!(before, format!("{seq:?}"));
    }

    /// Three roles, any of which will do: each way out keeps the checks after
    /// it from running.
    #[test]
    fn every_way_out_of_a_helpers_block_counts() {
        let check = |call| vec![LocalGet(0), Call(call), BrIf(0)];
        let body = |last: Vec<WasmInstr>| {
            code([vec![blk()], check(1), check(2), last, vec![End, End]].concat())
        };
        let mut seq = body(vec![I64Const(7), Call(9), Unreachable]);
        cov_mark::check!(block_exits_nested);
        assert!(nest_block_exits(&mut seq));
        let i = StructuredBlock::Instruction;
        let unless = |then_body| StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body: vec![],
        };
        let want = vec![StructuredBlock::Block {
            block_type: BlockType::Empty,
            body: vec![
                i(LocalGet(0)),
                i(Call(1)),
                i(I32Eqz),
                unless(vec![
                    i(LocalGet(0)),
                    i(Call(2)),
                    i(I32Eqz),
                    unless(vec![i(I64Const(7)), i(Call(9)), i(Unreachable)]),
                ]),
            ],
        }];
        assert_eq!(format!("{seq:?}"), format!("{want:?}"));
        // One way out is read as it stands.
        let mut one = code([vec![blk()], check(1), vec![Call(9), End, End]].concat());
        assert!(!nest_block_exits(&mut one));
    }

    /// `br_if 1; T` where `T` fails or ends at the same label: `if !c { T }`.
    #[test]
    fn a_branch_out_of_two_blocks_guards_what_follows() {
        let body = |after: Vec<WasmInstr>| {
            code(
                [
                    vec![blk(), blk(), LocalGet(0), BrIf(1), LocalGet(1), BrIf(1)],
                    after,
                    vec![End, Unreachable, End, Call(3), End],
                ]
                .concat(),
            )
        };
        let mut seq = body(vec![I64Const(7), Call(9), Unreachable]);
        cov_mark::check!(rest_of_block_guarded);
        assert_eq!(guard_the_rest_of_a_block(&mut seq), 2);
        let StructuredBlock::Block { body: outer, .. } = &seq[0] else {
            panic!("{seq:?}")
        };
        let StructuredBlock::Block { body: inner, .. } = &outer[0] else {
            panic!("{seq:?}")
        };
        let i = StructuredBlock::Instruction;
        let unless = |then_body| StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body,
            else_body: vec![],
        };
        let want = vec![
            i(LocalGet(0)),
            i(I32Eqz),
            unless(vec![
                i(LocalGet(1)),
                i(I32Eqz),
                unless(vec![i(I64Const(7)), i(Call(9)), i(Unreachable)]),
                i(Br(2)),
            ]),
            i(Br(1)),
        ];
        assert_eq!(format!("{inner:?}"), format!("{want:?}"));
        // What follows goes on past the inner block, or leaves elsewhere.
        for after in [vec![Call(9)], vec![Call(9), Br(0)], vec![Call(9), Return]] {
            assert_eq!(guard_the_rest_of_a_block(&mut body(after)), 0);
        }
    }

    /// `block  test  br_if 0  check  br_if 2  end` with label 2 landing on a
    /// trap is `block  if !test { check  br_if 3 }  end`: the contract's
    /// `if` around a check, as a build not passed through `wasm-opt` has
    /// it. Left alone when a branch of the rest goes anywhere else, when
    /// the code before the skip leaves more than the condition, when the
    /// rest does not end in its check, when the skip's test is not a
    /// parameter's, and in a function not made of what is read exactly.
    #[test]
    fn checks_behind_a_skip_are_nested_in_an_if() {
        // 9: `(list) -> len`; 3 and 1 take and return nothing.
        let arity = |f: u32| Some(if f == 9 { (1, 1) } else { (0, 0) });
        // Local 0 is a `u32` parameter, local 1 a `Vec` one.
        let t = U32Tests {
            locals: &[0],
            i32_locals: &[],
            vec_locals: &[1],
            len_call: &|f| f == 9,
            plain_call: &|f| f < 10,
        };
        let test = || vec![LocalGet(0), I64Const(2 << 32), I64LtU];
        let check = |to: u32| vec![LocalGet(1), Call(9), I64Const(5 << 32), I64LtU, BrIf(to)];
        // `landing` is what follows the outermost block.
        let body = |before: Vec<WasmInstr>, rest: Vec<WasmInstr>, landing: Vec<WasmInstr>| {
            code(
                [
                    vec![blk(), blk(), blk()],
                    before,
                    vec![BrIf(0)],
                    rest,
                    vec![End, Call(1), Return, End, End],
                    landing,
                ]
                .concat(),
            )
        };
        let inner = |seq: &[StructuredBlock]| {
            let StructuredBlock::Block { body: outer, .. } = &seq[0] else {
                panic!("{seq:?}")
            };
            let StructuredBlock::Block { body: middle, .. } = &outer[0] else {
                panic!("{seq:?}")
            };
            let StructuredBlock::Block { body: inner, .. } = &middle[0] else {
                panic!("{seq:?}")
            };
            inner.clone()
        };
        let trap = || vec![Call(3), Unreachable];

        let mut seq = body(test(), check(2), trap());
        cov_mark::check!(checks_behind_a_skip_nested);
        assert_eq!(nest_checks_behind_a_skip(&mut seq, &arity, &t), 1);
        let i = StructuredBlock::Instruction;
        let mut want: Vec<StructuredBlock> = test().into_iter().map(i).collect();
        want.push(i(I32Eqz));
        want.push(StructuredBlock::IfElse {
            block_type: BlockType::Empty,
            then_body: check(3).into_iter().map(i).collect(),
            else_body: vec![],
        });
        assert_eq!(format!("{:?}", inner(&seq)), format!("{want:?}"));
        // Rewritten once: the block now starts with an `if`.
        assert_eq!(nest_checks_behind_a_skip(&mut seq, &arity, &t), 0);

        // Two checks behind one skip, one of them to the end of the block
        // around, which runs off into the same trap.
        let two = [check(2), check(1)].concat();
        assert_eq!(
            nest_checks_behind_a_skip(&mut body(test(), two, trap()), &arity, &t),
            1
        );

        let unchanged = |before: Vec<WasmInstr>, rest: Vec<WasmInstr>, landing: Vec<WasmInstr>| {
            let mut seq = body(before, rest, landing);
            let was = format!("{seq:?}");
            assert_eq!(nest_checks_behind_a_skip(&mut seq, &arity, &t), 0, "{was}");
            assert_eq!(format!("{seq:?}"), was);
        };
        // The check's branch lands on code that goes on.
        unchanged(test(), check(2), vec![Call(3)]);
        // It goes to the block's own end: a second skip, not a check.
        unchanged(test(), check(0), trap());
        // The rest leaves another way, or does not end in its check.
        unchanged(test(), [check(2), vec![Br(1)]].concat(), trap());
        unchanged(test(), [check(2), vec![Return]].concat(), trap());
        unchanged(test(), [check(2), vec![Call(1)]].concat(), trap());
        unchanged(test(), vec![Call(1)], trap());
        // The code before the skip leaves a value under the condition, or
        // is not known to leave one (a call of unknown arity).
        unchanged([vec![LocalGet(5)], test()].concat(), check(2), trap());
        let unknown = |f: u32| (f == 9).then_some((1, 1));
        let mut seq = body([vec![Call(4)], test()].concat(), check(2), trap());
        assert_eq!(nest_checks_behind_a_skip(&mut seq, &unknown, &t), 0);
        // Nothing before the skip: the condition is not the block's own.
        unchanged(vec![], check(2), trap());

        // The skip is on a test that is not a parameter's read exactly: an
        // argument's tag, in a function otherwise read exactly.
        let tag = vec![LocalGet(0), I64Const(255), I64And, I64Const(4), I64Ne];
        unchanged(tag, check(2), trap());
        // Anything in the function is not read exactly: a local that is
        // not a parameter compared (PR #285 review: the `if` came out with
        // a hole for its test and an unconditional `panic!()` under it), or
        // arithmetic after the block.
        cov_mark::check_count!(skip_left_in_a_function_not_read_exactly, 3);
        unchanged(
            vec![LocalGet(5), I64Const(2 << 32), I64LtU],
            check(2),
            trap(),
        );
        let other = vec![LocalGet(1), Call(9), I64Const(5 << 32), I64LtU, BrIf(2)];
        let other = other.into_iter().map(|w| match w {
            LocalGet(1) => LocalGet(6),
            w => w,
        });
        unchanged(test(), other.collect(), trap());
        let mut seq = body(test(), check(2), trap());
        seq.insert(0, i(I64Const(1)));
        seq.insert(1, i(I64Const(1)));
        seq.insert(2, i(I64Add));
        seq.insert(3, i(Drop));
        assert_eq!(nest_checks_behind_a_skip(&mut seq, &arity, &t), 0);
    }

    /// A branch that lands on a trap is the walk's `if c { panic }`: written
    /// as a `br` after a guard, the walk would pass over it and the function
    /// carry on (PR #273 review). `block block c0 br_if 0  c1 br_if 1  fail
    /// end  set  return end  panic`.
    #[test]
    fn a_branch_to_a_trap_is_left_to_the_walk() {
        let body = |landing: Vec<WasmInstr>| {
            code(
                [
                    vec![blk(), blk(), LocalGet(0), BrIf(0), LocalGet(1), BrIf(1)],
                    vec![I64Const(7), Call(9), Unreachable],
                    vec![End, Call(3), Return, End],
                    landing,
                    vec![End],
                ]
                .concat(),
            )
        };
        let mut seq = body(vec![Call(4), Unreachable]);
        let before = format!("{seq:?}");
        cov_mark::check!(branch_to_a_trap_is_left);
        assert_eq!(guard_the_rest_of_a_block(&mut seq), 0);
        assert_eq!(format!("{seq:?}"), before);
        // The trap the compiler puts after a call that does not return.
        let mut seq = body(vec![Call(4), Unreachable]);
        *seq.last_mut().unwrap() = StructuredBlock::SafetyNetUnreachable;
        assert_eq!(guard_the_rest_of_a_block(&mut seq), 0);
        // The same landing on code that goes on is guarded.
        assert_eq!(guard_the_rest_of_a_block(&mut body(vec![Call(4)])), 1);
        // The trap may be further out: the end of the block it lands on.
        let mut nested = code(
            [
                vec![blk(), blk(), blk(), LocalGet(1), BrIf(1)],
                vec![I64Const(7), Call(9), Unreachable],
                vec![End, Call(3), Return, End, End, Call(4), Unreachable, End],
            ]
            .concat(),
        );
        assert_eq!(guard_the_rest_of_a_block(&mut nested), 0);
    }

    /// A counted loop that stores what an encode gives is its passes; one
    /// whose count is not known, or that has no call, is left.
    #[test]
    fn a_counted_encode_is_its_passes() {
        let encode = |start: Vec<WasmInstr>, work: WasmInstr| {
            let mut seq = code(
                [
                    start,
                    vec![
                        Loop {
                            block_type: BlockType::Empty,
                        },
                        LocalGet(4),
                        I32Const(16),
                        I32Ne,
                        If {
                            block_type: BlockType::Empty,
                        },
                        LocalGet(5),
                        LocalGet(6),
                        work,
                        I64Store(0),
                        LocalGet(4),
                        I32Const(8),
                        I32Add,
                        LocalSet(4),
                        Br(1),
                        End,
                        End,
                        End,
                    ],
                ]
                .concat(),
            );
            let n = unroll_flag_loops(&mut seq, 3, &|_| Some((1, 1)));
            let stores = seq
                .iter()
                .filter(|b| matches!(b, StructuredBlock::Instruction(I64Store(0))))
                .count();
            (n, stores)
        };
        let zero = || vec![I32Const(0), LocalSet(4)];
        assert_eq!(encode(zero(), Call(9)), (1, 2));
        assert_eq!(encode(zero(), I64Load(0)), (0, 0));
        assert_eq!(encode(vec![LocalGet(0), LocalSet(4)], Call(9)), (0, 0));
    }

    /// What the test of a counted loop writes is kept: it is run before each
    /// pass and once more to leave, its result dropped (PR #273 review: a
    /// test that copies the counter to the local the pass indexes by).
    #[test]
    fn a_counted_loops_test_keeps_its_writes() {
        let mut seq = code(vec![
            I32Const(0),
            LocalSet(4),
            Loop {
                block_type: BlockType::Empty,
            },
            LocalGet(4),
            LocalTee(7),
            I32Const(16),
            I32Ne,
            If {
                block_type: BlockType::Empty,
            },
            LocalGet(5),
            LocalGet(7),
            Call(9),
            I64Store(0),
            LocalGet(4),
            I32Const(8),
            I32Add,
            LocalSet(4),
            Br(1),
            End,
            End,
            End,
        ]);
        assert_eq!(unroll_flag_loops(&mut seq, 3, &|_| Some((1, 1))), 1);
        let i = StructuredBlock::Instruction;
        let test = || {
            vec![
                i(LocalGet(4)),
                i(LocalTee(7)),
                i(I32Const(16)),
                i(I32Ne),
                i(Drop),
            ]
        };
        let pass = || {
            vec![
                i(LocalGet(5)),
                i(LocalGet(7)),
                i(Call(9)),
                i(I64Store(0)),
                i(LocalGet(4)),
                i(I32Const(8)),
                i(I32Add),
                i(LocalSet(4)),
            ]
        };
        let want = [
            vec![i(I32Const(0)), i(LocalSet(4))],
            test(),
            pass(),
            test(),
            pass(),
            test(),
        ]
        .concat();
        assert_eq!(format!("{seq:?}"), format!("{want:?}"));
    }
}
