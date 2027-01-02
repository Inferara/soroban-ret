//! Where the value of one local goes in a function, and in the functions it
//! is passed to: whether everything done with it is written of a variable as
//! it is (issue #66).
//!
//! The walk reads some operations off constants and arguments only. `w >> 35`
//! of an argument is the argument, the sum of two halves of an `i128` is one
//! half, and a local a loop changes is its first value. Each is a hole for a
//! value the walk does not know. Before it is told one that an `if` picks,
//! this follows the value instead of guessing from the code around the `if`:
//! what is not known to be written exactly says no.

use crate::wasm::ir::{BlockType, WasmInstr};
use crate::wasm::parser::WasmModule;
use std::collections::{HashMap, HashSet};

/// The value followed, or computed from it.
const FOLLOWED: u8 = 1;
/// Computed: not a constant, an argument, a number read or a comparison of
/// them.
const COMPUTED: u8 = 2;
/// A comparison of the value followed.
const COMPARED: u8 = 4;

/// Made by an instruction the lifter has no name for, which leaves an
/// operand of it for its result.
const UNREAD: u8 = 8;

/// Calls followed into functions of the contract.
const MAX_DEPTH: u32 = 6;

/// The bounds of a number that fits a small 64-bit `Val`. A function that
/// holds one encodes integers: what it does with the bits is the encoding.
const TWO_POW_55: i64 = 1 << 55;
const TWO_POW_56_LESS_1: i64 = (1 << 56) - 1;

#[derive(Clone, Copy, Default)]
struct Value {
    flags: u8,
    /// A whole `Val`: an argument whose tag the function tests.
    raw: bool,
    constant: Option<u64>,
}

impl Value {
    fn of(flags: u8) -> Self {
        Value {
            flags,
            ..Value::default()
        }
    }

    fn is(self, flags: u8) -> bool {
        self.flags & flags != 0
    }
}

struct Frame {
    height: usize,
    results: usize,
    is_loop: bool,
    /// The flags of the values that leave for its end.
    joined: u8,
}

/// What [`follow`] finds of a function that does nothing unwritten.
#[derive(Clone, Copy, Default)]
struct Found {
    /// The flags of what it returns.
    returned: u8,
    /// The flags of what memory holds after it: what was there, and what it
    /// stored, a result it writes to its caller's frame among it.
    memory: u8,
    /// A computed value is set to the local followed.
    set_computed: bool,
}

/// The functions being followed, and what was found of each with arguments and
/// memory of these flags.
#[derive(Default)]
struct Calls {
    active: HashSet<u32>,
    found: HashMap<(u32, Vec<u8>, u8), Option<Found>>,
}

/// What a function does with its local `l`.
pub(super) struct LocalUse {
    /// Everything done with its value is written of a variable as it is.
    pub(super) as_a_whole: bool,
    /// Each value set to it is a constant, an argument, a number read, or a
    /// comparison of them.
    pub(super) set_plainly: bool,
}

pub(super) fn use_of_local(module: &WasmModule, body: &[WasmInstr], l: u32) -> LocalUse {
    match follow(
        module,
        body,
        &Given::default(),
        Some(l),
        0,
        0,
        &mut Calls::default(),
    ) {
        Some(found) => LocalUse {
            as_a_whole: true,
            set_plainly: !found.set_computed,
        },
        None => LocalUse {
            as_a_whole: false,
            set_plainly: false,
        },
    }
}

/// The parameters whose tag `body` tests: `local.get p; (i32.wrap_i64); const
/// 255; and`.
fn tagged_params(body: &[WasmInstr]) -> HashSet<u32> {
    use WasmInstr as W;
    let mask = |rest: &[WasmInstr]| {
        matches!(
            rest,
            [W::I64Const(255), W::I64And, ..] | [W::I32Const(255), W::I32And, ..]
        )
    };
    body.iter()
        .enumerate()
        .filter_map(|(at, i)| match (i, &body[at + 1..]) {
            (W::LocalGet(p), [W::I32WrapI64, rest @ ..] | rest) if mask(rest) => Some(*p),
            _ => None,
        })
        .collect()
}

/// What a function starts with.
#[derive(Default)]
struct Given {
    /// The flags of its arguments.
    args: Vec<u8>,
    /// The flags of what memory holds.
    memory: u8,
}

/// Follows the value of the local `l`, or what the function is given, through
/// `body`. `None` where something not known to be written exactly is done
/// with it.
fn follow(
    module: &WasmModule,
    body: &[WasmInstr],
    given: &Given,
    l: Option<u32>,
    results: usize,
    depth: u32,
    calls: &mut Calls,
) -> Option<Found> {
    let mut locals: Vec<u8> = given.args.clone();
    let mut memory = given.memory;
    let tagged = tagged_params(body);
    let encodes = body
        .iter()
        .any(|i| matches!(i, WasmInstr::I64Const(TWO_POW_55 | TWO_POW_56_LESS_1)));
    // A local holds what any path sets it to. Each round carries that one
    // read further.
    loop {
        let before = (locals.clone(), memory);
        let mut pass = Pass {
            module,
            body,
            l,
            depth,
            tagged: &tagged,
            encodes,
            locals: &mut locals,
            memory: &mut memory,
            stack: Vec::new(),
            frames: vec![Frame {
                height: 0,
                results,
                is_loop: false,
                joined: 0,
            }],
            found: Found::default(),
        };
        for at in 0..body.len() {
            pass.step(at, calls)?;
        }
        pass.leave_for(0);
        let found = pass.found;
        if (locals.clone(), memory) == before {
            return Some(Found { memory, ..found });
        }
    }
}

struct Pass<'a> {
    module: &'a WasmModule,
    body: &'a [WasmInstr],
    l: Option<u32>,
    depth: u32,
    tagged: &'a HashSet<u32>,
    encodes: bool,
    locals: &'a mut Vec<u8>,
    memory: &'a mut u8,
    stack: Vec<Value>,
    frames: Vec<Frame>,
    found: Found,
}

impl Pass<'_> {
    fn pop(&mut self) -> Value {
        // Code after a branch has no stack of its own.
        let floor = self.frames.last().map_or(0, |f| f.height);
        if self.stack.len() > floor {
            self.stack.pop().unwrap_or_default()
        } else {
            Value::default()
        }
    }

    fn push(&mut self, flags: u8) {
        self.stack.push(Value::of(flags));
    }

    fn held(&self, k: u32) -> u8 {
        self.locals.get(k as usize).copied().unwrap_or(0)
    }

    /// The value on top goes to the end of the construct `k` levels out, or
    /// is returned.
    fn leave_for(&mut self, k: u32) {
        let top = self.stack.last().map_or(0, |v| v.flags);
        let outermost = self.frames.len().saturating_sub(1);
        let to = outermost.saturating_sub(k as usize);
        let Some(frame) = self.frames.get_mut(to) else {
            return;
        };
        if frame.results > 0 && !frame.is_loop {
            frame.joined |= top;
            if to == 0 {
                self.found.returned |= top;
            }
        }
    }

    fn unreachable(&mut self) {
        if let Some(f) = self.frames.last() {
            self.stack.truncate(f.height);
        }
    }

    fn set(&mut self, k: u32, v: Value) -> Option<()> {
        if self.l == Some(k) {
            if v.is(UNREAD) {
                return None;
            }
            self.found.set_computed |= v.is(COMPUTED | COMPARED);
        } else {
            if self.locals.len() <= k as usize {
                self.locals.resize(k as usize + 1, 0);
            }
            self.locals[k as usize] |= v.flags;
        }
        let follows = self.l == Some(k) || self.held(k) & FOLLOWED != 0;
        // Read at its first value in every pass.
        if follows && self.frames.iter().any(|f| f.is_loop) {
            return None;
        }
        Some(())
    }

    fn block_results(&self, ty: &BlockType) -> usize {
        match ty {
            BlockType::Empty => 0,
            BlockType::Value(_) => 1,
            BlockType::FuncType(t) => self
                .module
                .types
                .get(*t as usize)
                .map_or(0, |t| t.results.len()),
        }
    }

    fn enter(&mut self, ty: &BlockType, is_loop: bool) {
        let results = self.block_results(ty);
        self.frames.push(Frame {
            height: self.stack.len(),
            results,
            is_loop,
            joined: 0,
        });
    }

    /// An operation on the bits of `a`, with `by`.
    fn bits(&mut self, a: Value, by: Value) -> Option<()> {
        if (a.is(FOLLOWED | COMPARED) || by.is(FOLLOWED | COMPARED)) && !self.encodes {
            return None;
        }
        self.push(a.flags | by.flags | COMPUTED);
        Some(())
    }

    /// A load, of a `whole` word of 64 bits or of what may be a part of one.
    fn load(&mut self, whole: bool) -> Option<()> {
        if self.pop().is(FOLLOWED | COMPARED) {
            return None;
        }
        let part = if whole { 0 } else { COMPUTED };
        let flags = *self.memory | part;
        self.push(flags);
        Some(())
    }

    /// A store, of a `whole` value or of its low bits.
    fn store(&mut self, whole: bool) -> Option<()> {
        let (v, to) = (self.pop(), self.pop());
        if to.is(FOLLOWED | COMPARED) || (!whole && v.is(FOLLOWED)) {
            return None;
        }
        *self.memory |= v.flags;
        // What a loop stores may be what it read there, changed.
        let copied = v.is(FOLLOWED) && !v.is(COMPUTED);
        if *self.memory & FOLLOWED != 0 && !copied && self.frames.iter().any(|f| f.is_loop) {
            return None;
        }
        Some(())
    }

    /// Whether a tag is put in the word the instruction at `at` makes.
    fn is_tagged_next(&self, at: usize) -> bool {
        use WasmInstr as W;
        matches!(
            self.body.get(at + 1..),
            Some([W::I64Const(0..=0xFF), W::I64Or, ..])
        )
    }

    fn call(&mut self, f: u32, calls: &mut Calls) -> Option<()> {
        let ty = self.module.get_func_type(f);
        let (params, results) = ty.map_or((0, 0), |t| (t.params.len(), t.results.len()));
        let mut args: Vec<u8> = (0..params).map(|_| self.pop().flags).collect();
        args.reverse();
        let followed = args.iter().any(|a| a & (FOLLOWED | COMPARED) != 0);
        // What it is given in memory is not told apart from what else is
        // there.
        let followed = followed || *self.memory & (FOLLOWED | COMPARED) != 0;
        let flags = match self.module.get_function(f) {
            // The host takes a `Val` or a number, and gives one.
            None => 0,
            Some(func) => {
                let key = (f, args, *self.memory);
                let called = if let Some(found) = calls.found.get(&key) {
                    *found
                } else if self.depth >= MAX_DEPTH || !calls.active.insert(f) {
                    None
                } else {
                    let given = Given {
                        args: key.1.clone(),
                        memory: key.2,
                    };
                    let found = follow(
                        self.module,
                        &func.body,
                        &given,
                        None,
                        results,
                        self.depth + 1,
                        calls,
                    );
                    calls.active.remove(&f);
                    calls.found.insert(key, found);
                    found
                };
                match called {
                    Some(found) => {
                        *self.memory |= found.memory;
                        found.returned
                    }
                    None if followed => return None,
                    None => {
                        *self.memory |= COMPUTED;
                        COMPUTED
                    }
                }
            }
        };
        for _ in 0..results {
            self.push(flags);
        }
        Some(())
    }

    fn step(&mut self, at: usize, calls: &mut Calls) -> Option<()> {
        use WasmInstr as W;
        match &self.body[at] {
            W::I32Const(k) => self.stack.push(Value {
                constant: Some(u64::from(*k as u32)),
                ..Value::default()
            }),
            W::I64Const(k) => self.stack.push(Value {
                constant: Some(*k as u64),
                ..Value::default()
            }),
            W::LocalGet(k) => {
                let flags = if self.l == Some(*k) {
                    FOLLOWED
                } else {
                    self.held(*k)
                };
                self.stack.push(Value {
                    flags,
                    raw: self.tagged.contains(k),
                    constant: None,
                });
            }
            W::LocalSet(k) => {
                let v = self.pop();
                self.set(*k, v)?;
            }
            W::LocalTee(k) => {
                let v = self.pop();
                self.set(*k, v)?;
                self.stack.push(v);
            }
            W::GlobalGet(_) | W::MemorySize => self.push(0),
            W::GlobalSet(_) => {
                if self.pop().is(FOLLOWED | COMPARED) {
                    return None;
                }
            }
            W::I32Add | W::I32Sub | W::I64Add | W::I64Sub | W::I32Mul | W::I64Mul => {
                let (b, a) = (self.pop(), self.pop());
                // The carry of a 128-bit sum.
                if a.is(COMPARED) || b.is(COMPARED) {
                    return None;
                }
                self.push(a.flags | b.flags | COMPUTED);
            }
            W::I32DivS
            | W::I32DivU
            | W::I32RemS
            | W::I32RemU
            | W::I64DivS
            | W::I64DivU
            | W::I64RemS
            | W::I64RemU => {
                let (b, a) = (self.pop(), self.pop());
                self.bits(a, b)?;
            }
            W::I32Eqz | W::I64Eqz => {
                let a = self.pop();
                self.push(compared(a.flags));
            }
            W::I32Eq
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
            | W::I64GeU => {
                let (b, a) = (self.pop(), self.pop());
                self.push(compared(a.flags | b.flags));
            }
            W::I32And | W::I64And => {
                let (b, a) = (self.pop(), self.pop());
                match b.constant {
                    // The tag of a `Val`, or its number with the tag or not.
                    Some(0xFF) if a.raw => self.push(0),
                    Some(0xFFFF_FFFF_0000_0000 | 0xFFFF_FFFF_0000_0004 | 0xFFFF_FFFF_0000_0005)
                        if a.raw =>
                    {
                        self.stack.push(Value {
                            constant: None,
                            ..a
                        })
                    }
                    _ => self.logic(a, b)?,
                }
            }
            W::I32Or | W::I64Or => {
                let (b, a) = (self.pop(), self.pop());
                if b.constant.is_some_and(|k| k <= 0xFF) {
                    self.push(a.flags);
                } else {
                    self.logic(a, b)?;
                }
            }
            W::I32Xor | W::I64Xor => {
                let (b, a) = (self.pop(), self.pop());
                self.bits(a, b)?;
            }
            W::I64Shl if self.is_tagged_next(at) => {
                let (b, a) = (self.pop(), self.pop());
                match b.constant {
                    Some(8 | 32) => self.push(a.flags),
                    _ => self.bits(a, b)?,
                }
            }
            W::I32Shl | W::I32ShrS | W::I32ShrU | W::I64Shl => {
                let (b, a) = (self.pop(), self.pop());
                self.bits(a, b)?;
            }
            W::I64ShrS | W::I64ShrU => {
                let (b, a) = (self.pop(), self.pop());
                match b.constant {
                    // The number in a `Val`, or the sign of a small one.
                    Some(8 | 32 | 63) if a.raw => self.push(a.flags),
                    _ => self.bits(a, b)?,
                }
            }
            W::I32WrapI64 | W::I64ExtendI32S | W::I64ExtendI32U => {
                let a = self.pop();
                self.stack.push(Value {
                    constant: None,
                    ..a
                });
            }
            W::I64Load(_) => self.load(true)?,
            W::I32Load(_)
            | W::I32Load8S(_)
            | W::I32Load8U(_)
            | W::I32Load16S(_)
            | W::I32Load16U(_)
            | W::I64Load8S(_)
            | W::I64Load8U(_)
            | W::I64Load16S(_)
            | W::I64Load16U(_)
            | W::I64Load32S(_)
            | W::I64Load32U(_) => self.load(false)?,
            W::I32Store(_) | W::I64Store(_) => self.store(true)?,
            W::I32Store8(_)
            | W::I32Store16(_)
            | W::I64Store8(_)
            | W::I64Store16(_)
            | W::I64Store32(_) => self.store(false)?,
            W::Block { block_type } => self.enter(block_type, false),
            W::Loop { block_type } => self.enter(block_type, true),
            W::If { block_type } => {
                self.pop();
                self.enter(block_type, false);
            }
            W::Else => {
                let top = self.pop().flags;
                if let Some(f) = self.frames.last_mut() {
                    f.joined |= top;
                }
                self.unreachable();
            }
            W::End => {
                // The function's own `end` closes no construct.
                if self.frames.len() > 1 {
                    let top = self.pop().flags;
                    let f = self.frames.pop()?;
                    self.stack.truncate(f.height);
                    for _ in 0..f.results {
                        self.push(f.joined | top);
                    }
                }
            }
            W::Br(k) => {
                self.leave_for(*k);
                self.unreachable();
            }
            W::BrIf(k) => {
                self.pop();
                self.leave_for(*k);
            }
            W::BrTable { targets, default } => {
                if self.pop().is(FOLLOWED | COMPARED) {
                    return None;
                }
                for k in targets.iter().chain([default]) {
                    self.leave_for(*k);
                }
                self.unreachable();
            }
            W::Return => {
                let out = self.frames.len() as u32 - 1;
                self.leave_for(out);
                self.unreachable();
            }
            W::Unreachable => self.unreachable(),
            W::Call(f) => self.call(*f, calls)?,
            W::CallIndirect(ty) => {
                self.pop();
                let (params, results) = self
                    .module
                    .types
                    .get(*ty as usize)
                    .map_or((0, 0), |t| (t.params.len(), t.results.len()));
                for _ in 0..params {
                    if self.pop().is(FOLLOWED | COMPARED) {
                        return None;
                    }
                }
                for _ in 0..results {
                    self.push(COMPUTED);
                }
            }
            W::Drop => {
                self.pop();
            }
            W::Select => {
                let (_, b, a) = (self.pop(), self.pop(), self.pop());
                self.push(a.flags | b.flags | COMPUTED);
            }
            W::Nop => {}
            // A bit count, a rotation, a copy of memory: how many operands it
            // has is not said, so each that is near is taken for one.
            W::MemoryGrow | W::Unknown(_) => {
                let near = self.stack.iter().rev().take(3);
                if near.clone().any(|v| v.is(FOLLOWED | COMPARED)) {
                    return None;
                }
                for v in self.stack.iter_mut().rev().take(3) {
                    *v = Value::of(v.flags | COMPUTED | UNREAD);
                }
            }
        }
        Some(())
    }

    /// `and` or `or` of two words: of two comparisons, the test of both.
    fn logic(&mut self, a: Value, b: Value) -> Option<()> {
        if a.is(FOLLOWED) || b.is(FOLLOWED) {
            return self.bits(a, b);
        }
        self.push(a.flags | b.flags | COMPUTED);
        Some(())
    }
}

fn compared(flags: u8) -> u8 {
    let of_it = if flags & (FOLLOWED | COMPARED) != 0 {
        COMPARED
    } else {
        0
    };
    of_it | flags & (COMPUTED | UNREAD)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the last function of a module does with its local 2, set to `7`
    /// where the first argument is not zero, followed by `rest`.
    fn used(functions: &str, rest: &str) -> LocalUse {
        let wat = format!(
            "(module (import \"l\" \"_\" (func $host (param i64 i64 i64) (result i64)))
               (memory 1)
               {functions}
               (func (export \"f\") (param i64 i64) (local i32 i32 i64)
                 i32.const 2 local.set 2
                 block
                   local.get 0 i64.eqz br_if 0
                   i32.const 7 local.set 2
                 end
                 {rest}))"
        );
        let module = WasmModule::parse(&wat::parse_str(&wat).expect("wat parses")).expect("parses");
        let body = &module.functions.last().expect("a function").body;
        use_of_local(&module, body, 2)
    }

    const ENCODED: &str = "i64.extend_i32_u i64.const 32 i64.shl i64.const 4 i64.or";

    #[test]
    fn a_value_stored_compared_or_added_is_used_as_a_whole() {
        for rest in [
            format!("i64.const 1 local.get 2 {ENCODED} i64.const 1 call $host drop"),
            "local.get 2 i32.const 5 i32.gt_u if nop end".into(),
            format!(
                "i64.const 1 local.get 2 i32.const 1 i32.add {ENCODED} i64.const 1 call $host drop"
            ),
            // Read in a loop, not changed by it.
            "loop local.get 2 i32.const 9 i32.gt_u br_if 0 end".into(),
            // Bits of something else.
            "local.get 1 i64.const 35 i64.shr_u drop local.get 2 drop".into(),
        ] {
            let found = used("", &rest);
            assert!(found.as_a_whole && found.set_plainly, "{rest}");
        }
    }

    #[test]
    fn what_is_not_written_of_a_variable_is_found_through_copies() {
        for rest in [
            "local.get 2 i32.const 2 i32.shl drop",
            "local.get 2 i32.popcnt drop",
            "i32.const 3 local.get 2 i32.rotl drop",
            "local.get 2 i64.extend_i32_u local.set 4 local.get 4 i64.const 34 i64.shl drop",
            // The copy is changed in a loop, or the value itself.
            "local.get 2 local.set 3
             loop local.get 3 i32.const 1 i32.add local.tee 3 i32.const 9 i32.lt_u br_if 0 end",
            "loop i32.const 1 local.set 2 local.get 0 i64.eqz br_if 0 end",
            // The carry of a wider sum.
            "local.get 2 i32.const 9 i32.lt_u i64.extend_i32_u local.get 1 i64.add drop",
            "i32.const 0 local.get 2 i32.store
             i32.const 0 i32.load i32.const 2 i32.shl drop",
            // Changed where it is, and a half of it.
            "i32.const 0 local.get 2 i32.store
             loop i32.const 0 i32.const 0 i32.load i32.const 1 i32.sub i32.store
               i32.const 0 i32.load br_if 0 end",
            "i32.const 0 local.get 2 i32.store8",
        ] {
            assert!(!used("", rest).as_a_whole, "{rest}");
        }
    }

    #[test]
    fn a_value_is_followed_into_the_functions_it_is_passed_to() {
        let shifts = "(func $g (param i32) local.get 0 i32.const 2 i32.shl drop)";
        let counts = "(func $g (param i32)
            loop local.get 0 i32.const 1 i32.sub local.tee 0 br_if 0 end)";
        let reads = "(func $g (param i32) local.get 0 i32.const 2 i32.gt_u if nop end)";
        let back = "(func $g (param i32) (result i32) local.get 0)";
        let itself = "(func $g (param i32) local.get 0 call $g)";
        assert!(!used(shifts, "local.get 2 call $g").as_a_whole);
        assert!(!used(counts, "local.get 2 call $g").as_a_whole);
        assert!(!used(itself, "local.get 2 call $g").as_a_whole);
        assert!(used(reads, "local.get 2 call $g").as_a_whole);
        assert!(used(shifts, "i32.const 1 call $g local.get 2 drop").as_a_whole);
        assert!(!used(back, "local.get 2 call $g i32.const 2 i32.shl drop").as_a_whole);
    }

    #[test]
    fn a_value_is_followed_through_memory_across_a_call() {
        // A result written to the caller's frame.
        let gives = "(func $g (param i32 i32) local.get 0 local.get 1 i32.store)";
        let shifted = "i32.const 8 i32.load i32.const 2 i32.shl drop";
        assert!(!used(gives, &format!("i32.const 8 local.get 2 call $g {shifted}")).as_a_whole);
        assert!(used(gives, &format!("i32.const 8 i32.const 1 call $g {shifted}")).as_a_whole);
        // A struct passed by reference.
        let takes = "(func $g (param i32) local.get 0 i32.load i32.const 2 i32.shl drop)";
        let counts = "(func $g (param i32)
            loop local.get 0 local.get 0 i32.load i32.const 1 i32.sub i32.store
              local.get 0 i32.load br_if 0 end)";
        let reads = "(func $g (param i32) local.get 0 i32.load drop)";
        let passed = "i32.const 8 local.get 2 i32.store i32.const 8 call $g";
        assert!(!used(takes, passed).as_a_whole);
        assert!(!used(counts, passed).as_a_whole);
        assert!(used(reads, passed).as_a_whole);
    }

    #[test]
    fn what_an_unnamed_instruction_makes_is_not_read() {
        for set in [
            "local.get 1 i32.wrap_i64 i32.clz",
            "local.get 1 i32.wrap_i64 i32.const 3 i32.rotl",
        ] {
            let found = used("", &format!("{set} local.set 2 local.get 2 drop"));
            assert!(!found.as_a_whole, "{set}");
        }
    }

    #[test]
    fn a_computed_value_is_not_set_plainly() {
        let tag = "local.get 1 i64.const 255 i64.and i64.const 4 i64.ne if unreachable end";
        for (set, plain) in [
            ("local.get 1 i64.const 32 i64.shr_u i32.wrap_i64", true),
            ("local.get 1 i64.const 35 i64.shr_u i32.wrap_i64", false),
            ("local.get 1 i64.const 9 i64.gt_u", true),
            (
                "i32.const 8 local.get 1 i64.store i32.const 8 i64.load16_u i32.wrap_i64",
                false,
            ),
            ("local.get 1 i32.wrap_i64 i32.const 9 i32.add", false),
            (
                "local.get 1 i64.const 32 i64.shr_u i32.wrap_i64 call $g",
                false,
            ),
        ] {
            let wraps = "(func $g (param i32) (result i32) local.get 0 i32.const 9 i32.add)";
            let found = used(wraps, &format!("{tag} {set} local.set 2 local.get 2 drop"));
            assert!(found.as_a_whole, "{set}");
            assert_eq!(found.set_plainly, plain, "{set}");
        }
    }
}
