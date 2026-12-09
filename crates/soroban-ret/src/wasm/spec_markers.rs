//! Spec-shaking markers (soroban-sdk 28+).
//!
//! soroban-sdk 28 started embedding a 14-byte marker in the data section for
//! each spec entry a contract uses (`SpEcV1` followed by 8 bytes of the entry's
//! hash), and in SDK 30 still does so for events and for errors raised by
//! `panic_with_error!`. The marker is kept alive by a volatile one-byte read
//! where the type is used:
//!
//! ```text
//! i32.const <base>
//! i32.load8_u offset=<off>   ;; base + off = address of the marker
//! drop
//! ```
//!
//! The read has no effect on the contract's behaviour; `stellar contract build`
//! scans for the markers to decide which spec entries to keep. It lands in the
//! middle of the code the lift recognizes, such as just before the
//! `fail_with_error` call that ends a `panic_with_error!` guard, so the guard
//! was not recognized and was dropped. The decompiled source regenerates the
//! read (the SDK's macros emit it), so removing it before the lift loses
//! nothing.

use super::data::DataSection;
use super::ir::{WasmFunction, WasmInstr};

const MAGIC: &[u8] = b"SpEcV1";
const MARKER_LEN: u32 = 14;

/// True when `addr` is the start of a spec marker in the module's data.
fn is_marker(data: &DataSection, addr: u32) -> bool {
    data.read_bytes(addr, MARKER_LEN)
        .is_some_and(|bytes| bytes.starts_with(MAGIC))
}

/// Remove every `i32.const; i32.load8_u; drop` whose address is a spec marker.
/// Returns how many were removed.
pub fn strip_spec_marker_reads(functions: &mut [WasmFunction], data: &DataSection) -> usize {
    let mut removed = 0;
    for func in functions {
        let body = &func.body;
        let mut out = Vec::with_capacity(body.len());
        let mut i = 0;
        while i < body.len() {
            if let [
                WasmInstr::I32Const(base),
                WasmInstr::I32Load8U(off),
                WasmInstr::Drop,
                ..,
            ] = &body[i..]
                && let Some(addr) = (*base as u32).checked_add(*off)
                && is_marker(data, addr)
            {
                removed += 1;
                i += 3;
                continue;
            }
            out.push(body[i].clone());
            i += 1;
        }
        func.body = out;
    }
    removed
}

#[cfg(test)]
mod tests {
    use super::*;

    fn func(body: Vec<WasmInstr>) -> WasmFunction {
        WasmFunction {
            index: 0,
            type_index: 0,
            locals: Vec::new(),
            body,
        }
    }

    fn data() -> DataSection {
        let mut d = DataSection::new();
        d.add(1_048_576, b"SpEcV1\xc2\xe1\xcf\xc1\xe39A\xe2rest".to_vec());
        d
    }

    #[test]
    fn removes_a_volatile_read_of_a_marker() {
        // The shape soroban-sdk 30 puts before `fail_with_error` in a
        // `panic_with_error!` path (tests/fixtures/sdk30/test_guard_panic.wasm).
        let mut fs = vec![func(vec![
            WasmInstr::LocalGet(0),
            WasmInstr::I32Const(0),
            WasmInstr::I32Load8U(1_048_576),
            WasmInstr::Drop,
            WasmInstr::Unreachable,
        ])];
        assert_eq!(strip_spec_marker_reads(&mut fs, &data()), 1);
        assert_eq!(
            format!("{:?}", fs[0].body),
            format!("{:?}", vec![WasmInstr::LocalGet(0), WasmInstr::Unreachable])
        );
    }

    #[test]
    fn address_may_be_in_the_constant() {
        let mut fs = vec![func(vec![
            WasmInstr::I32Const(1_048_576),
            WasmInstr::I32Load8U(0),
            WasmInstr::Drop,
        ])];
        assert_eq!(strip_spec_marker_reads(&mut fs, &data()), 1);
        assert!(fs[0].body.is_empty());
    }

    #[test]
    fn keeps_reads_of_other_data_and_reads_that_are_used() {
        let body = vec![
            // Not a marker: the bytes there are not `SpEcV1`.
            WasmInstr::I32Const(0),
            WasmInstr::I32Load8U(1_048_576 + 14),
            WasmInstr::Drop,
            // A marker address whose value is used, not dropped.
            WasmInstr::I32Const(0),
            WasmInstr::I32Load8U(1_048_576),
            WasmInstr::LocalSet(1),
        ];
        let mut fs = vec![func(body.clone())];
        assert_eq!(strip_spec_marker_reads(&mut fs, &data()), 0);
        assert_eq!(format!("{:?}", fs[0].body), format!("{body:?}"));
    }
}
