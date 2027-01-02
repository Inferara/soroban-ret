# Test Fixtures

This directory holds the WASM contracts used by `crates/soroban-ret/tests/integration.rs`
and `crates/soroban-ret-cli/tests/cli.rs`. Each `.wasm` file is a real Soroban
SDK build artifact — not synthetic — so the integration suite exercises the
decompiler against representative output from the upstream toolchain.

## Provenance

Most fixtures come from the Stellar `rs-soroban-sdk` test suite (the SDK ships
contracts under `soroban-sdk/test_contracts/` and `soroban-sdk-macros/test_contracts/`
that are built into `.wasm` for the SDK's own integration tests). A few come from
`soroban-examples`. The fixtures here were captured from those upstream sources
at the SDK version reported by each fixture's own `contractmetav0` section —
run `soroban-ret --info <fixture>` to read it back.

| Fixture | Origin | Demonstrates |
|---|---|---|
| `contract.wasm` | rs-soroban-sdk | Minimal `#[contract]` smoke contract |
| `contract_with_constructor.wasm` | rs-soroban-sdk | `__constructor` entry point |
| `test_account.wasm` | rs-soroban-sdk | `__check_auth` custom-account contract |
| `test_add_i128.wasm` | rs-soroban-sdk | i128 arithmetic shape |
| `test_add_u128.wasm` | rs-soroban-sdk | u128 arithmetic shape |
| `test_add_u64.wasm` | rs-soroban-sdk | u64 arithmetic shape (`checked_add` recovery) |
| `test_sub_u64.wasm` | this repo (`tests/fixtures-src/sub_u64`) | u64 `checked_sub().ok_or(..)` recovery |
| `test_alloc.wasm` | rs-soroban-sdk | Allocator-using contract |
| `test_auth.wasm` | rs-soroban-sdk | `require_auth` / `require_auth_for_args` |
| `test_bls.wasm` | rs-soroban-sdk | BLS12-381 host calls (g1/g2/msm/pairing) |
| `test_guard_panic.wasm` | this repo (`tests/fixtures-src/guard_panic`) | `panic_with_error!` validation guard in a small contract (issue #80) |
| `test_guard_multi.wasm` | this repo (`tests/fixtures-src/guard_multi`) | several `panic_with_error!` guards at different branch depths, then a storage write (issue #80) |
| `test_has_guard.wasm` | this repo (`tests/fixtures-src/has_guard`) | `if has(&k) { panic!("..") }` / `if !has(&k) { panic!("..") }`: message panics through `core::panicking::panic_fmt` (issue #80) |
| `test_select_folds.wasm` | this repo (`tests/fixtures-src/select_folds`) | an `i128` `<= 0` guard and an `i128` `min`, both lowered to a wasm `select` (issue #80) |
| `test_bn254.wasm` | rs-soroban-sdk | BN254 host calls (g1/g2/pairing_check) |
| `test_constructor.wasm` | rs-soroban-sdk | `__constructor` with state setup |
| `test_contract_data.wasm` | rs-soroban-sdk | persistent/temporary/instance storage |
| `test_empty.wasm` | synthetic | Smallest possible contract (1-fn no-op) |
| `test_empty2.wasm` | synthetic | Empty contract for boundary testing |
| `test_errors.wasm` | rs-soroban-sdk | `#[contracterror]` enum + `Result<T, E>` |
| `test_events.wasm` | rs-soroban-sdk | `#[contractevent]` + `Topics::publish` |
| `test_events_ref.wasm` | rs-soroban-sdk | Events with reference data |
| `test_fuzz.wasm` | rs-soroban-sdk | Fuzz target contract |
| `test_generics.wasm` | rs-soroban-sdk | Generic functions in contractimpl |
| `test_import_contract.wasm` | rs-soroban-sdk | `#[contractclient]` cross-import |
| `test_invoke_contract.wasm` | rs-soroban-sdk | `env.invoke_contract::<T>` cross-call |
| `test_liquidity_pool.wasm` | soroban-examples | Larger real-world contract |
| `test_logging.wasm` | rs-soroban-sdk | `log!` macro |
| `test_macros.wasm` | rs-soroban-sdk | macro-heavy patterns |
| `test_modular.wasm` | rs-soroban-sdk | Multi-module contract |
| `test_multiimpl.wasm` | rs-soroban-sdk | Multiple `#[contractimpl]` blocks |
| `test_mutability.wasm` | rs-soroban-sdk | Mutable bindings |
| `test_tuples.wasm` | rs-soroban-sdk | Tuple parameters and returns |
| `test_udt.wasm` | rs-soroban-sdk | `#[contracttype]` structs/enums/tuples |
| `test_zero.wasm` | synthetic | Trivial-body boundary case |
| `test_associated_types.wasm` | rs-soroban-sdk | Trait with associated types (flattened) |
| `test_associated_types_contracttrait.wasm` | rs-soroban-sdk | Associated types via `#[contractimpl(contracttrait)]` |
| `test_contracttrait_impl_full.wasm` | rs-soroban-sdk | `impl Trait for Contract {}` — full default-method impl |
| `test_contracttrait_impl_partial.wasm` | rs-soroban-sdk | Partial trait impl (some methods overridden) |
| `test_contracttrait_path_crate.wasm` | rs-soroban-sdk | Trait referenced via `crate::` path |
| `test_contracttrait_path_global.wasm` | rs-soroban-sdk | Trait referenced via `::global` path |
| `test_contracttrait_path_relative.wasm` | rs-soroban-sdk | Trait referenced via relative path |
| `test_contracttrait_path_self.wasm` | rs-soroban-sdk | Trait referenced via `self::` path |
| `test_contracttrait_path_super.wasm` | rs-soroban-sdk | Trait referenced via `super::` path |
| `test_workspace_contract.wasm` | rs-soroban-sdk | Multi-crate workspace contract |
| `sdk30/test_*.wasm` | this repo (`tests/fixtures-src/*`) | the five fixtures-src contracts rebuilt with soroban-sdk 30.0.0 (see below) |
| `sdk30_1/test_*.wasm` | this repo (`tests/fixtures-src/*`) | the same five rebuilt with soroban-sdk 30.1.0 and `wasm-opt`, and thirty-eight small contracts built only that way (see below) |

## Rebuilds with newer SDKs (`sdk30/`)

`sdk30/` holds the five `tests/fixtures-src` contracts rebuilt with
soroban-sdk **30.0.0** through `stellar contract build` (stellar-cli 30.0.1,
rustc 1.95.0): `scripts/build-fixtures-sdk.sh 30.0.0`. The SDK 26.0.1 builds
above stay as regression inputs. `integration.rs`
(`sdk30_builds_decompile_like_their_sdk26_builds`) holds each rebuild to the
same decompiled source as its 26 build; `sub_u64` differs only because SDK 30
names the contract's own `Error` enum in the spec, so its variant is recovered.
The compile-back, spec-consistency and equivalence gates sweep `sdk*/` too.

SDK 30 builds differ from 26 builds in ways the decompiler has to absorb:

- a volatile one-byte read of a 14-byte `SpEcV1…` spec marker on every
  `panic_with_error!` path and every event publish (stripped at parse time,
  `wasm/spec_markers.rs`);
- `sparse_map_new_from_linear_memory` / `sparse_map_unpack_to_linear_memory`
  for map-format events and `#[contracttype]` struct decodes;
- spec type names reduced by the CLI from fully qualified paths (a raw cargo
  build keeps the paths; the spec reader reduces them the same way).

## Optimized builds with soroban-sdk 30.1 (`sdk30_1/`)

`sdk30_1/` holds the same five contracts rebuilt with soroban-sdk **30.1.0**
through `stellar contract build` from stellar-cli 30.1.0 (rustc 1.95.0):
`STELLAR=<path to stellar 30.1.0> scripts/build-fixtures-sdk.sh 30.1.0`. A
minor release writes to `sdk<major>_<minor>/`, so the 30.0.0 builds stay.

stellar-cli 30.1 runs `wasm-opt` on a build by default (`--optimize`), so
these are about half the size of the 30.0.0 builds and take shapes the
unoptimized ones do not:

- every parameter's type tag checked in one condition
  (`tag(a) != A | tag(b) != B`, an `i32.or` of two compares);
- an `i128` argument decoded in place: a value block the small form leaves by
  a `br` carrying the low half, with the high half in a local, and the object
  form read by direct `obj_to_i128_lo64` / `_hi64` calls;
- a guard as `if ok { ..; br_if small; ..; br object } trap`, the passing arm
  leaving by two exits;
- an `i128` encoded across two exits of one value block (the small form by
  falling off the end, the object by a `br`).

`integration.rs` (`sdk30_1_builds_decompile_like_their_sdk30_builds`) holds
each build to the same decompiled source as its 30.0.0 build. The
compile-back, spec-consistency and equivalence gates sweep this directory
with the other `sdk*/` ones.

Two more contracts exist only here, for the shapes small arithmetic takes
once optimized (`scripts/build-fixtures-sdk.sh 30.1.0 arith_shapes
encode_shapes`):

- `test_arith_shapes.wasm` (`tests/fixtures-src/arith_shapes`): adds on
  `u64`, `i64` and `i128`, a division, an add behind a check, an add of a
  widened `u32`, the two saturating operations, a guard before a stored
  `u128`, four parameters' type checks in front of two calls and a sum, and
  an `i128` checked and handed back. The decompiler reads the last three.
  The two-parameter arithmetic it leaves as holes: it cannot answer for the
  value in this build, and no longer guesses `a + b`
  (`sdk30_1_arithmetic_is_read_or_left_a_hole`).
- `test_encode_shapes.wasm` (`tests/fixtures-src/encode_shapes`): three of
  those functions under the release profile of a `stellar contract init`
  project (size-optimized, one codegen unit, LTO), which lays them out
  another way. The sum is read through the two arms of its encode, the
  stored `u128` keeps its guard, and the body behind the joined type checks
  stays under an unknown test, because the walk has no statement for the
  `return` it ends in (`sdk30_1_small_contract_layouts_keep_their_guards`).

Two more hold one function each, an `i128` checked and then stored. Alone
in its contract the check is a `br_if` to a block at the end of the function
(`scripts/build-fixtures-sdk.sh 30.1.0 guard_store panic_store`,
`sdk30_1_lone_checked_store_keeps_its_check_or_a_hole`):

- `test_guard_store.wasm` (`tests/fixtures-src/guard_store`, the
  `stellar contract init` release profile): the block calls the host's
  `fail_with_error` itself, with no wrapper around the import. The check is
  read as the guard it is.
- `test_panic_store.wasm` (`tests/fixtures-src/panic_store`, size-optimized
  without LTO): a plain `panic!()`, a bare trap. The decompiler does not read
  the check, and so does not show the stored amount as read either.

Five more, again one function each
(`scripts/build-fixtures-sdk.sh 30.1.0 bounded_store frozen_store len_store byte_store val_store`):

- `test_bounded_store.wasm` (`tests/fixtures-src/bounded_store`, the
  `stellar contract init` release profile): an `i128` held between two
  bounds. The upper bound is tested on the value's two halves as the
  unsigned compare, and is written as one, `amount as u128 > 1000`
  (`sdk30_1_upper_bound_after_a_lower_one_is_the_unsigned_compare`). The
  function has no hole, so every gate runs it whole.
- `test_frozen_store.wasm` (`tests/fixtures-src/frozen_store`,
  size-optimized without LTO): a stored flag refuses the call with a plain
  `panic!()`, tested by a `br_table` whose `true` target is a bare trap. The
  check is not read, and the stored amount is not shown as read either
  (`sdk30_1_store_behind_a_lost_flag_check_is_a_hole`).
- `test_len_store.wasm` (`tests/fixtures-src/len_store`, size-optimized
  without LTO): a list of the wrong length refuses the call with a plain
  `panic!()`. The length is not read, so the check is an unread value
  against 5, which is also the number of a type tag. It is a lost check all
  the same, and the stored amount is not shown as read
  (`sdk30_1_store_behind_a_lost_length_check_is_a_hole`).
- `test_byte_store.wasm` (`tests/fixtures-src/byte_store`, size-optimized
  without LTO): a payload whose first byte is not 5 refuses the call with a
  plain `panic!()`. The byte is masked with 255 like a type tag, after a
  shift; only the low byte of a parameter's own value is a type check, so
  this one is a lost check too
  (`sdk30_1_store_behind_a_lost_byte_check_is_a_hole`).
- `test_val_store.wasm` (`tests/fixtures-src/val_store`, size-optimized
  without LTO): a parameter declared `Val` that is not a `u32` refuses the
  call with a plain `panic!()`. The test of its tag is the contract's own
  check, since the declared type fixes no tag, and it is lost
  (`sdk30_1_store_behind_a_lost_check_of_a_val_parameter_is_a_hole`).

Three more are built without the CLI's own optimizer pass and then with
binaryen `wasm-opt -O3` (version 116) run on the result, the layout of a
contract optimized outside the CLI
(`WASM_OPT=wasm-opt scripts/build-fixtures-sdk.sh 30.1.0 two_val_store muxed_store flag_store`):

- `test_two_val_store.wasm` (`tests/fixtures-src/two_val_store`, the
  `stellar contract init` release profile): two parameters declared `Val`
  refuse the call with a plain `panic!()` unless one is a `u32` and the
  other an `Address`. The tag tests head a block whose end is a trap, where
  a parameter's tag test is read as one that always passes; these two are
  the contract's own checks, and they are lost, so the stored amount is not
  shown as read
  (`sdk30_1_store_behind_a_lost_check_of_two_val_parameters_is_a_hole`).
- `test_muxed_store.wasm` (`tests/fixtures-src/muxed_store`, the same
  profile): a `MuxedAddress` that carries an id refuses the call with a
  plain `panic!()`, tested by a `br_table` on its tag. The check is lost and
  the amount is a hole; its key is read, where the two exits of the amount's
  encode once both stayed on the stack and pushed the key out of place
  (`sdk30_1_store_after_a_refused_join_keeps_its_key`).
- `test_flag_store.wasm` (`tests/fixtures-src/flag_store`, the same
  profile): a `bool` that is not set refuses the call with a plain
  `panic!()`, then a `u64` is stored. The check tests the parameter alone
  and is written as `if !enabled { panic!(); }` (issue #66); with no check
  lost, the `u64`, decoded and encoded again by a value `if` whose two arms
  are one value, is read. A second function stores the same way with no
  check (`sdk30_1_flag_check_before_a_u64_store_is_read`).

One more with the default build (`scripts/build-fixtures-sdk.sh 30.1.0 tag_store`):

- `test_tag_store.wasm` (`tests/fixtures-src/tag_store`, the
  `stellar contract init` release profile): a parameter declared `Val` that
  is not a `u32` refuses the call with a plain `panic!()`, then a `u128` is
  stored. Here the check is an `if` on the parameter's tag, which read as
  the SDK's own decode check and was dropped. The declared type makes no
  such check: the `if` stays with its test a hole, and the store is read
  (`sdk30_1_tag_test_of_a_val_parameter_stays_as_a_hole`).

Three for issue #66, with the default build
(`scripts/build-fixtures-sdk.sh 30.1.0 checked_flag checked_len arm_check`):

- `test_checked_flag.wasm` (`tests/fixtures-src/checked_flag`) and
  `test_checked_len.wasm` (`tests/fixtures-src/checked_len`): a plain
  `panic!()` unless a `bool` parameter is set, or unless a list parameter
  holds five items, then a `Symbol` is stored. Each check is a branch to a
  bare trap that the walk passes over; both came out as the store alone.
  They are written as `if !enabled { panic!(); }` and
  `if items.len() != 5 { panic!(); }`, and both functions have no hole
  (`sdk30_1_param_check_to_a_bare_trap_is_written_as_its_guard`).

- `test_arm_check.wasm` (`tests/fixtures-src/arm_check`): the `bool` check
  in the `else` arm of an `if` whose other arm removes an entry, then a
  `u64` is stored. Only some calls reach the check and the walk reads the
  rest as one line, so it is not written (with no condition around it, it
  refused calls the contract accepts); it is counted as lost and the store
  shows a hole (`sdk30_1_param_check_only_some_calls_reach_is_not_written`).
  The hole stands in the value's place and the amount in the key's: the two
  exits of the block that encodes the value are both left on the stack.
  That is not fixed.

Three more for issue #66, built with `opt-level = 3` and no link-time
optimization (their own `Cargo.toml` sets it;
`scripts/build-fixtures-sdk.sh 30.1.0 u32_above u32_at`):

- `test_u32_above.wasm` (`tests/fixtures-src/u32_above`) and
  `test_u32_at.wasm` (`tests/fixtures-src/u32_at`): a check under an `if` on
  a `u32` parameter (`n > 3`, `n == 2`), then a `Symbol` is stored. At this
  level the `if` is a branch out of two blocks around the check, which the
  walk passed over, so the check read as made on every call. The region is
  rewritten to nested `if`s before it is read, and both functions have no
  hole (`sdk30_1_check_under_an_if_on_a_u32_parameter_stays_under_it`).

- `test_u32_error.wasm` (`tests/fixtures-src/u32_error`;
  `scripts/build-fixtures-sdk.sh 30.1.0 u32_error`): `test_u32_at` with
  `panic_with_error!` in place of `panic!()`. The call that fails with the
  error runs on into the trap the argument checks branch to; with the
  region rewritten, the check of the `Symbol` argument came out as
  `if todo!() { panic!(); }` in front of everything. A function that calls
  `fail_with_error` is not taken, and one that comes out of the rewrite
  with a hole is lifted again as before
  (`sdk30_1_contract_error_under_an_if_on_a_u32_parameter_adds_no_hole`).
  The output is the store alone: the check and its error are lost with
  nothing marking them, as on `main`. The equivalence gate does not see it,
  because none of its cases calls with `n == 3`. That is not fixed.

Three more for issue #66 (`scripts/build-fixtures-sdk.sh 30.1.0 arm_u32
arm_i32 i32_at`):

- `test_arm_u32.wasm` (`tests/fixtures-src/arm_u32`) and
  `test_arm_i32.wasm` (`tests/fixtures-src/arm_i32`), built with the
  profile `stellar contract init` writes: a check under an `if` on a
  parameter (`n > 1` on a `u32`, `i == 1` on an `i32`), then a `Symbol` is
  stored. At this level the `if` is a WASM `if` with the check alone in
  its arm. The walk passed over the check, the arm came out empty and the
  `if` was dropped: the store alone. The check is written in the arm
  (`sdk30_1_check_in_the_arm_of_an_if_on_a_parameter_is_written_there`).
- `test_i32_at.wasm` (`tests/fixtures-src/i32_at`), built with `opt-level
  = 3` and no link-time optimization: `test_u32_at` on an `i32`
  (`i == 1`). The region is rewritten to nested `if`s as a `u32`'s is
  (`sdk30_1_check_under_an_if_on_an_i32_parameter_stays_under_it`).

One more from that PR's review (`WASM_OPT=wasm-opt WASM_OPT_LEVEL=-O1
scripts/build-fixtures-sdk.sh 30.1.0 i32_pick`):

- `test_i32_pick.wasm` (`tests/fixtures-src/i32_pick`), built with
  `opt-level = 3` and no link-time optimization, optimized outside the
  CLI at `-O1`: one of two `u32` numbers, chosen by `i == 1` on an `i32`
  parameter, is stored. In this build the store is a helper the
  decompiler inlines, lifted with no parameters of its own; the payload
  of `i` was not read there and the stored value came out as a hole. It
  is `&if i == 1 { 2u32 } else { 3u32 }`, the numbers with their type
  (`sdk30_1_value_chosen_by_an_i32_equality_is_read_in_an_inlined_helper`).

Three more for an `if` on a list's length
(`scripts/build-fixtures-sdk.sh 30.1.0 arm_len len_above len_at`):

- `test_arm_len.wasm` (`tests/fixtures-src/arm_len`), built with the
  profile `stellar contract init` writes: `test_arm_u32` with
  `other.len() > 1` on a second list for its `if`. The compare of the
  length as the host returned it was not among the tests read exactly,
  so the check stayed lost
  (`sdk30_1_check_in_the_arm_of_an_if_on_a_length_is_written_there`).
- `test_len_above.wasm` (`tests/fixtures-src/len_above`) and
  `test_len_at.wasm` (`tests/fixtures-src/len_at`), built with
  `opt-level = 3` and no link-time optimization: `other.len() > 1` and
  `other.len() == 3`. The `if` is a branch out of two blocks around the
  check, and the check was printed on every call. The region is rewritten
  to nested `if`s
  (`sdk30_1_check_under_an_if_on_a_length_stays_under_it`).

One more from that PR's review (`WASM_OPT=wasm-opt WASM_OPT_LEVEL=-O1
scripts/build-fixtures-sdk.sh 30.1.0 u32_pick`):

- `test_u32_pick.wasm` (`tests/fixtures-src/u32_pick`), built as
  `test_i32_pick` is: one of two `u32` numbers, chosen by `n > 1` on a
  `u32` parameter, is stored through a helper the decompiler inlines.
  The compare of the parameter as it arrived was not read in the helper
  and the stored value came out as a hole. It is `&if n < 2 { 3u32 }
  else { 2u32 }`
  (`sdk30_1_value_chosen_by_a_u32_order_test_is_read_in_an_inlined_helper`).

Four more in the layout of a build not passed through `wasm-opt`
(`WASM_OPT=wasm-opt WASM_OPT_LEVEL=-O0 scripts/build-fixtures-sdk.sh
30.1.0 skip_u32 skip_flag skip_read skip_default`; at `-O0` the binary
only rewrites the file):

- `test_skip_u32.wasm` (`tests/fixtures-src/skip_u32`) and
  `test_skip_flag.wasm` (`tests/fixtures-src/skip_flag`), built with the
  profile `stellar contract init` writes: a check under an `if` (`n > 1`
  over a length check; `items.len() > 1` over a `bool` check), then a
  `Symbol` is stored. The `if` is a block whose first branch skips the
  check. The walk passed over both branches: the store alone. The block
  is read as the `if` it is
  (`sdk30_1_check_behind_a_skip_is_written_under_its_if`).
- `test_skip_read.wasm` (`tests/fixtures-src/skip_read`): under `if n >
  1`, a `Symbol` is read from storage and stored under another key. The
  value read is kept in the local `n` arrived in, and the test of `n`
  before it printed as `n >= 8589934592`, which does not compile. It is
  `n >= 2`, and the function has no hole
  (`sdk30_1_test_of_a_u32_parameter_is_read_before_its_local_is_reused`).
- `test_skip_default.wasm` (`tests/fixtures-src/skip_default`): under `if
  n < 2`, `get(..).unwrap_or(4)` is stored under another key. The stored
  value was read as the default on both paths, `&4u32`. It is a hole
  (`sdk30_1_default_replaced_under_a_skipped_block_is_not_the_value`).

The constants are ones the equivalence gate calls with (it calls a `u32`
with 0, 1, 2, the maximum and one random value, an `i32` with the minimum,
-1, 0, 1, the maximum and one random value, a list with none, one and
three items), so its cases take both sides of each `if`. The inner check
of the three length fixtures is on three items, so its cases pass it
and fail it.

One more at `opt-level = 3` (`scripts/build-fixtures-sdk.sh 30.1.0
joined_len`; its `Cargo.toml` sets the level):

- `test_joined_len.wasm` (`tests/fixtures-src/joined_len`): the source of
  `skip_flag`. At this level `items.len() > 1` and the flag check are one
  test, `flag | (len < 2)`, which the decompiler does not read. The
  length, already read by its compare, was written into the lost test's
  place: `if items.len() == 0 { panic!(); }`. The test is a hole
  (`sdk30_1_length_a_compare_read_is_not_written_into_a_lost_test`).

Two more at that level, each one function over list parameters
(`scripts/build-fixtures-sdk.sh 30.1.0 two_lens len_walk`):

- `test_two_lens.wasm` (`tests/fixtures-src/two_lens`): a plain panic
  unless two lists are as long as each other. The compiler tests the two
  raw lengths as `(a.len() ^ b.len()) < 2^32`. The `xor` was not read and
  the second length was written into its place, `if b.len() >= 1 {
  panic!(); }`; it reads `if a.len() != b.len()`
  (`sdk30_1_two_lengths_compared_through_xor_read_as_unequal`). No hole.
- `test_len_walk.wasm` (`tests/fixtures-src/len_walk`): a walk over the
  neighbouring pairs of a path. Its bounds checks compare the loop's
  counter with the length, read through a shift that is not followed. The
  length's statement was guessed into each, with the counter at its
  start: `if path.len() <= 0`, `if path.len() <= 1`. They are holes
  (`sdk30_1_length_is_not_guessed_into_a_loop_counter_s_test`).

Two more whose check went missing from the output altogether
(`scripts/build-fixtures-sdk.sh 30.1.0 two_lens_small shared_panic`):

- `test_two_lens_small.wasm` (`tests/fixtures-src/two_lens_small`):
  `two_lens`'s function at the default `opt-level = "z"`, with the
  release profile's `lto` and one codegen unit. The test is a branch from
  the middle of the function's block to its trap, which is written as its
  check only for a test of the parameters read exactly; two lists'
  lengths against each other is one now
  (`sdk30_1_two_lengths_check_before_a_trap_is_kept`). No hole.
- `test_shared_panic.wasm` (`tests/fixtures-src/shared_panic`): two
  functions at `opt-level = 3`, each a plain panic on a check of its
  parameters and then a store. The panic is one function both call, and
  each check is a branch around that call (two branches, for `if n > 3 {
  if items.len() != 5 { panic!() } }`). Both functions came out as the
  store alone; they read `if a.len() != b.len()` and `if n >= 4 &&
  items.len() != 5`
  (`sdk30_1_check_that_branches_around_a_shared_panic_is_kept`). No hole.
- `test_arm_exits.wasm` (`tests/fixtures-src/arm_exits`): `if .. else ..`
  whose arms leave the function, nested, in a loop, and on joined tests, at
  `opt-level = 3`, where the first arm returns from inside the block that
  checks the arguments and the other comes after it
  (`an_arm_that_returns_is_not_followed_by_the_other`).
- `test_result_arms.wasm` (`tests/fixtures-src/result_arms`): a
  `Result<u32, E>` whose arms return a value or an error through the SDK's
  out-of-line encoding, an arm that fails ahead of a store, and arms that
  pick an element, a key or a number for the code after them
  (`a_result_is_encoded_by_its_status`,
  `what_two_arms_pick_is_the_value_or_a_hole`). Neither is passed through
  `wasm-opt`: `scripts/build-fixtures-sdk.sh 30.1.0 arm_exits result_arms`
  with stellar-cli 30.0.1, which runs none.
- `test_skipped_block.wasm` (`tests/fixtures-src/skipped_block`) and
  `test_skipped_block_o3.wasm` (a copy of its source, at `opt-level = 3`):
  a value set in an `if` beside a store and read after it, for each kind of
  constant, as a key, in a test, in a helper, and where the block can end
  the call. One of the two values was written on both paths
  (`a_value_set_in_a_skipped_block_is_set_there`). Built as the two below.
- `test_number_types.wasm` (`tests/fixtures-src/number_types`) and
  `test_number_types_o3.wasm` (a copy of its source, at `opt-level = 3`):
  each integer type made every other before it is stored, returned,
  published or put in a struct, arithmetic widened before and after, and
  constants of each type. The number was written without the cast, so with
  its own type (`a_stored_number_has_the_type_its_tag_says`,
  `arithmetic_is_cast_where_it_is_widened`). Built as the two above.
- `test_arm_values.wasm` (`tests/fixtures-src/arm_values`): a value two arms
  pick, each ahead of a store of its own, and the code after them stores,
  returns, publishes, indexes or calls with, for each type with a small
  `Val` and as a wider type than its own. The encoded word was stored
  (`a_constant_two_arms_pick_is_written_with_its_type`). Built as the two
  above.
- `test_else_arms.wasm` (`tests/fixtures-src/else_arms`): ordinary `if ..
  else ..` on each kind of test a contract makes, errors returned ahead of a
  store, and the same `if` in a helper. Not passed through `wasm-opt`
  (`scripts/build-fixtures-sdk.sh 30.1.0 else_arms` with stellar-cli 30.0.1,
  which runs none), so an `if` with two arms is one block in another. Both
  arms ran (`an_if_else_laid_out_as_blocks_runs_one_arm`).
- `test_pair_key.wasm` (`tests/fixtures-src/pair_key`): a storage key made
  of two addresses a helper puts in order (`match a.cmp(&b)`, a switch whose
  arms only store), with an error for two equal ones. The key's enum has two
  variants, so its encoder tests the tag where a wider enum has a switch.
  The key was written under the other variant
  (`a_pair_put_in_order_by_a_switch_is_the_key`). Built with
  `WASM_OPT=wasm-opt scripts/build-fixtures-sdk.sh 30.1.0 pair_key` under
  stellar-cli 30.0.1.
- `test_struct_key.wasm` (`tests/fixtures-src/struct_key`): storage keys
  whose payload is a struct (issue #68), under the `stellar contract init`
  release profile and `wasm-opt -O3`, where the key encoder is a function
  of its own. `has_seven` keys by a struct with a constant `i128` field and
  reads `has(&K::Amt(AmtKey { amt: 7, user }))`; the constant came out as
  the bits of its small `Val`, `1803`
  (`a_constant_i128_field_of_a_struct_key_is_its_value`). `sweep` builds a
  key for each element of a list and `allowance` reads one with a default:
  both name the variant and leave the struct a hole.
- `test_deep_store.wasm` (`tests/fixtures-src/deep_store`): three
  functions that store their `i128` argument after a check, at `opt-level
  = "z"` with no LTO and not passed through `wasm-opt`, so nothing of the
  SDK is inlined and the argument's encode sits six calls deep. The
  stored value is a hole, and never the result of the call before it
  (`a_value_six_calls_deep_is_a_hole_not_the_call_before_it`). The check
  before the store is not in the output either (issue #66); the hole
  stops every run of these functions before that can matter.

Seventeen of the thirty-eight carry holes, so the compile-back gate skips them
(not `test_bounded_store`, `test_flag_store`, `test_checked_flag`,
`test_checked_len`, `test_u32_above`, `test_u32_at`, `test_u32_error`,
`test_arm_u32`, `test_arm_i32`, `test_i32_at`, `test_i32_pick`,
`test_arm_len`, `test_len_above`, `test_len_at`, `test_u32_pick`,
`test_skip_u32`, `test_skip_flag`, `test_skip_read`, `test_two_lens`,
`test_two_lens_small` or `test_shared_panic`);
the equivalence gate runs what they do read against the original.

## Reference sources for accuracy scoring

The canonical Rust source for every `test_*.wasm` fixture (except the
`soroban-examples`-origin `test_liquidity_pool.wasm`) is checked out as a git
submodule at `vendor/rs-soroban-sdk`, pinned to **v26.0.1**
(commit `f52b6aa…`) — the exact SDK version+commit every fixture reports in its
`contractmetav0` section. The `soroban-ret-accuracy` harness reads
`vendor/rs-soroban-sdk/tests/<name>/src/` as the comparison reference. Run
`git submodule update --init --recursive` after cloning.

> **Note on trait-based contracts.** `contractspecv0` (XDR `ScSpecEntry`) carries
> only `FunctionV0`/`UdtStructV0`/`UdtUnionV0`/`UdtEnumV0`/`UdtErrorEnumV0`/`EventV0`
> — there is no trait-function entry. Trait structure (`impl Trait for Contract`,
> default trait-method bodies) is therefore erased in compiled WASM, so the
> `contracttrait_*` fixtures decompile to a semantically-equivalent flat
> `impl Contract`. See `docs/pattern-coverage.md`.

## Regeneration

There is no automated rebuild script yet — these are pinned binaries committed
to the repo so the integration suite is hermetic. To regenerate:

1. Clone the SDK at the version you want to target:
   ```bash
   git clone --depth 1 --branch v22.0.0 https://github.com/stellar/rs-soroban-sdk
   ```
2. Build the SDK test contracts (the SDK has its own `Makefile` /
   `cargo xtask` flow that produces `.wasm` outputs into a `target/` subtree).
3. Copy the resulting `.wasm` files into this directory, preserving the
   filenames in the table above.
4. Run `cargo test -p soroban-ret --test integration` and review any diffs.

For `soroban-examples`-origin fixtures, follow the same flow against
`https://github.com/stellar/soroban-examples`.

## Adding a new fixture

1. Drop the `.wasm` here with a descriptive `test_*.wasm` name.
2. Add a row to the table above explaining where it came from and what it
   exercises.
3. Add the filename to the `ALL_FIXTURES` constant in
   `crates/soroban-ret/tests/integration.rs`.
4. Either add a targeted assertion in `integration.rs` or rely on the
   generic `test_all_fixtures_decompile` / `test_all_fixtures_no_artifacts`
   sweeps to verify no panics and no `var_N` / `todo!(...)` placeholders
   leak into the output.

## SDK 30 builds of the SDK's own test contracts (issue #162)

`sdk30/test_add_u64.wasm` and `sdk30/test_fuzz.wasm` are rs-soroban-sdk
v30.0.0's `test_add_u64` and `test_fuzz`, built with `stellar contract build`
(stellar-cli 30.0.1, rustc 1.95.0). They keep two SDK 30 layouts recovered:

- `checked_add(..).ok_or(E)` whose overflow test is `sum >= b` branching over
  the error arm (SDK 26 sets the error first and tests `sum < a`);
- `panic!("..")` with the message stripped: a call to a panic handler that
  takes nothing and is only `unreachable`.

`integration.rs` (`sdk30_upstream_builds_keep_their_guards`) holds them.

## SDK 30 builds of the SDK's own `events` and `udt` test contracts (issue #162)

`sdk30/test_events.wasm` is rs-soroban-sdk v30.0.0's `tests/events` built with
stellar-cli 30.0.1 (`stellar contract build --package test_events`). Its events
are named by explicit `topics = [..]` and use all three data formats (map, vec,
single value). `sdk30_events_are_matched_by_their_topics` checks that each
publish is read back as its `#[contractevent]` struct.

`sdk30/test_udt.wasm` is the same SDK's `tests/udt`, built the same way. SDK 30
lays out `recursive`'s `a.b.first()` (an `Option` return) differently from
SDK 26; `sdk30_vec_first_returned_as_option_is_recovered` checks it.
