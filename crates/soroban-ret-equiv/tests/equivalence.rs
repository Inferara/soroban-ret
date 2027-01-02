//! Functional-equivalence gate (RFP "run through soroban-env-host, compare
//! outputs against original").
//!
//! For every fixture (and the clean mainnet corpus contracts), decompiles →
//! recompiles → registers both the original and recompiled contract in a
//! `soroban-sdk` test host → invokes each exported function with generated
//! inputs of every spec type, with auth enforced and with auth mocked →
//! compares the two contracts' outcomes.
//!
//! A divergence (same inputs → different result/error/trap) is a decompiler
//! correctness limitation. Some are known and expected (e.g. the decompiler
//! lowers `a.checked_add(b).ok_or(E)` to `Ok(a + b)`, which traps instead of
//! returning `Err` on overflow), so the gate is a **ratchet on the divergence
//! count** — like `corpus_soundness` — plus a behavioral-match metric and a
//! coverage floor. New divergences fail; drive the ceiling down as the
//! decompiler recovers more behavior.
//!
//! Skipped unless `SOROBAN_RET_EQUIV=1` (it `cargo build`s `soroban-sdk` for
//! `wasm32v1-none` — slow). One sequential test on purpose: the recompile step
//! shares a single build-cache dir.
//!
//! ```text
//! SOROBAN_RET_EQUIV=1 cargo test -p soroban-ret-equiv --test equivalence -- --nocapture
//! ```

// `ERRORED_MAX` is a deliberate zero ratchet; the `<= 0` comparison it produces
// is intentional, not an absurd comparison.
#![allow(clippy::absurd_extreme_comparisons)]

use std::fs;
use std::panic::AssertUnwindSafe;
use std::path::PathBuf;

use soroban_ret_equiv::{EquivError, Options, SkipReason, check_equivalence_with};

/// Max tolerated behavioral divergences (input cases where the original and
/// recompiled contracts differ). A ratchet: drive DOWN as the decompiler
/// recovers more behavior; never raise without understanding the new divergence.
///
/// Measured baseline = 0 (74 fns / 490 cases executed; 63 contracts checked —
/// 39 fixtures + 24 corpus — 100% match): every function the harness can
/// execute behaves like the original on every generated case.
///
/// Previously 2 (issue #69 stages 2–4: digicus `get_repos` /
/// `get_repos_and_issues` read the `repos` map through its proven
/// `unwrap_or(Map::new(&env))` default; that became possible once the
/// `for x in vec.iter()` loops consuming the same map were rebuilt from the
/// proven iterator protocol, so digicus keeps compiling).
/// Previously 4 (issue #69: `version` — a looped parse of a static string —
/// is evaluated as the constant it is; `clear_repos`'s admin check renders
/// its real `panic_with_error!(Error::Unauthorized)` instead of `.unwrap()`).
/// Previously 6 (issue #38 t24 closed the 2 `test_alloc` overflow cases:
/// the byte-count `i32.shl` now renders wrapping-exact `count << 2` instead
/// of `count * 4`, and the vestigial never-read byte-offset counter — whose
/// checked `var_4 + 4` trapped where the original's wrapping add did not —
/// is removed by `remove_dead_carried_counters`; both sides now exhaust the
/// host budget identically on overflow inputs). Previously 8 (t21: the vec
/// accumulator recovered, `count = 0` matched; t23's populate→push value
/// relay then recovered the pushed VALUE, making every in-range case return
/// the correct full vec); 9 before that (t19 unmask: `num_list` first became
/// compilable in this harness, exposing 5 divergences hidden behind a
/// unit-never-type-fallback compile error); before that 4 (digicus); 60 → 4
/// came from the fallible-storage-get recovery
/// (`detect_fallible_storage_get_helper`) eliminating `unknown-oracle`'s 56
/// empty-storage divergences; 75 → 60 from the `checked_add`/`checked_sub`
/// recovery (`recover_checked_arith_from_body`).
///
/// Still 0 after campaign stage 1b, under a much stronger gate: every argument
/// type is generated and each case runs with auth enforced and mocked. The
/// first such run had 404 diverging cases in 11 functions that the
/// integer-only gate had reported as matching (`errors::hello`,
/// `import_contract::safe_add_with*`, unknown-oracle `set_admin` /
/// `set_price` / `upgrade`, fxdao-oracle `init` / `price` / `prices` /
/// `lastprice`, soroswap factory `initialize`). Each was fixed or turned into
/// an honest hole; a case that reaches a `todo!()` is now counted separately
/// ("reached a hole"), neither a match nor a divergence. fxdao-oracle and the
/// soroswap factory no longer recompile (their truncated bodies came back,
/// partly unrecovered), so they are not executed until they compile again.
///
/// Still 0 after campaign stage 1c, where every function also runs in states
/// the original contract reaches (and callees exist behind an address). The
/// first such run had 17 diverging cases in 3 functions: digicus `config`
/// accepted a second initialisation (a guard whose error path a branch skips
/// was dropped; fixed in the lifter, which also restored guards in eleven
/// other outputs), and unknown-oracle `get_admin` / `get_price` read a stored
/// struct as a bare scalar (now honest holes).
///
/// Campaign stage 1d (a case matches only if the call's effects match too:
/// events, ledger, lifetimes, authorizations) found 100 diverging cases in 3
/// functions that all matched on the return value: `test_errors::hello`
/// stored the integer `1` where the original stores `true` (fixed, with six
/// corpus outputs), and `transfer` in both events fixtures published
/// `to_muxed_id: None` for a muxed address (now an honest hole).
const DIVERGENCE_CEILING: usize = 0;

/// Contracts whose divergences are counted against their own ceiling instead
/// of [`DIVERGENCE_CEILING`]: the output of each first compiled with wrong
/// behaviour already in it, which the compile error had hidden. Each ceiling
/// is a ratchet like the global one: lower it as the divergences are fixed,
/// and remove the entry at 0. A divergence in any other contract still fails.
///
/// None at present. `soroban-domains-CATRNPHY` was listed at 180 (issue #66:
/// a name check that failed the names it accepts, and a read made where the
/// contract had found nothing stored); it was removed at 0 once a check that
/// loops kept its exit and the getter its test.
///
/// `xycloans-CBV4OSTR` was listed at 491 (issue #73: the
/// change that made it compile exposed 378 cases that lost an `amount <= 0`
/// or `balance < amount` guard, 88 that trapped where its `i128` getters
/// read `0`, 16 `initialize` cases that returned where the original fails
/// with `AlreadyInitialized`, and 5 `withdraw_matured` cases that trapped);
/// it was removed at 0 once its decoded `i128` arguments, its defaulting
/// getters and its table-returned errors were recovered.
const KNOWN_DIVERGENT_CONTRACTS: &[(&str, usize)] = &[];

/// Corpus contracts whose output recompiles today and must be executed when
/// selected. A corpus contract that stops recompiling goes to the
/// `not_recompilable` bucket, which is not a failure, and a targeted run
/// (`SOROBAN_RET_EQUIV_ONLY`) skips the coverage floors that would otherwise
/// notice; without this list such a run would pass without comparing
/// anything. The fixtures are held to compiling by the compile-back gate.
const MUST_EXECUTE_CONTRACTS: &[&str] = &[
    "digicus-CCZLARB4",
    "unknown-oracle-CAWGFKEL",
    "xycloans-CBV4OSTR",
    "fxdao-liquidity-locking-pool-CDCART6W",
    "ybx-claim-contract-CBBM3WOK",
    "arb-bot-contract-CCBVCCNP",
    "fxdao-oracle-CB5OTV4G",
    "blend-emitter-CCOQM6S7",
    "phoenix-amm-CCLZRD4E",
    "fxdao-vault-CCUN4RXU",
    "band-protocol-CCQXWMZV",
    "soroswap-CA4HEQTL",
    "blend-pool-factory-CDSYOAVX",
    "lightecho-CDOR3QD2",
    "comet-blnd-usdc-amm-CAS3FL6T",
    "soroswap-CAG5LRYQ",
    "reflector-CAFJZQWS",
    "reflector-CALI2BYU",
    "soroban-domains-CATRNPHY",
    "aqua-rewards-CCY2PXGM",
    "blend-backstop-CAQQR5SW",
    "blend-fixed-pool-CAJJZSGM",
    "blend-yieldblox-pool-CCCCIQSD",
    "aqua-amm-CBQDHNBF",
];

/// Minimum functions differentially executed. Guards against silent coverage
/// collapse (a change that stops recompilation or signature recovery).
/// Measured 147 of the 149 functions in the contracts that recompile (the
/// two others are `__constructor` and `__check_auth`); floored with headroom.
///
/// 397, as measured, once the corpus contracts that compile were counted.
///
/// 473: aqua-rewards' 76 functions on top.
///
/// 541: blend-backstop's 16 and the blend pools' 26 each.
///
/// 616: aqua-amm's 75.
const EXECUTED_FN_FLOOR: usize = 616;

/// Maximum cases that may reach a `todo!()` hole. A case that reaches a hole
/// is not compared, so without this limit a change that turns working bodies
/// into holes would remove their checks while every other number stayed
/// green. Lower it when holes are filled, and raise it only with the reason
/// recorded here.
///
/// 630 at campaign stage 1c, up from 262: each case now also runs in up to
/// three built states, which multiplies the cases of the functions that
/// already reached a hole (unknown-oracle's four admin-gated setters, 488 of
/// the 630), and three unknown-oracle getters reach their hole only now that
/// the key exists (see [`HOLE_FN_CEILING`]).
///
/// 918 at campaign stage 1d, up from 630: the three events functions below
/// (96 cases each).
///
/// 1065 at issue #73's stage 4h fix, up from 918: a lost cross-contract call
/// argument or stored value was filled with an unused parameter (a guess,
/// wrong for `init_value * 2` and for xycloans's `amount + fee`) and is now a
/// hole, so every `test_import_contract` call reaches one, and so does the
/// `test_constructor` constructor while registering (one case).
///
/// 1265 at issue #73's xycloans fix, up from 1065: xycloans compiles and is
/// executed for the first time; 200 of its cases reach a hole in `borrow`,
/// `borrow_erc` (the decoded `i128` amount and the fee they pass on) and
/// `matured` (the balance it returns).
///
/// 1137 at issue #73's xycloans getter fix, down from 1265: `matured`
/// returns its balance and `borrow` / `borrow_erc` pass the decoded amount,
/// so xycloans's holes fall from 200 cases to 72, now in `deposit`,
/// `update_fee_rewards` and `withdraw_matured` (the fee arithmetic on a
/// balance read the lift does not bind), which run further than before.
///
/// 2061 at issue #73's unchecked element reads, up from 1137: fxdao-llp
/// compiles and is executed for the first time (12 functions, 2360 cases,
/// 0 divergences). 924 of its cases reach a hole in seven functions: the
/// conditions the lift does not read (`init`'s `AlreadyStarted` check,
/// `set_admin` / `set_manager`'s admin check) and the pool and deposit
/// structs `set_pool`, `remove_pool`, `distribute` and `withdraw` write
/// back, whose fields it does not bind.
///
/// 2833 at issue #80's decoded-struct layout, up from 2061: fxdao-oracle
/// compiles and is executed for the first time (14 functions, 1256 cases,
/// 0 divergences). Its holes are in 13 functions: the getters return a
/// field of the stored struct the lift does not bind, and `init`'s
/// "already initialized" flag comes from an `Option` getter the lift does
/// not read (it read the getter's last-walked path, and `init` always
/// failed).
///
/// 2929 with issue #162's SDK 30 fixtures on top: `sdk30/test_events`
/// (rs-soroban-sdk v30.0.0's `tests/events`) is executed for the first time
/// (6 functions, 440 cases, 0 divergences). Its `transfer` reaches the same
/// `to_muxed_id` hole as `transfer` in the two SDK 26 events fixtures (96
/// cases): the muxed id is not tracked to the field it is published in.
///
/// 2730 with issue #66's `Option::unwrap` guards: fxdao-oracle's five admin
/// entry points no longer stop at `if todo!() { panic!() }` before their
/// `CoreData` read, so their cases run to completion (199 fewer hole cases).
/// `set_records` now stops at the `todo!()` value of its first record write.
///
/// 2584 with a decode arm that leaves its block no longer leaking its
/// constants (issue #80): `test_constructor` stores the decoded
/// `init_value` and `init_value * 2`, and `test_import_contract` passes the
/// decoded `x` and `y`, so their cases run past those values (146 fewer).
///
/// 3597 at issue #66's three one-error contracts, up from 2584:
/// blend-emitter, phoenix-amm and fxdao-vault compile and are executed for
/// the first time (22 functions, 1897 cases, 0 divergences). 1013 of their
/// cases reach a hole, in 16 functions: blend-emitter's `distribute`,
/// `drop`, `get_last_distro`, `get_queued_swap`, `initialize`,
/// `queue_swap_backstop` and `swap_backstop`; fxdao-vault's `evict` and
/// `upgrade`; phoenix-amm's `__constructor` (while registering),
/// `accept_admin`, `propose_admin`, `revoke_admin_change`,
/// `simulate_reverse_swap`, `simulate_swap` and `swap`. The other
/// contracts' count is unchanged at 2584.
///
/// 3857 at issue #66's hole-keyed field reads, up from 3597: band compiles
/// and is executed for the first time (15 functions, 442 cases, 0
/// divergences). 260 of its cases reach a hole, in 6 functions:
/// `get_ref_data`, `get_reference_data`, `init`, `is_relayer`, `relay` and
/// `update_ttl_config`. The other contracts' count is unchanged at 3597.
///
/// 4333 with the soroswap factory, up from 3857: it compiles and is executed
/// for the first time (12 functions, 632 cases, 0 divergences). 476 of its
/// cases reach a hole, in 8 functions: `all_pairs`, `create_pair`,
/// `get_pair`, `initialize`, `pair_exists`, `set_fee_to`,
/// `set_fee_to_setter` and `set_fees_enabled`. The other contracts' count is
/// unchanged at 3857.
///
/// 4382 with the blend pool factory, up from 4333: it compiles and is
/// executed for the first time (2 functions, 105 cases, 0 divergences; its
/// constructor is not directly callable). 49 of its cases reach a hole, in
/// `__constructor` (while registering) and `deploy`. The other contracts'
/// count is unchanged at 4333.
///
/// 4470 with lightecho, up from 4382: it compiles and is executed for the
/// first time (23 functions, 2000 cases, 0 divergences). 88 of its cases
/// reach a hole, in 6 functions: `add_prices`, `add_prices_light`,
/// `bump_instance`, `get_internal_assets`, `remove_assets` and
/// `remove_sources`. The other contracts' count is unchanged at 4382.
///
/// 5370 with comet, up from 4470: it compiles and is executed for the first
/// time (30 functions, 5800 cases, 0 divergences). 900 of its cases reach a
/// hole, in 10 functions: `allowance`, `approve`, `burn`, `burn_from`,
/// `exit_pool`, `get_swap_fee`, `init`, `join_pool`, `transfer` and
/// `transfer_from`. Most are the token helpers' new balance or allowance,
/// which the lift loses where the read joins its `0` default (issue #66).
/// The other contracts' count is unchanged at 4470.
///
/// 8022 with the Soroswap router (issue #239), up from 5370: it compiles
/// now and runs all 20 functions (2980 cases, 0 divergences), 2652 of its
/// cases reaching a hole. Its guards return their errors, but the amounts,
/// reserves and pair addresses its swaps and liquidity paths compute are
/// lost in the lift. The other contracts' count is unchanged at 5370.
///
/// 7830, down from 8022: the router's negative-amount guards test their
/// real amounts (`a < 0 || b < 0 || ..`, issue #66) instead of a hole.
///
/// 7239, down from 7830: a 64-byte frame (`global.get 0; i32.const -64;
/// i32.add`) is followed like any other (issue #66), so the router's swaps
/// read their decoded amounts and deadline, and their guards are exact.
///
/// 8429 with reflector's two builds, up from 7239: they compile and are
/// executed for the first time (23 functions each, 2368 cases, 0
/// divergences). 1190 of their cases reach a hole, in 16 functions each:
/// `add_assets`, `base`, `config`, `estimate_retention_cost`, `expires`,
/// `extend_asset_ttl`, `fee_config`, `history_retention_period`,
/// `last_timestamp`, `lastprice`, `price`, `prices`, `resolution`,
/// `set_fee_config`, `set_price` and `version`. The first run found
/// `history_retention_period` returning the stored milliseconds where the
/// contract returns `Some(p / 1000)` or `None`: a hole now, like
/// `resolution`, whose `/ 1000` was lost too (every stored resolution here
/// is 0, so no case told them apart). The other contracts' count is
/// unchanged at 7239.
///
/// 8385, down from 8429: reflector's `history_retention_period`,
/// `last_timestamp` and `resolution` return their stored value divided by
/// 1000 (issue #66).
///
/// 8731, up from 8385: between two calls that change as many entries, state
/// discovery takes the one that stores numbers a computation shows on, not
/// the first, which stores zeros (issue #66). The output is unchanged; seven
/// contracts are compared in other states, with 492 more cases in them and 47
/// more matched on a value.
///
/// 10583 with soroban-domains, up from 8731: it compiles and is executed for
/// the first time (15 functions, 2352 cases). 1852 of its cases reach a
/// hole, in 13 functions: all but `burn_offer` and `parse_domain`. The other
/// contracts' count is unchanged at 8731.
///
/// 10635, up from 10583: soroban-domains' `burn_offer` no longer traps on a
/// missing offer and reaches the hole after its lookup.
///
/// 14051: aqua-rewards compiles and runs for the first time (3416 cases in 46
/// functions reach a hole, 0 divergences).
///
/// 13863: comet's `get_swap_fee` has no hole left, and its share transfers
/// fail with `ErrInsufficientBalance` before the hole that follows (the
/// overflow check of the subtraction).
///
/// 19863: blend-backstop (1340 cases, 10 functions) and the two blend pools
/// (2330 cases, 19 functions each) compile and run for the first time, with 0
/// divergences.
///
/// 26263: aqua-amm compiles and runs for the first time (6400 cases in 63
/// functions reach a hole, 0 divergences). Every corpus contract runs.
///
/// 21609: aqua-amm's admin checks and pool lookups are read whole, so 39 of
/// its functions reach no hole any more (4054 cases). The other 600 cases are
/// aqua-rewards' and blend-emitter's.
///
/// 20208: aqua-rewards' role checks are read whole, and aqua-amm's upgrade
/// deadline and token set counter.
///
/// 20081: the ownership transfers of both aqua contracts are read whole
/// (`commit_`, `apply_` and `revert_transfer_ownership`), with aqua-amm's
/// `apply_upgrade` and `revert_upgrade`, aqua-rewards' `revert_upgrade` and
/// `get_protocol_fees`, and the blend pools' `cancel_set_reserve`.
///
/// 20065: a branch that lands on a trap is left to the recovery that reads it
/// (PR #273 review), so the reflectors' `set_fee_config` and the blend pools'
/// `set_emissions_config` keep the check they had.
///
/// 18010: parameter type checks joined by one `i32.or` are read (issue
/// #240), so the bodies that sat under `if todo!() { .. }` in aqua-amm,
/// aqua-rewards, band, blend-backstop, blend-emitter and
/// fxdao-liquidity-locking-pool are compared.
///
/// 20554, up from 18010, with the two arithmetic fixtures built by
/// soroban-sdk 30.1.0 (issue #240, PR #280 review): 2544 cases in ten of
/// their functions. Eight are small two-parameter functions the lift cannot
/// answer for in an optimized build (an add behind a check, a division, a
/// saturating add) and leaves a hole, where it used to guess `a + b`; two are
/// `sum_authed`, which keeps a hole in front of its recovered body.
///
/// 20794 with the two one-function stores of a checked `i128` (PR #280
/// review, round 2): 240 cases. `guard_store`'s check is read and compared,
/// and its stored amount is a hole (48 cases); `panic_store`'s check is not
/// read, so its amount is not answered for (192 cases).
///
/// 20986 with `frozen_store` (PR #280 review, round 3): 192 cases. Its
/// check of a stored flag is not read, so the amount stored after it is a
/// hole. `bounded_store`, added with it, has no hole and matches in all of
/// its cases; the four mainnet contracts whose text changed in that round
/// reach a hole in the same cases as before.
///
/// 21082 with `len_store` (PR #280 review, round 4): 96 cases. Its check of
/// a list's length is not read, so the amount stored after it is a hole.
///
/// 21178 with `byte_store` (round 5): 96 cases, the same for a check of a
/// payload's first byte.
///
/// 21562 with `val_store` (round 6): 384 cases, the same for a type check
/// of a parameter declared `Val`.
///
/// 21754 with `two_val_store` and `muxed_store` (round 7): 96 cases each,
/// the same for the type checks of two parameters declared `Val` and for a
/// check of a `MuxedAddress`'s id, both optimized outside the CLI.
///
/// 21946 with `flag_store` and `tag_store` (round 8): 96 cases each, a
/// `u64` stored behind a lost check of a `bool`, and a `u128` stored behind
/// a tag test of a parameter declared `Val` (its `if` is kept, the test a
/// hole). `flag_store`'s second function has no check and matches in all
/// of its 48 cases.
///
/// 21850 once a `bool` parameter's check in front of a plain panic is read
/// (issue #66): `flag_store`'s `store_enabled` has no hole left, and
/// matches in all of its 96 cases.
///
/// 22234 with `arm_check` (PR #281 review): its one function has the check
/// in an `else` arm, where it is counted as lost, and all 384 of its cases
/// reach the hole in the store after it.
///
/// 22282 with `skip_default` (issue #66): its one function stores
/// `get(..).unwrap_or(4)`, and the stored value is a hole where it was the
/// default on both paths. The 48 cases that take that path reach it. No
/// case stores the key, so with `4u32` in the output all 120 matched.
///
/// 22534 with `joined_len` (issue #66), and with a length a compare had
/// already read no longer written into a lost value's place. The
/// fixture's one function printed its lost test as `items.len() == 0`
/// and diverged in 72 of its 144 cases; the test is a hole, which all 144
/// reach. aqua-amm's `swap_chained` declared a variable that holds an
/// address with `swaps_chain.len()`; declared with a hole, the 108 of its
/// cases that matched reach it at the function's start.
///
/// 22558 with `len_walk` and `two_lens` (issue #66). `len_walk`'s one
/// function reaches a hole in its loop in 24 of its 72 cases; `two_lens`
/// has none.
///
/// 22478, down from 22558, with a helper's code after an array fill kept
/// where the helper is inlined (issue #68): event topics built that way
/// are read, and the functions that published an event with a hole for
/// its topics match (matched cases that publish an event: 305 to 344, in
/// 11 to 16 functions).
///
/// 22602 with the code after an array fill that ends in a trap kept
/// (issue #68). The code that was dropped has unknown values in it, and a
/// case that runs into one counts here: aqua-rewards goes from 88.9% of
/// its 8848 cases matching to 86.0%. Its `gauge_schedule_reward` declares
/// the local its recovered call and event read with a hole, at the
/// function's start, as `swap_chained` did. aqua-amm goes the other way,
/// 87.2% to 88.4% of 11192: `swap_chained` has that declaration no more,
/// and `pool_gauge_switch_token` publishes its event with no loop on a
/// hole around it. Matched cases that publish an event: 344 to 368, in
/// 16 to 17 functions.
///
/// 22350 with the function's own `return` written at the end of an arm
/// whose other exits are not traced (issue #68). The soroban-sdk 30.1.0
/// fixture's `sum_authed` goes from 48.4% of its contract's 744 cases
/// matching to 82.3%: its `TooBig` failure matches, where every case
/// stopped at the unknown test the body stood under.
///
/// 22230 with an enum argument decoded by a helper of the contract's own
/// read as the argument (issue #68), measured at 22221. Each reflector
/// build goes from 49.8% of its 1280 cases matching to 54.5%: its lookups
/// of the `asset` argument in the stored list are real code, and a call
/// for an asset that is not listed fails or returns `None` as the
/// contract does. soroban-domains stays at 19.0% of 2352: its recovered
/// keys are read in functions whose cases still stop at a hole first.
///
/// 22110 with the two tokens soroswap's `Pair::new` puts in order read as
/// the storage key they make (issue #68), measured at 22101.
/// soroswap-factory goes from 29.4% of its 632 cases matching to 48.4%:
/// two equal tokens fail with `CreatePairIdenticalTokens` as the contract
/// does, and `pair_exists` reaches no hole.
///
/// 22214 with the `pair_key` fixture (issue #68): 104 of its 976 cases stop
/// at a hole, in `key_of`, which hands its argument back, and `mark_once`,
/// for two equal addresses. Its other cases match the contract.
///
/// 22398 with the `else_arms` fixture (issue #66): 184 of its 1200 cases stop
/// at a hole, all in `twice`, whose error is not read for two equal
/// addresses. Its other twelve functions match the contract in every case.
///
/// 22646 with the `arm_exits` and `result_arms` fixtures (issue #66): 24 of
/// 1352 cases stop at a hole in `each`, a loop over a list, and 224 of 792
/// in `result` and `second`, whose error is not read, and `by_helper`, whose
/// helper's result is not.
///
/// 23192 with the `arm_values` fixture (issue #66): 546 of 3136 cases stop
/// at a hole, an `i128` or a `bool` two arms pick as constants, a `u64` made
/// an `i128`, a length, a sum made wider, and two numbers no type holds.
///
/// 27360 with the `number_types` and `number_types_o3` fixtures (issue #66):
/// 4168 of 18752 cases stop at a hole, a list filled in a loop, a difference
/// not told to be signed or not, a `u64` moved by a signed number, and bits
/// of the contract's own that look like an encoded number.
///
/// 42288 with the `skipped_block` and `skipped_block_o3` fixtures (issue
/// #66): 14928 of 33056 cases stop at a hole, a value set in a block the
/// contract also returns from, one it computes, one it or a helper shifts,
/// adds as half of an `i128` or changes in a loop later, an `Option`, and
/// one set in the second of two blocks or returned by a helper at `opt-level
/// = 3`.
const HOLE_CASE_CEILING: usize = 42288;

/// Maximum functions with at least one case reaching a hole. Unlike the case
/// count this does not grow with the number of states.
///
/// 9 at campaign stage 1c, up from 6: unknown-oracle `get_price` and
/// `get_admin` were rebuilt as a scalar read of a stored struct and failed on
/// every stored value, so their value is now an honest hole; and
/// `get_transaction_gas_cost_in_usd` always had one, hidden while every call
/// stopped at "no data for chain".
///
/// 12 at campaign stage 1d, up from 9: `test_events::transfer` and
/// `test_events_ref::transfer` published a constant `None` as the muxed id
/// (wrong for every muxed address; seen once events were compared), and
/// `test_events_ref::failed_transfer` got its correct `None` from the same
/// "an unknown value in an `Option` slot is `None`" guess, which is gone.
///
/// 14 at issue #73's stage 4h fix, up from 12: `test_constructor`'s
/// constructor and `test_import_contract::add_with` (see
/// [`HOLE_CASE_CEILING`]).
///
/// 17 at issue #73's xycloans fix, up from 14: three xycloans functions (see
/// [`HOLE_CASE_CEILING`]).
/// Still 17 after the getter fix: xycloans's three are different ones.
///
/// 24 at issue #73's unchecked element reads, up from 17: seven fxdao-llp
/// functions (see [`HOLE_CASE_CEILING`]).
///
/// 37 at issue #80's decoded-struct layout, up from 24: thirteen
/// fxdao-oracle functions, executed for the first time (see
/// [`HOLE_CASE_CEILING`]).
///
/// 38 with issue #162's SDK 30 fixtures on top: `sdk30/test_events`'s
/// `transfer` (see [`HOLE_CASE_CEILING`]).
///
/// 50 at issue #66's three one-error contracts, up from 34 measured (38
/// allowed): the sixteen functions listed at [`HOLE_CASE_CEILING`].
///
/// 56 with band, up from 50: its six functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 64 with the soroswap factory, up from 56: its eight functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 66 with the blend pool factory, up from 64: its two functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 72 with lightecho, up from 66: its six functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 82 with comet, up from 72: its ten functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 102 with the Soroswap router, up from 82: each of its 20 functions
/// reaches a hole on some case.
///
/// 101: the router's `add_liquidity` no longer reaches a hole on any case,
/// with its negative-amount guard recovered.
///
/// 133 with reflector's two builds, up from 101: the sixteen functions of
/// each listed at [`HOLE_CASE_CEILING`].
///
/// 127: those three getters, in each of reflector's two builds.
///
/// 130: with those states, fxdao-llp's `deposit`, `migrate_deposits` and
/// `toggle_pool` reach a hole on some case.
///
/// 143 with soroban-domains, up from 130: its thirteen functions listed at
/// [`HOLE_CASE_CEILING`].
///
/// 144: soroban-domains' `burn_offer` (see [`HOLE_CASE_CEILING`]).
///
/// 190: aqua-rewards' 46 (see [`HOLE_CASE_CEILING`]).
///
/// 189 (see [`HOLE_CASE_CEILING`]).
///
/// 237: blend-backstop's 10 and the blend pools' 19 each.
///
/// 300: aqua-amm's 63.
///
/// 254 (see [`HOLE_CASE_CEILING`]).
///
/// 228 (see [`HOLE_CASE_CEILING`]).
///
/// 219 (see [`HOLE_CASE_CEILING`]).
///
/// 216 (see [`HOLE_CASE_CEILING`]).
///
/// 226: ten functions of the two soroban-sdk 30.1.0 arithmetic fixtures (see
/// [`HOLE_CASE_CEILING`]).
///
/// 228: `store_positive` in `guard_store` and in `panic_store`.
///
/// 229: `store_unfrozen` in `frozen_store`.
///
/// 230: `store_for_five` in `len_store`.
///
/// 231: `store_versioned` in `byte_store`.
///
/// 232: `store_tagged` in `val_store`.
///
/// 234: `store_checked` in `two_val_store`, `store_plain` in `muxed_store`.
///
/// 236: `store_enabled` in `flag_store`, `store_for_u32` in `tag_store`.
///
/// 235: `store_enabled` is read whole (issue #66).
///
/// 236: `store_checked` in `arm_check`.
///
/// 237: `copy_below_two` in `skip_default`.
///
/// 238: `store_past_one` in `joined_len`.
///
/// 239: `store_distinct` in `len_walk`.
///
/// 230: nine functions whose only hole was an event's topics (issue #68).
///
/// 229: aqua-amm's `pool_gauge_switch_token` and aqua-rewards'
/// `claim_protocol_fees` reach none; aqua-rewards'
/// `gauge_schedule_reward` reaches one at its start (issue #68).
///
/// 232: `h1`, `h2` and `h3` in `deep_store`, each storing a value the
/// output leaves a hole (issue #68). The four functions of `struct_key`
/// that reach a hole brought the count from 225 to the 229 above.
///
/// 233: blend-backstop's `__constructor`. Its `BadRequest` check was
/// dropped with no trace and is now kept under a hole (issue #66), so the
/// one case that gets that far stops there: 22343 cases in all, within
/// [`HOLE_CASE_CEILING`]. The other seventeen checks kept the same way
/// stand in functions that already reached a hole.
///
/// 232: soroswap-factory's `pair_exists` reaches none (issue #68).
///
/// 234: `key_of` and `mark_once` of the `pair_key` fixture (issue #68).
///
/// 235: `twice` of the `else_arms` fixture (issue #66).
///
/// 239: `each` of the `arm_exits` fixture, and `result`, `second` and
/// `by_helper` of `result_arms` (issue #66).
///
/// 248: `bools`, `event`, `flag_bool`, `i128s`, `length`, `ret_i128`,
/// `sum_narrow`, `u64to128` and `unfit` of the `arm_values` fixture (issue
/// #66).
///
/// 274: 12 functions of `number_types` and 14 of `number_types_o3` (issue
/// #66): `zeros`, `sub_then_i64`, `time_moved`, `signed_add_as_u128`,
/// `product_minus_const`, those that compute with bits that look encoded
/// (`own_or`, `own_or_compared`, `own_shift_compared`, the three `if_own_`),
/// `minus_five_i128` of the first, and `first_field`, `add_seven_then_u64`
/// and `const_minus_checked` of the second.
///
/// 323: `bits_counted`, `changed_by_reference`, `changed_from_a_tuple`,
/// `changed_in_a_loop`, `copy_changed_in_a_loop`, `counted`,
/// `cut_to_32_bits`, `divided`, `helper_adds_i128s`, `helper_counts_down`,
/// `helper_in_an_if`, `left_with_an_error`, `low_bits`, `maybe_seven`,
/// `maybe_stored`, `product_as_u64`, `remainder`, `rotated`,
/// `shifted_after`, `some_either_way`, `sum_of_i128s` and `sum_that_wraps`
/// of `skipped_block` and of `skipped_block_o3`, `from_zero_i128` and
/// `left_early` of the first, and `helper_returns`, `tested_inside` and
/// `twice` of the second (issue #66).
const HOLE_FN_CEILING: usize = 323;

/// Minimum executed functions with at least one case where both sides
/// returned the same value (not the same error). The second guard against
/// the same loss: a body that degrades to "always fails" on both sides still
/// "matches". 129 of 147 at campaign stage 1c (118 of 146 at stage 1b, before
/// functions ran against built state and reachable callees). 127 at stage
/// 1d: the two `transfer` functions above now stop at a hole.
///
/// 201, as measured with the corpus contracts that compile.
const VALUE_FN_FLOOR: usize = 201;

/// Minimum functions that match on a returned value in a BUILT state (not
/// the freshly registered one). Guards the state machinery itself: if state
/// discovery or the code swap stops working, every such case silently falls
/// back to comparing "not initialised". Measured 15 (digicus 10,
/// `test_contract_data` 3, unknown-oracle 1, `test_errors` 1).
///
/// 70, as measured with the corpus contracts that compile.
const STATEFUL_VALUE_FN_FLOOR: usize = 70;

/// Minimum functions with a matched case whose compared effects contained
/// the named effect (campaign stage 1d). "Effects are compared" is only a
/// claim about the cases that had one: these floors keep the comparison from
/// silently shrinking to "two empty lists are equal".
///
/// Measured: writes 9 (digicus 6, `test_contract_data` 2, `test_errors` 1),
/// authorizations 8 (digicus 6, `test_auth` 2).
///
/// As measured with the corpus contracts that compile: events 4, writes 29,
/// lifetime-only changes 2, authorizations 17. Events and lifetimes had no
/// floor while no recompilable contract compared one.
const EVENT_FN_FLOOR: usize = 4;
const WRITE_FN_FLOOR: usize = 29;
const LIFETIME_FN_FLOOR: usize = 2;
const AUTH_FN_FLOOR: usize = 17;

/// Contracts whose cross-contract calls expect a specific callee. The harness
/// registers it behind the first `Address` candidate; every other contract
/// gets a second copy of itself there.
const CALLEES: &[(&str, &str)] = &[("test_import_contract", "test_add_u64")];

/// Max contracts that may hard-panic the harness (should be zero).
const ERRORED_MAX: usize = 0;

/// The stack the gate runs on: a main thread's 8 MiB, where the CLI runs,
/// not a test thread's 2 MiB. The lifter recurses over a contract's
/// structured blocks and a debug build's frames are large: blend-backstop
/// needs about 1.8 MiB, so on 2 MiB any lifter change could tip the gate
/// over without changing what it decompiles.
const GATE_STACK: usize = 8 << 20;

#[test]
fn equivalence_within_ceiling() {
    std::thread::Builder::new()
        .name("equivalence".into())
        .stack_size(GATE_STACK)
        .spawn(equivalence_gate)
        .expect("spawn the gate thread")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

fn equivalence_gate() {
    if std::env::var("SOROBAN_RET_EQUIV").as_deref() != Ok("1") {
        eprintln!(
            "skipping equivalence: set SOROBAN_RET_EQUIV=1 to run the recompile→host→diff gate \
             (cargo build for wasm32v1-none)"
        );
        return;
    }

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../");
    let targets = collect_targets(&root);
    assert!(!targets.is_empty(), "no target wasm contracts found");

    // The harness deliberately provokes host traps/budget-exhaustion, which the
    // host reports by panicking with a verbose event log. Those panics are
    // caught and recorded; silence the default hook so the output stays
    // readable. Restored before the asserts so a genuine failure still prints.
    let prev_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));

    // Development aid: `SOROBAN_RET_EQUIV_ONLY=digicus,test_udt` runs only the
    // contracts whose name contains one of the parts. The coverage floors are
    // not checked on such a partial run; the ceilings still are.
    let only = std::env::var("SOROBAN_RET_EQUIV_ONLY").ok();
    let mut stateful_cases = 0usize;
    let mut stateful_value_cases = 0usize;
    let mut stateful_value_fns = 0usize;
    let mut effects = soroban_ret_equiv::EffectCoverage::default();
    let mut contracts_with_state = 0usize;
    let mut exec_fns = 0usize;
    let mut exec_cases = 0usize;
    let mut matched = 0usize;
    let mut value_cases = 0usize;
    let mut value_fns = 0usize;
    let mut hole_cases = 0usize;
    let mut hole_fns: Vec<String> = Vec::new();
    let mut divergences = Vec::new();
    // (contract, divergences, its ceiling) for [`KNOWN_DIVERGENT_CONTRACTS`].
    let mut known_divergences: Vec<(String, usize, usize)> = Vec::new();
    let mut executed: Vec<String> = Vec::new();
    let mut not_recompilable = Vec::new();
    let mut errored = Vec::new();
    let mut skipped_total = 0usize;
    // Unsupported parameter type → functions it blocks (in recompilable
    // contracts): what a new argument generator would un-skip.
    let mut blocked_by_type: std::collections::BTreeMap<String, usize> = Default::default();
    let mut skipped_by_kind: std::collections::BTreeMap<&'static str, usize> = Default::default();
    let mut json_contracts: Vec<serde_json::Value> = Vec::new();

    for (name, path) in &targets {
        if only
            .as_ref()
            .is_some_and(|o| !o.split(',').any(|part| name.contains(part)))
        {
            continue;
        }
        let wasm = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        // Isolate each contract: a hard panic in one must not abort the gate.
        let callee = CALLEES.iter().find(|(c, _)| c == name).map(|(_, callee)| {
            let p = root.join("tests/fixtures").join(format!("{callee}.wasm"));
            fs::read(&p).unwrap_or_else(|e| panic!("read callee {}: {e}", p.display()))
        });
        let options = Options {
            callee: callee.as_deref(),
        };
        let result =
            std::panic::catch_unwind(AssertUnwindSafe(|| check_equivalence_with(&wasm, &options)));
        match result {
            Ok(Ok(rep)) => {
                executed.push(name.clone());
                exec_fns += rep.executed_fns;
                exec_cases += rep.executed_cases;
                matched += rep.matched_cases;
                value_cases += rep.value_cases;
                value_fns += rep.value_fns;
                hole_cases += rep.hole_cases;
                hole_fns.extend(rep.hole_fns.iter().map(|f| format!("{name}::{f}")));
                stateful_cases += rep.stateful_cases;
                stateful_value_cases += rep.stateful_value_cases;
                stateful_value_fns += rep.stateful_value_fns;
                effects.add(rep.effects);
                if !rep.states.is_empty() {
                    contracts_with_state += 1;
                }
                eprintln!(
                    "{name}: {} fns / {} cases, {:.1}% match, {} skipped, {} divergences",
                    rep.executed_fns,
                    rep.executed_cases,
                    rep.behavioral_match_pct(),
                    rep.skipped_fns.len(),
                    rep.divergences.len(),
                );
                for (i, st) in rep.states.iter().enumerate() {
                    let shown: String = st.chars().take(300).collect();
                    eprintln!("    STATE {} {name}: {shown}", i + 1);
                }
                skipped_total += rep.skipped_fns.len();
                for s in &rep.skipped_fns {
                    eprintln!("    SKIP {name}::{} — {}", s.function, s.reason);
                    *skipped_by_kind.entry(s.reason.kind()).or_insert(0) += 1;
                    if let SkipReason::UnsupportedParamTypes(types) = &s.reason {
                        for t in types {
                            *blocked_by_type.entry(t.clone()).or_insert(0) += 1;
                        }
                    }
                }
                json_contracts.push(serde_json::json!({
                    "contract": name,
                    "status": "executed",
                    "executed_fns": rep.executed_fns,
                    "executed_cases": rep.executed_cases,
                    "matched_cases": rep.matched_cases,
                    "value_cases": rep.value_cases,
                    "value_fns": rep.value_fns,
                    "hole_cases": rep.hole_cases,
                    "hole_fns": rep.hole_fns,
                    "states": rep.states,
                    "stateful_cases": rep.stateful_cases,
                    "stateful_value_cases": rep.stateful_value_cases,
                    "stateful_value_fns": rep.stateful_value_fns,
                    "effects": effects_json(&rep.effects),
                    "skipped": rep.skipped_fns.iter().map(|s| serde_json::json!({
                        "function": s.function,
                        "kind": s.reason.kind(),
                        "reason": s.reason.to_string(),
                        "unsupported_types": match &s.reason {
                            SkipReason::UnsupportedParamTypes(t) => t.clone(),
                            _ => Vec::new(),
                        },
                    })).collect::<Vec<_>>(),
                    "divergences": rep.divergences.iter().map(|d| serde_json::json!({
                        "function": d.function,
                        "inputs": d.inputs,
                        "original": d.original,
                        "recompiled": d.recompiled,
                    })).collect::<Vec<_>>(),
                }));
                let known = KNOWN_DIVERGENT_CONTRACTS
                    .iter()
                    .find(|(c, _)| c == name)
                    .map(|(_, ceiling)| *ceiling);
                for d in &rep.divergences {
                    eprintln!(
                        "    DIVERGE {name}::{} inputs={} orig={} recomp={}",
                        d.function, d.inputs, d.original, d.recompiled
                    );
                    if known.is_none() {
                        divergences.push(name.clone());
                    }
                }
                if let Some(ceiling) = known {
                    known_divergences.push((name.clone(), rep.divergences.len(), ceiling));
                }
            }
            Ok(Err(EquivError::NotRecompilable(reason))) => {
                json_contracts.push(serde_json::json!({
                    "contract": name, "status": "not_recompilable", "reason": reason,
                }));
                not_recompilable.push((name.clone(), reason));
            }
            Ok(Err(e)) => {
                json_contracts.push(serde_json::json!({
                    "contract": name, "status": "errored", "reason": format!("{e}"),
                }));
                errored.push((name.clone(), format!("{e}")))
            }
            Err(p) => {
                let msg = p
                    .downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| p.downcast_ref::<String>().cloned())
                    .unwrap_or_else(|| "<non-string panic>".to_string());
                json_contracts.push(serde_json::json!({
                    "contract": name, "status": "errored", "reason": format!("panic: {msg}"),
                }));
                errored.push((name.clone(), format!("panic: {msg}")));
            }
        }
    }

    std::panic::set_hook(prev_hook);

    let match_pct = if exec_cases == 0 {
        100.0
    } else {
        matched as f64 / exec_cases as f64 * 100.0
    };

    eprintln!("\n=== functional-equivalence summary ===");
    eprintln!("contracts checked:   {}", targets.len());
    eprintln!("not recompilable:    {}", not_recompilable.len());
    for (n, r) in &not_recompilable {
        eprintln!("    - {n}: {r}");
    }
    eprintln!("errored:             {}", errored.len());
    for (n, r) in &errored {
        eprintln!("    - {n}: {r}");
    }
    eprintln!(
        "functions executed:  {exec_fns} of {} in recompilable contracts",
        exec_fns + skipped_total
    );
    eprintln!(
        "in a built state:    {stateful_cases} cases in {contracts_with_state} contracts; \
         {stateful_value_cases} matched on a value, in {stateful_value_fns} functions"
    );
    eprintln!("functions skipped:   {skipped_total}");
    for (kind, n) in &skipped_by_kind {
        eprintln!("    - {kind}: {n}");
    }
    // Most-blocking types first: the order in which new argument generators
    // pay off. A function with several unsupported types counts under each.
    let mut blockers: Vec<(&String, &usize)> = blocked_by_type.iter().collect();
    blockers.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    eprintln!("blocked by parameter type (functions):");
    for (t, n) in &blockers {
        eprintln!("    - {t}: {n}");
    }
    eprintln!("cases executed:      {exec_cases}");
    eprintln!("behavioral match:    {match_pct:.1}%");
    // How much of the match is real work: the rest agree only on failing
    // (no state is initialised, so most calls stop at the first storage read).
    eprintln!(
        "matched on a value:  {value_cases} cases, in {value_fns} of {exec_fns} executed functions (floor {VALUE_FN_FLOOR})"
    );
    // What the compared effects of those cases contained.
    eprintln!("effects compared (matched cases / functions that had one):");
    for (label, c, floor) in [
        ("published an event", effects.events, EVENT_FN_FLOOR),
        ("wrote to the ledger", effects.writes, WRITE_FN_FLOOR),
        (
            "extended a lifetime only",
            effects.lifetimes,
            LIFETIME_FN_FLOOR,
        ),
        ("recorded an authorization", effects.auths, AUTH_FN_FLOOR),
    ] {
        eprintln!(
            "  {label:<26} {} cases, {} functions (floor {floor})",
            c.cases, c.fns
        );
    }
    // Cases that stopped at a `todo!()` in the recompiled contract: declared
    // unrecovered by the decompiler, so not comparable.
    eprintln!(
        "reached a hole:      {hole_cases} cases (ceiling {HOLE_CASE_CEILING}), in {} functions",
        hole_fns.len()
    );
    for f in &hole_fns {
        eprintln!("    - {f}");
    }
    eprintln!(
        "divergences:         {} (ceiling {DIVERGENCE_CEILING})",
        divergences.len()
    );
    for (name, n, ceiling) in &known_divergences {
        eprintln!("  known, {name}: {n} (its own ceiling {ceiling})");
    }

    // Opt-in machine-readable report of everything above.
    if let Ok(path) = std::env::var("SOROBAN_RET_EQUIV_REPORT") {
        let report = serde_json::json!({
            "contracts_checked": targets.len(),
            "not_recompilable": not_recompilable.len(),
            "errored": errored.len(),
            "functions_executed": exec_fns,
            "functions_skipped": skipped_total,
            "cases_executed": exec_cases,
            "cases_matched": matched,
            "cases_matched_on_value": value_cases,
            "functions_with_a_value_case": value_fns,
            "cases_reaching_a_hole": hole_cases,
            "cases_in_a_built_state": stateful_cases,
            "cases_matched_on_value_in_a_built_state": stateful_value_cases,
            "functions_with_a_value_case_in_a_built_state": stateful_value_fns,
            "contracts_with_a_built_state": contracts_with_state,
            "effects": effects_json(&effects),
            "functions_reaching_a_hole": hole_fns,
            "divergences": divergences.len(),
            "known_divergences": known_divergences
                .iter()
                .map(|(c, n, ceiling)| serde_json::json!({
                    "contract": c, "divergences": n, "ceiling": ceiling,
                }))
                .collect::<Vec<_>>(),
            "skipped_by_kind": skipped_by_kind,
            "blocked_by_param_type": blocked_by_type,
            "contracts": json_contracts,
        });
        let text = serde_json::to_string_pretty(&report).expect("report serializes");
        fs::write(&path, text).unwrap_or_else(|e| panic!("write {path}: {e}"));
        eprintln!("report written:      {path}");
    }

    assert!(
        errored.len() <= ERRORED_MAX,
        "{} contract(s) errored/panicked the harness (max {ERRORED_MAX})",
        errored.len()
    );
    assert!(
        divergences.len() <= DIVERGENCE_CEILING,
        "{} behavioral divergence(s) exceed ceiling {DIVERGENCE_CEILING} — a decompiler change \
         introduced new semantic differences between original and recompiled contracts",
        divergences.len()
    );
    // A listed contract must have run: if it stopped recompiling (or
    // errored), its ceiling would go unchecked and its functions' checks
    // would disappear with the gate still green.
    let listed = KNOWN_DIVERGENT_CONTRACTS
        .iter()
        .map(|(c, _)| *c)
        .chain(MUST_EXECUTE_CONTRACTS.iter().copied());
    for listed in listed {
        assert!(
            targets.iter().any(|(name, _)| name == listed),
            "{listed} is listed in the equivalence gate but is not a target"
        );
        let selected = only
            .as_ref()
            .is_none_or(|o| o.split(',').any(|part| listed.contains(part)));
        assert!(
            !selected || executed.iter().any(|name| name == listed),
            "{listed} was not executed (it no longer recompiles, or errored): its \
             functions' checks would go unchecked"
        );
    }
    for (name, n, ceiling) in &known_divergences {
        assert!(
            n <= ceiling,
            "{name}: {n} behavioral divergence(s) exceed its own ceiling {ceiling} — a \
             decompiler change introduced new semantic differences"
        );
    }
    assert!(
        hole_cases <= HOLE_CASE_CEILING,
        "{hole_cases} cases reach a `todo!()` hole (ceiling {HOLE_CASE_CEILING}): a decompiler \
         change replaced compared behaviour with holes"
    );
    assert!(
        hole_fns.len() <= HOLE_FN_CEILING,
        "{} functions reach a `todo!()` hole (ceiling {HOLE_FN_CEILING})",
        hole_fns.len()
    );
    if only.is_some() {
        eprintln!("partial run (SOROBAN_RET_EQUIV_ONLY): coverage floors not checked");
        return;
    }
    assert!(
        exec_fns >= EXECUTED_FN_FLOOR,
        "differential coverage collapsed: only {exec_fns} functions executed (floor {EXECUTED_FN_FLOOR})"
    );
    assert!(
        stateful_value_fns >= STATEFUL_VALUE_FN_FLOOR,
        "only {stateful_value_fns} functions match on a value in a built state \
         (floor {STATEFUL_VALUE_FN_FLOOR}): state discovery or the code swap regressed"
    );
    assert!(
        value_fns >= VALUE_FN_FLOOR,
        "only {value_fns} functions match on a returned value (floor {VALUE_FN_FLOOR}): \
         compared behaviour was lost"
    );
    for (label, c, floor) in [
        ("publish an event", effects.events, EVENT_FN_FLOOR),
        ("write to the ledger", effects.writes, WRITE_FN_FLOOR),
        (
            "only extend a lifetime",
            effects.lifetimes,
            LIFETIME_FN_FLOOR,
        ),
        ("record an authorization", effects.auths, AUTH_FN_FLOOR),
    ] {
        assert!(
            c.fns >= floor,
            "only {} functions match on a case that does {label} (floor {floor}): \
             compared effects were lost",
            c.fns
        );
    }
}

fn effects_json(e: &soroban_ret_equiv::EffectCoverage) -> serde_json::Value {
    let one =
        |c: soroban_ret_equiv::Covered| serde_json::json!({"cases": c.cases, "functions": c.fns});
    serde_json::json!({
        "published_an_event": one(e.events),
        "wrote_to_the_ledger": one(e.writes),
        "extended_a_lifetime_only": one(e.lifetimes),
        "recorded_an_authorization": one(e.auths),
    })
}

/// Fixtures (`tests/fixtures/test_*.wasm`), their rebuilds with newer SDKs
/// (`tests/fixtures/sdk<major>/test_*.wasm`, named `sdk<major>/test_*`), plus
/// every mainnet corpus contract.
/// Corpus contracts whose decompiled output does not (yet) recompile are routed
/// to the `not_recompilable` bucket by the harness rather than excluded here, so
/// newly-recompilable contracts are picked up and executed automatically.
fn collect_targets(root: &std::path::Path) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();

    let fixtures = root.join("tests/fixtures");
    let fixture_dirs = std::iter::once((fixtures.clone(), String::new())).chain(
        fs::read_dir(&fixtures)
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_dir()
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.starts_with("sdk"))
            })
            .map(|p| {
                let prefix = format!("{}/", p.file_name().unwrap().to_string_lossy());
                (p, prefix)
            })
            .collect::<Vec<_>>(),
    );
    for (dir, prefix) in fixture_dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        let mut fs_paths: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.extension().is_some_and(|e| e == "wasm")
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.starts_with("test_"))
            })
            .collect();
        fs_paths.sort();
        for p in fs_paths {
            let name = format!("{prefix}{}", p.file_stem().unwrap().to_string_lossy());
            out.push((name, p));
        }
    }

    // Every corpus contract: the harness recompiles each and drops the ones that
    // do not rebuild into `not_recompilable` (not a failure), so only the
    // recompilable ones are actually executed. This auto-discovery future-proofs
    // the gate — as the decompiler improves and more corpus contracts rebuild,
    // they are executed automatically (today: fxdao-oracle + unknown-oracle), and
    // any new divergence they surface trips the ceiling.
    let mainnet = root.join("benchmark-data/mainnet");
    if let Ok(entries) = fs::read_dir(&mainnet) {
        let mut corpus: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "wasm"))
            .collect();
        corpus.sort();
        for p in corpus {
            let name = p
                .file_name()
                .unwrap()
                .to_string_lossy()
                .trim_end_matches(".wasm")
                .to_string();
            out.push((name, p));
        }
    }

    out
}
