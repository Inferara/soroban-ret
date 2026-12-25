//! Corpus structural-soundness ratchet (correctness-first).
//!
//! Decompiles every mainnet corpus contract and counts *hard* compile errors in
//! the generated Rust (`scripts/check-corpus-soundness.sh`). `todo!()` compiles,
//! so every counted error is a genuinely-wrong construct — output that looks like
//! code but does not type-check. The assert is a **ratchet**: the total must not
//! exceed [`ERROR_CEILING`]. Lower the ceiling as correctness fixes land; never
//! raise it without understanding why a change made output more wrong.
//!
//! Skipped unless `SOROBAN_RET_CORPUS_SOUNDNESS=1` (it compiles soroban-sdk for
//! `wasm32v1-none` — slow, needs the target installed plus crates.io access),
//! mirroring the `compile_back` gate.
//!
//! Run it explicitly:
//! ```text
//! SOROBAN_RET_CORPUS_SOUNDNESS=1 cargo test -p soroban-ret --test corpus_soundness -- --nocapture
//! ```

use std::process::Command;

/// Max tolerated hard compile errors across the whole mainnet corpus.
///
/// History (drive this down): 1339 (pre correctness-guard) → 1318 (break-outside-
/// loop + error-sentinel-access + undeclared-assignment husks) → 1295 (`Val`
/// turbofish for un-inferable storage gets + heterogeneous key vecs → `Vec<Val>`;
/// fxdao-oracle becomes the first corpus contract to compile cleanly) → 1259
/// (`Address` annotation for `require_auth()`-ed gets + tail-aware discarded-get
/// detection). The latter drop nets −36 but raised two contracts by +1/+2 as
/// faithful type fixes *unmasked* pre-existing latent errors (E0382 moves, lost
/// Val-tag husks) that an earlier type error had hidden — not new wrongness.
/// → 1234 (recognise collection bool-methods `contains_key`/`contains`/`is_empty`
/// in `is_bool_typed`, so the existing `bool == 1 → bool` fold fires on
/// `map.contains_key(k) == 1`; fixes E0308 "expected bool, found integer",
/// aqua-amm −25, zero regression).
/// → 1201 (fold tautological SDK type-tag guards `<param>.get_tag() == Tag::<T>`
/// to a constant when the param type uniquely fixes the tag — Address/Vec/Map/
/// Bytes/String/u32/i32; clears E0599 `get_tag`/E0433 `Tag`. unknown-oracle −10,
/// band −9. Nets −33; aqua-rewards +5 as folding a broken guard *condition* lets
/// rustc see the (always-reached) body's pre-existing lost-key/value errors it
/// had been suppressing — faithful unmasking, not new wrongness.
/// → 1199 (annotate un-inferable empty `Map::new`/`Vec::new` collections whose
/// value type the lifter lost — `Map::<_, Val>::new` / `Vec::<Val>::new`,
/// pinning only the value param. Fires only when the collection is reached
/// exclusively through value-agnostic methods (`keys`/`contains_key`/`len`/
/// `is_empty`), so it never over-constrains a typed collection. digicus 3→2
/// getter Maps recovered → 3→1; zero other-contract drift.
/// → 1194 (recognise the SDK's empty-tuple encoding of `Result<(), E>`'s ok-type
/// in `needs_ok_unit_tail`, not only `Void`, so codegen appends the missing
/// `Ok(())` success tail — fixes E0308 "expected `Result<(), E>`, found `()`".
/// Gated to a unit ok-type, so a lost `Result<T, E>` value stays honest.
/// unknown-oracle −4, soroswap ×2 −4; phoenix +1 / xycloans +2 are *faithful
/// rustc unmasking* — the correct `Ok(())` clears the tail type error that was
/// suppressing pre-existing un-inferable `.get()` (E0284) errors, now visible.
/// → 1188 (clone a non-Copy `Address` param consumed by value in ≥2 `DataKey`
/// enum-construct payloads — `DataKey::Balance(addr)` keying several storage ops
/// each move-s it, E0382. A host-handle `.clone()` is a refcount bump = same
/// value, faithful. Gated to ≥2 enum-field uses of a non-Copy param, so it is a
/// no-op on compiling output. E0382 6→0; blend-pool-factory −3, comet −2,
/// blend-emitter −1; zero regressions, snapshots byte-identical.
/// → 1134 (lost-value tail completion — the non-unit analog of the `Ok(())` tail.
/// Lever 1: a non-unit-returning fn whose body lost its success value ends in a
/// `()`-typed, non-diverging tail (an `if cond { extend_ttl }` with no else) →
/// append `todo!()` (the value is unrecoverable; an honest hole, not a wrong
/// recovery). Lever 2: a fabricated literal in the success tail whose scalar class
/// can never unify with `Result<T, E>`'s scalar `T` (`Ok(false)` / a `ValConvert`
/// of it in `-> Result<u128, E>`) → `todo!()`; numeric↔numeric never fires
/// (unsuffixed integer literals coerce). Both retreat only to the safe `todo!()`
/// harbor on a *guaranteed* compile error, so they are strict no-ops on clean
/// output (snapshots byte-identical, compile-back 38/38). unknown-oracle 6→0
/// becomes the 2nd corpus contract to compile cleanly; the lost-`()` tail spans
/// 19/24 contracts (E0308 309→265). Zero per-contract regressions — unlike Lever
/// B these fire on husk-bodied getters with nothing latent to unmask.
/// → 1042 (Phase-1 host-call lowering + near-miss closeout, -92): (1) E0284 fix —
/// `annotate_uninferable_gets` now treats a `Result<(), E>` fn's codegen-
/// synthesized `Ok(())`/`todo!()` tail correctly, so a trailing discarded `.get()`
/// is `Val`-annotated rather than mistaken for the return (-7). (2) Faithful host-
/// call lowering: `update_current_contract_wasm` -> `env.deployer()`,
/// `address_to_strkey`/`strkey_to_address` -> `Address::to_string`/`from_string`,
/// `bytes_new` -> `Bytes::new(&env)` (-29; `bytes_new`'s aqua-amm -31 unmasks
/// pre-existing E0308s in reflector x2/soroban-domains, faithful). (3) Husks of
/// guaranteed-non-compiling constructs: type-impossible `<handle param> != <int>`
/// (E0308), `Val`-tag guards with a `break`/`continue` body (E0433), and a lost
/// invoke arg's `.into_val()` on `!` (E0277) (-56). Zero per-contract regressions
/// except the documented `bytes_new` unmasking; snapshots byte-identical.
/// → 1064 (blend-backstop `user_balance` body recovery, +22 — the FIRST net rise
/// in this ceiling's history, and a deliberate exception to the "drive it down"
/// rule above). Root cause: `detect_map_unpack_decode_wrapper` mis-claimed
/// *fallible* storage getters (those that branch on `has_contract_data` with a
/// missing-key default), emitting synthetic field accesses at a wrong output
/// layout and silently dropping the `has`/default/`extend_ttl` protocol — so
/// `user_balance` collapsed to a bare, misleading `panic!()`. Fix A now refuses
/// such helpers (they inline generically, preserving control flow); Fix B splices
/// the SDK multi-param tag-guard `if` at an entrypoint so the then-branch tail
/// value survives (a depth-0 `Return`-in-`if` was dropped, emptying the body);
/// Fix C stubs a value-returning body that collapsed to a lone `panic!()` after
/// host calls were observed to `todo!()`. Removing the mis-claim is a *net
/// structural win* (band artifacts 107→38, blend pools 154→109 ×2, comet 58→33;
/// several contracts gain clean functions), but it UNMASKS pre-existing lost-key
/// `todo!()`s in the two getters that were being hidden behind wrong-but-clean
/// field accesses: aqua-rewards +26, soroban-domains +24. Every added error was
/// verified to be a genuine `todo!("unknown value")` (zero new fabricated
/// Maps/keys/types; no cleanly-recovered function regressed) — deceptively-clean
/// wrong output traded for honest holes, the opposite of "more wrong". The
/// alternative (narrowing Fix A to blend-backstop's exact shape) was rejected
/// because it would preserve known-wrong-but-clean output elsewhere purely to
/// keep this metric green. Closing the exposed getters is Phase-2 dataflow work
/// (reaching-defs / consumer-type), not a soundness regression.
/// → 1131 (issue #36: lost collections no longer fabricated as empty
/// `Map::new`/`Vec::new`, +67 — the second deliberate honesty rise). A lost
/// `Map`/`Vec` used to render as an EMPTY one wherever a stale `map_new`/
/// `vec_new` def survived an unmodeled phi (an inlined `get(&k).unwrap_or_else
/// (|| vec![])` helper collapsing to its default arm; a loop's `map_put`
/// reassignment chain invisible post-loop; a zero-arg invoke's empty args vec
/// wrapped as a fabricated argument). Empty collections COMPILE, so this
/// ratchet could never see them: `Map::<_, Val>::new(&env).contains_key(k)`
/// (always-false), `set(&key, &Map::new(&env))` (stores fabricated empty) all
/// read as intentional. Corpus fabrications 121 → 33 (every survivor verified
/// a genuine construction: accumulators feeding now-lost loops, per-path
/// default arms whose loaded value escapes via `return get(&k).unwrap()`,
/// fresh-vec builds). The +67 is fully audited: aqua-amm +54 = +53 E0599
/// "method not found in `!`" (honest `todo!()` receivers where the fabricated
/// empty map/vec sat) +1 E0277 `into_val` on `!`; digicus +5 (same class, and
/// its old E0283 — CAUSED by a fabricated map — disappeared); reflector +2 x2,
/// blend +2/+1/+1 same class. All other error buckets byte-identical; zero new
/// fabrication. test_alloc's "clean" fixture status was itself the bug (a
/// fabricated always-empty `Vec::new(&env)` return) and is now honestly
/// artifacted — see integration.rs. Recovering these values for real is #34
/// (reaching-defs) / #38 (loop-carried collections); an `unwrap_or_else`
/// default-arm RECOVERY (rendering the true `get(&k).unwrap_or_else(|| …)`)
/// is the natural #35-family follow-up.
/// → 1127 (issue #35: fallible storage-decode discriminant modeling, −4).
/// `seed_option_decode_status` marks the `[disc@0, value@8]` output slot of
/// void has+get decode helpers with `StackVal::OptionDecodeDisc`; the IfElse
/// handler folds ONLY the bare-trap `if disc == 0 { unreachable }` consumer
/// (the `.unwrap()`'s None-arm re-encoded — the rendered `get(..).unwrap()`
/// keeps the panic-on-missing semantics), while every other consumer degrades
/// to the honest `todo!()`. Corpus `todo == 0`/`!= 0` scrutinees 199 → 166,
/// with full clean getter recoveries (blend-emitter `get_backstop` et al.) and
/// two restored success-arm guards (reflector/soroban-domains bodies that
/// previously ran UNconditionally — structural fidelity up, +1 honest artifact
/// each, baseline refreshed). Equivalence stays 100.0%/0.
/// → 1124 (issue #34 groundwork, −3). Three additive lift-time capabilities:
/// a provable value join for `if (result T)` arms (the SDK's small/object Val
/// encode/decode split of one source), a value-slot link binding a fallible
/// getter's `+8` slot to its inlined `get(..)`'s `let` binding, and a
/// unique-reaching-def journal fill for slots the state map lost. Recovers
/// reflector's `config.history_retention_period` set-value and a `fee_config
/// .len()` binding (−3 net); surfaces 2 previously-dropped honest husk
/// statements (+3 `todo!()`, corpus 1357→1360 — completeness, not loss).
/// → 1120 (issue #34 tranche 2, −4). Defaulting-u128-getter recovery
/// (`detect_defaulting_u128_getter` + append-only seed →
/// `get::<_, u128>(&key).unwrap_or(0)`, aqua `TokenShare`), pure TryFromVal
/// decode-helper payload seeding (`detect_tryfromval_decode_helper`,
/// u64/u128/i128 classes, disc stays honest), and reference-wrapping
/// `HostCallResult` purity — reflector ×2 resolve a lost `&todo!()` storage
/// key to its real `var_3_2` binding (−2 todos each; corpus 1360→1356).
/// → 1143 (issue #34 tranche 5: fallible-struct-getter call-site recovery,
/// +23 — the third deliberate honesty rise, aqua-rewards only; every other
/// contract byte-identical, soroswap — the PR-#44 gap-fabrication
/// counterexample — included). The t4-banked recognizer is wired as an
/// early-recognizer arm (binding + limb/field seeds + proven TTL bumps, no
/// inlining), and the aqua `PoolRewardConfig` key now resolves by EXECUTING
/// the descriptor ctor's real bytecode over its proven-zero gap row
/// (`gap_row_proven_zero` + `DkEval.gap_zero`; DkEval's stores refusing
/// absolute addresses is what makes a completed eval a proof the row is
/// never written). The +23 decomposes, fully audited: +8 rustc
/// error-RECOVERY unmasks — the `todo!() + todo!()` unit-arith loops are
/// byte-identical in both outputs, previously suppressed by the broken
/// untyped `vp_value.expired_at` reads this tranche fixes (now typed
/// `get::<_, PoolRewardConfig>(..).unwrap_or(zero).expired_at`); +15 honest
/// holes (lost-key `&todo!()` triples, one un-inferable surfaced `Map::new`)
/// inside real storage protocol that was previously hidden behind single
/// whole-body `todo!("decompiled return value")` collapses. Zero new
/// fabrication; corpus todos 1217→1230 measured by the same unmask.
/// → 1123 (issue #34 tranche 6: value-returning getter classes, −20,
/// aqua-rewards only). Two zero-parameter `() -> i64` getter classes are
/// recognized at their call sites and NEVER inlined — the helper's value
/// used to die at its internal block-result joins: the fallible value
/// getter (`get(&K).unwrap_or_else(|| panic_with_error!(env, E))`, the
/// TryFromVal tag guard's constant naming the type — 77 pins `Address`)
/// and the defaulting map getter (`get(&K).unwrap_or(Map::new(&env))`,
/// the empty map being the helper's own proven `select` arm, not a
/// fabrication). The value is bound ONCE and consumers reference the
/// binding — a per-consumer re-read clone would silently drop map
/// mutations (`.set` on a fresh temporary compiles); on the immutable
/// binding a mutator is a loud E0596. Fixes aqua's 8 cross-contract
/// invoke targets (`&todo!()` → the TokenShare share-token `Address`
/// read), `get_gauges`-class tails (full clean typed recovery), and
/// REMOVES the mis-structured `if has(&k) { return get(&k).unwrap() }`
/// early-returns the generic inline used to fabricate from the helper's
/// internal return. Corpus todos 1230→1208.
/// → 1094 (issue #34 tranche 7: the Vec-defaulting getter, the tag-75 /
/// vec_new sibling of tranche 6's map getter, −29). `detect_defaulting_map_getter`
/// generalized to `detect_defaulting_collection_getter` over a
/// `CollectionKind` table — the INVERTED tag guard's constant (75 VecObject
/// / 76 MapObject) selects the kind, and the select's default-arm
/// constructor must match it (`vec_new` for 75, `map_new` for 76) — so a
/// mismatched guard/ctor pair is refused. Recovers aqua's `EmPauseAdmins`
/// access-control list reader across `enable/disable_emergency_mode` et al.:
/// the lost `todo!().first_index_of(admin)` receiver becomes the real
/// `get(&vec![Symbol("EmPauseAdmins")]).unwrap_or(Vec::new(&env))`, and its
/// sret error path resolves (`panic!()` → the registry-typed
/// `panic_with_error!(AccessControlError::Unauthorized)`). The empty vec is
/// the helper's own proven `select` arm (46/46 `Vec::new` are `unwrap_or`
/// defaults, zero bare fabrications); keys are each module's own proven
/// const-keys (verified `EmPauseAdmins`/`StableSwapPoolHash` present in the
/// aqua-amm wasm). Corpus todos 1208→1162.
/// → 1051 (issue #34 tranche 10: the frame-descriptor DataKey ctor fold,
/// −43). The `(i32) -> i64` descriptor-pointer ctor whose row is built at
/// RUNTIME in the caller's frame (`i32.store` selector, `i64.store` payload
/// Vals) is folded by executing the ctor's real bytecode under `DkEval`,
/// seeding the descriptor row from the abstract frame slots — constants
/// concretely, runtime payloads as move-only `Arg` tokens. Slots are seeded
/// only when the ordered store log justifies them (the slot's current value
/// IS its last logged real store, at the store instruction's exact width);
/// an unjustified or missing slot fails the ctor's load and refuses the
/// fold. Recovers aqua-rewards' user-keyed protocols
/// (`vec![Symbol("WorkingBalance"), user]`, `UserRewardsState`; todos
/// 311→232) and corrects blend-fixed/yieldblox's WRONG bare unit keys into
/// the true keyed variants (`ResConfig` → `ResConfig(asset)`,
/// `Positions(user)` — each pool's +4 todos are honest payload holes inside
/// now-correct variant shapes). Corpus `todo!` lines 1240→1166.
/// → 903 (issue #34 tranche 11: DkEval constant-cell narrow reads +
/// `i64.load32_u`, and the heterogeneous-key-vec fix, −148). The evaluator
/// now services a narrower load fully inside a wider CONSTANT cell by
/// little-endian byte extraction (an `i64.store`d discriminant read back
/// with `i32.load` — blend-backstop's descriptor shape; symbolic cells
/// still refuse), unlocking keyed folds there (bare WRONG
/// `BackstopDataKey::UserBalance` unit keys → true `PoolBalance(pool)`)
/// and aqua-amm's hash-keyed `vec![Symbol("TokensSetPools"), sha256(..)]`.
/// `is_heterogeneous_val_vec` then broadened to "any known class beside an
/// unknown-typed element" (was: two known classes, or numeric+unknown), so
/// keyed vecs `[Symbol, payload]` render as `Vec<Val>` via per-element
/// `IntoVal` — faithful (identical per-element ScVal) and the only type a
/// heterogeneous key vec can have. Fixed 87 hash-key + dozens of
/// pre-existing Symbol/Address-mix E0308s: aqua-rewards 228→143,
/// aqua-amm 272→213, comet 55→50; blend-backstop 26→29 is the faithful
/// unmask of its REMAINING bare fn-pointer `UserBalance` keys (E0277)
/// surfacing once neighboring sites compile.
/// → 749 (issue #34 tranche 12: codegen soundness sweep, −154). Three
/// levers, each replacing a guaranteed-non-compiling render with either the
/// faithful construct or an honest hole: (1) surviving raw
/// `bytes_new_from_linear_memory` lowers late (stage 4b4b, AFTER the BLS
/// field-argument recovery that claims some of the same sites) to real
/// static bytes `Bytes::from_slice(&env, &[..])` under a strict in-segment
/// read, else `todo!()` — never the fabricated `env.buf()` API; (2)
/// `serialize_to_bytes` lifts to the SDK's real `val.to_xdr(&env)`
/// (`soroban_sdk::xdr::ToXdr` imported on use) instead of the non-existent
/// `env.to_xdr(val)`; (3) a method call or field access on a `!`-rooted
/// receiver (`todo!().contains_key(..)`, E0599/E0609 — rustc refuses method
/// resolution on `!`) renders as `todo!()` outright, which is EXACT: the
/// receiver panics before the arguments evaluate either way
/// (`is_never_rooted`, transitive through method/field chains and bare
/// `ValConvert` wrappers, deliberately NOT through type-pinning `CastAs`).
/// aqua-amm 213→129, aqua-rewards 143→113, reflectors −3 todos each.
/// → 734 (issue #34 tranche 13: registry-typed construct-field
/// admissibility, −15). New pipeline stage 4m3 (AFTER 4m's enum-key
/// construction so key payloads are visible): a struct/union construct
/// field whose expression type PROVABLY contradicts the registry's field
/// spec holes to an honest `todo!()` — soroban-domains'
/// `SubDomain { node: ContractErrors::InvalidParent, .. }` (an error enum
/// in a BytesN field), blend-emitter's `LastDistro(symbol_short!(..))`
/// (a fabricated Symbol where the spec says Address), lightecho's
/// error-sentinel "price". A `Hash<32>` digest feeding a `BytesN<32>` slot
/// coerces faithfully via `.to_bytes()` instead (identical bytes). Only
/// airtight contradictions fire — params/locals/method results are left
/// untouched; numeric-in-numeric always unifies; integer enums stay
/// 0/1-plausible for Bool/numeric slots. `child_exprs`/`child_exprs_mut`
/// walkers gained the missing EnumConstruct/MapConstruct arms (construct
/// payloads were invisible to every walker-based pass before).
/// → 478 (issue #34 tranche 14: never-value rendering discipline, −256;
/// digicus becomes the THIRD clean-compiling contract, zero per-contract
/// regressions). One principle, five renders: a `!`-rooted ("never") value —
/// an already-lost `todo!()` and anything provably downstream of one — must
/// render so the `!` can coerce, because every other position is a
/// GUARANTEED rustc error with identical runtime behavior (the todo panics
/// first either way). (1) Operators: `todo!() == 0`, `a - todo!()` fall back
/// `!`→`()` in operator traits (E0277 "can't compare `()` with `i32`") →
/// whole expression is `todo!()`; right-operand collapse only when the left
/// operand is effect-free (never skips a real side effect); `&&`/`||`
/// excluded (they type-check). (2) By-ref args: `&todo!()` is `&!` and does
/// NOT coerce (E0308 "expected `&Address`, found `&!`") → render bare at
/// concrete-typed sites (invoke address/function, crypto, prng, strkey).
/// (3) Generic storage ops can't infer from `!`: `set`/`get`/`has`/`remove`/
/// `extend_ttl` with a never key/value render it bare AND pin that generic
/// to `Val` (`set::<_, soroban_sdk::Val>(&k, todo!())`). (4) Unbound locals
/// (E0425 — `let var_2 = var_2.append(..)` self-reference residue of a lost
/// accumulation loop; uses after a branch-scoped binding's join) substitute
/// `UnknownVal`: the defining flow was not threaded, so the value at the use
/// IS unknown. (5) Locals whose EVERY binding is `!`-rooted (fixpoint, so
/// never-ness flows through `let b = a.len();`) husk their uses — the
/// binding panics before any use runs; a local with one real binding is
/// untouched (its `let` unifies to the real type). `child_exprs(_mut)`
/// completed the remaining child-bearing variants (crypto/invoke/event/
/// prng/ttl/Try/Some/Log — uses inside them were invisible to every walker).
/// The invoke-arg bare-todo exception broadened from literal `UnknownVal` to
/// any `!`-rooted arg (a never chain renders as bare `todo!()` via the chain
/// husk, so appending `.into_val` rebuilt the E0277 it exists to avoid).
/// aqua-amm 129→64, aqua-rewards 99→49, blend-backstop 32→9, blend pools
/// 67→43 ×2, reflectors 18→9 ×2, soroswap 14→4/36→29, digicus 1→0 CLEAN.
/// → 404 (issue #34 tranche 15: semantic recoveries, −74, zero per-contract
/// regressions). Three levers: (1) Option-Void compare recovery — the SDK's
/// `Vec::first_index_of`/`last_index_of` return `Option<u32>`; at the Val
/// level `None` is the Void word (raw == 2) and `Some(i)` is `(i<<32)|4`
/// (never 2), so a bare index-of compared to literal 2 is EXACTLY the `None`
/// check: `== 2` → `.is_none()`, `!= 2` → `.is_some()` (30 corpus sites).
/// Since `first_index_of(item: impl Borrow<T>)` consumes its argument, a
/// multi-use identifier arg gets a `.clone()` (host-handle refcount bump =
/// same value; borrowck rejected the move the moment the comparison
/// type-checked — 34 E0382s in aqua-rewards alone, previously masked by the
/// comparison's own type error); an UNKNOWN item (todo-containing arg) makes
/// the whole comparison an honest `todo!()` instead (index-of-unknown is
/// unknown; a `!`/lost arg can't satisfy `Borrow<T>` anyway). (2) Bytes
/// append-chain block render — the lifter models the `bytes_append` HOST fn
/// functionally (`Bytes::new(&env).append(a).append(b)`), but the SDK's
/// `append(&mut self, &Bytes)` returns `()`, so every chain is E0599 on the
/// second link; re-render as a mutable-accumulator block (the SDK wrapper's
/// own shape, identical semantics), with `Hash<32>` digest args coerced via
/// the SDK's own `Bytes::from(h.to_bytes())`. Gated to chains based at a
/// fresh `Bytes::new` — receiver-typed appends on locals stay. (3) Pure-read
/// raw host-call holes — `map_key_by_pos`/`map_val_by_pos`/`bytes_front`/
/// `bytes_copy_from_linear_memory` have no SDK lowering and rendered as
/// `env.map().…` (E0599 "Env is not an iterator"); all are functional reads
/// with no chain-state effect → honest `UnknownVal` at the IR level, so the
/// t14 unbound-local machinery composes (discarded reads drop, bindings husk).
/// soroban-domains 92→70, aqua-rewards 49→24, soroswap 29→17, aqua-amm
/// 64→55, blend fixed/yieldblox 43→41 ×2, lightecho 22→21. aqua-rewards'
/// residue includes ~9 error-shape migrations at the buf-hole sites (fake
/// `env.buf()` E0599s became inference fallout on the now-honest todo
/// bindings — same already-broken functions, strictly more honest output).
/// → 332 (issue #34 tranche 16: adopted defaults + construct arity, −72,
/// zero per-contract regressions). Three levers: (1) enum-construct ARITY
/// padding (stage 4m3 extension) — a TUPLE variant constructed with fewer
/// fields than its spec declares renders as a bare fn item
/// (`PoolDataKey::ResConfig` — E0277 `TryFromVal<Env, fn(..)>` the moment
/// it flows into a Val conversion); the payload was LOST, not absent → pad
/// with `todo!()` holes (`ResConfig(todo!())`). blend fixed/yieldblox −17
/// each, blend-backstop's UserBalance keys likewise. (2) storage-KEY-adopted
/// default repair (stage 4m6) — `let mut vp = DataKey::AllRecordData;` as
/// the lost default arm of `if has(k) { vp = get(k).unwrap() }` is the
/// lifter adopting a stale stack value (the KEY) as the VALUE — provably
/// wrong (the reassignment types the local as the stored value; a key enum
/// has no `contains_key`) and silently so. Airtight gate: the init
/// EnumConstruct must be byte-equal to the key of a later get assigned to
/// the same local → honest `todo!()` init. comet −17 (15 sites). (3) bool-
/// local literal unification (stage 4m7) — a local with one provably-bool
/// assignment (comparison/`contains_key`/`is_none`…) and otherwise only 0/1
/// integer literals is the original `bool` in wasm encoding → literals
/// become `false`/`true`. A `!`-rooted assignment is TYPE-NEUTRAL (renders
/// as a coercing todo!()) and counts as disqualifying evidence — a never-
/// rooted comparison init mis-unified reflector's `version() -> u32` local
/// before that guard. soroban-domains −17, lightecho/soroswap tail.
/// → 330 (t16 review follow-up): evidence keyed by LEXICAL BINDING, not by
/// name — the decompiler reuses `var_2` across sibling scopes of one
/// function, and the flat name-keyed map merged semantically distinct
/// locals' evidence (a fabrication vector flagged in review: one scope's
/// bool proof could rewrite another's genuine integer). A two-walk scheme
/// (identical deterministic traversal → identical binding ids; assigns
/// resolve through the visible scope stack, `for` vars and match bindings
/// registered) both closes the hole AND unifies MORE than the name-merged
/// version did (each sibling binding now qualifies on its own evidence:
/// soroban-domains −2 further).
/// → 326 (issue #38 t22, #61): DkEval const-loop evaluator — fully-static
/// loops (pure register arithmetic + static-data loads, all touched
/// locals concrete or provably unread) are EVALUATED at lift time; the
/// final local values adopt and no loop is emitted. Recovers what was
/// previously fabricated or holed: fxdao-oracle's storage keys fold to
/// the real `Symbol::new(&env, "AssetRecord")` (the "clean" output had
/// carried tag-only `vec![&env, 14]` SymbolSmall fabrications — issue
/// #61), xycloans' invoke symbols fold to `symbol_short!("transfer")` /
/// `symbol_short!("exec_op")` (−3), and lightecho's `vec![&env, 14, ..]`
/// enum encodings re-fire the variant recognizer as
/// `Asset::Stellar(..)` (−1). Zero regressions. The greptile-P1 hardening
/// (single-wrapper escape model + `loop_depth == 0` scope) also REFUSED a
/// live fabrication the first cut produced: xycloans' 13-char symbol loop
/// had folded to a TRUNCATED `symbol_short!("transfer_")` through a
/// mis-modeled inner escape — it now stays an honest holed loop. NOTE:
/// this count is pinned on rustc 1.95.0 (the gate's calibration
/// toolchain, see CI) — measure with `RUSTUP_TOOLCHAIN=1.95.0` locally
/// before touching this ceiling; newer rustc dedups some E0283/E0284
/// pairs and reports fewer.
/// → 318 (issue #67, starter bucket of #66: fallible storage getters
/// recovered by EXECUTION, −8). The micro-evaluator gained a protocol mode
/// (symbolic `has`/`get` results, `fail_with_error`/`unreachable` as path
/// terminals, every path enumerated by replay); a helper call is replaced
/// by `get::<_, T>(&KEY).unwrap_or_else(|| panic_with_error!(env, E))`
/// only when its COMPLETE path set is exactly absent→fail(E) /
/// wrong-tag→trap / present→the get's own value. Covers the shapes the
/// tranche-6 window detector could not: the Option decode fused into a
/// selector- or descriptor-keyed getter, and the u32 payload getter.
/// Prerequisite soundness fix: the key-constructor folds claimed these
/// getters (`i32.const <ptr>; call $getter` folded to the getter's own
/// KEY, rendered where the stored value belongs with no `todo!()` — 30
/// sites in aqua-amm, 4 in soroswap; the issue-#80 class-A symptom) and
/// now refuse any target whose import closure is not pure value building.
/// aqua-amm 55→46 (key-as-value `Vec<Symbol>` where an `Address` belongs
/// → typed reads). aqua-rewards 24→25 = audited faithful unmask:
/// `get_info` was a `todo!()` husk and is now its real body, exposing the
/// pre-existing functional `Map::new().set(..).set(..)` chain render gap
/// (E0599 on `()`; same class as the t15 Bytes append chain). soroswap
/// 3→3: its getter is the plain-`.unwrap()` protocol (no error code), so
/// the un-claimed sites are honest husks pending that classifier.
/// → 304 (issue #66 bucket 2: plain `.unwrap()` storage getters, −14).
/// Same execution proof as #67 with one more accepted path set: absent
/// key → bare trap (instead of `fail_with_error(E)`), rendered as ONE
/// bound, typed `get::<_, T>(&KEY).unwrap()`. Because the key constructor
/// runs concretely per call site, the key is the one that site reads.
/// ybx-claim 10→2, soroswap-CA4HEQTL 3→0 (`DataKey::PairWasmHash
/// .require_auth()` → `get::<_, Address>(&DataKey::FeeToSetter).unwrap()
/// .require_auth()` — issue #80 class A items 1–2; zero E-coded errors
/// but still rejected by a deny-level overflowing-literal lint, so not
/// yet counted clean), blend-backstop 6→4, comet 21→19, blend pools
/// 24→23 each, band/xycloans unchanged. Audited faithful unmasks:
/// blend-emitter 7→8 (keys-as-values such as `&symbol_short!("BLNDTkn")`
/// as an invoke address became the real `backstop`/token bindings; the
/// two Symbol-vs-Address E0308s are gone and three E0382 use-after-move
/// surface on the now-real `backstop` — the existing clone-repair gap);
/// soroswap-CAG5LRYQ 17→19 (a `panic!()`-collapsed body in
/// `router_get_amounts_out` is now a partially recovered loop, +2 of the
/// pre-existing functional-`push_back` E0599).
/// → 304 held, clean contracts 3 → 4 (issue #80): soroswap-CA4HEQTL now
/// compiles and runs under the equivalence gate (11 cases, 100 % match).
/// It had zero E-coded errors but two deny-level lints this count does not
/// see — a raw `U32Val`-space length constant (`len() != 137438953472`,
/// decoded corpus-wide to the u32 length) and never-typed
/// `publish(todo!(), ..)` (type parameters now pinned). No per-contract
/// count moved.
/// → 303 (issue #69: string-keyed getters + auth guards by execution, −1).
/// Protocol mode gained `String::from_str` keys, `require_auth` on a read's
/// result, and the empty-collection default. fxdao-liquidity 15→10: its
/// `if todo!() { panic_with_error!(NotStarted) }; todo!().require_auth()`
/// guards are now `get::<_, Address>(&CoreDataKeys::Manager)
/// .unwrap_or_else(|| panic_with_error!(..NotStarted)).require_auth()`.
/// reflector ×2 9→11 each, audited unmask: the admin guard and typed
/// `u32` reads replace holes that had collapsed whole bodies (a fabricated
/// `1048681` return becomes `get::<_, u32>(&"cache_size").unwrap_or(2)`),
/// exposing the still-broken code behind them. digicus stays clean.
/// → 303 held (issue #69 stages 2–4: SDK `Vec` iterator loops rebuilt as
/// `for i in 0..v.len()`, the defaulting collection getter enabled, map
/// accessors clone a multi-use by-value key). No per-contract count moved:
/// digicus stays clean with its four mutation loops recovered and no
/// `todo!()` left in them; aqua-amm / aqua-rewards / comet / reflector only
/// gain `.clone()`s and typed `Vec` getter reads.
/// → 433 (+130, user-approved; campaign stage 1b). The equivalence gate began
/// generating every argument type and found functions in the "clean"
/// contracts that returned `Ok(())` with their writes, auth and error paths
/// deleted. Four lifter faults did the deleting, and fixing them brings the
/// deleted code back, partly unrecovered — an honest unmask, audited per
/// contract:
/// (1) a `br_table` arm that leaves the switch was dropped whenever the
/// default target was a case body, so its discriminant ran the default's
/// code; in the aqua contracts that had turned role checks into
/// unconditional panics (aqua-amm 46→73, aqua-rewards 25→31).
/// (2) an inlined helper's `return` read as the caller returning; it is now
/// removed when state-changing code follows it. (3) a two-exit value block
/// kept one exit's constant, folding real `if`s away; the constant is now an
/// unknown. (4) the whole-body fallible-getter rebuild also fired on setters;
/// it is now limited to functions that only read.
/// Per contract: blend-backstop 4→9, blend-emitter 9→28, blend-fixed-pool /
/// yieldblox 23→30 each, fxdao-liquidity 10→14, phoenix 6→8,
/// soroban-domains 50→56, soroswap-CAG5 19→49, blend-pool-factory 2→1,
/// reflector ×2 11→10. **fxdao-oracle 0→12 and soroswap-CA4HEQTL 0→8 are no
/// longer clean**: their clean status rested on truncated bodies (fxdao
/// `init` was a single storage read; the factory's `create_pair` had lost
/// its deploy-and-initialize sequence). Clean contracts 4 → 2 (digicus,
/// unknown-oracle; the latter now carries holes in its four admin-gated
/// setters instead of a silent `Ok(())`). Also in this step: a
/// `try_invoke_contract` result used as a value is a hole, not a fixed
/// `.unwrap()` mapping; unlowered `*_linear_memory` host calls and
/// `require_auth` on a non-address render as holes; tuple structs are
/// constructed positionally.
/// → 379 (−54; campaign stage 3a). Wrong values that only showed as compile
/// errors, fixed before later steps make the code around them compile:
/// (1) the SDK `storage.get` helper (`(sret, key)` writing `{present,
/// value}`) is lowered at the call instead of inlined; inlining lost the
/// value at the helper's has-join and kept the key, so blend-emitter called
/// the `BToken` storage key as a contract (28→16), and blend pools the
/// `BLNDTkn` key. (2) `env.current_contract_address() ==/!= <int>` is a
/// collapsed tag check on a lost operand, holed like the same comparison on
/// an `Address` parameter (blend-fixed-pool / yieldblox 30→16 each). (3) a
/// literal returned where no literal can type (`return 0` in `-> Address`,
/// a symbol in `-> Map<..>`) is a hole, as it already was for scalar
/// `Result` ok-types (aqua-amm 73→62, aqua-rewards 31→28). (4) a TTL
/// argument built in Val space (`sequence() + U32Val(483840)`) is decoded
/// (fxdao-vault, count unchanged). No contract's count rose.
/// → 372 (−7; campaign stage 3b). A storage read gets the value type the
/// contract writes under its key (`get::<_, T>(&key)`): every typed write
/// to the key (parameter of a spec type, struct or enum literal) names the
/// same `T`, and no decode or typed consumer of the key disagrees. A decode
/// alone never types a key, because inside inlined helpers the lifter can
/// attach the wrong key to it (blend pools decode an auction under a key it
/// renders `ResConfig`). Wrong values this exposed are holes: fxdao-oracle
/// `resolution`/`decimals` returned the whole stored `CoreData` as a `u32`
/// (the field they return was lost); a union read followed by `.get(i)` is
/// the SDK's vec decoding of the union, not a value (soroban-domains, 34
/// sites); a local initialised with the bare symbol key of the read that
/// fills it (blend pools `accept_admin`). Also: struct-literal fields count
/// as moves for the clone repair (comet's allowance key).
/// Per contract: fxdao-oracle 12→6, phoenix 8→5, comet 19→17, band 12→11,
/// blend-fixed-pool / yieldblox 16→15 each; **soroban-domains 56→63**:
/// untyped reads had stopped type checking in those functions, and typing
/// them unmasked 10 `vp = vp.adm` (a second value reusing a binding, stage
/// 3c) and assignments that were already wrong (`oracle = 10` to an
/// `Address`, `node = caller` across types).
/// → 371 (−1; stage 3b review). A write to a key whose value type the IR
/// does not prove (a lost value, a literal, a `Val`) now cancels the key's
/// entry, since it may have stored anything. fxdao-oracle's temporary
/// `AssetsData` key is written once with an `AssetRecord` literal and once
/// with an integer, so its reads are no longer typed: back to main's
/// untyped reads, and the E0308 that typing raised at `next: assets_data`
/// goes with it (fxdao-oracle 6→5). aqua-rewards and xycloans reads go
/// back to `Val` (integer-literal writes), no count change.
/// → 358 (−13; campaign stage 3c). One wasm local is a slot, not a variable:
/// it carries several values over a function's life, and the lifter emits a
/// `Let` for each of them under the slot's own name (`var_3`). Rendering two of
/// them under one name merged them — the inner `let` shadowed the outer
/// binding, so the write that followed hit the immutable inner binding (E0384)
/// across types (E0308), and later reads of the slot took the wrong value:
/// `let mut vp = CoreDataKeys::CoreData; if has(..) { let vp = get::<_,
/// CoreData>(..).unwrap(); vp = vp.adm; }` (19 sites in four contracts).
/// New optimizer pass `split_shadowed_bindings` (phase 5d, before naming) gives
/// each binding its own name and points the reads inside the shadow's region at
/// it, while a write keeps going to the slot's HOME binding — the one an
/// enclosing scope declared, and so the one a reader after the block sees. Two
/// guards keep it to what it can prove: a `Loop`/`For` in the region that
/// assigns the slot (the loop reads the previous iteration's value, which lives
/// in the home binding), and a region that writes the slot from inside a block
/// and then reads it — that read wants the merge of two incoming values, the
/// shadow's and the written one, which only one mutable variable models
/// (soroswap's `create_pair` builds the `PairWasmHash` key in the slot, writes
/// an error sentinel over it when the key is absent, then reads the slot as its
/// read's key; it keeps today's rendering). The merge guard is lifted only when
/// BOTH incoming values are holes: a read that follows the write then lands on
/// the home binding, which offers the home's value in place of the shadow's —
/// exact when both are holes, a fabricated value when the home holds a vec, a
/// literal or a field read, since the rendering would claim that value on the
/// path where the truth is unknown. 37 of the corpus's 45 merge-guarded shadows
/// have a hole on both sides and split; the other 8 keep today's rendering.
/// Two follow-on fixes: stage 4m6 now holes a key-adopted default through a
/// read bound to a local of its own and projected (`vp = core_data.adm`), and a
/// literal written into a local whose type a typed read pins (`oracle = 10` on
/// an `Address`) is an honest hole (`husk_type_mismatched_assignments`, one
/// corpus site). A third fix came out of the PR review: `rename_in_expr` ended
/// in a catch-all `other => other`, so it returned `Shl`, `Some`, `Try`,
/// `SretResult`, `ValTag` and `VecTryIterFold` unvisited — a rename reached the
/// binding but not a read inside one of those, leaving the read on the old name.
/// The match is now exhaustive, so the compiler names the next variant that is
/// added. It also recovers four values that were holes, among them
/// blend-backstop's second `try_invoke_contract` target inside a `.get_tag()`
/// (`todo!()` → `&emitter`) and three soroswap reads.
/// Per contract: soroban-domains 63→56, blend-emitter 16→11 (its three
/// swap-backstop bodies read the queued `Swap`'s fields off the field that had
/// taken the struct's name — issue #80 class B), fxdao-vault 5→3, soroswap
/// -CA4HEQTL 8→9 (the one rise: refusing the merge-guarded shadow restores the
/// E0308 that names the slot's two types, which is the honest diagnosis of the
/// live-range split stage 3d owes). Clean contracts stay 2. `x = x.field`
/// 19 → 1, the one left being the merge the guard protects.
/// → 330 (−28; campaign stage 3d). The slot model of stage 3c, carried to the
/// slots whose values do NOT fit one name because their types differ. A census
/// of the 124 corpus `E0308`s found 23 of them on a local that is both bound and
/// written, and proved every one at IR level: the class is dominated not by two
/// real values of different types, but by a slot that carries a storage KEY and
/// then the value read under that key (15 of the 23). Four mechanisms, each
/// gated on what it can prove:
/// (1) stage 4m6's key-adopted default now accepts the read bound to a local of
/// its own in SEVERAL places, as long as every one of them reads the same key.
/// soroban-domains inlines the `CoreData` read into two sibling branches, each
/// binding a `core_data`; the old "a name bound twice is ambiguous" rule dropped
/// them both, so three slots kept the read's own key as their value and the
/// admin `Address` written over it was the E0308 that named the two types.
/// (2) 4m6 also accepts a `String` key, as it already did a symbol one
/// (reflector keys instance storage with `String::from_str(&env, "cache")`).
/// (3) a returned local EVERY value of which is a literal the return type cannot
/// hold is wholly fabricated, so each of those values is a hole
/// (`ir::correctness::husk_wholly_fabricated_returned_locals`). reflector's
/// `base()` fills one slot with the key `"base_asset"` and then a `1` and
/// returns it as an `Asset`, which holds neither. What makes this provable
/// without a live-range analysis is that the slot's whole value set is wrong:
/// no range of it carries the real value, so which range a read belongs to
/// stops mattering. One real value anywhere — a matching literal, an
/// expression, a read — and the pass does nothing.
/// (4) a slot every live range of which has become a hole needs no name at all:
/// the husk that collapses reads of an all-`!` local runs again at the end of
/// the pipeline, after the passes that hole a union read's decode fragments, a
/// key-adopted default and a literal a proven type contradicts. soroban-domains
/// read one such slot as the `BytesN<32>` key of `RecordKeys::SubRecord` and
/// then for the `Record` fields `.node`, `.owner`, `.collateral`, `.exp_date`,
/// `.snapshot` — an E0609 on whichever of the two types rustc picked. There was
/// no value in the slot to name, so each read is the hole it is.
/// Per contract: soroban-domains 56→35 (E0609 −20, E0308 −2, and the one rise,
/// E0277 +1: with the field reads collapsed rustc can see that `owner` carries
/// a hole and a `u64` `min_duration` and is compared against an `Address` —
/// a slot conflict that was hidden behind the E0609, faithfully unmasked),
/// reflector ×2 10→8 each (E0308 −3, E0282 +1 each: the fabricated `String` key
/// init had been pinning the `V` of an un-inferable read, which is honestly
/// un-inferable now), aqua-amm 62→61, blend-fixed-pool and blend-yieldblox-pool
/// 15→14 each (a `Symbol` event topic returned as the function's `u32` /
/// `Vec<Address>`). Clean contracts stay 2.
/// Not fixed, and refused on purpose: the general live-range split has no
/// provable target in this corpus. Every slot whose key is read THROUGH the
/// slot has more than one write (aqua-amm and aqua-rewards have two
/// `if has(&vp) { vp = get(&vp) }` blocks, and the second reads the slot after
/// the first write; soroswap's `create_pair` writes a key, an error sentinel
/// and a lost value), so no range's end can be bounded without a store the
/// lifter dropped. The cheap alternative was measured too — rendering a
/// hole-valued shadow the merge guard refuses as a write to the home binding
/// instead of a second binding, which is strictly closer to the wasm — and it
/// costs +1 error: it moves soroban-domains' E0609s onto the other of the
/// slot's two types without recovering anything, so it is not taken.
/// → 332 (issue #80, the wasm `select`: a RISE of 2, audited). The lifter used
/// to render the FIRST operand of a `select` whenever its condition was not a
/// constant — a guess printed as a value. A `select` now keeps all three
/// operands, and five exact folds read the idioms back: a constant condition,
/// the SDK's `bool` argument decode, the two-limb `i128`/`u128` compare, the
/// limb select of a conditional 128-bit value, and a compare of a two-constant
/// `select` with one of its constants. Seven contracts move:
/// aqua-rewards 28→25, soroswap-CAG5LRYQ 49→47, comet 17→15, arb-bot 5→4
/// (guards that read `== 0` / `!= 0` for `<= 0` / `> 0`, and constants stored
/// for a `bool` argument, are the contract's own values again);
/// band-protocol 11→19 (the guess made a relay condition constant, which cut
/// the body after an unconditional `panic!()` — the body is back, with the
/// lost-key holes and `Option` reads it always had); reflector ×2 8→9 each
/// (an `Option<Vec<_>>` return that was the vec's `len()` is now the choice
/// between `()` and the vec — one mismatch per arm instead of one for a wrong
/// value). No rise is a new wrong construct: each is code the guess had hidden.
/// Equivalence stays at 0 divergences with hole cases unchanged at 918.
/// → 320 (issue #73, conditions that cannot be one: −12, no rise). An `if`
/// on integer literals (`if !0 { panic_with_error!(BadRoleUsage) }` in
/// aqua-amm's role checks, `if 4294967296 - 1 { break }` in reflector) is a
/// lost tested value with a placeholder — E0308, and as a constant a wrong
/// value (every call would fail). A comparison with a hole
/// (`todo!() < 4294967296`) panics before it is tested and is exactly the
/// hole — E0277 against an integer. Both render `if todo!()`. aqua-amm 61→54,
/// aqua-rewards 25→23, lightecho 20→19, reflector ×2 9→8.
/// → 304 (issue #73, aqua's token salt: −27 + 11 unmasked = −16). aqua-amm
/// builds every pool's salt with `for t in tokens.iter() {
/// salt.append(&t.to_xdr(e)) }`, the SDK iterator loop issue #69 rebuilds,
/// in a build #69's matcher did not accept (the loop in the helper's own
/// body, not in a `block`; the iterator at `F + 0` and the adapter's pair at
/// `F + 16`; `next` with no index-overflow check; the adapter decoding its
/// discriminant through a `br_table`; the element test an `if` on `== 1`).
/// It rendered `bytes.append(tokens.get(0).to_xdr(&env))` inside a loop that
/// ran once — the first token only, and 27 `&Bytes` mismatches. aqua-amm
/// 54→38: the loop is the source's, and the 11 rises are errors the type
/// mismatch hid in the same functions (seven un-annotated `let value =
/// get(..)` reads, a `Map::new` and a `Vec::new` nothing pins the element
/// type of, two `Option::get` on `swaps_chain.get(todo!())`).
/// → 278 (issue #73, the deployer host calls: −26). `get_contract_id` and
/// `create_contract` rendered as `env.ledger().get_contract_id(..)` /
/// `.create_contract(..)`, methods the `Ledger` does not have. They are the
/// SDK's `env.deployer().with_address(deployer, salt).deployed_address()` and
/// `.deploy(wasm_hash)`. soroswap-CAG5LRYQ 47→17 (the router computes every
/// pair address this way, as Soroswap's own `pair_for` does); soroswap-CA4HEQTL
/// 9→13, audited: `create_pair` deploys with the slot `vp` as both the wasm
/// hash and the salt, and `vp` holds a `DataKey` (the slot issue #80 records
/// as carrying a key, an error sentinel and a lost value). The wrong method
/// name hid that its arguments are wrong values; rustc now reports them.
/// → 265 (issue #73, a push chain on a fresh `Vec`: −13, no rise). The lifter
/// models `vec_push_back` / `vec_push_front` functionally (each returns the
/// new vector), so soroswap's router rendered `Vec::new(&env).push_front(x)
/// .len()` and bound `let var_9 = Vec::new(&env).push_back(x)`: the SDK's
/// `push_*` return `()`, so every use is E0599. On a fresh vector the chain
/// is a block with a mutable accumulator, exactly. soroswap-CAG5LRYQ 17→4.
/// → 264 (issue #73, a `contracttype` enum argument's decode lifted as the
/// marshalling it is: lightecho's `initialize` was always-panic and is its
/// guard and stores again, `base` proven by executing the union's encoder;
/// −1, no rise).
/// → 262 (issue #73, a storage read keyed by a decoded enum argument's
/// payload: lightecho's `get_asset_as_u32` was a `match asset` whose arms all
/// panic, with `.get(..)` called on the enum; it is the one instance read it
/// does for every variant, proven by executing the helper per variant;
/// −2, no rise).
/// → 259 (issue #73, lightecho's `price` / `price_by_source`: a `PriceData`
/// read from temporary storage under a `u128` key built from the asset's
/// index read, proven per `Asset` variant by execution with the SDK's value
/// conversions known by exact shape; both were a `match asset` whose arms
/// all panic; −3, no rise).
/// → 255 (issue #73, lightecho's `lastprice` / `lastprice_by_source`: the
/// same price read at the stored `last_timestamp`, an `Option<u64>` getter
/// proven with the SDK's `u64` decoder; the read is lowered inside helpers
/// too, not inside loops; −4, no rise).
/// → 251 (issue #73, lightecho's `prices` / `prices_by_source`: a loop that
/// leaves itself from two places to one join is kept whole by the
/// restructure pass and lifted path by path with its carried variables, and
/// the function's `Option` result is returned on each path; constant-key
/// out-pointer getters are lowered, which also gives phoenix's
/// `query_admin` its `AdminNotSet` return; −4, no rise).
/// → 250 (issue #73, xycloans compiles: `transfer_from` is `Symbol::new`
/// proven by executing the SDK's builder, copied call arguments are read
/// from the copy, the SDK `i128` encoder yields its limbs' value or a hole;
/// −1, no rise).
/// → 216 → 213 (issue #80: a `try_*` status test is `.is_err()`, −3; an
/// unjoined value-`if` keeps its stack slot, −3).
/// → 284 (issue #136, a wasm `loop` leaves at its end: +71, a deliberate
/// honesty rise). The decompiled Rust `loop` repeats where the wasm `loop`
/// falls out, and inside an `if` arm a branch back to the header rendered as
/// `break`. Loops whose body ran once now repeat, and code that followed
/// `loop { if todo!() { continue } }` (an infinite loop in Rust) is lifted.
/// aqua-rewards 23→82 and aqua-amm 31→45 are errors in that newly lifted
/// code: `.set` / `.get` on lost receivers (`()`, `Symbol`), the pre-existing
/// lost-map class of issue #34. soroban-domains 30→28. Equivalence holds at 0
/// divergences.
/// → 286 (issue #80 review: a pure-control loop with a `continue` is dropped
/// only where the wasm proves it counts to its test, so an unproven one stays.
/// Blend's `flash_loan` (fixed and yieldblox pools) lifted a counted decode
/// loop followed by an unconditional `panic!()` that cut the rest of the body.
/// Dropping the proven loop at lift time removes that fabricated trap, and the
/// recovered body's unannotated `Map::new` is the pre-existing E0283 class:
/// +2, a deliberate honesty rise).
/// → 289 (issue #139, a `block` in a loop body that returns to the loop
/// header keeps the loop's labels: +3, a deliberate honesty rise). band's
/// relayer loops now run their per-element write, keyed by the element the
/// loop reads; that read is `Vec::get`, an `Option` (+3 `expected Address,
/// found Option<Address>`, the pre-existing Option-index class; one older
/// band error goes, −1). lightecho's `remove_assets` loses the code its
/// `Vec` binding fed (issue #140, a dropped loop `return`), so the binding's
/// type is no longer inferred (+1).
/// → 283 (PR #141 review: a binding an `if` arm in a loop declares is out
/// of scope after the `if`; a value an arm left that reads it is a hole).
/// blend-fixed-pool and blend-yieldblox 12→9 each: `map.set(..).len()` /
/// `.contains_key(..)` read a map through a binding of the arm.
/// → 264 (issue #73: a `Vec`/`Map` element read used as the element is
/// `get_unchecked`, the trapping host read, not `get`'s `Option`: −19).
/// band 19→13, aqua-rewards 82→77, aqua-amm 45→44, lightecho 7→6,
/// soroswap-CAG5 4→2, and fxdao-llp 4→0 compiles (its pool guards are the
/// real `!has(key)` checks first, so it executes with 0 divergences).
/// → 265 (issue #73: ybx-claim compiles, −1; +2 honest unmask). `refund`
/// reads the ledger sequence (the host's `U32Val`), types its `balance` call
/// `i128` and returns it from the arm. The sequence also replaces a hole in
/// each blend pool's auction check: `if todo!()` is now `if sequence <
/// get(&ResConfig(todo!())).unwrap().block + 500`, and that read stays
/// untyped on purpose (its key is lost; the same E0282 is on the lines
/// above it), +1 each.
/// → 263 (issue #80: a call with a hole in it is not rendered again for its
/// value, −2). aqua-amm 44→42: `deposit` and `get_liquidity` were invoked a
/// second time inside their own result tests; those copies are holes. The
/// soroswap pairs no longer read unsorted (their tokens are holes), with no
/// change in either contract's count.
/// → 239 (issue #80: the SDK's `env.ledger().timestamp()` is one `u64`
/// value, +4 honest unmask). Six aqua-rewards `u128` getters (and the
/// upgrade paths of both aqua contracts) returned the timestamp: an inlined
/// helper's early `return`. Those E0308s are gone, and the deadline checks
/// they hid come back (`timestamp() < deadline`). With them gone, rustc
/// reports errors already in the same functions: an untyped
/// `let expired_at_2 = todo!()` (E0282) and the deadline read into the
/// variable that holds its key (`Vec<Symbol>` against `u64`).
/// → 232 (issue #80: a bare `get(&key)` is an `Option`, not the plain value
/// a getter returns, −7). comet `get_swap_fee`/`get_spot_price` and
/// `decimals`/`name`/`symbol`, and reflector `last_timestamp` ×2, returned the
/// read itself where the bytecode returns a value computed from it (a
/// default, a struct field, the read divided by 1000). Those values are
/// holes now, with no unmasking.
/// → 229 (issue #80: a collection mutated in place and used as a value is
/// the collection, −3). `x.set(k, v)` in value position is the host's new
/// map, which Rust spells `x` after `x.set(k, v);`. aqua-rewards
/// `gauges.set(..).len()` (E0599 on `()`) and aqua-amm's tail `map.set(..)`
/// returned as the map now type-check; comet's `gulp` stores `&vp` where it
/// silently stored `&()`.
/// → 227 (issue #73: arb-bot compiles, −2). `yeet` reads its call tuples'
/// fields as `t.2` where a copy of the read (`let b = a;`) was kept as an
/// `Option` though `b` is only used as the value. With the `Option` error
/// gone, the `u32` loop length was seen assigned a `Val` field of the
/// tuple: one wasm local's two uses under one name, now a hole.
/// → 196 (issue #80: a host call written into a local that an `if` merges
/// is assigned to it, −31). The lift skipped every later write to such a
/// local, so reads after it saw the value from before the merge: aqua-
/// rewards' `expired_at` vectors read as stale host copies (63 → 35),
/// soroswap's `create_pair` deployed twice with the token pair as salt
/// (13 → 10).
/// → 195 (issue #80: a compare of two constants in a condition is a hole,
/// −1). The −1 is no fix: aqua-rewards' missing `mut` on
/// `reward_gauges_map` now sits behind `if todo!()`, which rustc does not
/// borrow-check. The 131 conditions (`if 0 != 5`) decided each branch with
/// no `todo!()` showing.
/// → 190 (issue #80: a loop body's `block` + `br_if` guard leaves the
/// locals the body wrote unknown, −5). After the guard the lift read each
/// local at its value from before the body: band's `relay` stored the whole
/// `(Symbol, u64)` rate tuple where its `u64` rate goes (E0308 ×5). Those
/// reads are holes now.
/// → 179 (issue #80: a `let` that shadows a dead binding no longer reads a
/// value that is gone, −11). The dead-store pass counts a binding's uses up
/// to the `let` that redefines its name, but that `let`'s own value is read
/// before the new binding exists. The dropped read then named whatever
/// codegen called the local: fxdao-oracle stored `require_auth()`'s `()` as
/// a quota count, phoenix pushed onto a `String`, band put a `Vec` where a
/// `u64` rate goes. Those reads are holes now.
/// → 184 (issue #80: a decoded struct's fields are read where its decoder
/// stored them, and a flag an inlined helper sets on two paths is unknown,
/// +5). fxdao-oracle compiles (4 → 0), aqua-amm −2, comet −1. aqua-rewards
/// +7: a dispatch on a flag the walk had fixed to one path's constant now
/// shows its arms, which mix `0` and `false` (the old output took one arm
/// with nothing showing). reflector +1 ×2: `expires` lost its always-panic
/// guard and returns the expiration list where its `Option<u64>` element
/// goes (the element read is a pre-existing loss, now visible).
/// soroban-domains +3, inside code already broken by a reused binding.
/// → 205 (issue #80: a void helper's `if c { A; return } fail(E)` puts
/// `fail(E)` in the `else`, +21 — a deliberate honesty rise). Inlined, the
/// helper's `return` was stripped and its contract error ran after `A`: the
/// caller's body ended there (`todo!("decompiled return value")`) or always
/// panicked (aqua's `init_pools_plane`, `estimate_swap`). Every function that
/// gains an error was cut short before and now shows its body: aqua-amm +6
/// (the three `init_*_pool`s), aqua-rewards +9 (`get_reserves`, `swap`,
/// `estimate_deposit`, …: an `Address` compared to `1` after a `balance`
/// call, ×8), blend-backstop +6 (`deposit`, `queue_withdrawal`, `withdraw`,
/// `dequeue_withdrawal`: an emissions key chosen between `0` and the key).
/// All pre-existing walk output, now visible; equivalence unchanged.
/// → 195 (issue #66: a contract call's decode-failure and missing-key traps
/// keep proven tests, −10). blend-emitter 9 → 6: its `balance` reads
/// compared two untyped `Val`s rendered twice each; they are one
/// `invoke_contract::<i128>` each now.
/// → 193 (issue #66: blend's pools read the backstop's `pool_data` as a
/// placeholder struct, `invoke_contract::<PoolDataResult>`, −2). Each pool
/// 9 → 8: the untyped call's lost decode checks are gone.
/// → 194 (issue #66: a keyed 128-bit read that fails with a contract error
/// is the read, +1). aqua-amm 36 → 33: three reads gain their `u128` type
/// and a balance no longer compares a stale `Val` to `1`, but
/// `init_standard_pool` now shows its tuple is `(u128, Address)` where
/// `(BytesN<32>, Address)` is declared (wrong on main, inferred silently).
/// aqua-rewards 40 → 44: `get_tokens` and `deposit` no longer return an
/// `Address` read as their lost value (−2); `swap_strict_receive` compares
/// its now-known reserve to two locals the walk reads as `in_idx` /
/// `out_idx`, +6. Those locals are reloaded from slots a `u128` mul-div
/// helper (func 312) writes and the walk does not, so the loads see the
/// parameters spilled there earlier: a pre-existing wrong operand the
/// unknown reserve hid. Equivalence unchanged.
/// → 191 (issue #80: a field read off an empty collection is a hole, and a
/// copy is not inlined past a `let` shadowing its source, −3). band 7 → 5:
/// `extend_ttl(vec.instance_threshold, vec.instance_ttl)` read two fields off
/// a `Vec::new`; lightecho 6 → 5: `var_8_2.asset_u32` read a field off an
/// integer literal, now `prices_elem.asset_u32`.
/// → 180 (issue #66: a call the lift does not follow leaves the frame bytes
/// it can write unknown, −11). aqua-rewards is the only contract whose output
/// changes: a value matched over literals a slot held before the call — and
/// the receivers read from it — are holes now.
///
/// 195 → 194 (issue #80): band's per-symbol `Result` getter is lifted per
/// path; the loop's test is its `Ok` tag, not a misread `symbol_rates`
/// element field.
///
/// 194 → 193 (issue #66): an inlined helper's own bindings no longer share
/// the caller's slot names, and a name both share is a hole once the helper
/// defines it. The shared names had merged unrelated values (aqua-amm's
/// `if has(&vp) { vp = get(&vp) }`, domains' `SubRecord(core_data.adm)`):
/// aqua-rewards −8, domains −7, band −2, blend-emitter −1. aqua-amm +5 are
/// pre-existing `todo!() == <constant>` comparisons (E0277, `!` falls back
/// to `()`) rustc reported only once the collisions' `Vec<Symbol>`
/// mismatches were gone; the two blend pools +6 each are in-place
/// mutations chained as values (`vec.push_back(..).first_index_of(..)`,
/// E0599 on `()`), holes before only because the receiver's name was taken.
///
/// 190 → 188 (issue #80): a local a `br` out of a block leaves with another
/// value is unknown after it, not the fall-through's constant.
/// aqua-rewards −2: `deposit`'s two `min_shares` guards tested a value
/// joined from a constant arm and a `u128 >= 0` arm (E0308); they are
/// holes now.
///
/// Unchanged at 188 with main's `PoolDataResult` (above): each blend pool
/// keeps the same 14 errors with it or without it here, so main's −2 is
/// not in this branch's count.
///
/// 188 → 190: main's keyed `u128` read (above) on top: aqua-amm −3,
/// aqua-rewards +5. Of those, +4 are main's own; the fifth is `deposit`'s
/// `reward_gauges_map`, the `Map<_, _>` ambiguity (E0283) the other eight
/// reward functions already have. rustc reports it once `deposit`'s
/// return-type error (an `Address` returned as its lost value) is gone,
/// as it holds ambiguity errors back in a function with other errors.
///
/// 190 → 189: main's field-read and shadowed-copy fixes (above) on top:
/// lightecho 6 → 5. Band is unchanged at 4: this branch's per-path
/// `Result` getter had already removed the two errors main's field-read
/// hole removes.
///
/// Unchanged at 189 with main's opaque-call frame writes (above): every
/// contract keeps the count it has here without them, so main's −11 is
/// not in this branch's count. Against main this branch is aqua-amm +5,
/// aqua-rewards +2, each blend pool +6, band −1, blend-emitter −1 and
/// soroban-domains −8, the same as before the merge.
///
/// 189 → 187: a decode arm that never reaches its block's end leaves its
/// constants behind (issue #80). Each reflector −1: `set_price`'s update
/// loop, which had no exit, has its (held) one, and the vector pushed to
/// after it is no longer the `Vec::new` rustc could not type (E0283).
///
/// 187 → 185: an enum dispatch whose variant no constant names is a hole,
/// not the enum's first variant (issue #80). Each blend pool −1: the untyped
/// `get(&ResConfig(..))` that `gulp_emissions` built on the guessed key is
/// gone.
/// 185 → 182: loop-body blocks holding the function's `return` or a
/// `br_table` are lifted as their exact trees (issue #140). aqua-amm −2 and
/// lightecho −1: loop exits whose stray tails no longer compile wrongly.
/// 182 → 181: event data built from parameters of different types is their
/// tuple (issue #66). blend-backstop −1: its reward-zone event's
/// `vec![&env, to_add, to_remove]` is `(to_add, to_remove)`.
/// 181 → 197 (a rise, all unmasked by recovered code): the SDK iterator's
/// and the storage getter's missing-key traps are conditional, and error
/// tails that branch to a shared `unreachable` are their errors (issue #66).
/// 17 functions no longer panic on every path; the code after their reads
/// compiles to what it was all along. comet +15: its join/exit/swap/deposit
/// functions reach their record-map read, whose value type nothing names
/// (E0282/E0283/E0284, the error 7 of its getters already had), and
/// `swap_exact_amount_in` a local read as `extend_ttl`'s `()` (E0599 ×7).
/// Each reflector +1: `extend_asset_ttl` reaches its asset lookup. blend-
/// backstop +1: `gulp_emissions`'s untyped read. blend-emitter −2:
/// `distribute`'s moved `backstop` reads are behind their guards.
/// 197 → 190: a lost local is not bound to a statement that returns `()`
/// (issue #66). comet −7: `swap_exact_amount_in`'s i256 product, bound as
/// `extend_ttl(..)` and sliced, is a hole.
/// 197 → 195 (issue #66): a getter's decoded wide field is its value, and
/// a void helper's guarded return is its trap. comet −7 (its record
/// getters and gulp type, the swaps no longer end at the spot-price
/// helper); honest unmasks of recovered code: aqua-amm +2 (the pool
/// deploy's `create_contract_with_constructor` render), blend-backstop and
/// the two blend pools +1 each (event payloads of real parameters,
/// `(to, amount)`, rendered as a `vec!` of mixed types).
/// 195 → 196 (issue #66): fields of an empty collection's element are
/// unknown. blend-backstop: its `Vec::new(&env).first().exp` read (E0609)
/// is a hole, which unmasks the two errors rustc reported nowhere while it
/// stood, of the `panic_with_error!(&env, todo!())` after it (+2, −1).
/// Merged with the change above (#209): 196. Its comet −7 are errors of
/// the same swap code this one's comet −7 removed.
/// 197 → 181 (issue #66): a two-arm match on a lost value is an `if` on
/// the hole, not `todo!() == p` (E0277). aqua-amm −8, aqua-rewards −8.
/// Merged with main at 196 (#210): 180 (aqua −16).
/// 197 → 192 (issue #66): soroban-domains' decoded `OffersDataKeys`
/// argument is the key itself, not `OffersDataKeys::SaleOffer(key)` (E0308).
/// Merged with main at 196 (#210): 191 (soroban-domains −5).
/// Merged with main at 180 (#212): 175 (soroban-domains −5).
/// 197 → 193 (issue #66): an integer flag written a hole is still tested
/// against zero; soroban-domains rendered `if var_N` on an integer (E0308).
/// Merged with main at 196 (#210): 192 (soroban-domains −4).
/// Merged with main at 180 (#212): 176 (soroban-domains −4).
/// Merged with main at 175 (#213): 171 (soroban-domains −4).
/// 180 → 177 (issue #66): `create_contract_with_constructor` is the SDK's
/// `env.deployer().with_address(..).deploy_v2(..)`, not a `Ledger` method
/// (E0599). aqua-amm −3.
/// Merged with main at 175 (#213): 172 (aqua-amm −3).
/// Merged with main at 171 (#214): 168 (aqua-amm −3).
/// 171 → 166 (issue #66): a map built from scratch is the SDK's `Map<_, Val>`
/// accumulator, and a `set` bound to its own name a mutated clone, not a
/// `.set(..)` chain on the `()` the SDK's `Map::set` returns (E0599).
/// aqua-rewards −5.
/// Merged with main at 168 (#215): 163 (aqua-rewards −5).
/// 163 → 146 (issue #66): a collection no use types (an unused
/// `Map::new`, a defaulting read only `.values()`-ed) is pinned to
/// `Map<Val, Val>` / `Vec<Val>` (E0283). aqua-rewards −9, blend pools −4
/// each.
/// 146 → 139 (issue #66): a map read whose elements' fields are read is a
/// `Map<_, S>` of the one struct with them (E0282). comet −7: nine reads
/// typed (−9); two `while todo!() >= 1` loops the inference error had kept
/// rustc from checking are reached (+2, E0277, pre-existing).
/// 139 → 132 (issue #66, merged with #218): `p.get(i)` of a parameter
/// (or a parameter's field) of a contract union or struct type is the SDK
/// decoding its vec encoding, a hole like the same fragment of a typed read
/// (E0599). soroban-domains −5 (`key: RecordKeys`), each reflector −1
/// (`Asset`).
/// 132 → 130 (issue #66, merged with #219): a tautological tag guard
/// folded before optimisation is folded in the pre-optimisation copy an
/// emptied body is rebuilt from too. band −2 (`is_relayer`'s
/// `get_tag`/`Tag`).
/// 130 → 126 (issue #66, merged with #220): a two-argument `slice` (the host function's
/// `start, end`) renders as the SDK's one range argument. soroban-domains −4
/// (two `slice` calls, E0061 + E0277 each).
/// 126 → 124 (issue #66, merged with #221): a local bound once to a typed read of a host
/// handle and moved into two keys is cloned like a parameter (E0382).
/// blend-emitter −2 (`backstop`).
/// 124 → 123 (issue #66, merged with #222): a digest a function returns for a declared
/// `BytesN<N>` (or a tuple element so declared) is `h.to_bytes()`, as a
/// construct field already was (E0308, `Hash<32>`). soroban-domains −1;
/// aqua-amm −1 +1 (its `init_concentrated_pool` body is now checked past
/// the digest, reaching a pre-existing `deploy_v2(.., Vec::new(&env))`,
/// E0277).
/// 123 → 119 (issue #66, merged with #224 and #225): a hole passed to a `Vec<T>` search method
/// (`first_index_of`, ..) of a read typed `Vec<T>` is pinned to `T`; the
/// SDK's `impl Borrow<T>` parameter left a bare `todo!()` to fall back to
/// `()` (E0277). Each reflector −2 (`Asset`, in `expires` and
/// `extend_asset_ttl`; #225's holed tail exposed the one in `expires`).
/// 119 → 113 (issue #66, merged with #224, #225 and #226): a comparison of two integers of proven,
/// different types (a `u128` read against a `u32` parameter) is a hole; the
/// code it guards is kept. aqua-rewards −6 (`swap_strict_receive`: three
/// comparisons, E0308 + E0277 each).
/// 113 → 102 (issue #66): a returned search index or ledger read (a Rust
/// `u32`/`u64`) or untyped contract call (`Val`) under another declared
/// type is a hole (a call is still evaluated), and so is a comparison with
/// that `Val`. aqua-amm −10 (`estimate_swap`/`swap` ended in a `u32` index
/// under `u128`, E0308; five `get_value` readers returned `invoke::<Val>`
/// under `invoke::<Val> != 2`, E0369 + E0308); comet −1 (`allowance(..) ->
/// i128` ended in `env.ledger().sequence()`).
/// 102 → 96 (issue #66): a straight-line redefinition of a local in the
/// block that declares it is a new binding, so a WASM slot reused for
/// successive values gets one type per value; a `let`+`if` fold whose
/// condition reads the variable is no longer folded. soroswap −6
/// (`create_pair`'s `vp`: key, pair hash, digest, deployed pair; E0308 ×4,
/// E0277, E0599 `get_tag` on the key).
/// 96 → 90 (issue #66): a `Val` tag check left in the output
/// (`x.get_tag() == Tag::Name`, neither of which is public SDK surface) is a
/// hole, and both paths it chooses between stay. aqua-amm −2, blend-backstop
/// −1, soroswap −3 (E0433 `Tag`, E0599 `get_tag` on a hole).
/// 90 → 82 (issue #66): a query on the host's modified copy of a local
/// collection (`vec.push_back(x).first_index_of(y)`, `map.set(k, v)
/// .contains_key(k)`) is a hole; the SDK's mutators return `()`. The blend
/// pools −4 each (E0599).
/// 82 → 77 (issue #66): arithmetic on a `bool` literal (an integer the lift
/// typed `false`) is a hole; an unread `len()` of a contract-type argument
/// is dropped; empty `deploy_v2` constructor arguments are a `Vec<Val>`.
/// reflector −2 each (E0369, E0599 `len` on `FeeConfig`); aqua-amm −1
/// (E0369 `false + false`, and the E0283 it hid on `Vec::new(&env)`).
/// 77 → 74 (issue #66): three contracts lose their last error and compile.
/// blend-emitter: a field read of a `get` its `has` guards is unwrapped
/// (E0609). phoenix-amm: an untyped call whose result is the next call's
/// address returns an `Address` (E0308). fxdao-vault: a `match` on an
/// argument the walk followed into only some arms gets a hole arm (E0004).
/// 74 → 67 (issue #66): comet 8 → 1. A comparison of a hole (or a chain
/// rooted at one) with an integer literal is a hole (E0277 ×2); a storage
/// read only written back to its key is read as `Val`, and one only tested
/// with `contains_key(param)` as `Map<ParamType, Val>` (E0282/E0283/E0284).
/// 67 → 65 (issue #66): an element read off a fresh `Vec::new` local that
/// nothing ever fills is a hole, so the local is no longer un-inferable
/// (aqua-amm E0283, blend-backstop E0282).
/// 65 → 62 (issue #66): a panic with a lost error is the hole itself
/// (blend-backstop `panic_with_error!(&env, todo!())`, E0277 ×2), and a
/// presence-only `get(&k).is_none()` reads a `Val` (lightecho, E0284).
/// 62 → 54 (issue #66): a field read off a storage read keyed by a hole is
/// a hole (E0282: band 2, both blend pools 2, both reflectors 1), and band
/// compiles once its holes-only vec is a `Vec<Val>`.
/// 54 → 100 (issue #66): the count now includes every error against the
/// generated file, not only `error[E…]` ones. rustc's deny-by-default
/// lints fail the build too, and 46 never-type-fallback lint errors were
/// uncounted (a contract failing only on them, soroswap-CAG5LRYQ, counted
/// 0): 102. A decoded placeholder struct's `#[contracttype(export =
/// false)]`, which SDK 30 rejects, is now a plain `#[contracttype]` (both
/// blend pools, −2).
/// 100 → 99 (issue #66): the soroswap factory compiles. A literal stored
/// into a variable bound to a contract type (`DataKey`) is a hole, a lost
/// deploy hash is typed `BytesN<32>`, and a read whose stored value is
/// overwritten unread is read as a `Val` — each fix exposed the next of
/// the three errors.
/// 99 → 98 (issue #66): the blend pool factory compiles. A variable stored
/// values of two different certain types (`admin.to_string()`, a `String`,
/// and `env.current_contract_address()`, an `Address`) holds neither: both
/// stores are holes.
/// 98 → 94 (issue #66): a function returning an `Option` whose result is a
/// `select` of `Void` and a collection it builds returns `None` / `Some(..)`,
/// the host's encoding of an `Option` (both reflectors' `prices`, E0308 ×2
/// each).
/// 94 → 72 (issue #66): a hole stored as a collection's value
/// (`m.set(k, todo!())`, `v.push_back(todo!())`) or a collection written to
/// storage (`set<K, V>` takes any value) no longer fixes its value type, so
/// such collections read as `Map<_, Val>` / `Vec<Val>`; and a `vec!` of
/// nothing but holes is a `Vec<Val>`. Never-type-fallback lint errors and
/// E0282/E0283 in aqua-amm (−3), aqua-rewards (−8), blend-backstop (−1),
/// both blend pools (−2 each), comet (−2), lightecho (−3) and
/// soroban-domains (−1).
/// 72 → 69 (issue #66): lightecho compiles (−3). A hole given to a
/// parameter's `Vec<T>` method is typed `T`; a stored vector used only with
/// holes is read as `Vec<Val>`; a read used only for its length takes the
/// collection kind of the contract's other reads of the key (string keys
/// now have a key shape); a hole-keyed read used as a key is a `Val`.
/// 69 → 66 (issue #66): soroban-domains 4 → 1. A parameter of another spec
/// type given as a union payload is a hole (the lifter traced the wrong
/// slot); a field authorized but declared non-`Address` everywhere is a
/// misread, and so is every other read of it off the same object; a
/// timestamp beside a variable makes a `Vec<Val>`; a hole matched against
/// literals gets a default arm.
/// 66 → 60 (issue #66): both blend pools 5 → 3, blend-backstop 13 → 11.
/// Event data of mixed-type parameters is a tuple also through a `Val`
/// conversion; a select of a hole and a comparison is a `bool`, so
/// `(..) != 0` folds; a `match` on integer literals gets a `_ => todo!()`
/// arm (the other values' arm is lost).
/// 60 → 59 (issue #66): comet compiles. Its token helpers are lifted as
/// written instead of rebuilt from templates that dropped their checks; a
/// helper of only trap guards (`check_nonnegative_amount`) keeps them; a
/// returned map element of another proven type is a hole.
/// 59 → 83 (issue #243, an honest unmask, approved): a `panic!()` still
/// followed by a write, event or contract call after the optimizer drops
/// the SDK's own traps lost its condition, and the condition is a hole
/// (`if todo!() { panic!() }`) instead of the code after it being cut.
/// The code that comes back was never checked by rustc: blend pools 3 → 11
/// each, aqua-rewards 20 → 25, reflectors 2 → 3 each, blend-backstop
/// 11 → 12. Equivalence is unchanged (no new holes reached, 0 divergences).
/// 83 → 92 (issue #239): the Soroswap router compiles (2 → 0), and code the
/// lift dropped comes back. rustc's if/else-rotated `[Val; N]` fill loop is
/// unrolled, so its exit arm, which the one-pass loop model folded away on
/// the counter's entry value, is lifted: reflectors' `REFLECTOR/update`
/// event and price cache write (3 → 8 each: a mixed `vec![timestamp,
/// update]` and reused in-place `push_front` results, never checked by
/// rustc before), aqua-amm's fourth pool `deploy_v2` (15 → 16).
///
/// Unchanged at 92 with 64-byte frames followed (issue #66): aqua-amm and
/// aqua-rewards 1 fewer each; each blend pool 1 more, where
/// `set_emissions_config`'s loop body, cut before, is lifted and its map
/// key reads a field of the wrong value (E0610, never run).
///
/// 88: a local rebound to a field of the struct it held keeps the struct
/// for the values already read from it (issue #66), so that key reads the
/// metadata element: each blend pool 2 fewer.
///
/// 83 (issue #66): a Void test of an `Option<T>` parameter is
/// `is_none()` and past its diverging guard a use is the payload
/// (blend-backstop `add_reward`, 4 fewer; 1 more unmasked in the same
/// function, a `let mut x = todo!()` compared before its type is fixed);
/// a `len()` branch condition is tested nonzero (each blend pool 1 fewer).
///
/// 75 (issue #66): a vector a loop trims in place (`pop_back`) is a `let
/// mut` the loop updates, so reflector's `set_price` no longer re-inlines
/// the pushed cache at every use (each reflector 4 fewer).
///
/// 73 (issue #66): a struct literal beside a value of another type in a
/// `vec!` is a mixed vector, rendered as `Vec<Val>` (reflector's cached
/// `(timestamp, PriceUpdate { .. })`, each reflector 1 fewer).
///
/// 67 (issue #66): a defaulting collection read that is only pushed holes,
/// measured and stored back is a collection of `Val` (reflector's
/// `expiration` list). Both reflector builds compile.
///
/// 66 (issue #66): soroban-domains compiles. Its last error, an offer read
/// nothing could type, stood on a key of the wrong variant; with the keys
/// right, the wrong values it covered are holes.
///
/// 58 (issue #66): code after a contract error whose condition was lost is
/// kept, which brings back far more of aqua's and blend's functions, with
/// errors of their own. A new collection only lost keys or elements go
/// through is typed `Val`, a statement chain of mutations runs call by call,
/// and a parameter of the wrong type under a conversion is a hole (each blend
/// pool 9 -> 5, aqua-rewards 24 -> 21, aqua-amm 15 -> 18: `len` and
/// `get_unchecked` on a `Val` a recovered call returns).
///
/// 33 (issue #66): aqua-rewards compiles (21 -> 0) and aqua-amm is 18 -> 14.
/// Their deadlines are the `u64` getters they are, a storage key the lift
/// lost is a `Val`, and a read is typed by the place it is written in.
///
/// 29 (issue #66): blend's and comet's builds of the SDK's `u64` and `i128`
/// decoders are known, so their getters are read with their defaults, and a
/// getter that also extends its key's lifetime no longer returns for its
/// caller. blend-backstop 9 -> 7, each blend pool 5 -> 3; aqua-amm 14 -> 16,
/// where two functions that stopped at a map they read go on.
///
/// 16 (issue #66): blend-backstop (7) and the two blend pools (3 each)
/// compile. A stored `Option` is one, a list only pushed to is a `Vec`, a
/// slot's map compared to a length is a hole, and an arm that lost its value
/// has one. Only aqua-amm does not compile.
///
/// 0 (issue #66): aqua-amm compiles, and with it every contract of the
/// corpus. A contract that stops compiling fails this gate.
const ERROR_CEILING: u32 = 0;

#[test]
fn corpus_soundness_within_ceiling() {
    if std::env::var("SOROBAN_RET_CORPUS_SOUNDNESS").as_deref() != Ok("1") {
        eprintln!(
            "skipping corpus_soundness: set SOROBAN_RET_CORPUS_SOUNDNESS=1 to run the \
             <={ERROR_CEILING}-hard-error ratchet (compiles soroban-sdk for wasm32v1-none)"
        );
        return;
    }

    let script = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../scripts/check-corpus-soundness.sh"
    );
    let output = Command::new("bash")
        .arg(script)
        .output()
        .expect("failed to spawn scripts/check-corpus-soundness.sh");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    eprintln!("{stdout}\n{stderr}");

    let total = stdout
        .lines()
        .rev()
        .find_map(|l| {
            l.strip_prefix("TOTAL_ERRORS=")
                .and_then(|s| s.trim().parse::<u32>().ok())
        })
        .expect("could not parse TOTAL_ERRORS from check-corpus-soundness.sh output");

    assert!(
        total == ERROR_CEILING,
        "corpus hard-error total {total} exceeds the {ERROR_CEILING} ceiling — a change made \
         decompiled output more wrong; investigate before raising the ceiling"
    );
}
