# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Fixed — a new reward configuration read as always failing (issue #68)

aqua-rewards' `set_rewards_config` refuses a configuration with the
expiry already stored, and one whose expiry is in the past. It read as
failing for every new expiry:

```rust
            if expired_at != /* the stored expiry */ {
                if env.ledger().timestamp() > expired_at {
                    panic_with_error!(&env, RewardsError::PastTimeNotAllowed);
                }
            }
            panic_with_error!(&env, RewardsError::SameRewardsConfig);
```

The bytecode is `if tps != 0 { if expired_at != stored { if now >
expired_at { fail }; ..; br 2 } fail(SameRewardsConfig) } rest`: the arm
with the time check leaves for the end of the sequence the outer `if` is
in. It never reaches the failure after it, and never runs `rest`. That
branch was not followed. The failure is now the arm's guard, and `rest`
the outer `if`'s `else`:

```rust
            if expired_at == /* the stored expiry */ {
                panic_with_error!(&env, RewardsError::SameRewardsConfig);
            }
            if env.ledger().timestamp() > expired_at {
                panic_with_error!(&env, RewardsError::PastTimeNotAllowed);
            }
```

Taken only for an arm of straight-line code with a check of its own
(`if c { trap }`), no call and no other branch, whose last instruction
leaves for the end of the outer `if`'s sequence. An arm that leaves for
anywhere else skips code that would be shown as running, and is left as
it was. An arm without a check that carries a value out is a decode's
small form, and one with a call decodes its result; both are read off
their own shape and are left alone.

One mainnet function changes; no other build of the 2331 swept does.

### Fixed — a stored number lost its type (issue #66)

```rust
// `set(&k, &(n as u64))` of a `u32`, `set(&k, &(n as i128))`: before
env.storage().persistent().set(&k, &n);
env.storage().persistent().set(&k, &0);
// after
env.storage().persistent().set(&k, &(n as u64));
env.storage().persistent().set(&k, &(n as i128));
```

The number in a `Val` has the type its tag says. Where the contract made it
of a number of another type, the cast was dropped: the entry, the returned
value, the event or the field had the other type, or did not compile.

- Every conversion between `u32`, `i32`, `u64`, `i64`, `u128` and `i128`
  parameters is written, also where the SDK's encoding is folded into the
  shifts around it (`opt-level = 3`), which was a hole.
- Arithmetic is cast where the contract widens it: `(a + b) as u64` of two
  `u32`s computed in 32 bits, `a as u64 + b as u64` in 64. With a sign,
  stored without one, it is cast as a whole: `(a as i64 + b as i64) as u64`.
  What can be either is a hole.
- A constant in a struct field, a list or an `i64` entry is the number, with
  its type: a field of `7` was `1798`, and `-7i64` was stored as an `i32`.
- The check that a struct argument's field has its type is no longer a test
  of the field: `if u.e != 4 { panic!() }` refused every other value.
- aqua-rewards has 37 fewer holes, among them the reserves and fees it sets
  to zero, and the Blend contracts have 5 fewer.

### Fixed — an arm that leaves the function was followed by the other (issue #66)

```rust
// `if has(&w) { set(x, 1); n } else { set(w, 2); 7 }` at `opt-level = 3`: before
env.storage().persistent().set(&symbol_short!("w"), &2u32);
env.storage().persistent().set(&symbol_short!("x"), &1u32);
n
// after
if !env.storage().persistent().has(&symbol_short!("w")) {
    env.storage().persistent().set(&symbol_short!("w"), &2u32);
    return 7;
}
env.storage().persistent().set(&symbol_short!("x"), &1u32);
n
```

At `opt-level = 3` the block that checks the arguments is around the first
arm, which returns from inside it, and the other arm comes after that
block. Both ran, and the test was lost.

- A `Result<u32, E>` encoded by the SDK's out-of-line helper keeps its
  status. The function returned `Ok(1)` where the contract fails with its
  error 1.
- A contract error is no longer raised a second time behind the store its
  check guards: `if n > 3 { panic_with_error!(..) } set(..)` always failed.
- What two arms leave for the code after them is the value it is, with its
  type: a constant was written as its encoded word (`var = 4294967300` for
  an index of 1, `25611` for an `i128` of 100), a number stored later as an
  `i32`, and a test kept as a number as a `bool`. One stored as a wider type
  keeps its own and is cast there, and two arms of different types share the
  wider. What a helper's arms write to its caller's memory is a hole, not
  the last arm's.
- A returned `i128` or `u128` constant is the number, not its encoded word.
- `n + 1` keeps its overflow check, `n == u32::MAX`, which read as
  `n == 0`, and the trap at the end of an arm.
- A stored number tested with `==` is compared with the number:
  `== 8589934592` for `== 2`.
- Blend's `set_reserve` checks the queued change is unlocked
  (`InitNotUnlocked`) before it removes it and writes the reserve, as the
  contract does, and adds the reserve to the list only where it is new.

### Fixed — an `if .. else ..` in a build without `wasm-opt` ran both arms (issue #66)

```rust
// `if has(&w) { set(x, 1) } else { set(w, 2) }`: before
if !env.storage().persistent().has(&symbol_short!("w")) {
    env.storage().persistent().set(&symbol_short!("w"), &2u32);
}
env.storage().persistent().set(&symbol_short!("x"), &1u32);
// after
if env.storage().persistent().has(&symbol_short!("w")) {
    env.storage().persistent().set(&symbol_short!("x"), &1u32);
} else {
    env.storage().persistent().set(&symbol_short!("w"), &2u32);
}
```

rustc lays out an `if` with two arms as one block in another, and the
jump from the first arm over the second was read as no jump. The second
arm ran on every path, with no hole. It happened on a stored key, a
stored value, an `i128` or an address, in a function or a helper, in
builds not passed through `wasm-opt`, which writes the `if` itself. The
24 mainnet contracts are all optimized and do not change.

- The same for an error returned ahead of a store: `if a <= 0 { return
  Err(..) }`, `if paused { return Err(..) }` and two `helper(..)?` in a
  row. The function returned the error on success, or never.
- An arm that stores and returns a value keeps its `return`.
- A switch on a number or a flag the function is given is read as its
  tests, `if !f { .. }` where `match f { 0 => .. }` did not compile.
- `match n { 1 => .., 2 => .. }` tests `n == 1`, where `n - 1 == 0` trapped
  for `n` of 0.
- A stored value compared with a number is read with its type, which the
  contract's own check of it proves: `get::<_, u32>(..)`.

### Fixed — a storage key of a two-variant enum was written as the other variant (issue #68)

```rust
// `enum PairKey { Total, ByPair(Pair) }`, `pair(a, b)` puts the two in order: before
env.storage().persistent().set(&PairKey::Total, &v);
// after
if a != b {
    env.storage().persistent().set(
        &PairKey::ByPair(Pair(
            if a > b { b.clone() } else { a.clone() },
            if a > b { a.clone() } else { b.clone() },
        )),
        &v,
    );
}
```

The encoder of an enum with two variants tests the tag against one
constant, where a wider enum has a switch. It was not recognized as an
encoder, and read as plain code its last name was the key whatever the
tag. It is now run on the record like any other encoder. Where the run
proves no key, the key is a hole.

- A helper that puts two values in order with `match a.cmp(&b)` is a
  switch whose arms only store. The arms were read one after another, so
  the last one's order was the result on every path and the error for two
  equal values was gone. The switch is now read as the tests it stands for.
- `if has(&key) { return Err(..) }` ahead of a store was dropped where the
  error is what the skipping path carries out. That path returns it.
- After an `if` on two compared values, a local both arms set holds the one
  its path set, also where it came in as a parameter.

### Added — two tokens a helper puts in order are the storage key they make (issue #68)

```rust
// soroswap-factory, `pair_exists(env, token_a, token_b)`: before, the whole tail
todo!("unknown value")
// after
if token_a == token_b {
    return Err(FactoryError::CreatePairIdenticalTokens);
}
Ok(env
    .storage()
    .persistent()
    .has(&DataKey::PairAddressesByTokens(Pair(
        if token_a >= token_b { token_b.clone() } else { token_a.clone() },
        if token_a >= token_b { token_a.clone() } else { token_b.clone() },
    ))))
```

soroswap stores a pair under its two tokens in order. One helper,
`Pair::new`, compares them, returns an error for two equal tokens, and
otherwise hands back the two in order. Its branches were not read as
branches, so the key was a hole, and `pair_exists` and `get_pair` did
not have the check for equal tokens at all.

- A helper with no loop that compares two of its own arguments, as they
  arrived, keeps its branches. What it returns is then a pick between two
  values on that comparison, and the comparison is written out
  (`token_a == token_b`).
- A key whose variant is declared to hold a tuple struct is written with
  that struct, `PairAddressesByTokens(Pair(..))`.
- An address picked by an `if` expression is a clone, so that the same
  two can be picked from again.
- Where a caller's path for the helper's error is not read, it is a hole
  (`else { return todo!(..) }`), or the error where that is known: with
  the comparison written out, the function would otherwise go on to
  `Ok(())`. A returned pick of an error and a value is written as
  `if c { Err(..) } else { Ok(..) }`.

`create_pair` also extended the lifetime of `DataKey::TotalPairs` where
the contract extends the pair's own record; that key is now the pair's.

soroswap-factory has no storage call with a lost key where it had 7, and
9 holes where it had 25. soroswap-router, which puts two tokens in order
the same way, has 201 holes, from 223. Over the 24 mainnet contracts, 37
of 5044 storage calls have a lost key, down from 44 of 5043.

Run against the original, soroswap-factory matches it in 48.4% of 632
cases, up from 29.4%, with no divergence on any contract.

### Added — an enum argument decoded by a helper of the contract's own is the argument (issue #68)

```rust
// soroban-domains, `update_address(env, key: RecordKeys, address)`: before
if !env.storage().persistent().has::<soroban_sdk::Val>(todo!("unknown value")) {
// after
if !env.storage().persistent().has(&key) {
```

The SDK decodes a union argument where the function uses it. Some builds
keep that decode in one helper, `(out, value)`, that every function with
such an argument calls. Followed like any other call, the helper left
the variant and its payload unknown, and the storage key the function
builds back from them was a hole.

The helper is now proven to be the union's decoder by running it: once
for each variant and each kind of payload, on a value the run knows only
the type of, checking that it writes the variant's index, hands the
payload through unchanged, and writes nothing else for its caller. A proven call leaves the argument's variant
and payload as the argument's own, and the key built back from them
reads as the argument (the existing proof of the union's encoder). The
test of the decoder's failure code is one the SDK's decode of the
argument makes again.

soroban-domains has 6 storage calls with a lost key where it had 18, and
210 holes where it had 246. Over the 24 mainnet contracts, 44 of 5043
storage calls have a lost key, down from 56.

Both reflector builds call such a helper for their `asset` argument, and
their lookups of it in the stored list are now real code (98 holes each,
from 107). Two faults that a hole in the argument had hidden came out
with it, and are fixed here:

- `prices` tests whether the asset is listed as `tag & 1`. The mask of a
  0-or-1 value read as unknown, an unknown test reads as one that always
  passes, and the function went on to trap where the contract returns
  `None`. One of the constants 0 and 1 picked by a test, masked with 1,
  is now itself.
- `expires` and `extend_asset_ttl` load the found index ahead of their
  test for "not listed". The lift names that index `.unwrap()`, and bound
  where it was loaded it trapped before the contract's `AssetMissing`.
  Right before the `if` on whether the index was found, it is now bound
  under that test.

The equivalence gate caught both: 137 cases of one reflector build
failed differently from the contract. With the fixes neither build has
any, and 698 of each build's 1280 cases match where 637 did.

Also here: one of two integer constants picked by a `bool` and used as
an `if`'s test is that `bool`, also under `!`, `&&` and `||`
(`if if found { 1 } else { 0 } {` did not compile), and a vector iterator's `next` that tests for its end with
`>=u` is read at a known index as the other build's is, except over the
function's own argument, where the enum decode in the function's body
reads it.

Over the whole equivalence gate: 0 divergences, and 22221 cases reach a
hole where 22343 did, in the same 233 functions.

Not recovered: reflector's `lastprice` still reads the index with no
test for "not listed" around it, that test lost another way.

### Fixed — a contract error a function raises in one place only was dropped with its check (issue #66)

```rust
// aqua-rewards, `swap`: before
    panic_with_error!(&env, LiquidityPoolValidationError::CannotSwapSameToken);
}
env.storage().instance().extend_ttl(2592000, 3110400);

// after
    panic_with_error!(&env, LiquidityPoolValidationError::CannotSwapSameToken);
}
if todo!("unknown value") {
    panic_with_error!(&env, LiquidityPoolError::PoolSwapKilled);
}
env.storage().instance().extend_ttl(2592000, 3110400);
```

A `panic_with_error!` standing alone in a function's own statement list,
with live code after it, is dropped as a stray: where the lift wrote a
check elsewhere, its failing exit can be left behind a second time. But
where the function raises that error nowhere else, the stray is the only
trace of the check, and dropping it left a function that could no longer
fail with that error at all: the pool's `swap` above went on with swaps
killed.

Such an error is now kept, under a hole for the condition the lift lost.
An error the function also raises elsewhere is dropped as before, and so
is a plain `panic!()`. "Raises" counts every way the function fails with
the error: a `panic_with_error!`, an `Err(E)` it returns, and a storage
read's `.ok_or(E)` or `.unwrap_or_else(|| panic_with_error!(..))`. A
stray whose error code is itself lost is dropped too: it is evidence of
no check. The kept check holds no value, so a read right before it is
still bound to the local that uses it.

Over the 24 mainnet contracts seven change, by 18 checks in all, each
now a hole where there was nothing:

| Contract | Function: error kept |
| --- | --- |
| aqua-rewards | `deposit`: `PoolDepositKilled`; `swap`, `swap_strict_receive`: `PoolSwapKilled` |
| aqua-amm | `pool_gauge_schedule_reward`: `RewardDurationTooShort`; `swap_chained`: `PathIsEmpty` |
| blend-backstop | `__constructor`: `BadRequest` |
| blend-fixed-pool, blend-yieldblox-pool (each) | `accept_admin`, `queue_set_reserve`: `BadRequest`; `set_reserve`: `InitNotUnlocked`; `get_reserve`, `gulp`: `InternalError` |
| reflector (both builds) | `set_price`: `AssetLimitExceeded` |

Not changed: a stray error the function raises elsewhere too may still
be a second check of its own, and a plain `panic!()` may be the
contract's check or a conversion the SDK writes again. Neither can be
told apart here.

### Fixed — a slot only the `else` arm of an `if` stored to read as that arm's value on both paths (issue #305)

```rust
// the contract stores 7 where `c` holds, 5 where not
env.storage().persistent().set(&14, &5);
```

A slot only the then arm stored to was already marked at the join, and a
read after the `if` that still saw the arm's value was a hole. A slot
only the `else` arm stored to was left as that arm left it, for every
path. It is now marked the same way where the then arm falls through.
Where the then arm ends the call, on its own or on both paths of an `if`
inside it, only the else path reaches the read and the value stands; where the `else` arm ends the call, the read is a
hole, since the then path never made that value.

One case is left as it was: an `if` that yields a value. An encoder
leaves a status as the `if`'s value and writes its payload to a slot on
the `else` path, and the payload is read where the status says it is
there. Marking those slots turned the stored value into a hole in 18 of
the test builds (`set(&k, &a)` for a `u128` or `i128` argument). A read
of such a slot with no test of the status still sees the else arm's
value.

No output changes: the 24 mainnet contracts and the 2331 test builds
decompile as before. The case was found on a hand-written module.

### Fixed — a slot a helper wrote in one arm of an `if` read as the other arm's value (issue #303)

A helper that is given the address of a slot in its caller's stack frame
stores to that slot. With the helper called in one arm of an `if` and a
store to the same slot in the other, the code after the `if` read the
other arm's value on both paths, with no hole to mark it:

```rust
// the contract stores the ledger sequence where `c` holds, 5 where not
env.storage().persistent().set(&14, &5);
```

The join after an `if` reads what each arm wrote from a log, and counts
only the stores made at its own call depth, so that a helper's stores to
its own frame are not taken for the arm's. A store through a pointer
into the caller's frame was left out with them. After a followed call,
each slot of a frame the caller already had that the call wrote is now
logged for the caller as well. The join then sees it:

- with a store in the other arm, the slot is `if c { .. } else { .. }`
  of the two values;
- where the slot held a value before the `if` and only the helper's arm
  wrote it, the read after the `if` is a hole, as for a store of the
  arm's own. It read as the helper's value on both paths;
- where the slot held nothing before the `if`, the read is kept. The
  other path has no value of its own there: a getter fills a struct
  where the entry exists, and the read is past the other path's trap.
  Without this, two right reads in fxdao-liquidity-locking-pool would
  have become holes.

The same holds for a loop: a slot a helper writes in the body holds one
pass's value after it.

Two things keep a helper's write in step with a store of the arm's own.
A store the arm makes itself after the helper's is the arm's: the read
after the `if` is a hole, as without the call. And a helper's write
clears the mark an earlier `if` or loop left on the slot, as a store
does, where the helper has no branch in it and so writes on every call,
and loads nothing from memory, so what it stores is no one path's value;
a helper that stores under a test of its own, or stores back what it
read from the slot, leaves the mark.

Over the 24 mainnet contracts one changes. In soroswap's `swap` loops
the pair address passed to two calls was
`env.deployer().with_address(factory, sha256(<two holes>)).deployed_address()`,
a value one arm's helper left over an earlier one, and is now a hole. Its
count of holes goes 206 → 204, since the address held two itself. No
wrong value of this kind was seen in a mainnet contract; the case was
found on a hand-written module in review.

### Fixed — a read six calls deep lost its key, and the `extend_ttl` before it was missing (issue #68)

Each Blend pool reads a reserve as `extend_ttl(&key, ..); get(&key)`. In
the loop over a request's reserves that read is six calls deep, one past
how deep calls are followed, and it came out as

```rust
                    env.storage()
                        .persistent()
                        .get::<soroban_sdk::Val, Val>(todo!("unknown value"))
                        .unwrap();
```

The `extend_ttl` is two small helpers that only hand the key's address
on. The first was the call not followed: its effect was missing from the
output, and since it was given the address of the key's record, the
record counted as overwritten and the read after it had no key. The read
is now

```rust
                    env.storage().persistent().extend_ttl(
                        &PoolDataKey::ResConfig(todo!("unknown value")),
                        777600,
                        794880,
                    );
                    env.storage()
                        .persistent()
                        .get::<_, Val>(&PoolDataKey::ResConfig(todo!("unknown value")))
                        .unwrap();
```

A helper that only hands its arguments on is followed up to two calls
past the limit. It returns nothing, has no control flow, writes no
local, and touches neither memory nor a global: all it does is in the
calls it makes, with its arguments, constants and a `u32` packed as a
`Val`. What it calls is judged as any call at that depth is.

One that returns a value is left unfollowed. Followed, it gave a wrong
value in a build where nothing of the SDK is inlined: a function that
stores its `i128` argument came out as `set(&f, &sequence)`, the result
of the call before the store. The new fixture `test_deep_store` holds
that value to a hole.

A followed helper is walked in a context of its own, which shares the
frame but not the variables the caller's loops carry frame slots in. A
slot the helper stored to, or that a call inside it left unknown, kept
its variable's value from before the call: a sum a loop carried was
stored after a helper had overwritten it. After any followed call such a
variable is now assigned a hole, and the caller drops its loop-indexed
entries of a frame a call inside the helper left unknown. Only the
caller's own view is touched: what the helper stored after such a call
is still the slot's value. That unknown is also logged as a write of the
caller's, so the join after an `if` sees it: with the helper called in
one arm and a store to the same slot in the other, the slot read as the
other arm's value on both paths. A slot the calling arm's own loop
carries is logged too: its variable is that arm's alone. One pair is
left alone: the capacity and pointer of a proven `RawVec` populate loop,
which its grow helper writes and the proof answers for. The stale value
was already there for helpers within the depth limit; following helpers
past it reached calls that were holes before (PR #302 review). The
output of the 24 mainnet contracts does not change.

Storage calls with no key at all, over the 24 mainnet contracts: 102 →
56. Each Blend pool 25 → 2: its 23 keyless reads and tests are gone, and
the two left are `extend_ttl` calls that were not in the output before.
Calls that were missing and are now written: 33 `extend_ttl` in each
Blend pool; in aqua-rewards 54 `extend_ttl` and 13 writes of the working
supply where it is not stored yet. Holes: each Blend pool 1493 → 1529,
aqua-rewards 2371 → 2447, nearly all of them the unknown parts of keys
in the calls now written. All 24 still compile.

### Fixed — a storage key whose payload is a struct was a hole (issue #68)

Blend's pool keys an auction by a struct, and its backstop keys a user's
balance by one. Every such key was lost:

```rust
        if !env.storage().temporary().has::<soroban_sdk::Val>(todo!("unknown value")) {
            panic_with_error!(&env, PoolError::BadRequest);
        }
```

It is now the key the contract builds:

```rust
        if !env.storage().temporary().has(&PoolDataKey::Auction(AuctionKey {
            auct_type: auction_type as u32,
            user: user.clone(),
        })) {
            panic_with_error!(&env, PoolError::BadRequest);
        }
```

Storage calls with no key at all, over the 24 mainnet contracts: 224 →
102. blend-backstop 51 → 0, each Blend pool 55 → 25, comet 9 → 0,
fxdao-vault 2 → 0. Holes: blend-backstop 229 → 188, each Blend pool
1510 → 1493, comet 421 → 403, fxdao-vault 14 → 12; aqua-rewards gains 9
(below). All 24 still compile.
Of 2331 other test builds one changes, a copy of blend-backstop.

fxdao-vault read its vault index under the bare symbol `VaultIndex`, a
key the contract never uses. It reads it under
`VaultsDataKeys::VaultIndex(VaultIndexKey { denomination, user })`.

**The cause.** The SDK encodes a struct as a map: the caller stores the
key's variant and the struct's fields in a record, and the encoder calls
`map_new_from_linear_memory` over the field names, which are string
slices in static data, and the values, which it has put in its frame.
The evaluator that runs a key encoder's bytecode knew the call that
builds a `Vec` and not this one, so it gave up on the whole key.

It now follows the call. The names must be valid symbols in strictly
ascending order, as the host requires (it traps otherwise), and the
values must be frame slots the run filled. The names are refused where
the module has a store to their bytes at an address it names as a
constant; a store through a computed address or a bulk memory operation
is not seen (the bytes are the field names of a Rust struct, which Rust
code does not write). The struct is the one declared struct with exactly
those field names.

Where the map cannot be read, or none or two declared structs have the
names, the variant is still proven and its payload is a hole
(`Auction(todo!())`), not the bare variant the lift printed before. A
field whose value is of another kind than the field is declared (a `u64`
the encoder made for a `u32` field, a constant `Val` of another type) is
a hole in the struct. A tuple struct is never matched: the SDK encodes
one as a `Vec`.

A small constant in a key is written as its value: `AmtKey { amt: 7, .. }`
for an `i128` field holding 7, which first came out as the bits of its
`Val`, `1803`. A small constant `Timepoint`, `Duration`, `U256` or `I256`,
for which the output has no literal, is a hole. In a loop, a field that
reads a list's element at a constant index is a hole too: the walk makes
one pass, and `all.get_unchecked(0)` would name the first pass's key for
every pass. An element the lift bound for the loop stays.

**Four wrong or uncompilable results this uncovered, each closed:**

- *A key field shown as half of a token amount.* blend-backstop's
  `claim` walks a list of pools; the walk last saw the slot of the
  loop's pool hold the high half of an `i128`. Half an integer is no
  `Val`, so a key part that is one is a hole. Before this change the
  whole key was a hole there.
- *A struct field given a parameter of another type.* The existing rule
  for an enum payload (a parameter of another declared type was traced
  to the wrong slot, so it is a hole) now covers a field of a declared
  struct.
- *A pair pushed onto a list of pairs.* With every persistent write in
  blend-backstop keyed, the list `drop` reads is typed by its write,
  `Vec<(Address, i128)>`, and the `vec![..]` of two parts pushed onto it
  no longer compiled. The SDK encodes a tuple as the `Vec` of its parts:
  a list of as many parts as the tuple has, pushed onto a typed list of
  tuples, is written as the tuple.
- *A read that trapped where the contract answers 0.* comet's token
  reads an allowance as `if !has(k) { 0 } else { get(k) }`. The lift
  drops an `if` it keeps nothing of and reads the arm's branch out as a
  no-op, so the read after it ran for a missing key too, as
  `get(k).unwrap()`. While the key was a hole, the hole stopped the
  function first. With the key recovered, `allowance` trapped for an
  owner who never approved anyone, where the contract answers 0: 373
  cases of the equivalence gate, in `allowance`, `burn_from` and
  `transfer_from`. Such an `if` on whether a key is stored, whose arm
  for a missing key branches past the code after it, now leaves a hole
  for that arm in front of a read of the key that traps without it:

  ```rust
          if !env.storage().temporary().has(&DataKeyToken::Allowance(AllowanceDataKey {
              from: from.clone(),
              spender: spender.clone(),
          })) {
              return todo!("unknown value");
          }
  ```

  The gate is back to no divergence; those cases stop at the hole.
  aqua-rewards reads a user's reward data the same way, and 9 of its
  reads get the hole. A test that branches to a trap is another shape
  (band's admin check, `if !has(Admin) { trap }`): its read keeps its
  `unwrap` and gets no hole. Nor does a read the output already has as
  an `Option` (aqua-rewards' boost token).

Not recovered: 25 reads in each Blend pool, where the walk does not know
which variant the key record holds, and a struct field that is itself a
struct (a hole in the struct). Not detected: a field's value is what the
walk holds for the record's slot, as for every other key payload, so a
stale value of the field's own type would be printed (the loop rule
above covers a struct's fields only; a plain payload in a loop is as
before). An `if` the lift
drops is given a hole only in the one shape above: a test of anything
other than a stored key, or an arm for a present key that leaves, is
dropped as before.

### Fixed — a reward page written and read under a hole, five calls deep (issue #68)

aqua-rewards writes a page of its reward history from a helper five
calls below the entry point, in a loop of its caller. The page's key was
lost there, in 30 writes and 16 reads:

```rust
            env.storage().persistent().set::<soroban_sdk::Val, _>(todo!("unknown value"), &var_1048658);
```

Each is now under the key the contract builds, with holes for the two
integers the lift does not recover:

```rust
            env.storage().persistent().set(
                &vec![&env, Symbol::new(&env, "RewardInvDataV2"), todo!("unknown value"), todo!("unknown value")],
                &var_1048658,
            );
```

Storage calls with no key at all in aqua-rewards: 47 → 1. Its holes go
from 2247 to 2340, since each key found is written around two.

Three causes, in the lift:

**A helper past the depth limit was a call the lift did not follow.**
Calls are followed five deep. The helper stores the key's variant in its
frame and copies the key with the enum's `Clone`; at that depth the copy
was not followed, and a call that is not followed leaves every frame it
is handed unknown. A helper that only copies (loads, stores, address
arithmetic, a switch; no call, no loop) is now followed past the limit:
its walk ends in it. A helper that computes is not: a 128-bit multiply
calls nothing either, and following it made Blend's pools worse.

**A switch in a loop was walked arm after arm.** The copy switches on
the variant. In a loop, or in a helper inlined from one, a constant
selector is not trusted: it may be the first pass's, and so may any
address or branch the walk settled on one. It is now where the code
itself proves it, on every pass:

- the caller stores a literal through a local, then stores only other
  fields through the same local, pushes the call's arguments (the
  local, a constant, or a local plus a constant), and calls;
- nothing else stands between that store and the call: no branch, no
  call, no store through another address, no write to the local;
- the callee opens with the switch, on the word it loads at that
  address, before anything else runs.

The proof is read from the functions' own instructions, not from the
copy the walk lifts (which is specialized to the constants passed in),
and a function is trusted only if every call of it in the caller is
proven. What the walk knows of the frame is not asked.

**A word copied whole was logged at eight bytes.** The copy moves the
variant and the field packed next to it as one word. The log of stores
the key evaluator reads then held the low slot at the word's width, and
took the inner slot's store for one that overwrote it.

And in the output, where the keys now arrive:

- **A variable that holds a key and then the value read under it is read
  as the key while it holds it.** The contract asks its page cache with
  the key in a local and writes the page found into the same local. The
  lift binds the key and, where an `if` gives the local another value,
  binds the name again for the arms to assign; each pass counting the
  first binding's readers stopped at the second, which was left reading
  itself. Where the key is one that cannot change (symbols, holes,
  literals, parameters), its reads are written as the key, and the
  variable starts as a hole.
- **An element read assigned to a name nothing reads is a statement that
  still traps.** `v = map.get(key)` traps where the element is missing;
  discarded, it is written `map.get_unchecked(key);`. Only of a new
  collection or a parameter: the name may be all that types any other.
  A name read as an `Option` elsewhere keeps its assignment.
- **A map bound with its first entry** (`Map::new(&env).set(key, page)`)
  has the key type its later entries have, and a map keyed only by keys
  written as a `Val` holds `Val`s where nothing reads an element.

### Fixed — the CLI's work runs on 8 MiB of stack on every platform

The lifter recurses as deep as a contract's blocks nest and its calls are
followed. The main thread has 8 MiB of stack on Linux and macOS and 1 MiB
on Windows, where a debug build of `soroban-ret --info` overflowed on the
`test_udt` fixture. The same build needs more than 900 KiB on Linux
before this change too. The work now runs on a thread with 8 MiB.

### Fixed — a storage key whose variant is known and whose integers are not read as nothing, or as the value stored under it (issue #68)

aqua-rewards keeps its reward history in pages under
`RewardInvDataV2(pow, page)`. A page is looked up in a cache, then
tested, read, extended and written back under that key. The two integers
come out of loops the lift loses. The key was lost with them, and one of
its reads was keyed by the page found in the cache:

```rust
        if env.storage().persistent().has::<soroban_sdk::Val>(todo!("unknown value")) {
            env.storage().persistent().get::<_, Val>(&var_1048694).unwrap();
            env.storage().persistent().extend_ttl::<soroban_sdk::Val>(todo!("unknown value"), ..);
```

It is now the key the contract builds, with holes for the two integers:

```rust
        if env.storage().persistent().has(&vec![
            &env,
            Symbol::new(&env, "RewardInvDataV2"),
            todo!("unknown value"),
            todo!("unknown value"),
        ]) {
            env.storage().persistent().get::<_, Val>(&vec![&env, Symbol::new(&env, "RewardInvDataV2"), ..]).unwrap();
            env.storage().persistent().extend_ttl(&vec![&env, Symbol::new(&env, "RewardInvDataV2"), ..], ..);
```

Two causes.

**The key evaluator gave up on a key with an unknown integer.** It runs
the contract's key constructor on what the caller wrote to the key's
frame. The variant is the frame's first word, a constant; an integer
field it could not trace made the whole key unknown. The variant does
not depend on the integer: the key is now built around a hole.

**A local an `if` had merged kept its merged value.** The helper holds
the page from the cache and, later, the key in one local. Once an
`if`/`else` joins a local, later writes to it are taken only from a host
call that has just run; any other write was skipped, so the local went
on reading as the merged variable. Two more writes are now taken:

- a named storage key, which is no call: the evaluator built it from the
  variant's name and the caller's values, and reading the local again
  writes the same key. Only a key every part of which is a constant, a
  hole or a parameter: one that names a variable or reads something may
  be another key by the time the local is read, and leaves the local
  unknown;
- the lost result of a call that has just run, which leaves the local
  unknown. This is what turns the read keyed by the cached page into a
  read under a hole where the key is not recovered.

Not for a local a `br_table` merged (the code after it is walked arm
after arm, and the value written last is the last arm's), nor for one a
loop carries.

Three follow-ups keep the output compiling and say no more than is
known:

- A read assigned to a name nothing reads afterwards is the read alone.
  With the key named, the page read inside the `if` is assigned to the
  merged variable and never used; the assignment gave it a type the read
  does not have. The pass that drops dead assignments now follows a name
  through loops (the rest of the pass, the next pass up to its first
  assignment, the code after the loop, `break` and `continue`), and an
  assignment ends the life of the value above it. Only for a storage
  read, or an element read under a hole key.
- A key list that keys a collection (the cache is a `Map` of pages by
  key) is one `Val` there: `IntoVal::<_, Val>::into_val(&vec![..], &env)`.
  Where the same collection is also asked for another kind of key (in
  `get_rewards_info` the lift takes the cache and the function's
  `Map<Symbol, i128>` result for one variable), which key it was asked
  for is not known: a hole. A list of symbols alone is a key only next
  to a key with a payload, and a collection whose type is declared (a
  parameter, or the one the function returns) is left as it is.
- A map only asked whether a key is there, whose element reads are
  statements, is a `Map<Val, Val>`. Not one read where the function
  ends, which may be the value it returns.

Measured on the 24 mainnet contracts, three change:

- aqua-rewards: storage calls with no key at all 160 → 47, reads keyed
  by a variable that holds something else 83 → 0. `RewardInvDataV2` is
  named at 252 places and `RewardInvData` at 46 (0 and 0 before). The 47
  left are 30 writes, 16 page reads and one instance read, in loops
  where the constructor's variant switch is walked arm after arm.
  `todo!("unknown value")` rises 1921 → 2247: a key that was one hole is
  a name around two.
- blend-fixed-pool and blend-yieldblox-pool: `PoolDataKey::EmisData(..)`
  named at 18 places each around the reserve index, and the value read
  under it is named `emis_data`.

All three compile as before. No other build in the 2,331-build sweep
changes.

### Fixed — a value read by the `let` that takes its name again was a hole (issue #68)

aqua-rewards' reward getters read the reward config's expiry and clamp
it to the current time. The read was lost, and the test with it:

```rust
        let mut var_1048699 = todo!("unknown value");
        if todo!("unknown value") {
            var_1048699 = todo!("unknown value");
```

now reads

```rust
        let mut expired_at = pool_reward_config.expired_at;
        if env.ledger().timestamp() < expired_at {
            expired_at = todo!("unknown value");
```

The walk binds a wasm local each time it is set, so a local set from its
own value gives `let v = a; let v = f(v);`. The optimizer counted a
binding's uses up to the next `let` of its name, and the read in that
`let`'s own value was not among them: the first binding was dropped as
unread, and the read was written as a hole (issue #80: left in place it
named whatever else took the local's name).

The read is counted now. Where it is the binding's only use, the `let`
always makes it (it is not in one arm of a select), and the value is the
same there as where it was bound (nothing it reads is assigned or stored
in between, and it makes no call), the value goes into the read. It is
still a hole everywhere else: where the first value is a hole or a call
on one, where the value cannot move, and where a nested scope binds or
assigns the name between the two. The first binding is never kept for
the second to read: the passes that follow do not allow for two live
bindings of one name.

fxdao-oracle's `price` counts the request it serves: it stores the
caller's quota with `current: <the stored quota's current> + 1`, a hole
before.

Two things this showed at a function's end, both now followed by
`todo!("decompiled return value")` in a function that returns a value:
a binding (phoenix's `simulate_swap` ends in the `symbol` call it
binds), and a collection's mutator on a variable, which gives `()` in
the SDK (`v.push_back(x)`).

Four mainnet contracts change (aqua-rewards, fxdao-oracle, phoenix-amm,
lightecho), none for the worse; no other build of the 2331 swept does.

### Fixed — a loop that leaves for the code at the function's end read as running on into a failure (issue #68)

aqua-rewards' `apply_upgrade` upgrades the token and every reward gauge,
publishes an `apply_upgrade` event with the two new code hashes and
returns them. It read as upgrading the gauges and then failing, with no
event and no result:

```rust
                        while !todo!("unknown value") {
                            env.invoke_contract::<soroban_sdk::Val>(..);
                        }
                        reward_gauges_map.values();
                    }
                    panic_with_error!(&env, StorageError::ValueNotInitialized);
```

The function body is `block A { ..; unreachable } TAIL`: the event and
the `return` are TAIL, at the function's end, and the loop over the
gauges leaves by a branch to A from seven levels down. The walk does not
follow such a branch: it read the loop, then what follows the loop's own
`if`, which is another path's failure.

The loop now gets a block of its own for that branch, with a copy of
TAIL and a `return` after it, which is the same code:

```text
..; loop { ..; br_if A; ..; br 0 }; unreachable
..; block { loop { ..; br_if 0'; ..; br 0 }; unreachable }; TAIL; return
```

```rust
                        while !todo!("unknown value") {
                            env.invoke_contract::<soroban_sdk::Val>(..);
                        }
                        env.events().publish(
                            (Symbol::new(&env, "apply_upgrade"),),
                            vec![&env, /* FutureWASM */, /* TokenFutureWASM */],
                        );
                        return (/* FutureWASM */, /* TokenFutureWASM */);
                    }
                    panic_with_error!(&env, StorageError::ValueNotInitialized);
```

The copy sits in a block that says it ends the function, and the walk
writes its `return` wherever that block is: a bare `return` gets a
statement only at the end of some arms, and in a `block` another branch
skips the success path would have run on into the code after it.

Only in a function that returns a value, and only where it is exact for
the walk: the loop cannot fall through, is not inside another loop, is
the last thing in its sequence, and has no other way out than the branch
to A (the walk may read another as the loop's end); TAIL has
no trap, no `return` and no branch out of itself (comet's `init` leaves
its loop for a TAIL that is only a trap: a failure, left as it was); and
TAIL reads no local the loop writes, because the walk may read a loop's
body once and a local as it stood before the loop (measured without
this: aqua-rewards' `gauges_get_reward_info` returned the map its loop
fills as an empty one). A fill loop in the copy is unrolled only from a
counter nothing before TAIL has written. Where no branch to A is left,
TAIL at the function's end is dead and is dropped. A `return` of a tuple nested in
an arm is now written as a tuple, as the one at a function's end is.

**What changed in the output**

- **aqua-rewards** `apply_upgrade`: as above. No other mainnet function,
  no fixture and no test build changes.
- Equivalence gate: 0 divergences, and the same counts as before
  (22350 cases reach a hole, in 229 functions): an earlier hole stops
  `apply_upgrade` in every case the gate runs. Restoration: 87.3%, as
  before.

**Still wrong.** The loop over the gauges keeps its holes (its test, the
gauge it calls, the argument), and the event's data and the returned
pair are written as reads of the two stored hashes, not as the values
read earlier. A loop that leaves for the function's end from inside
another loop, or whose last code reads a local it writes, is read as
before.

### Fixed — a function ran on into a failure when its `return` ends a block inside an `if` (issue #68)

reflector's `extend_asset_ttl` burns the sponsor's fee, stores the
asset's new expiration and returns it. It read as storing the expiration
and then failing:

```rust
                env.storage()
                    .instance()
                    .set(&String::from_str(&env, "expiration"), &var_1048595);
            }
            panic_with_error!(&env, Error::AssetMissing);
```

The arm of that `if` ends `..; block { ..; return } unreachable`: the
function's `return` is the last instruction of a block, and every other
way out of the block is the trap after it. An arm's `return` was written
only where it is the arm's own last instruction, so this one had no
statement, and the paths that reach it ran on into what follows the
`if`. It is written now, under the conditions of an arm's own `return`:
every branch out of the arm goes to a label that only traps, and the
function returns a value. That value is a hole, with one exception:
where the arm's last statement is a host call and the `return` takes
its result, the call is returned (`return get(b)` stays the read it
was).

Where the block's own test was read, its `return` is written under
that test already (`if b == 6 { return 10; }`). What reaches the arm's
end then is the trap after the block, and it is written as `panic!()`,
when the arm holds no other `return` and calls no function of the
module. With another `return` in the arm, such an arm is left as it
was.

```rust
                    .set(&String::from_str(&env, "expiration"), &var_1048595);
                return todo!("unknown value");
            }
            panic_with_error!(&env, Error::AssetMissing);
```

**What changed in the output**

- **reflector** (both builds) `extend_asset_ttl`: as above.
- **aqua-rewards** `claim` returns after its last read instead of
  failing with `ClaimKilled`.
- No fixture and no test build changes.
- Over the corpus: `todo!("unknown value")` 6943 → 6946, the three
  `return`s. Restoration: 87.3%, as before.
- Equivalence gate: 0 divergences, and the same counts as before
  (22350 cases reach a hole, in 229 functions): an earlier hole stops
  these three functions in every case the gate runs.

**Still wrong.** The value these functions return is a hole.
aqua-rewards' `apply_upgrade` still runs on into
`ValueNotInitialized`: its `return` is lost another way. A function
whose success is `()` and whose arm has this shape still runs on into
the code after the `if`.

### Fixed — a function ran on into an unrelated failure after its own `return`, and a queue was popped off a list just made (issue #68)

ybx-claim's `claim` transfers the tokens, publishes `dist_claim`, and
returns. It read as doing all that and then failing:

```rust
            env.events().publish(.., var_3);
        }
        panic_with_error!(&env, ContractError::AlreadyClaimedError)
    }
```

The walk has no statement for a `return` at the function's own level:
it reads the result off the stack at the function's end. An arm of an
`if` that ends in `return` never gets there, so the arm is given an
explicit `return` with the value on its stack. That was declined
whenever a branch leaves the arm untraced, because the paths that left
may not have run the code that made the value. Declining left no
statement at all, and the paths that do reach the arm's end ran on into
whatever follows the `if`. The `return` is now written, with a hole for
the value, where every branch out of the arm goes to a label that only
traps. An arm with a branch to code that runs and goes on keeps none, as
before: the lift reads that path as reaching the arm's end, and a
`return` there would hide the code it really runs. Nor does a function
whose success is `()`, which has no value to lose:

```rust
            env.events().publish(.., var_3);
            return todo!("unknown value");
        }
        panic_with_error!(&env, ContractError::AlreadyClaimedError)
    }
```

**A read guessed from a function's name is gone.** A stage wrote a
function whose body was nothing but a hole as a storage read, when the
function's name contained the name of a key variant taking its one
parameter: `is_relayer(address)` as
`env.storage().persistent().get(&DataKey::Relayer(address)).unwrap()`.
band's `is_relayer` tests its instance storage with `has`, and traps
when there is no admin. The stage fired on none of the 24 mainnet
contracts, the 97 fixtures or the 2234 test builds, and would have fired
on band with the change above. A body left with only `return todo!()`
is now rebuilt with the reads the optimizer dropped as orphans, as an
emptied body already was, so band's `is_relayer` is unchanged.

**An empty collection made on one path is not the value at the join.**
Blend backstop reads a user's balance with a default: no shares and an
empty withdrawal queue. In the bytecode the stored balance's path
branches past the default (`block { if has { ..decode..; br 1 } q4w =
vec_new() }`), and the walk, which reads both in a row, took the new
vector for the queue. `dequeue_withdrawal` read:

```rust
let mut vec = Vec::<Val>::new(&env);
..
vec.last();
..
vec.pop_back();
```

where the contract pops the user's stored queue. At the end of a block,
a local the walk holds as a constant, which a branch out of the block
carried with another value, was already unknown; a collection made
empty now counts as such a constant. The three calls are holes.

**What changed in the output**

- **ybx-claim** `claim`: `return todo!(..)` after its event, as above.
- **comet**: `swap_exact_amount_in`, `swap_exact_amount_out`,
  `dep_tokn_amt_in_get_lp_tokns_out` and
  `dep_lp_tokn_amt_out_get_tokn_in` return after their last store
  instead of failing with `ErrFreezeOnlyWithdrawals`;
  `wdr_tokn_amt_in_get_lp_tokns_out` and
  `wdr_tokn_amt_out_get_lp_tokns_in` instead of `ErrNotBound`.
- **blend-backstop** `queue_withdrawal` returns after its event instead
  of failing with `BalanceError`; `dequeue_withdrawal` no longer makes
  a vector to pop.
- soroban-sdk 30.1.0 fixture `test_encode_shapes`, `sum_authed`: the
  two `require_auth` calls and the `TooBig` check stand at the
  function's level, where the whole body was under `if todo!(..)`. The
  parameters' joined type checks fold away now that the arm's `return`
  is a statement.
- Functions that end in a loop or a call end in
  `todo!("unknown value")` where codegen wrote
  `todo!("decompiled return value")` (band `get_ref_data` and
  `get_reference_data`, aqua-amm `get_total_liquidity`, each Blend pool's
  `gulp`).
- Over the corpus: `todo!("unknown value")` 6929 → 6943, nine of them the
  new `return`s.
- Restoration over the corpus: 87.3%, as before.
- Equivalence gate: 0 divergences, as before. Cases that reach a hole:
  22602 → 22350, in 229 functions as before; the case ceiling is lowered
  to that. All of it is `sum_authed`, whose contract goes from 48.4% of
  its 744 cases matching to 82.3%: a call that fails with `TooBig` now
  matches.

**Still wrong.** reflector's `extend_asset_ttl` and aqua-rewards'
`apply_upgrade` still run on into the failure after their recovered
code; their `return` is lost another way. The functions that now end in
`return todo!(..)` return a hole where the contract returns a value.

### Fixed — code after an array fill that ends in a trap was dropped, and a deployment was printed once per reader (issue #68)

Blend's pool factory `deploy` deploys a pool, records its address and
publishes it. The decompiled function made no deployment, wrote nothing
and published nothing, with no marker where that code had been. It now
reads

```rust
let deployed = env
    .deployer()
    .with_address(
        env.current_contract_address(),
        env.crypto().keccak256(todo!("unknown value")),
    )
    .deploy_v2(
        {
            let typed_hole: BytesN<32> = todo!("unknown value");
            typed_hole
        },
        vec![
            &env,
            IntoVal::<_, Val>::into_val(&(admin), &env),
            IntoVal::<_, Val>::into_val(&(name), &env),
            IntoVal::<_, Val>::into_val(&(oracle), &env),
            IntoVal::<_, Val>::into_val(&(backstop_take_rate), &env),
            IntoVal::<_, Val>::into_val(&(max_positions), &env),
            todo!("unknown value"),
            todo!("unknown value"),
            todo!("unknown value"),
        ],
    );
env.storage().persistent().set::<_, soroban_sdk::Val>(
    &PoolFactoryDataKey::Contracts(deployed.clone()),
    todo!("unknown value"),
);
env.storage().persistent().extend_ttl(
    &vec![&env, todo!("unknown value"), deployed.clone()],
    1728000,
    2073600,
);
env.events().publish(
    Vec::<Val>::from_array(&env, [todo!("unknown value")]),
    deployed.clone(),
);
return deployed;
```

rustc compiles `[CONST; N]` to a loop whose exit arm holds the rest of
the function, and `unroll_fill_loops` rewrites that loop as its stores
followed by the rest. One form of the loop ends in a trap after its
`if`, reached where the rest falls off its arm. The pass did not know
that form: the loop stayed, the walk does not follow a loop it cannot
count, and everything in the exit arm went with it. The loop is now
unrolled, and the rest stands where it was. Where the rest can fall off
its end, the trap stays after it. Where it always leaves, by the
function's `return` or by a branch out, the trap is dead and is
dropped: the walk reads an arm that ends in a trap as never reaching
what follows it, and what the rest had put in its locals was lost there
(aqua's `init_standard_pool` returned its payment token as the address
of the pool it had just deployed).

A second fault showed in the recovered code. A deployment's result was
kept as the call's expression, so each place that read the new address
printed the call again: two deployments in aqua-rewards' `initialize`
and `initialize_all` before this change, and three in the pool
factory's recovered code.
A deployment is now bound where it is made (`let deployed = ..`), and
its readers read the binding. A reader that takes the address by value
(a key's payload, a list's item, an event's data) moves it, so every
such reader but the last read of all takes a copy.

The recovered code had values the output could not type, which are now
written as what they are:

- constructor arguments are each the `Val` the host reads, whatever
  their types;
- an event's topics that start as `vec![&env, name]` and have other
  values pushed are a list of `Val`s (aqua-rewards' `deposit` and
  `withdraw` push the pool's two token addresses);
- an assignment of a variable, a constant or a field to a name nothing
  reads afterwards is dropped (a wasm local reused for a string and an
  address joined the two in one untyped assignment). Where it was the
  last statement of a function that returns a value, a hole stands in
  its place, so the statement before it does not read as the value
  returned; a name declared with no value (`let mut x;`) keeps its
  assignments, which give it its type;
- a list of nothing but holes that a function returns is one hole; a
  list that only has holes written or pushed into it, and is stored or
  published, is a list of `Val`s; a read passed to a contract call is a
  `Val`;
- an authorization entry whose invocation is lost is a hole;
- a digest bound to a name is written as the bytes it holds
  (`name.to_bytes()`) where it keys a map or is returned as a declared
  `BytesN<32>`, as a digest written in place already was.

A copy loop that takes its source address by a subtraction
(`frame - (-64)`, which is how wasm-opt writes `frame + 64`) is read as
one: aqua-rewards' `set_rewards_state` copies its event's topics from
there.

Two values in aqua-rewards' recovered code were wrong, not merely
untyped, and are holes now: `gauge_schedule_reward` published a
contract call's `Address` result as its event's topics, and
`gauges_get_reward_info`, which returns a map of maps, stored a map
into itself. The topics vector and the outer map the contract built
are lost.

Measured on the 24 mainnet contracts (14 change; of the 97 fixtures the
two large real contracts `aquarius` and `blend` change, and no output of
the 2234 test builds does):

- **blend-pool-factory** `deploy`: the deployment, the record of the
  pool's address, its lifetime extension, the event and the address
  returned, as above.
- **reflector** (both builds) `extend_asset_ttl`: the `burn` call on the
  fee token and the write of the `expiration` list.
- **soroswap router** and **phoenix**: a `swap` call on the pair or
  pool. **aqua-amm** `estimate_swap` makes its call to the pool, and
  `distribute_outstanding_reward` its `transfer_from`.
  `init_standard_pool` calls the new pool's `initialize_all`, records
  the pool, publishes `add_pool` and returns
  `(hash_13.to_bytes(), deployed)`.
- **aqua-rewards**: `set_rewards_state` and aqua-amm's
  `pool_gauge_switch_token` publish their events once, with their
  topics, where each stood in a `loop` on a hole. `commit_upgrade` ends
  in `return;` after its event, and `gauge_schedule_reward` fails with
  `Unauthorized` in its `else` only.
- **ybx-claim**: a `loop` around its `dist_claim` event, which the
  contract does not have, is gone.
- Over the corpus: contract calls 270 → 311, events 143 → 157, storage
  writes 841 → 890. `todo!("unknown value")` 6426 → 6929: the recovered
  code has unknown values in it, where before there was no code and no
  marker. All 24 contracts compile, as before.
- Restoration over the corpus: 87.1% → 87.3%.
- Equivalence gate: 0 divergences, as before. Matched cases that
  publish an event: 344 → 368, in 16 → 17 functions; that write to the
  ledger: 4081 → 4105, in 85 → 86 functions; that record an
  authorization: 521 → 545, in 41 → 42 functions.
- Cases that reach a hole: 22478 → 22602, in 230 → 229 functions; the
  case ceiling is raised and the function ceiling lowered to those.
  aqua-amm has fewer (87.2% → 88.4% of its cases match):
  `pool_gauge_switch_token` publishes its event with no loop on a hole
  around it, and `swap_chained` no longer declares a hole at its start.
  aqua-rewards has more (88.9% → 86.0%): its recovered code has unknown
  values, and a case that runs into one is counted here where it matched
  before.

**Still wrong.** Where the recovered code ends in the function's
`return` and code before it branches out of the same arm, the `return`
is not written, and the output runs on into what follows the `if`.
ybx-claim's `claim` transfers the tokens, publishes `dist_claim` and
then reads as failing with `AlreadyClaimedError`; reflector's
`extend_asset_ttl` stores the new expiration and then reads as failing
with `AssetMissing`; aqua-rewards' `apply_upgrade` makes its recovered
`upgrade` calls and then reads as failing with `ValueNotInitialized`.
Before this change ybx-claim's event stood in a `loop` that never
ended, and the other two had none of that code.

The value the pool factory's `deploy` stores under the pool's address is
a hole.

aqua-rewards' `gauge_schedule_reward` now declares the start time its
recovered call and event read as `let mut var_8 = todo!(..)` at the top
of the function, set under `if start_at.is_some()`. Every case of that
function stops there, before its `require_auth`.

aqua-amm's `swap_chained` sent its final `transfer` to `token_in`, the
first hop's token; with the swap call in the loop recovered, the token
is a hole. aqua-rewards' `claim_protocol_fees` named the token of its
one `transfer` as `token_a`; it transfers two, and the token is a hole
now.

### Fixed — a helper's code after an array fill was dropped where the helper is inlined (issue #68)

aqua-rewards has a helper that reads the pool's fee and reserves and
calls `update` on its pools plane with them. Six functions call it. The
decompiled contract had no `update` call in any function:
`backfill_plane_data`, which is that helper and nothing else, printed as
three storage reads and ended. It now ends with

```rust
let plane = env.storage().instance().get::<_, Address>(&DataKey::Plane)
    .unwrap_or_else(|| panic_with_error!(&env, StorageError::ValueNotInitialized));
env.invoke_contract::<()>(
    &plane,
    &symbol_short!("update"),
    vec![
        &env,
        env.current_contract_address().into_val(&env),
        symbol_short!("standard").into_val(&env),
        Vec::<Val>::from_array(&env, [todo!("unknown value")]).into_val(&env),
        todo!("unknown value"),
    ],
);
```

rustc compiles `[CONST; N]` to a loop whose exit arm holds the rest of
the function. `unroll_fill_loops` rewrites that loop as its stores
followed by the rest, but it ran only for a function lifted on its own.
A helper inlined into its caller kept the loop, the walk does not follow
a loop it cannot count, and everything in the exit arm went with it.
The pass now runs on an inlined helper's body too, and reads one more
form of the store's address: the counter added to the buffer in either
order (`c + buf` as well as `buf + c`).

Measured on the 24 mainnet contracts (seven change; no output of the 97
fixtures or the 2234 test builds does):

- **aqua-rewards**: `backfill_plane_data`, `initialize` and
  `initialize_all` make the `update` call, with the pool's address and
  `"standard"`; the two lists it sends are still holes. `get_tokens`
  returns its list of the two tokens where it returned a hole.
- **Event topics**: an event's topics are built the same way. Events
  whose topics are a hole: 49 → 17. comet reads `("POOL", "join_pool")`
  and `("transfer", from, to)`, the Blend pools `("delete_auction",
  auction_type, user)`, phoenix and the two soroswap contracts their
  text topics.
- `todo!("unknown value")` over the corpus: 6469 → 6426. All 24
  contracts compile, as before.
- Restoration over the corpus: 86.9% → 87.1%.
- Equivalence gate: 0 divergences, as before. Cases that reach a hole:
  22558 → 22478, in 239 → 230 functions. Matched cases that publish an
  event: 305 → 344, in 11 → 16 functions. The two hole ceilings are
  lowered to the measured values.

**Still wrong.** aqua-rewards' `deposit`, `withdraw`, `swap` and
`swap_strict_receive` call the same helper after code the walk does not
follow yet, and still print no `update` call. Those functions are full
of holes; `backfill_plane_data` was not.

Two things the recovered lists showed, fixed here:

- **A list named as a struct it is not.** A list of N values built from
  memory is named as the contract's tuple struct of N fields. Soroswap's
  factory has `Pair(Address, Address)`, and its event topics
  `("SoroswapFactory", "init")`, now read, printed as `Pair(..)` of two
  holes, which does not compile. A struct is not the list's type where
  a text or symbol constant stands in a field of another type
  (`a_constant_rules_out_the_field`). `Some(x)` is stored as `x`, so an
  `Option` field is read as what it holds: `Tagged(Option<Symbol>, u32)`
  built with `Some(symbol_short!("hello"))` is still `Tagged`.
- **A storage read dropped with an unread list, or carried past a
  write.** aqua-rewards reads its two tokens, asks each for its balance
  and stores the reserves; the tokens are a list, `[token_a, <read of
  TokenB>]`, whose reader the walk loses or finds behind those calls
  and stores. A binding nobody reads is removed, and one whose value is
  a list was removed whole: the read of `TokenB`, which fails where the
  key is missing, went with it. A binding read once goes to its reader,
  and the list took the read there, after the stores. A list with an
  effect for an item (`is_a_list_with_an_effect_for_an_item`) is now
  made where it is built: unread, what is left of it is those effects,
  in order; read once, it goes to its reader only where that is the
  next statement, or stands behind bindings of constants. In the eight
  functions of aqua-rewards that read both tokens, the reads, balance
  calls and stores are in the order they have on `main`.
  The reader is not looked for past a binding that takes the name of a
  variable the list reads.
- **A list that stays bound and is published.** Where a write stands
  between such a list and the event that publishes it, the list is now
  a `let`. Two later steps did not expect one: an event's data naming a
  variable was taken for an unbound local and replaced with a parameter
  (`resolve_event_data_params`), and the list's untyped reads had
  nothing to fix their type. A name the body binds is left alone, and
  the reads of a bound list that is an event's data and nothing else
  are `Val`s, as they are written in the event itself
  (`annotate_published_list_gets`). A contract that reads two addresses,
  stores a number and publishes the two, built at `opt-level = 3` with
  soroban-sdk 30.1.0, prints the reads in front of the store and
  publishes the list.

### Fixed — a check that branches around a shared panic, or tests two lists' lengths before a trap, was dropped (issue #66)

Two shapes of `if .. { panic!() }` on a function's parameters that came
out as nothing: the function printed as the code after the check, and
accepted every call the contract refuses.

**A branch around the panic.** A contract of two functions at `opt-level
= 3`, each with a `panic!()`: the panic is one function both call, and
each check is a `br_if` out when the test passes, then the call.

```rust
pub fn store_matched(env: Env, a: Vec<u32>, b: Vec<u32>, name: Symbol) {
    if a.len() != b.len() { panic!() }
    env.storage().persistent().set(&symbol_short!("k"), &name);
}
pub fn store_past_three(env: Env, n: u32, items: Vec<u32>, name: Symbol) {
    if n > 3 { if items.len() != 5 { panic!() } }
    env.storage().persistent().set(&symbol_short!("j"), &name);
}
```

The walk reads a `br_if` as nothing and went on into the call, which it
read as `panic!()` on every call; a later pass drops a bare `panic!()`
standing in front of more code. Both functions printed as their store
alone. A run of `br_if`s to one label with nothing after it but that
call (`skips_of_a_bare_trap`: values worked out between them, a list's
length asked of the host, then a function that only panics, or the trap)
is a check with its tests' sense turned: the panic is reached exactly
when none is taken. Where the run is on the function's own line of
blocks, so that every call reaches it, and each test is a compare read
exactly (`is_an_exact_test`), the check is written at the run's last
branch (`write_a_skipped_bare_trap_as_its_guard`): `if a.len() !=
b.len() { panic!(); }` and `if n >= 4 && items.len() != 5 { panic!();
}`. A run with a test that is not read exactly is left as it was.

The same holds where the branches go to the end of the block or `if` arm
they stand in (`br_if 0`), which the walk reads by another path. There the
output was not a missing check but a wrong one: `block { n <= 3 br_if 0;
items.len() == 5 br_if 0; call panic }` was read as `if n > 3 { .. }`
around the rest, with the second branch passed over, and printed `if n >=
4 { panic!(); }`; in an `if` arm the arm ended in a `panic!()` on every
call that took it. Both are the check now
(`write_a_block_s_skipped_bare_trap_as_its_guard`, and the walk's own arm
for `br_if 0`). A run written as its check stands for the trap it goes
around, which is not read again as a second `panic!()`. No fixture, no
mainnet contract and none of the 2234 builds has either shape; the cases
are hand-written modules in the tests.

Three things follow from a run standing for its trap, each found in
review and each with a hand-written module:

- A run is written as its check only where a call that takes a branch
  goes where the end of the run's own code would take it
  (`branches_to_their_own_end`): each block on the way to the label is
  the last thing in the one around it, or is followed by a trap only. In
  `block { if n > 3 { items.len() == 5 br_if 1; call panic } store j }`
  the branch goes around the store too, and the output is left as it was.
- A local written between two branches of a run has its new value only
  on the calls that got past the first. After the run it is unknown; read
  on, `x = 1; n <= 3 br_if; x = 7; ..` stored `7` on every call.
- A check in front of the run, to the trap after the run's block, used to
  stand behind the run's `panic!()`. With that gone it is written where
  it stands when its test reads exactly (`if n >= 10 { panic!(); }`), in
  a block read as one guard or as a chain of them, and is `if
  todo!("unknown value") { panic!(); }` when it does not: a check the
  output does not make, in the open.
  A parameter's type check in that place is neither: the typed
  parameter makes it. One made of several compares, a `Symbol`'s two tags
  or several parameters' checks joined by `or`, is read by the walk as no
  test at all, so it is recognised from the branch's own instructions
  (`tag_test_before`, `TagTest::is_the_type_check`): a test that is false
  whenever every parameter it reads has a tag a value of its declared
  type arrives with (`tags_a_declared_type_arrives_with`: for a type the
  contract declares, the one tag of its kind, a map for a struct with
  named fields, a vector for a tuple struct or a union, a `u32` for an
  integer enum; for a `bool`, `false` and `true`).
  `count_a_lost_check` no longer counts such a branch anywhere.

A list's length against a whole `u32` `Val`, `vec_len(a) == (5 << 32) |
4`, was accepted as a test that reads exactly and printed with the `Val`
as the number: `if a.len() != 21474836484`, which does not fit `u32`. It
is decoded where the compare is printed (`decode_whole_len_val_compare`)
and reads `if a.len() != 5`.

**Two lengths before a trap.** At the default `opt-level = "z"` the first
function's test is a branch from the middle of the block to its trap.
Such a branch is already written as its check for a test of the
parameters that reads the same wherever it stands
(`is_a_test_of_parameters`); two `Vec` parameters' lengths against each
other, for equality, is one now. It printed as the store alone and reads
`if a.len() != b.len() { panic!(); }`.

- New fixtures `tests/fixtures/sdk30_1/test_shared_panic.wasm` (the two
  functions above, `opt-level = 3`) and `test_two_lens_small.wasm` (the
  first alone at `"z"`), `tests/fixtures-src/shared_panic` and
  `two_lens_small`. On the code before this change the equivalence gate
  saw 440 of `test_shared_panic`'s 768 cases and 240 of
  `test_two_lens_small`'s 384 diverge; all match now, with no hole.
- Of 2234 one-function and two-function builds, 13 change, each from no
  check to the contract's: the two-lengths check at `"z"` alone and with
  a second function at `"z"` and at 3, five builds not passed through
  `wasm-opt` of `if items.len() != 5 { panic!() }` at 3, and one of `if
  n > 3 { if i == -2 { panic!() } }`, which reads `if n >= 4 && i == -2 {
  panic!(); }`.
- No mainnet contract and none of the 95 fixtures before these changes.
- The equivalence gate's hole ceilings stay at 22558 cases and 239
  functions.

**Still wrong**, before and after:

- The first function in a build where the two lengths are compared
  after their `>> 32`, in a helper (the default profile without `lto`):
  the check is dropped. The length is not read through that shift.
- `if a.len() > b.len() { if !enabled { panic!() } }` in the two-function
  contract: the check is dropped. Its tests are an order compare of two
  lengths and a flag, neither read exactly.
- A run of `br_if 0` around a trap, from a block's first branch, with a
  test that is not read exactly: the check prints with its first test
  alone, so it refuses calls the contract accepts. `block { n <= 3 br_if
  0; name == "k" br_if 0; call panic }` prints `if n >= 4 { panic!(); }`.
- A branch around a trap and around code after it, `block { if n > 3 {
  items.len() == 5 br_if 1; call panic } store j }`: the branch is passed
  over and the arm is a `panic!()` for every call that takes it.
- An `if` with no `else` followed by a bare trap, `if n > 3 { .. }
  unreachable`: the trap after the `if` is not in the output, so a call
  that skips the arm runs on.

## [0.0.5] - 2026-12-29

The SDK 30.1 release, and the first in which every mainnet contract in the
corpus compiles. soroban-ret now builds on soroban 30.1.0. It reads contracts
built with **soroban-sdk 20 through 30 (protocol 20 through 30)**, measured on
builds from 20.0.3 to 26.0.1, on 30.0.0 and on 30.1.0, the last as
stellar-cli 30.1 builds them (passed through `wasm-opt`). The Rust it
generates targets **soroban-sdk 30.1.0**. Two themes ran through the cycle:
values that compiled but were wrong (issue #80), each now either recovered or
an honest `todo!()`, and checks that came out as `if todo!() { panic!() }`
or not at all (issue #66, which stays open).

A 0.0.5 section was first written on 2026-12-12 and never tagged or
published. This one replaces it and covers everything since 0.0.4.

Gates measured on the release branch with `main` at `7279ec5` merged in
(after #290), plus this release's `test_udt` fix, with rustc 1.95.0; figures
for 0.0.4 in parentheses:

- **Corpus soundness:** 0 hard errors across the 24 mainnet contracts (326).
  All 24 compile (3).
- **Functional equivalence:** 0 divergences (4) over 71517 cases in 115
  contracts, none of them left out for not recompiling. 694 of 702 functions
  are executed (the other 8, seven constructors and one `__check_auth`, are
  not callable directly), 294 of them match on a returned value, and the
  behavioral match is 68.5%. 22558 cases in 239 functions reach a `todo!()`
  hole; they count as unverified, not as matches. Since 0.0.4 the gate runs
  every function, runs functions in state the original reaches, and compares
  events, ledger writes, lifetimes and authorizations, so its match rate is
  not comparable with 0.0.4's 99.2%.
- **Compile-back:** 71 of 71 non-skipped fixtures compile (100%); 20 are
  skipped because they contain holes.
- **Accuracy:** 98.2% over 37 scored fixtures.
- **Spec consistency:** 0 dropped or extra functions and 0 arity mismatches
  on 115 contracts (91 fixtures and the corpus). Signatures score 99.4% and
  types 99.3%.
- **Restoration benchmark:** 86.9% over the 24 mainnet contracts. The
  grader has counted lost return values and unread parameters since 0.0.4,
  so the figure is not comparable with 0.0.4's.

### Fixed — a sum bound by a `match` on the parameter it is named after compiles again

- `test_udt`'s `add(a, b)` reads `let a = match a { .. }; let b = match b
  { .. }; a + b`. Since the change that stopped a `let` and the `if` or
  `match` after it from being joined when they read the binding, it came out
  as `let mut a = 0; match a { .. }`: the `match` then read the new integer
  `a`, and the fixture (both builds) stopped compiling back.
- A parameter of the binding's name is not the binding. The scrutinee and
  the arms' values are evaluated before the `let` binds, so the two
  statements are joined again when only the parameter is read; a read of the
  binding itself still keeps them apart.
- A payload the arm's own pattern binds under that name is not the binding
  either (`UdtC(val) => val as i64` for a parameter called `val`).
- The pass that names a binding after the scrutinee counted on the join.
  Where the binding is assigned again after the `match` (in a `for` body
  too), or read inside it, the pair stays two statements, and the binding
  now keeps a name of its own.

Not changed: at the top level of a function that returns nothing, and in a
`while` body, statements are written one at a time and the pair is never
joined, so such a binding still takes the parameter's name there. No
contract in the corpus or the fixtures has the shape.

Only `test_udt`'s output changes (the 24 mainnet contracts and the other 91
fixtures are byte-identical).

### Fixed — the release workflow runs its tests with the stack the build workflow gives them

`publish.yml` ran `cargo test --workspace` at the default 2 MiB test-thread
stack, where the spec-consistency test overflows in a debug build; pushing a
tag would have stopped at "Run tests", before publishing. It now sets
`RUST_MIN_STACK` as `build.yml` does.

### Fixed — a storage key with an integer part, and a decode's status read stale (issue #68)

A `DataKey` variant that carries an integer was a lost key. The contract
builds the key record in its frame, copies it with the enum's `Clone` (a
switch on the record's tag) and hands the copy to the key's encoder, which
makes a `Val` of the integer. The walk ran every arm of that switch on one
frame, so the copy was left with no tag, and the key evaluator stopped at the
integer.

- A switch whose selector the walk knows as a constant takes one arm: every
  arm is still lifted, each against the frame as it was at the switch, and the
  frame afterwards is the one the taken arm leaves. The stores of the other
  arms are marked as not run, so nothing reads them as what a slot may hold.
  This applies outside loops only (a helper inlined from a loop body, and
  the body of a loop rebuilt from the SDK's iterator, count as inside), and
  only where the taken arm's code runs alone: an arm that
  reaches its end, or branches to another block of the switch, is walked as
  before.
- The key evaluator follows a `u32` or `u64` argument into the `Val` the
  encoder makes of it (`(x << 32) | 4`, or the SDK's `u64` encoder), and the
  key's part is that argument.
- soroswap's factory (`CA4HEQTL`): `all_pairs` reads
  `DataKey::PairAddressesNIndexed(n)` in its three storage calls, and
  `create_pair` stores the new pair under
  `DataKey::PairAddressesNIndexed(total_pairs)` and extends that entry's
  lifetime. Before, the store had a hole for its key and the `extend_ttl`
  named `DataKey::TotalPairs`, the key the switch's last arm had left in the
  frame: a wrong key, now the right one.
- blend's two pools: `get_reserve_emissions` reads
  `PoolDataKey::EmisData(reserve_token_index)` in its three storage calls.
- A key whose integer is not recovered stays one hole. aqua-rewards'
  `RewardInvDataV2(u32, u64)` keys are in this state: naming the key around
  two unknown integers made three contracts stop compiling (the slot the key
  sits in is reused for the value read under it), so the count of storage
  calls with a lost key in aqua-rewards is unchanged by this entry.

Two wrong readings this uncovered, both fixed:

- The SDK's `u128` decode stores its status word from a result block
  (`i64.store out, (block (result i64) ..)`). The walk leaves the values of
  the block's `br`s under the block's own value, so the store took one of
  them for its address and never reached the slot, which kept whatever it
  held before. The store now goes to the slot, as an unknown value.
  - aqua-rewards: 26 reads of a stored `u128` had their failed-decode check
    removed on the strength of a stale `0`. Each is now
    `if has(key) { get(key).unwrap(); if todo!() { panic!() } } else { panic!() }`:
    the check is back, its test a hole (26 more holes in that contract).
  - Of the 2234 test builds, 120 lose a `let var = true;` and the
    `if !var { panic!() }` checks on it that could never fire (134 such
    variables, 284 checks); nothing else in them changes. Four of the
    `tests/fixtures/sdk30_1` builds are among them.
- A variable nothing reads, stored the result of a call: the store is the
  call as a statement. blend's `get_reserve_emissions` kept the raw read of
  its entry and the entry's decoded first field in one such variable, which
  does not type (`Option<Val>` assigned a `u64`). A store is left as it is
  where it is the function's last statement (an expression there would read
  as the value returned), where it stores a new collection or a storage read
  with no value type written on it (the variable is what types those), and
  where the variable's `let` gives it no type.

All 24 mainnet contracts compile, as before. Restoration over the mainnet
corpus is 86.9% (was 86.7%): soroswap `CA4HEQTL` 91.1% (89.0%), each blend
pool 78.2% (76.5%), and aqua-rewards has 2639 artifacts (2613).

### Changed — soroban-rs 30.1.0, and the optimized builds its CLI makes (issue #240)

The spec and meta parsers are soroban-spec / soroban-meta 30.1.0, and the
compile-back, corpus-soundness and equivalence gates build the generated
source against soroban-sdk 30.1.0 (`VERIFY_SDK`). stellar-xdr 30.0.0 and
soroban-env-host 30.0.1 are still the latest.

stellar-cli 30.1 runs `wasm-opt` on a build by default. The five
`tests/fixtures-src` contracts rebuilt that way are in
`tests/fixtures/sdk30_1/` (`scripts/build-fixtures-sdk.sh 30.1.0`; a minor
release now writes to `sdk<major>_<minor>/`). Before this change four of them
decompiled wrong: `select_folds`'s `smaller(a, b)` returned `a + b`, its
`deposit` lost the `amount <= 0` check and stored a hole, and the guards of
`guard_multi`, `guard_panic` and `has_guard` sat under `if todo!()`. All five
now decompile to the same source as their 30.0.0 builds:

- several parameters' type tags checked in one condition
  (`tag(a) != A | tag(b) != B`) is the logical or of the checks, which the
  redundant-check fold then removes. Six mainnet contracts had this shape
  too: their function bodies come out from under `if todo!() { .. }`
  (aqua-amm's three `init_*_pool` and `set_privileged_addrs`, aqua-rewards
  `claim_protocol_fees` and `set_privileged_addrs`, band `init` and
  `update_ttl_config`, blend-backstop `donate`, blend-emitter `initialize`,
  fxdao-liquidity-locking-pool `withdraw`), with no effect lost or gained;
- `p >> 8` and `p >> 63` of a declared `i128` parameter are its low and high
  halves (the small form decoded in place), so they pair with the halves the
  object form reads;
- `if ok { ..; br_if small; ..; call; br object } trap` is the guard
  `if !ok { trap }` followed by the arm;
- the values a value block's exits leave on the stack are one value when
  they name the same number (the whole value, and the small form of its low
  half). Left two deep, the next call read its neighbour's argument: the
  storage key as the value to store;
- the same guard with the encode the other way round (the small form
  carried out by the `br`, the object built after the block) is read too.

The shortcut for a host-call-free function no longer returns `a + b` for
every two-parameter function it cannot read. `add(a, b)` was being guessed;
it is now lifted (the bytecode computes `b + a`, and a returned sum of two
parameters is written in the order they are declared), through the two arms
of an optimized encode as well. What the walk cannot answer for is a hole,
never one of the parameters:

- no value at the function's exit (an empty body used to be taken for a
  function that hands back its first parameter);
- a `return` inside an `if` arm, whose value is not the one the walk ends
  with;
- a check of the contract's own the walk passed over
  (`if b < 5 { panic!() }`), or a division's;
- a carry test that picks a value: `saturating_add` read
  `if a + b < a { -1 } else { a + b }`, a `u64` of `-1` and a `+` that traps
  where the original went on.

No mainnet contract depended on the guess.

Two cases stay visibly incomplete where a clean body would be wrong:

- a value block's exits are not read as one value when the block holds a
  trap that came out as no statement, or on no condition: the check in front
  of it is lost, and the consumer reads a hole;
- the joined type checks stay an unknown test when the body they guard ends
  in a `return` the walk has no statement for. Folded away, the failures
  placed after the `if` read as the end of every call.

A check that is a `br_if` to a block at the end of the function (a lone
function's layout) is read past by the walk unless a rule turns it into a
guard:

- a block that calls the host's `fail_with_error` itself, with no wrapper
  left around the import, is the guard's contract error, as the wrapped
  call already was. The check is read: `if amount <= 0 {
  panic_with_error!(..) }` where the output ended in the error on every
  call;
- after any other such branch that tests a parameter, a value block's exits
  are not read as one value, and a block whose trap came out as no statement
  does not hand on a parameter whole. The store behind a lost `panic!()`
  check shows a hole, not a clean `set(&who, &amount)`;
- a join that is refused leaves one unknown value, so the values after it on
  the stack keep their places. So do exits that name no one value when one
  of them is built on an unknown (the amount's decode refused, and its small
  form made from that): both stayed, and the store read its key one place
  along;
- such a branch counts whatever it tests (a parameter, a stored value, the
  ledger), and so does every `br_table` passed over: a case it sends to a
  trap is one the contract refuses (`if frozen { panic!() }` on a stored
  `bool`'s tag), and a flag set on one case only is read as set on all of
  them (`if m.id().is_some() { panic!() }`). Only a test the
  output makes by other means does not: a parameter's type check, a carry,
  a constant, the type tag of a value decoded in place;
- that last one is told by its instructions, and not by the constant: the
  low byte (`x & 255`) of a parameter's own value against a constant. An
  unread length against 5, which is also a tag's number, is a lost check
  (`if items.len() != 5 { panic!() }`), and so is a byte masked the same
  way after a shift (`if payload.get_unchecked(0) != 5 { panic!() }`);
- and it is a type check only against a tag the parameter's declared type
  fixes: the one tag of a `u32` or an `Address`, the two forms of a wider
  number. For a parameter declared `Val` no tag is fixed, so
  `if u32::try_from_val(&e, &x).is_err() { panic!() }` is the contract's
  own check; so is a test of a `bool`'s, an `Option`'s or a
  `MuxedAddress`'s tag;
- the same count is kept at the head of a block whose end is a trap, where
  a parameter's tag test is read as one that always passes and the body is
  written with no `if`: two parameters declared `Val`, refused unless one is
  a `u32` and the other an `Address`, left a clean store;
- a value `if` whose two arms encode one value is not joined after a lost
  check either, when that value is itself a conversion: a `u64` or `i64`
  parameter, decoded and encoded again for the store, read `&amount` behind
  a lost `if !enabled { panic!() }`;
- an `if` on a parameter's tag that the declared type does not make keeps
  its trap, with the test a hole: `if todo!("unknown value") { panic!(); }`.
  Written as a tag test it read as the SDK's decode check and was dropped
  (a parameter declared `Val` checked before a stored `u128`).

The high half of a 128-bit value says only the value's sign, and was
written as the whole value in every test:

- `hi == 0 ? lo > K : hi != 0`, the upper bound an optimizer leaves once
  `x > 0` is known, read `if x == 0 { x > K } else { x != 0 }`, true for
  every positive `x`. It is the unsigned compare of the whole value and is
  written as one: `x as u128 > K` for an `i128`, `x > K` for a `u128`;
- any other test of a lone high half that is not a sign test (`hi == 0`,
  `hi != 0`, `hi > 0`) is unknown. Four mainnet contracts had one next to a
  hole (`if amount == 0 { todo!() } else { amount > 0 }` in blend-backstop,
  both blend pools and aqua-rewards): the whole test is the hole now, with
  no effect lost or gained.

Two contracts built only with soroban-sdk 30.1.0 hold these shapes:
`test_arith_shapes` (eleven small functions) and `test_encode_shapes` (three
of them under the release profile of a `stellar contract init` project,
which the optimizer lays out another way). Seven more hold one store each:
`test_guard_store` and `test_panic_store` (a lone checked store),
`test_bounded_store` (an amount between two bounds), `test_frozen_store`
(a store behind a check of a stored flag), `test_len_store` (one behind a
check of a list's length), `test_byte_store` (one behind a check of a
payload's first byte) and `test_val_store` (one behind a type check of a
parameter declared `Val`). `test_tag_store` holds the same check before a
stored `u128`, where it is an `if` the optimizer dropped. Three are optimized by `wasm-opt -O3` run outside
the CLI (`WASM_OPT` in `scripts/build-fixtures-sdk.sh`):
`test_two_val_store` (a store behind the type checks of two parameters
declared `Val`), `test_muxed_store` (one behind a check of a
`MuxedAddress`'s id) and `test_flag_store` (a `u64` stored behind a check
of a `bool`, and the same store with no check).

Measured against soroban-sdk 30.1.0: corpus soundness 0 errors, 24 of 24
contracts compile; equivalence 0 divergences; restoration 86.7, as before.
Two contracts improve; the two blend pools go from 76.6 to 76.5, for the
tests of a lone high half that are now whole holes. Cases reaching a hole
on the contracts measured before: 20065 → 18010, in 219 → 216 functions
(the un-nested bodies are now compared, and match). The thirteen new
contracts add 3936 in twenty functions, the arithmetic and the stored
amounts left as holes, so the ceilings are 21946 and 236;
`test_bounded_store` has no hole and matches in all of its 192 cases.

### Fixed — two list lengths compared, and a length guessed into a loop counter's test (issue #66)

Two wrong tests on a list's length, on `main`.

**Two lengths compared.** In a contract built at `opt-level = 3`,

```rust
if a.len() != b.len() { panic!() }
```

came out as `if b.len() >= 1 { panic!(); }`: it fires on two lists of
one item and passes one item against none. The compiler tests the two
raw values as `(a.len() ^ b.len()) < 2^32`. The walk did not read the
`xor`, and a later pass (`recover_discarded_len_into_consumer`) wrote
the last length statement into the unknown's place. A length is a
`U32Val`, the number in its high half over one tag, so that test asks
whether the two are equal, and it is read so
(`two_lengths_compared_through_xor`): `if a.len() != b.len() { panic!();
}`.

**A length guessed into a loop counter's test.** A loop's body is read
once. A local the loop writes holds, where it is read before this pass
wrote it, the first pass's value. The bounds check of `path.get(i)`
compares that counter with the length, which the contract takes from
its `U32Val` with `>> 32`; the walk does not follow that shift, so the
test is unknown. The length's statement, left before the test, was then
guessed into the hole, against the counter at its start: `if path.len()
<= 0 { panic!(); }`, on every pass. Where one operand of a compare or of
arithmetic is such a read, or a value made from one, and the other is
unknown, the length statements left before it are dropped
(`tests_a_stale_loop_local_against_an_unknown`), and the test stays a
hole:

- soroswap `swap_exact_tokens_for_tokens`, `get_amounts_out` and
  `router_get_amounts_out`: `if path.len() <= 0 { panic!(); }` and `if
  path.len() <= 1 {` inside the loop over the path, the bounds checks of
  `path.get(i)` and `path.get(i + 1)`.
- aqua-amm `fill_liquidity` (and the `aquarius` fixture): `if
  get_liquidity.len() <= 0 { panic!(); }`, twice, inside its loop over
  the liquidity calculator's answer.

A loop variable the output declares and updates is read on every pass
and is not touched by this.

- New fixtures `tests/fixtures/sdk30_1/test_two_lens.wasm` and
  `test_len_walk.wasm` (`tests/fixtures-src/two_lens`, `len_walk`), each
  one function at `opt-level = 3`. On the code before this change the
  equivalence gate saw 192 of `test_two_lens`'s 384 cases diverge; all
  384 match. `test_len_walk` reaches a hole in 24 of its 72 cases,
  before and after: its wrong bounds checks sat behind one.
- Of 2228 one-function builds, seven change, each from a wrong test to
  the contract's or to a hole: the two-lengths compare, three builds of
  a loop over neighbouring pairs, two of `if n - i < path.len()` in a
  loop (it printed `if path.len() > n`), and one of `if path.len() - i
  == 4` in a loop, whose check before it printed `if path.len() < 0`.
- Two mainnet contracts change (soroswap, aqua-amm) and one of the 93
  fixtures besides the new ones (`aquarius`). All 24 mainnet contracts
  still compile.
- The equivalence gate runs 115 contracts with 0 divergences. Its hole
  ceilings go from 22534 to 22558 cases and from 238 to 239 functions:
  `test_len_walk`'s 24 cases and one function.
- The plausibility baseline counts the holes: soroswap 233 to 239
  artifacts (restoration 51.9% to 51.4%) and aqua-amm 468 to 470.

**Tried and not kept.**

- Reading a parameter's length through its `>> 32`. comet's `init` read
  its two tests of one list's length against another's where it has two
  holes, but the number then reached arithmetic and conversions that are
  not read as a length's (PR #288 review): a cast to `i128`, `u64` or
  `i32` printed without the cast, `x * (a.len() as i128)` stored as the
  length alone at `opt-level = "s"`, and inside a loop `a.len() - i`
  printed as `a.len()`. Passing every length through, not a parameter's
  alone, changed 17 mainnet contracts and left 46 compile errors in
  seven of them.
- Making every compare against a first-pass read unknown, whatever the
  other operand: 4811 lines of mainnet output changed and tests that are
  right were lost with the wrong ones (`if amount <= 0`, xycloans's
  repayment check).
- Keeping a length out of every local a loop writes: a local is reused,
  and `hash.len() != 32` in soroban-domains became a hole.

**Still wrong**, on `main` and here:

- A loop's counter read at its start anywhere but in a test against an
  unknown. The new `test_len_walk` prints `if path.get_unchecked(0) ==
  path.get_unchecked(todo!("unknown value"))` in its loop (the index is
  the counter), and a one-function build of the same loop over `u32`s
  tests `if 1 != var_6` against a variable. Both sit behind a hole
  earlier in the loop. aqua-amm's `swap_chained_strict_receive` prints
  `if 0 != swaps_chain.len() { if swaps_chain.len() <= 0 { panic!(); }`
  in the loop that walks the chain backwards.
- `if a.len() != b.len() { panic!() }` in a contract with a second
  function, and at `opt-level = "z"`: the check is dropped. The test is
  a branch out from the middle of a block, which the walk reads past.
- `if n >= 3 { if items.len() != 5 { panic!() } }` at `opt-level = "s"`:
  the same, the whole check is dropped.
- One-function builds from the PR's review, the same before this
  change: a range test on a length, `if n >= 2 && n <= 5` with `n =
  path.len()`, prints the compiler's wrapping form `if path.len() - 2 <=
  3` (`"z"`; at 3, `if path.len() - 8589934592 <= 3`); `if a.len() >
  b.len() { a.len() } else { b.len() }` prints `a.len()` at 3; and
  `if a.len() > limit { if !enabled { panic!() } }` prints `if a.len()
  == 0`.

### Fixed — a length a compare already read is not written into a lost test (issue #66)

On `main`, in a contract built at `opt-level = 3`:

```rust
if items.len() > 1 {
    if !enabled { panic!() }
}
env.storage().persistent().set(&symbol_short!("k"), &name);
```

came out as

```rust
if items.len() == 0 { panic!(); }
```

a check that fires on an empty list, where the contract's never does,
and never fires where the contract's does. At that level the two tests
are one, `flag | (len < 2)`, with no branch between them, and the walk
does not read it: the `if` is left with an unknown test. A later pass
(`recover_discarded_len_into_consumer`) then finds the statement
`items.len();` the call left before that `if` and writes the length
into the unknown's place. That pass is for a length that never reached
its reader. Here the compare `len < 2` had read it.

When an `i64` compare reads a `.len()`, the statement written for the
call is now dropped (`drop_the_statement_of_a_len_a_compare_reads`): the
call is pure and the compare's result carries it. The lost test stays a
hole: `if todo!("unknown value") { panic!(); }`.

- New fixture `tests/fixtures/sdk30_1/test_joined_len.wasm`
  (`tests/fixtures-src/joined_len`, the source of `skip_flag` at
  `opt-level = 3`). With the length in, the equivalence gate saw 72 of
  its 144 cases diverge; all 144 now reach the hole.
- Of 2198 one-function builds made to look for this, six change: this
  contract at `opt-level = 3` (the default `wasm-opt` pass, and `-O2`,
  `-O3`, `-Oz`), and two with a second length taken before the compared
  one.
- Six mainnet contracts lose one guessed length each to a hole, and all
  24 still compile:
  - both reflector builds, `set_price`: `if vec.len() >= 8193 { panic!();
    }`. In the wasm the test is on `min(x, len * 32)`, a bounds check of
    a fixed buffer, not on the length.
  - both blend pools: `if map_2.len() != 0 { panic_with_error!(..,
    InvalidBid) }`. The compare that read the length is `len >= 1`, and
    what the `if` tests is a value made from its result and lost.
  - aqua-amm `swap_chained`: `let mut len = swaps_chain.len();`
    declared a variable that is later given an address. It is declared
    with a hole, and the later assignment, which was a hole because of
    the type, is read: `var_10 = token_in;`.
  - blend-backstop `claim`: `let mut len = pool_addresses.len();`
    declared a variable that is the map the function fills. The
    declaration is gone and the later `len = todo!()` is read as
    `map.set(b_token.clone(), todo!("unknown value"));`. (In
    `queue_withdrawal` a `let` of a hole that nothing read is now the
    hole alone.)
  The two reflector builds I read in the wasm; the other four are judged
  from the output around them.
- The equivalence hole ceilings rise from 22282 to 22534 cases and from
  237 to 238 functions: the fixture's 144, and 108 cases of aqua-amm's
  `swap_chained` that matched while the guessed length sat unused in the
  variable and now reach the hole at the function's start. 0
  divergences.
- The plausibility baseline counts the new holes: aqua-amm 466 to 468
  artifacts, the two blend pools 1500 to 1501, the two reflector builds
  156 to 157.

The statement goes together with any length statements directly before
it: with only the compared one gone, `a.len(); b.len();` and a compare
of `b`'s length left `a.len();` next to the lost test, and it came out
as `if a.len() == 0` (PR #287 review). A length of something that has an
effect keeps its statement.

**Still wrong**, on `main` and here: the same contract when the compare
reads the length through a shift. `if a.len() > limit { if !enabled {
panic!() } }` compares `len >> 32` with `limit >> 32`, the walk loses
the length at the shift, and the output is still `if a.len() == 0 {
panic!(); }`; `a.len() < b.len()` gives `if b.len() == 0`. The host
returns a length as a `u32` value, so the shift is the length itself;
reading it that way changes 17 mainnet contracts and is left for its
own change.

The pass still writes a length nothing read into a lost value's place.
Whether that guess is right where it is left has not been checked case
by case.

### Fixed — two wrong values under an `if` in a build not passed through `wasm-opt` (issue #66)

Both are in contracts built with `stellar contract build
--optimize=false`, and both are on `main`.

**A test of a `u32` parameter printed as `n >= 8589934592`.** Such a
build keeps a value it reads later in the local the parameter arrived in:

```rust
if n > 1 {
    let x: Symbol = env.storage().persistent().get(&symbol_short!("x")).unwrap();
    env.storage().temporary().set(&symbol_short!("t"), &x);
}
```

`x` goes in `n`'s local. An unsigned compare of a `u32` parameter with a
constant was read as the number only for a local the function never
writes, so here it was printed raw, and rustc rejects the literal. A
write that comes later in the body has not run when the compare does,
so the local still holds the parameter there
(`u32_param_locals_compared_raw`): taken when every such compare of the
local comes before its first write, and no write of it is inside a
`loop`, which a branch back could run first. The rewrites that go by the
locals never written (#282, #285) still do.

**A value set under an `if` was read as the constant it held before.**

```rust
let mut c: i128 = 0;
if n > 1 { c = token.balance(&b); }
env.storage().persistent().set(&name, &c);
c                      // was `0`
```

and `get(..).unwrap_or(4)` stored as `&4u32`. After `block { c; br_if 0;
body }` the walk kept the value a local had before the block unless the
body's was better known. A constant the body replaced with a value that
is not a constant is neither of the two alone: it is now unknown
(`forget_constants_the_body_replaced`), and the output has a hole there.
Where the body ends in a `return` or a trap, the code after the block
sees only what the body wrote on the way to a branch of its own to the
block's end: with no such branch it is the first branch's path alone and
the local is what it was, and a write after the last one is not seen. A
local written on the way to such a branch, in a nested block or an `if`
arm too, is unknown whatever it holds at the body's end (PR #286 review,
four rounds: the constant was lost past a body that returns, then kept
past a second branch after the write, then kept when the write and the
branch sat together in a nested block, then lost to a write in an `if`
arm that returns before the branch). A nested block or arm that ends in
a `return` or a trap is on the way only by a branch of its own.
Not wider: taking any replaced value for unknown turned nine fixtures'
correct `a + b` and stored arguments into holes.

Measured on 2190 one-function contracts built with soroban-sdk 30.1.0: 6
change, all unoptimized builds. Four printed the raw test and now read
`n >= 2` or `n <= 1`; three of those have no hole and match the original
in every case of the equivalence gate, and one returns a hole where it
returned `5`. One returned `0` and one stored `4u32`; both are holes
now. None diverges. Mainnet output and every earlier fixture's are
unchanged.

Before, the four with the raw test did not compile, so the equivalence
gate did not run them. It ran the other two and found no divergence: it
has no case that reaches either wrong value (the call of another
contract fails in its environment, and it stores nothing under the key
the default stands in for). So for `4u32` the gate's count gets worse:
120 of 120 cases matched, and now 72 match and 48 reach the hole.

Two contracts hold it: `test_skip_read` (no hole, 120 of 120 cases match)
and `test_skip_default` (a hole for the stored value; 72 of 120 cases
match and 48 reach it). Those 48 cases and that one function are added
to the equivalence gate's hole ceilings: 22282 cases in 237 functions,
from 22234 in 236.

Still wrong in these builds, as on `main`: a contract call or a storage
read under an `if` on an `Option` or on a `u32` can lose its `if` and run
on every call (`if oa.is_none() { token.transfer(..) }`, `let mut c = 5;
if n > 1 { c = get(..).unwrap_or(8) }`); a value set under an `if` from a
parameter (`let mut c = m; if n > 1 { c = get(..).unwrap() }`) is read as
the parameter; a check on an `i128` or a `u64` under an `if` is lost; a
check after a contract call under `if oa.is_none()` is an unconditional
`panic!()`.

### Fixed — a check under an `if` is kept in a build not passed through `wasm-opt` (issue #66)

`stellar contract build --optimize=false` at the default `opt-level =
"z"` compiles

```rust
if n > 1 {
    if items.len() != 3 { panic!() }
}
```

to a block whose first branch skips the check:

```text
block  n < 2  br_if 0  items.len() != 3  br_if <trap>  end
```

The walk passed over both branches, so the output was the store alone,
with nothing marking the loss, and accepted calls the contract refuses.
This is on `main`, whatever the `if` tests.

Such a block is rewritten to `block  if n >= 2 { .. br_if <trap> }  end`
before it is read (`nest_checks_behind_a_skip`). It is taken only when:

- the code before the skip is straight-line and leaves the condition and
  nothing else on the stack, so the rest starts from an empty one as an
  `if` arm does;
- the rest is straight-line code whose every branch is a `br_if` to a
  label that lands on a trap, and it ends in one;
- the skip's own test is one of a parameter read exactly (a `u32` or
  `i32` parameter, the length of a `Vec` parameter), and the whole
  function is made of what is read exactly: the list the rewrite of a
  region on a `u32` parameter goes by (`reads_only_proven_tests`).

The last is because the rewrite gives the walk an `if` to read, with all
that is in it. Without it (PR #285 review), a struct field as the test
came out as a hole with an unconditional `panic!()` under it, a value
computed under the `if` as `if n >= 8589934592 { todo!() }`, which does
not compile, and an `i128` set under it was returned as `11`. Those are
left as they were. A function that still comes out with a hole is lifted
again without the rewrite, as for a region.

The check is then written in the arm where the `if`'s own test is read
exactly, by the three entries below.

Measured on 2182 one-function contracts built with soroban-sdk 30.1.0: 22
change, each the unoptimized build of its contract at the default level.
Before, the equivalence gate found 20 of them behaving differently from
the original; the other 2 lost the same check where the gate has no case
(they test `n == 3` and `n == -2`). Now every case of each of the 22
matches. Mainnet output and every earlier fixture's are unchanged.

Two contracts hold it, both built at the default level and not optimized:
`test_skip_u32` (`n > 1` over a length check, 384 of 384 cases) and
`test_skip_flag` (`items.len() > 1` over a `bool` check, 144 of 144).
Each decompiles with no hole. The hole ceilings are unchanged.

Not fixed here, each as on `main`:

- the same contracts at `opt-level = 3` without link-time optimization
  and not optimized: the list's length is read through a function of the
  contract's own, not the host's, and the check is still lost;
- in this layout, a function that does anything not on that list: it
  returns the `u32` it tested (an encode), stores a number, calls another
  contract, or tests a struct field. Its check under the `if` is still
  lost. Three such, found while reproducing the review: a storage read
  under `if n > 1` prints the test as `n >= 8589934592` and an `i128`
  set under `if n > 1` and returned comes back as `0` (both fixed by the
  entry above); a check after a contract call under `if oa.is_none()` is
  an unconditional `panic!()`.

### Fixed — a check under an `if` on a list's length stays under it (issue #66)

```rust
if other.len() > 1 {
    if items.len() != 3 { panic!() }
}
```

on two `Vec` parameters lost the check at the default `opt-level = "z"`
(the store alone, nothing marking the loss) and, at `opt-level = 3`
without link-time optimization, printed it on every call: one other item
with two items succeeds in the contract and panicked in the output. Both
are on `main`.

The `if` is a compare of the length as the host returned it, a `U32Val`,
with a constant: `len >=u 2 << 32` here, `len <=u (2 << 32) | 0xFFFF_FFFF`
for `other.len() < 3`. The two entries below read such a compare exactly
only for a `u32` parameter, so a check in the arm of this `if` stayed
lost, and a branch on it did not admit its region to the rewrite.

- The result of `vec_len`, compared with a constant right as it came
  back, is known to be the raw `Val` (the two instructions before the
  compare say so, as for a parameter's local) in the four directions its
  high half decides: `<u` and `>=u` against `N << 32`, `>u` and `<=u`
  against `(N << 32) | 0xFFFF_FFFF`. A `u32` parameter's local is taken
  in the second pair too.
- That second pair decodes to `> N` and `<= N` for any `N`. It was read
  only for `N` up to 1000, by a rule that takes the constant's shape for
  a threshold.
- A region that branches on the length of a `Vec` parameter, by order or
  for equality, is rewritten to nested `if`s, in a function made only of
  tests read exactly (the same list as for a `u32` parameter, with these
  compares added).

A length counts as an exact test only when it is a parameter's, as in
the entry below.

A `u32` parameter is known in a helper the decompiler inlines, as an
`i32` one already was (the entry below): a helper is lifted with no
parameters of its own, and a parameter's value in it is the lifted
function's. A compare marked in the function as one of a raw `u32`
parameter was otherwise a hole where it is read in the helper, for
`n > N` and `n <= N` a hole `main` did not have (PR #284 review). With
it, a value chosen by a test on a `u32` parameter and stored through an
outlined `set` is read (`&if n < 2 { 3u32 } else { 2u32 }`), which was a
hole on `main` for `>= N`, `< N` and equality.

Measured on 2176 one-function contracts built with soroban-sdk 30.1.0: 57
change.

- 56 with an `if` on a second list's length. Before, the equivalence
  gate found every one behaving differently from the original, in 48 to
  288 of its 384 cases. Now every case of each matches.
- 1 with a value chosen by `n == 1` on a `u32` parameter, stored through
  an inlined helper: a hole before, now matching in all 40 cases.

Mainnet output is unchanged, and so is every earlier fixture.

Four contracts hold it: `test_arm_len` (`other.len() > 1`) at the
default level, `test_len_above` (the same) and `test_len_at`
(`other.len() == 3`) at `opt-level = 3` with no link-time optimization,
each matching the original in all 384 of its cases; and `test_u32_pick`
(one of two `u32`s chosen by `n > 1`, stored through an inlined helper),
in all 40 of its cases. Each decompiles with no hole. The hole ceilings
are unchanged.

Not fixed here, both as on `main`:

- a build not passed through `wasm-opt` (`stellar contract build
  --optimize=false`): the `if` is a block with a branch to its own end,
  and the check under it is lost, on a `u32` parameter as on a length.
  16 of the builds made for this entry; the 8 at the default level are
  read by the entry above;
- a check under a test joined from two (`if items.len() > 1 { if
  !enabled { panic!() } }` is compiled to one test of both): lost in 6 of
  10 builds (one of them read by the entry above, where it is two
  tests), and in the other 4 printed as `if items.len() == 0 {
  panic!(); }`, a wrong test. That comes from an older pass that puts a
  discarded length in the place of a lone unknown value; ten mainnet
  contracts read through it today.

### Fixed — a check in the arm of an `if` on a parameter is written there (issue #66)

At the default `opt-level = "z"`, `if n > 3 { if items.len() != 5 {
panic!() } }` is a WASM `if` with the check alone in its arm, a branch to
the trap. The walk passed over the branch, the arm came out empty and the
`if` was dropped. The output was the store alone, with nothing marking
the loss, and accepted calls the contract refuses.

A check passed over is written as its guard only where no branch goes
around it (the entry below). An arm of an `if` on the function's own line
now counts: every call that takes the arm reaches the check, and what is
written for it stands in the arm, under the `if`. Two conditions keep
that from bringing a wrong `if` into the output where before there was
none:

- the check is still a test of the parameters alone to a plain panic (a
  `bool` that is false, a `Vec`'s length for equality);
- the `if`'s own test is one read exactly: one of those, a `u32`
  parameter or the length of a `Vec` parameter by order or equality in
  the forms already decoded, or an `i32` parameter for equality. Under
  any other test the check stays lost, as before. `i == -1` on an `i32`
  is compiled to an unsigned order compare and would have printed `i >=
  -4294967296`. A length counts only when it is a parameter's: the
  length of a list read from storage is read again where the test is
  printed, after a write that came between, and one a call returned is a
  `Val` there, with no `len` (PR #283 review).

An `i32` parameter's payload masked and compared with `N << 32` for
equality is now read as `i == N`. Without the mask it printed the raw
constant (`i == -8589934592` for `-2`), which does not compile; one
contract in the measurement below did so before this change. A region
branching on such a test is admitted to the rewrite of the next entry as
a `u32`'s is, for equality only. It is read in a helper the decompiler
inlines as well, where a value chosen by it is passed to an outlined
`set`: a helper is lifted with no parameters of its own, and the payload,
read by the declared type of `i`, came out there as a hole (PR #283
review).

Typed integer constants chosen by a test and stored keep their type
(`&if i == 1 { 2u32 } else { 3u32 }`). Nothing else types the stored
value, and bare the two were stored as an `i32`, on a `u32` parameter's
test too.

Measured on 2096 one-function contracts built with soroban-sdk 30.1.0: 91
change.

- 62 for the check in an arm. Before, the equivalence gate found 52 of
  them behaving differently from the original and 1 not compiling; the
  other 9 lost the same check where the gate has no case (it calls a
  `u32` with 0, 1, 2, the maximum and one random value, an `i32` with the
  minimum, -1, 0, 1, the maximum and one random value, and they test `n
  == 3` or `n == -2`). Now all 62 compile and every case of each matches.
- 29 for a stored value chosen by a test on a parameter. Before, the 20
  on an `i32` did not compile (`if i == 4294967296 { 2 } else { 3 }`) and
  the 9 on a `u32` differed from the original in every case, the numbers
  stored as `i32`s. Now all 29 compile and every case of each matches.

Mainnet output is unchanged, and so is every earlier fixture.

Four contracts hold it: `test_arm_u32` (`n > 1`) and `test_arm_i32`
(`i == 1`) at the default level, `test_i32_at` (`i == 1`) at `opt-level =
3` with no link-time optimization, each matching the original in all 384
of its cases; and `test_i32_pick` (one of two `u32`s chosen by `i == 1`
and stored, at `opt-level = 3`, optimized outside the CLI at `-O1`), in
all 48 of its cases. Each decompiles with no hole. The hole ceilings are
unchanged.

Not fixed here: a check under an `i32` compared by order or with `-1`,
under a second `if` on a `bool` that is true, or one of two checks under
an `if` and its `else if`. Of 80 more builds made for these forms, 8 are
among the 62; of the other 72, 56 still behave differently from the
original and 2 do not compile. Nor a check under an `if` on the length
of anything but a `Vec` parameter (the 40 builds made for it decompile
as on the base). A value chosen by a test on a `u32` parameter where
the test itself is lost in an inlined helper (1 build, a hole) is read
by the entry above.

### Fixed — code under an `if` on a `u32` parameter stays under it (issue #66)

At `opt-level = 3` without link-time optimization,

```rust
if n > 3 {
    if items.len() != 5 { panic!() }
}
```

came out as `if items.len() != 5 { panic!(); }` on every call: `n` of 1
with three items succeeds in the contract and panicked in the output. The
`if` on `n` is a branch out of two blocks, around the check, and the walk
passes over a branch it has no statement for.

A region with such a branch is now rewritten to nested `if`s before it is
read, by the pass that already does so for regions on a `bool` or an
`i128` parameter (issue #74). A region is taken when it branches on a
`u32` parameter, read from the local it arrived in, compared with a
constant in one of the forms the lifter decodes exactly:

- `v <u N << 32` (`n < N`) and `v >u (N << 32) - 1` (`n >= N`), the
  parameter as it arrived;
- `(v & 0xFFFF_FFFF_0000_0000) == N << 32` and `!=`, its payload masked.

Rewriting a region lifts its whole function exactly, which brings every
other test in the function into the output, and most are not read exactly.
A list length against a parameter is a `xor` of two `Val`s and came out as
a wrong length test; an equality on an `i32` parameter or a list element
came out against the raw constant; a length narrowed to a byte lost its
mask; an overflow check printed `u == -1`; a `u64` store read before came
out behind a hole. So the function has to be made only of what is read
exactly. The 64-bit operations it may hold are the two forms above (the
second also on the result of `vec_len`), tag checks, constants and stores
to the frame; besides those, locals, the 32-bit operations of a tag check
and of the frame pointer, branches, and calls of host functions that
return and of functions that only panic. Anything else (a load, a shift,
any arithmetic, a call of the contract's own code) leaves the function as
it was. An `i32` parameter is not taken.

The host's `fail_with_error` does not return, and is not on the list.
`panic_with_error!` under the `if` runs on into the trap the argument
checks branch to, and the check of a `Symbol` argument then came out as
`if todo!() { panic!(); }` in front of everything: a hole every call hit.
As a second guard, a function that comes out of such a rewrite with a
hole in its output is lifted again without it.

Measured on 1936 one-function contracts built with soroban-sdk 30.1.0: 22
change, and the equivalence gate finds every case of all 22 matching the
original; 19 of them behaved differently before. Of the 96 with a check
under an `if` on a `u32` parameter, by each of the six comparisons, 50
behaved differently from the original before; 15 of those are fixed and 35
remain. Mainnet output is unchanged, and so is every earlier fixture.

Two contracts hold the two forms, `test_u32_above` (`n > 3`) and
`test_u32_at` (`n == 2`; the equivalence gate calls a `u32` with 0, 1, 2,
the maximum and one random value). Both decompile with no hole and match
the original in all 384 of their cases.
A third, `test_u32_error`, holds the contract error under the `if`: its
output is unchanged from before this change (the store alone, the check
lost). The hole ceilings are unchanged.

Not fixed here: the same `if` at the default `opt-level = "z"`, where the
check is still lost with nothing marking it; on an `i32` parameter; with a
contract error under it; and in a function that does anything else outside
the list above.

### Fixed — a check of a parameter in front of a plain panic is read (issue #66)

`if !enabled { panic!() }` in front of a store came out as the store alone,
on every call, and so did `if items.len() != 5 { panic!() }`: the check is
a branch out of a block to a bare trap, and the decompiler's walk passes
over a branch it has no statement for. Such a branch is now written where
it stands, as `if <test> { panic!(); }`, when all of these hold:

- its label is a bare trap: the code after the block runs straight to
  `unreachable`, calling nothing on the way but functions that cannot
  return and never reach the host. A trap behind a call that fails with a
  contract error is not `panic!()`, and is left as it was;
- every call reaches it: it is on the function's own line of blocks, with
  no branch that goes on before it, and not in an arm of an `if` or in a
  loop. The walk reads some of those layouts as one line, and a check
  written there with no condition around it refuses calls the contract
  accepts (`if n == 3 { .. } else { if !enabled { panic!() } }` read as the
  check on every call). Such a check stays counted as lost, so a store
  after it that is decoded and encoded again shows a hole;
- it tests a parameter alone, in a form whose reading is exact: a `bool`
  parameter that is `false`, or the length of a `Vec` parameter compared
  with a constant for equality. A `bool` that is merely not `0` is also
  what its type check asks, and a `u32` as it arrives is not its number
  (`raw < 0` there is the overflow check of `n * 2`), so those stay
  unwritten.

Measured on 640 one-function contracts built with soroban-sdk 30.1.0 (four
checks in front of a store of ten types, in four profiles, each built four
ways): 181 came out as the store alone with the check gone; 129 do now. In
78 the check is read, in each of them as the source has it. Mainnet output
is unchanged, and so is every fixture but `test_flag_store`, whose checked
store is now read whole.

Two contracts hold the two forms, `test_checked_flag` and
`test_checked_len`. Both decompile with no hole, and the equivalence gate
runs them against the original: every case matches, the refused calls
included. A third, `test_arm_check`, has the check in an `else` arm: it is
not written, and the `u64` store after it is a hole (all 384 of its cases).
With `test_flag_store` read whole (96 cases fewer, one function fewer), the
ceilings are 22234 cases in 236 functions.

Not fixed here, and the same before this change: in `test_arm_check` the
hole stands in the value's place and the amount in the key's, because the
two exits of the block that encodes the value are both left on the stack.

### Fixed — code the passes cut at a stray trap leaves a hole (issue #80)

Stage 4r strips a function's trailing bare `panic!()`, the lift's artifact of
a lost return path. The passes can also move a trap there: lightecho
`remove_assets` lifted a stray trap from its iterator's `next()` in its loop
(#149), the loop body was cut at it, the loop collapsed, and 4r stripped the
trap, so the loop and its write vanished with no mark. 4r now strips only a
trap that ended the lifted body; a moved one becomes `todo!()` (lightecho
`remove_assets` and `add_prices_light`, both blend pools' `bad_debt`).

### Fixed — a loop counter stored at its first-pass value is a hole (issue #80)

A loop body is lifted once, so a local it advances holds its entry value
until the body writes it. fxdao-oracle `set_records` stores its asset index
into a frame slot from such a local, and its bounds check rendered as
`if data.len() <= 0 { panic!() }`. A store of a loop-written local still at
its entry value now stores a hole, unless the pass wrote that local on the
way to the store with a value of its own: a constant, a copy of a local
holding this pass's value (phoenix `swap`'s `deadline`, copied from its
parameter on every hop), or a binding or call result. A copy of a stale
local (`j = i`) or an integer or expression the body computed (`j = i + 1`)
stays stale. The record of a pass's writes is per path, so a write in one
`if` arm never marks the other, and keeps the value written: a local that
holds another one at the store took it from an `if`'s arms, and is stale.
An inner loop starts from the enclosing pass's record, less the locals it
writes, so a value an outer pass left stale stays stale inside it. The plausibility gate now runs on an
8 MiB thread, like the equivalence gate (a debug build's lift of
blend-backstop is near a test thread's 2 MiB). Corpus: that one
condition; hard errors 185, equivalence 2584 / 0 divergences, unchanged.

### Fixed — a loop's `Val`-tag trap is kept on a hole (issue #80)

A trap exit inside a loop lifts as `panic!()`, so a `Val`-tag test guarding
one read as the SDK's conversion check the optimizer drops, though the tested
value may stay a raw `Val` the rendered code never checks. Such a condition
is now a hole and the trap stays (`if todo!() { panic!() }`): blend pools,
comet, fxdao vault and locking pool, lightecho.

### Fixed — loops keep their iteration, and a trap inside one is a panic (issue #80)

- fxdao-oracle `set_records` walks its assets and prices together. Its
  per-asset block holds the SDK's `[Val; N]` fill loop, so the loop
  lifter's exact rewrite of that block refused. The block's exit test and
  its `continue` were then spliced away, and the loop rendered as one pass.
  A nested loop that no branch leaves is now kept in the rewrite.
- A branch from a loop body past the loop to a label that traps was a
  `break`: a decode or bounds trap read as a normal loop exit. It is a
  `panic!()` now (13 contracts). Two cases stay holes or `break`s:
  - A trap exit whose condition folded to a literal read a stale value
    (band `relay`'s decode error flag read `false == 0`); as an
    unconditional panic it took the loop body and its writes with it. Its
    condition is a hole.
  - A loop left from a nested loop (blend-backstop `distribute`) has that
    exit lifted as a `break` of the inner loop only; its other exits stay
    `break`s, or the code after the loop would be lost.
- An SDK `Val`-tag trap with the rest of the code in its `else` keeps both
  paths, with a hole for its condition (`Tag`/`get_tag()` are not public, so
  it kept fxdao-oracle from compiling).

Corpus hard errors unchanged at 185, equivalence unchanged (2584 hole
cases, 0 divergences); no storage, call or event is lost in any function.

### Fixed — an enum built from a runtime row is a hole, not its first variant (issue #80)

The lifter recognizes a helper that builds an enum value (a `br_table` over
the variant, `symbol_new` and `vec_new`) and takes the variant from its
first argument when that is a constant. Any other first argument (a pointer
to a row the caller builds in its frame) named variant 0, so keyed records
were written and read under the wrong key, with no hole:

- fxdao-oracle: `set_records` wrote both per-asset records under
  `AssetsKeys::AssetsData` (they are `AssetRecord` and `AssetLastStamp`),
  and three readers read `AssetsData` too.
- blend-backstop: every `UserBalance(todo!())` key, in `deposit` also its
  pool and emissions keys. `user_balance`'s own key was `UserBalance` by
  luck; it is a hole like the rest.
- blend pools: every `ResConfig(todo!())` key, with the `.eps` field read
  off it in `gulp_emissions`.

A variant no constant names, or an index past the last, is now a hole.
Corpus hard errors 187 → 185, equivalence unchanged (2584 hole cases, 0
divergences), restoration 87.0 → 86.8 (the keys are holes now).

### Fixed — a decode arm that leaves its block no longer leaks its constants (issue #80)

The SDK's `u64` decode is three arms in nested blocks: an error arm that
sets `ConversionError` and leaves by a `br`, a small-value arm (`v >> 8`)
reached only by a branch to the block's end, and the object arm. The lifter
lifts the arm after a tag check as the path that runs and carried the error
arm's constant into the small-value arm, so fxdao-oracle's `set_records`
stored `ConversionError >> 8` (`134217736`) as a price timestamp. After an
arm that never reaches its block's end, a local it set to a constant goes
back to its value at the branch; a value it computed is kept, as before.

- fxdao-oracle `set_records`: the stored `134217736` is a hole.
- `test_constructor` / `contract_with_constructor`: `init_value` and
  `init_value * 2` are stored where there were holes (the third value is
  still one); `test_import_contract` passes the decoded `x` and `y`.
- reflector `set_price`: its update loop, which had no exit, has a held one
  and the push after it; lightecho `add_prices` stores a `PriceData` with
  holes where it rendered an unrecognized host call.
- Corpus hard errors 189 → 187, equivalence hole cases 2730 → 2584 with 0
  divergences, restoration 87.1 → 87.0 (the reflector and lightecho holes).

### Added — loop reads of a slot the loop rewrites are lifted again (issue #34)

The lifter lifts a loop body once, against the frame slots as they were
before the loop, so a read the body makes before writing the same slot
gave every iteration the pre-loop value. A loop's loads and stores are now
classified by whether their address is the same on every pass (built only
from constants, globals and locals the body never writes) and whether a
store lies on a path that comes back to the loop's header. Where the body
reads such a slot before a repeating store to it, the body is lifted again
from the state before the loop with that slot unknown. The re-lift runs in
31 loops across the mainnet corpus. A guard that reads such a slot keeps
its condition as a hole rather than being dropped as a stale loop
condition: band's `env.ledger().timestamp()` call after its ref-data loop
is now under `if todo!()`, where it had run unconditionally. The same
holds for a slot a block's exits join to unknown, and one a call the lift
does not follow overwrites: aqua-rewards' reward-token balance and reserve
reads in two functions, and the blend pools' ledger timestamp read, are
now behind the guard that skips them. No other corpus output changes. An earlier version that skipped the classification
also holed per-iteration buffer reads, such as the SDK's argument
conversion loops.

### Fixed — a local a branch leaves with another value is not the fall-through's constant (issue #80)

The lifter walks a plain `block` as straight-line code and passes each `br`
out of it, so after the block every local holds the value the fall-through
path left. Where that is a constant and a branch out of the block carried
another value, the constant is one path's: taken as the join it folds every
later test of the local and stores one path's value. lightecho's
`add_prices` stored the decode failure path's encoded `134217736` as each
record's `PriceData.timestamp`; aqua-rewards' `deposit` and
`estimate_deposit` tested `min_shares >= 0` on an unsigned amount; blend's
pools published a literal `1` in an event payload. Such a local is now
unknown after the block (only a constant: a value the walk built is often
already the join). In fxdao-oracle's `set_records` the asset's decode tag
is now unknown, and the read keyed by it is no longer rendered: it was
`get(&AssetsKeys::AssetsData).unwrap()`, a field-less key for the helper's
`has`-guarded read of the asset's own entry, trapping where the contract
returns `None`. No other corpus output changes. Hard compile errors
190 → 188 (aqua-rewards); equivalence unchanged (0 divergences, 2929
holes).

### Fixed — a record loaded in an early-exit arm is not its default (issue #80)

`block { if c { A; br 1 } R }`: the lifter walks past the `br` and runs `R`
after `A`, so a frame slot both write held `R`'s value whatever `c` was.
blend's positions loader is `if has(key) { unpack the stored maps; br 1 }
default`, so the default's three empty maps replaced what it loaded:
`bad_debt` wrote the backstop's positions back as `Positions { .. }` of
fresh maps and tested `len() > 0` of a fresh map. A slot the arm and the
rest of the block write differently is now unknown after the block. The
corpus gains holes where it showed defaults (blend's pools, domains'
partial records, one aqua `swaps_chain` loop whose payload is an error on
the exit path) and recovers aqua's `get_liquidity` call. Compile-error
ceiling 193 → 190; equivalence unchanged (0 divergences).

### Fixed — a `Result` getter left from a nested block keeps its paths (issue #80)

A storage getter that writes its `Ok` / `Err` tag from a value block, and
leaves that block with a `br` out of a nested one, is now rewritten into
exact per-path arms before it is inlined: the block's value goes through a
local set on each way out. band's per-symbol `RefDatum` read had rendered
every stored record as `get(..).unwrap(); panic!();` (the constant `USD`
path's branch was dropped); it now reads the record under `has`, keeps its
decode checks as holes, and the caller tests the joined tag. A local written
only integer flags and tested bare reads `if x != 0` / `if x == 0`.

### Fixed — an inlined helper's variables no longer share names with the caller's (issue #66)

- A helper inlined into its caller names each binding after its own wasm
  local (`let var_2`), and the caller's locals have the same indices. The two
  sets of names were spliced together unchanged, so a binding of one could
  stand for the other. aqua's `apply_upgrade` read its deadline as
  `if has(&vp) { vp = get(&vp).unwrap() }`, the key and the value read under
  it one variable; blend-emitter's backstop swap read
  `new_backstop.new_backstop_token`, a field of a field. Each of the helper's
  own bindings now gets a fresh id wherever it leaves the helper: its
  statements, its value, and the caller's stack slots it wrote. A binding the
  caller passed in keeps its name.
- Renaming a binding to another `var_N` keeps it a binding reference, so the
  readers that resolve a binding by its id still find it.
- A name the helper defines and the caller also passed in stands for both;
  a read of it after the helper's own definition (a parameter read renders
  the same as one of the helper's local) is a hole, and the helper's
  definition takes a fresh name.
- An instance-storage key `Variant(<hole>)` is no longer rewritten to the
  union's payload-free variant: band's `DataKey::Relayer(<hole>)` had become
  a write to `DataKey::Admin`.

### Fixed — a value block a branch leaves with another value is not its fall-through (issue #80)

- The walk passes a `br` out of a `block (result ..)` as if not taken, so
  the block's result was the fall-through value alone, whatever the branch
  carried. Where that result is what the function returns (only
  straight-line code follows it, up to a `return` or the body's end), a
  branch carrying another value now makes it unknown. soroswap's
  `sort_tokens`, `add_liquidity` and `remove_liquidity` were always
  `Ok(..)` though each returns an `Error` on another path; aqua-amm's and
  aqua-rewards' `set_emergency_mode` always published
  `enable_emergency_mode`, where `value` chooses between it and
  `disable_emergency_mode`. They are holes now. Blocks whose result feeds
  later control flow are left as they were: an unknown there exposed other
  walks' misreads (soroswap compared a 500..=502 code against 16).
- The SDK's `Result<T, E>` `IntoVal` for a `T` held as one `Val` (a `Vec`,
  an `Address`) is the `Ok` value only under a proven `Ok` tag, as for
  `Result<i128, E>` (#151). soroswap's `router_get_amounts_in` and
  `router_pair_for` returned `Ok(..)` on their `Err` paths.
- A branch out of such a block that the walk does not lift (a guard
  handler consumes a leading `br_if 0` and does not make it a `return` of
  its own) makes the result unknown as well: `block (result i64) { a; f;
  br_if 0; drop; b }` returned `a`. `br_table` exits count too.
  aqua-rewards' `claim_protocol_fees` becomes a hole.

soroswap-CAG5LRYQ returns `Ok` once (`Ok(())`), down from six; restoration
49.1 -> 47.7. Hard errors and equivalence (0 divergences) unchanged. The
tuple-`Result` rendering (#150) is pinned by a unit test, since no corpus
function renders one any more.

### Fixed — a call the lift does not follow leaves the frame it writes unknown (issue #66)

- A call past the inline depth limit that received an address in the
  caller's frame kept every slot there as it was before the call, so a load
  after it read an earlier value. aqua-rewards matched a decoded status over
  integer and `bool` literals the slot held for another read, and called
  `contains_key` on that. The bytes such a callee can write through the
  address are now bounded by a scan of its body (stores at constant offsets
  from it, followed into the calls it makes), and the slots in them are
  unknown after the call; a callee the scan can't follow clears every slot
  from the address on. Corpus soundness ceiling 191 → 180.

### Fixed — a copy is not inlined past a `let` that shadows its source, and a field read off an empty collection is a hole (issue #80)

- The optimizer inlined `let b = a;` into a later read of `b` even when a
  `let a = …` in between rebound `a`, so the read named the new binding.
  fxdao's `clone_pool` copies every field of the existing pool; once the
  struct's slots were known, it stored the pool's `factor` as its
  `deposits`. The copy is now kept when its source is shadowed before the
  use, as it already was when the source was reassigned. On main this
  restores lightecho's `prices_elem.asset_u32` where the walk read a field
  off an integer literal.
- A collection has no named fields, so a field read whose object is an
  empty `Map::new`/`Vec::new` (or a local bound only to one) lost its object
  and an empty constructor took its place. The read is now a hole. Band's
  `extend_ttl(vec.instance_threshold, vec.instance_ttl)` becomes
  `extend_ttl(todo!(), todo!())`.

Corpus errors 194 → 191 (band 7 → 5, lightecho 6 → 5). Restoration: band
82.1 → 81.7 (two more holes). Equivalence unchanged (0 divergences, 2929

### Fixed — a keyed `u128` read that fails with a contract error is the read (issue #66)

- aqua's reserve and fee reads go through a helper that runs the key
  constructor on a constant index, reads and decodes a `u128` (or `i128`),
  and fails with `StorageError::ValueNotInitialized` when the key is
  missing. The read was lost and its trap lifted as
  `if todo!() { panic_with_error!(..) }`; in aqua-amm and the aquarius
  fixture the read rendered as `get(&k).unwrap()`, which fails with another
  error. The two functions are matched instruction for instruction, and
  the key comes from running the constructor on the index. The read is now
  `get::<_, u128>(&key).unwrap_or_else(|| panic_with_error!(&env, E))`.
- A decode's status slot that still holds part of a 128-bit value stored
  earlier reads as unknown: the decoder wrote its status there, and the
  lift lost that store.
- A function whose last expression the lift typed as a scalar other than
  its declared return type (a `u128` read in a `-> Vec<u128>` function) gets
  a `todo!()` tail: the read is not the lost value. `Option` and `Result`
  returns are left alone.

`ValueNotInitialized` guards: aqua-rewards 42 → 0, aqua-amm 3 → 0.
Restoration 86.8 → 86.9 (aqua-rewards 86.2 → 86.5; `get_tokens` moves from
clean to lost: it returned an `Address` read as its `Vec<Address>`).
Equivalence unchanged (0 divergences, 2929 holes). Corpus errors 193 → 194:
the reads expose a pre-existing wrong operand in aqua-rewards'
`swap_strict_receive` and a wrong tuple in aqua-amm's `init_standard_pool`.

### Fixed — a lifted value two unbound locals both reach is bound to neither (issue #80)

- `bind_unbound_locals` binds a local the walk read but never bound to the
  standalone call just before its first read. It visited the locals in a
  hash set's order, which changes from run to run, so when two locals reached
  back to the same call the first one visited took it: blend's `flash_loan`,
  with the stack-frame slots known, named either of an inlined helper's two
  collections `self_addr` depending on the run. The locals are now visited in
  index order, and a call two of them would claim is bound to neither — which
  one holds its value can't be told.

No output change on main (corpus and fixtures byte-identical): the shared
claim first appears with the stack-frame change in progress for issue #66.

### Fixed — a missing-key trap through `Option::unwrap`'s panic is the read's `.unwrap()` (issue #66)

- A helper that reads an optional storage value and then traps on `None`
  through a panic helper whose message is exactly Rust's
  ``called `Option::unwrap()` on a `None` value`` lifted as
  `if todo!() { panic!() }` before the read. The guard tests the read's own
  found/missing flag, so it is the read's `.unwrap()`: the guard is gone
  and the read stays `get(&k).unwrap()`. A guard raising a contract error,
  or a panic with any other message, is left as it was.
- A keyed storage-get wrapper took "the first constant argument" as its key
  variant. fxdao-oracle's func 48 stores its arguments as the key's fields
  and sets the tag itself, so `set_records` read a made-up
  `AssetsKeys::AssetsData` with `.unwrap()` that traps where the original
  returns `None`. The variant now comes only from the parameter the
  wrapper passes straight to its key constructor (the liquidity pool's
  func 20); otherwise the wrapper is not lifted as a keyed get.

5 guards removed and 1 wrong read dropped, all in fxdao-oracle (restoration
88.5 → 90.0, clean functions 1 → 4; overall 87.0 → 87.1). Corpus errors
unchanged (193). Equivalence: 0 divergences, hole cases 2929 → 2730.
`set_records`' remaining writes are still wrong on main (lost loop,
fieldless keys) and now sit behind a `todo!()` value.

### Fixed — a storage flag read through a defaulting `bool` getter is the condition it guards (issue #66)

- Comet reads its `Freeze` flag through a helper that is
  `get::<_, bool>(&DataKey::Freeze).unwrap_or(false)`. The five entry
  points that refuse to run while frozen (`join_pool`, both swaps, both
  single-token deposits) rendered the read as a discarded statement and the
  test as `if todo!() { .. } else { panic_with_error!(.., ErrFreezeOnlyWithdrawals) }`.
- The helper is recognized from its whole body: a missing key returns
  `false`, tag `True` returns `true`, tag `False` returns `false`, any other
  tag traps, as the SDK's `bool` decode inside `get` does. It now reads
  `if !env.storage().instance().get::<_, bool>(&DataKey::Freeze).unwrap_or(false)`.

Comet only (5 conditions). Corpus errors unchanged (193). Restoration
86.8 → 86.9 (comet 89.4 → 89.8). Equivalence unchanged (0 divergences, 2929
holes).

### Fixed — a contract call decoded into a struct the spec does not declare is typed, under a placeholder name (issue #66)

- Blend's pools call the backstop's `pool_data` and decode its result into
  `PoolBackstopData`, a type of the backstop's spec, not theirs. The call
  was `invoke_contract::<Val>` and each field's decode check a lost
  `if todo!() { panic!() }`.
- The struct is now declared as `PoolDataResult`, named after the called
  function, with a doc line saying the name is a placeholder. It is
  `#[contracttype(export = false)]`, so the rebuilt contract's spec gains
  no type. It is declared only when the bytecode proves it: one contract
  call whose function is a small symbol, a map unpack of its result under
  the field names (the unpack's own keys and count, in a struct's sorted
  order), each field handed to one decoder of proven type and stored at one
  offset, and no type of the spec with these fields. Every path through the
  helper is walked: each one that returns has tested every decode as
  succeeded and stores every field and nothing else, so a failed decode
  traps, as the typed call's does. A helper that handles a failure (an
  error, a default) is not the typed call.
- The struct is found only through the helpers proven to decode into it,
  never by its field names: a result with the same field names but other
  types, decoded elsewhere, is another struct.
- The call becomes `invoke_contract::<PoolDataResult>`, which decodes and
  traps exactly as the helper does, and each field's decode reads as `Ok`,
  so its trap folds away. Where the call statement cannot be matched one
  for one, nothing is bound and the field reads are holes.
- A `br_table` arm that leaves one 64-bit half of a 128-bit value in a
  local assigns it an unknown value. Blend's `update_status` keeps the high
  half of `q4w_pct` in the local that later carries the status; it read as
  `status = pool_data.q4w_pct`.

15 lost guards removed in each blend pool. Corpus errors 195 → 193 (each
pool 9 → 8). Restoration 86.8 → 86.9 (blend pools 84.0 → 84.5). Equivalence
unchanged (0 divergences, 2929 holes).

### Changed — contracts with nested loops and helpers decompile much faster

The Blend pools decompile in about 7 seconds instead of over two minutes, in
less than half the memory. A trial lift copied every abstract value it could
see; the copies now share their parts until one is changed. The output is
unchanged.

### Fixed — the changes that took the corpus from 7 compiling contracts to all 24 (issues #66, #140, #149, #239, #243)

The pull requests below were recorded in their own descriptions and in the
`ERROR_CEILING` history of `crates/soroban-ret/tests/corpus_soundness.rs`
rather than here. One line each, newest first:

- Leave the result of 256-bit fixed-point helpers unknown instead of inlining
  them (#279, issue #66)
- Keep a constant integer's type where nothing else types it (#278, issue #66)
- Give each contract call an identity; with #275 and #276 (#274, issue #66)
- Read a constant plain-integer argument as the number (#277, issue #66)
- Recover aqua's ownership transfers and lost guards (#273, issue #66)
- Check the role aqua-rewards checks (#272, issue #66)
- Fill in aqua's admin checks and pool lookups (#271, issue #66)
- aqua-amm compiles, and with it the whole corpus (#270, issue #66)
- blend-backstop and the blend pools compile (#268, issue #66)
- Read blend's and comet's getters; keep a helper's return its own (#267,
  issue #66)
- Aqua: right keys and defaults, u64 getters; aqua-rewards compiles (#266,
  issue #66)
- Keep the code after a contract error that lost its condition (#264, issue
  #66)
- Fix soroban-domains' 180 divergences: a looping check's exit, a getter's
  test (#262, issue #66)
- Equivalence: compare contracts in states that store telling numbers (#260,
  issue #66)
- Recover a proven u32/u64 read divided by a constant (#259, issue #66)
- Reflector compiles: type collections only pushed holes, hole lost returns
  after a typed read (#258, issue #66)
- Render a struct literal beside another type in a vec! as Vec<Val> (#257,
  issue #66)
- Keep a vector a loop trims in place as a let mut (#256, issue #66)
- Test an Option parameter's Void word as is_none; a len() condition as
  nonzero (#255, issue #66)
- Keep a struct for reads taken before its local is rebound to a field (#254,
  issue #66)
- Follow 64-byte stack frames (#253, issue #66)
- Test each i128 a sign test of or-ed high words covers (#252, issue #66)
- Soroswap router compiles: lift its guards' Result error exits (#251, issue
  #239)
- Hole the condition of a trap followed by writes instead of cutting the
  writes (#250, issue #243)
- Comet compiles: lift the token helpers as written, keep guard-only helpers
  (#249, issue #66)
- soroban-domains 4 -> 1, blend pools 5 -> 3: mistyped payloads, misread auth
  fields, mixed events (#247, issue #66)
- Lightecho compiles: type holes and length reads from proven collection kinds
  (#246, issue #66)
- A hole stored into a collection, or a collection written to storage, fixes
  no value type (#245, issue #66)
- Return None / Some(..) for an Option result encoded as a select of Void
  (#244, issue #66)
- Compile the blend pool factory: hole stores of two certain types into one
  variable (#242, issue #66)
- Compile the soroswap factory: hole a literal into a contract-typed local,
  type a lost deploy hash, read a dead-stored get as Val (#241, issue #66)
- Count every compile error in the corpus gate; drop SDK-30-rejected export =
  false (#238, issue #66)
- Render a panic with a lost error as the hole; read a presence-only get as
  Val (#236, issue #66)
- Hole an element read off a never-filled empty collection (#235, issue #66)
- Type comet's round-trip and membership reads; hole a hole-literal comparison
  (#234, issue #66)
- Three one-error contracts compile: blend-emitter, phoenix-amm, fxdao-vault
  (#233, issue #66)
- Hole arithmetic on a bool literal; drop an unread enum argument length
  (#232, issue #66)
- Hole a query on the host's modified copy of a local collection (#231, issue
  #66)
- Hole a Val tag check that cannot compile, keeping both paths (#230, issue
  #66)
- Bind a reused slot anew at each straight-line redefinition (#229, issue #66)
- Hole a returned index, ledger read or untyped call of another type (#228,
  issue #66)
- Hole a comparison of two integer widths (#227, issue #66)
- Type a hole searched for in a typed Vec (#226, issue #66)
- Hole a returned value of a type the return type can never be (#225, issue
  #66)
- Coerce a returned digest to the declared BytesN (#224, issue #66)
- Keep no unwrap the bytecode does not have when folding a presence guard
  (#223, issue #66)
- Clone a reused handle local like a parameter (#222, issue #66)
- Render a two-argument slice as the SDK's range (#221, issue #66)
- Keep a folded tag guard folded when an emptied body is rebuilt (#220, issue
  #66)
- Hole the decoding of a union or struct parameter (#219, issue #66)
- Type a map read by the struct its elements' fields name (#218, issue #66)
- Pin to Val a collection no use types (#217, issue #66)
- Render the value of a collection mutator the SDK way (#216, issue #66)
- Render a constructor deploy as the SDK's deploy_v2 (#215, issue #66)
- Test an integer flag written a hole against zero (#214, issue #66)
- Read soroban-domains' decoded key argument as the key itself (#213, issue
  #66)
- Read a two-arm match on a lost value as an if on the hole (#212, issue #66)
- Return a getter's decoded wide field; invert a void helper's guarded return
  (#210, issue #66)
- Do not bind a lost local to an operation that returns () (#209, issue #66)
- Read the iterator's and getter's traps, and error tails, as conditional
  (#208, issue #66)
- Put the failing path of a guard that branches out in its else (#207, issue
  #66)
- Lift a loop body's exits and its br_table exactly (#205, issue #140)
- Lower the SDK Vec iterator's next() without its stray trap (#204, issue
  #149)

### Fixed — a getter's `Option` tag built as `if has(k) { ..; 1 } else { 0 }` is the `has` test (issue #66)

- A value `if` whose arms leave `1` and `0` was joined only when both arms
  held the same value, so the tag was unknown and every trap on `None`
  stayed `if todo!() { panic!() }`. wasm takes the `then` arm exactly when
  the condition is non-zero: the result is the condition's truth (`0` and
  `1` give its negation). When the condition is a `bool` the lift can read,
  it is bound once (`let exists = env.storage()….has(&k);`) and the traps
  test `exists` / `!exists`, so a later read never re-asks the host after a
  write.
- An inlined helper ending `if c { return v } r` returned `v` as the
  caller's own value. Its value is now `if c { v } else { r }`; with `c` or
  `v` a hole it stays a `return` of a hole, as before: reflector's
  `prices` would otherwise have returned its timestamp.
- The joined flag read as a number is `1` or `0` also when an inlined helper
  returns it: the caller holds it as the helper call's result.
- A function returning an integer that returns the flag itself returns `1`
  or `0`, not the `bool`.

soroban-domains' `init` now refuses a second call
(`if exists { panic_with_error!(&env, ContractErrors::AlreadyStarted); }`),
and fxdao's `deposit` an existing deposit. Holes: soroban-domains 309 → 307,
blend-emitter 30 → 28, fxdao-llp 40 → 38, reflector ×2 66 → 64, aqua-rewards
1881 → 1878, aqua-amm 425 → 424. Corpus errors unchanged (195 after #173).
Restoration 86.7 → 86.8. Equivalence unchanged (0 divergences, 2929 holes).

### Fixed — a checked `i128` multiply's overflow trap keeps its test when compiler-rt computes the flag (issue #66)

- An `i128` multiply with overflow checks calls compiler-rt's `__muloti4`,
  which writes the overflow flag through its sixth argument. The flag was
  read as `a.checked_mul(b).is_none()` only when its store matched one exact
  window. Comet's build (the same one Blend and Soroswap carry) computes it
  in a value-`if`, so the trap on it stayed `if todo!() { panic!() }`.
- `is_proven_muloti4` proves that build: its code matches the known
  compiler-rt shape exactly, and run on 196 operand pairs across the
  overflow edges it writes `a.wrapping_mul(b)` and `a.checked_mul(b).is_none()`.

3 lost guards recovered in comet (`if pool_amount_out.checked_mul(100000000000).is_none()`).
Corpus errors unchanged (195 after #173). Restoration: comet 89.4 → 89.6. Equivalence
unchanged (0 divergences, 2929 holes).

### Fixed — a parameter decoded to its declared type leaves no trap guard (issue #66)

- A proven decode helper's status was kept unknown, so a trap on a failed
  decode stayed as `if todo!() { panic!() }`. When the operand is a
  parameter declared as the helper's type (`u64`, `u128`, `i128`), the
  decode cannot fail in the recompiled contract: its SDK wrapper decodes
  the parameter before the body runs and traps on failure. The status now
  reads `Ok` and the guard folds away (reflector's
  `set_history_retention_period(period: u64)`, aqua-amm's
  `get_tokens(index: u128)`).

3 guards removed: aqua-amm 1, reflector 1 each. Corpus errors unchanged
(181). Restoration: both reflectors 81.4 → 81.6. Equivalence unchanged (0
divergences, 2157 holes).

### Fixed — a trap on a missing storage key keeps its test, `if !has(k) { panic!() }` (issue #66)

- A guard whose branch leads to a trap was kept as `if todo!() { panic!() }`
  unless its test was the host's `has(k) == 1`. The negated test, `eqz` of
  that, is `!has(k)` exactly: the host's `Bool` is `1` only when the key is
  present. It now renders as `if !env.storage().instance().has(&k) {
  panic!(); }` (band's admin-gated functions; soroban-domains' `Oracle` and
  `OffersConfig` reads).

7 lost guards recovered: band 5, soroban-domains 2. Corpus errors unchanged
(181). Restoration 86.2 → 86.3 (band 79.8 → 82.1, soroban-domains 80.0 →
80.1). Equivalence unchanged (0 divergences, 2157 holes).

### Fixed — a contract call decoded as `i128`/`u128` is typed, and its decode check no longer leaves `if todo!() { panic!() }` (issue #66)

- The SDK's typed invoke wrapper decodes the call's `Val` through a separate
  decoder, then traps if the decoder's status says it failed.
  `decode_failure_traps` only read that check as `br_if` to a trap. Mainnet
  contracts write it as an `if` around the trap (`disc != 0`, blend; `disc ==
  1`, aqua), sometimes with the decoder's out-pointer at `fp + k`. Those
  forms are now proven as well. The call becomes `invoke_contract::<i128>` /
  `<u128>`, its value reaches its readers (blend pools' `if gulp_emissions >=
  10000000`), and every path past it reads the status as `Ok`, so the trap
  folds away.
- Two typed calls in a row are two calls. `remove_duplicate_exprs` used to
  drop the first as a lifter artifact (blend-backstop's two `get_balance`
  reads).
- The status is read as `Ok` only when `decode_fails_only_on_wrong_tag`
  proves the decoder fails on nothing but a wrong type. A decoder that also
  range-checks the number can fail where `invoke_contract::<u64>` succeeds,
  and its trap stays. Every decoder in the corpus passes the proof.
- A call that already has a type keeps it in tail position.
- A value-returning function whose lifted body ends without a value keeps
  its hole, even when the optimizer leaves a typed call as its last
  statement. Without this, aqua-amm's `get_total_shares` and
  `get_user_reward` and blend-backstop's `pool_data` would have returned
  that call.

45 lost guards removed: aqua-amm 10, aqua-rewards 12, blend-backstop 10,
blend-emitter 6, arb-bot 2, the two blend pools 3 each. Corpus errors 184 →
181 on top of #168 (blend-emitter 9 → 6); with the two entries above,
205 → 195 on top of #173. Restoration 86.1 → 86.2 (blend pools 91.9 →
93.0, blend-emitter 88.9 → 89.7, arb-bot 94.9 → 95.3). Equivalence
unchanged (0 divergences, 2157 holes).

### Fixed — a contract call that returns `()` no longer leaves its result check as `if todo!() { panic!() }` (issue #66)

- The SDK's `invoke_contract::<()>` wrapper traps unless the call returned
  `Void`. Its recognizer accepted only the `block; ..; i64.eq; br_if 0;
  unreachable` form. Mainnet contracts test with `i64.ne; if; unreachable`,
  often inside a stack frame the wrapper takes and gives back. Those
  wrappers are now recognized as well: the call renders as
  `invoke_contract::<()>`, which makes the same check, and the trap is gone.
- A call proven to return `()` at the end of a value-returning function is
  no longer given the function's return type. Without this, aqua-amm's
  `swap_chained` would have returned its `transfer` call as a `u128`. The
  function keeps its `todo!("decompiled return value")`.

21 lost guards removed: aqua-amm 5, aqua-rewards 7, soroswap 5, and one
each in blend-backstop and the two blend pools. Corpus errors unchanged. Equivalence unchanged (0 divergences, 2157 holes).

### Fixed — storing a call's result no longer deletes the statement before it (issue #80)

- A host call's result stored in a local becomes `let var = call`, in place
  of the call's own statement. The lift replaced the last statement whatever
  it was: when the call emitted none, another effect took its place and
  vanished. aqua-amm's `apply_upgrade` lost its
  `update_current_contract_wasm`; aqua-rewards lost storage `set`s and
  `extend_ttl`s; soroban-domains' `set_offers_config` lost its
  `require_auth`.
- Only the call's statement is replaced now: the same call, wrapped (a
  decode, a field of its result) or with operands since lost to holes. A
  lone `panic!()` is still replaced: it is an inlined decode's trap path
  flattened into the body, and the code after it runs. The call's statement
  may sit behind other plain calls emitted after it; it becomes the `let`
  where it stands.

aqua-amm's upgrade is back. aqua-rewards keeps 11 storage calls (8 `set`, 3
`extend_ttl`), with keys the lift cannot read. soroban-domains keeps its
`require_auth`, on an address the lift cannot read (a hole; restoration
80.3 → 80.1). Corpus errors unchanged (195 after #175). Equivalence unchanged (0 divergences, 2929 holes).

### Fixed — a key whose all-zero row the linker elided is read through getter and setter wrappers (issue #80)

- soroswap factory keeps `DataKey::FeeTo` (variant 0) in a row of zeros
  the linker left out of the data section. Reading such a gap is only safe
  once `gap_row_proven_zero` proves nothing writes it, and that proof
  accepted the row's address only as the direct argument of the key
  constructor. Soroswap passes it through its `get` and `set` wrappers, so
  `fee_to`, `set_fee_to` and `initialize` lost the key, and `fee_to`
  returned a hole behind a `todo!()` guard.
- The proof now also accepts a call to a wrapper whose first parameter is
  only ever passed on to the key constructor (`gap_row_passed_to_ctor`).
  The descriptor-key fold and the fallible-getter protocol run then read
  the proven row as zeros.

soroswap factory: `fee_to` returns `get::<_, Address>(&DataKey::FeeTo)`, and
`set_fee_to` rebuilds its `FeeToSettedEvent`; 2 trap guards and 7 holes
gone. aqua-rewards: one more `PoolRewardConfig` write keyed. Corpus errors
unchanged (205 after #173). Restoration: soroswap 85.1 → 89.1, aqua-rewards
87.3 → 87.4. Equivalence unchanged (0 divergences).

### Fixed — an inlined helper's early return no longer runs its error after the work (issue #80)

- A helper with no result that does `if ok { work; return } fail(E)` lost
  its `return` when inlined, so `fail(E)` ran after the work too. aqua's
  `init_pools_plane` always panicked with `PlaneAlreadyInitialized`, the
  role checks dropped their `BadRoleUsage` error, and several functions
  ended at `todo!("decompiled return value")`. The error now goes in the
  `else` (`if !c { fail(E) }` when the arm has nothing else). Only when
  the error is all that follows the `if`.
- Corpus soundness ceiling 184 → 205: the recovered bodies (aqua-amm,
  aqua-rewards, blend-backstop) show code the walk already produced and the
  early cut hid.

### Fixed — a success path that returns from inside a block no longer runs on into the error after it (issue #80)

- phoenix's `accept_admin` decodes the pending change, checks it, writes
  the new admin and returns `Ok(new_admin)` from inside a block, with the
  "no change in place" error after it. That `return` emitted nothing, so
  the accepted change fell through and the function returned
  `Err(NoAdminChangeInPlace)`. It now returns `Ok(p_admin.new_admin)`.
  Only for a `Result` function, a known value, and a block every branch
  out of which goes to a trap.

### Fixed — SDK 30 builds keep their `checked_add` and `panic!` guards (issue #162)

- soroban-sdk 30 tests `checked_add`'s overflow as `sum >= b` and branches
  over the error arm, where SDK 26 set the error first and tested
  `sum < a`. The recognizer took only the second shape, so `safe_add` read
  as `Ok(a + b)`, which traps where the contract returns `Err(Overflow)`.
  Both shapes now give `a.checked_add(b).ok_or(Error::Overflow)`.
- `stellar contract build` strips panic messages: `panic!("..")` is a call
  to a handler that takes nothing and is only `unreachable`. A branch to
  that call is the contract's own panic, so `if a < b { panic!() }` keeps
  its guard (it decompiled to an empty body).
- `tests/fixtures/sdk30/` gains rs-soroban-sdk v30.0.0's `test_add_u64` and
  `test_fuzz` built through the CLI. Corpus output is unchanged.

### Fixed — a decoded struct's fields are read where its decoder stored them (issue #80)

- A contract-type struct decoded from a `Val` was read as if field `i` sat
  at `8 * (i + 1)`. rustc packs `u32`s, 16-aligns an `i128` and reorders
  fields, so most reads named the wrong field: reflector's `set_price`
  checked the mask's length as the prices', fxdao-oracle's `init` stored the
  base asset as the asset list, fxdao-vault's `evict` read the denomination
  from another field. The lift now follows the decoder's own stores to find
  each field. A field whose store it cannot find is a hole, not what an
  earlier decode left in that memory.
- A word copied with one 64-bit load and store carries both packed `u32`
  fields it holds (fxdao-oracle's `set_core_data` stores the `core_data` it
  was given).
- An inlined helper's join is walked one path after the other, so a slot it
  set to different values on its paths held the last-walked path's value.
  When that is a constant, the slot is unknown after the call:
  fxdao-oracle's `Option<CoreData>` getter made `init`'s "already
  initialized" check always fire, and phoenix compared the ledger timestamp
  with an `Option<u64>` decoder's conversion error. Such a getter's own
  join on whether the key is stored is lifted exactly, so its read is no
  longer an unconditional `unwrap()`.
- A struct decoded from a `Vec` element the lift lost no longer reads its
  fields off the `Vec` (phoenix's `operations.offer_asset`); they are holes.
- A stored value written as a field of a value read from storage is typed
  by that field (phoenix's `Admin`, written as `p_admin.new_admin`).

Corpus errors 179 → 184: fxdao-oracle compiles (−4), aqua-amm −2,
comet −1; aqua-rewards +7 (a dispatch on a now-unknown flag shows arms that
mix `0` and `false`), reflector +1 ×2 (`expires` returns the list where its
element goes, a pre-existing loss now visible), soroban-domains +3.
Restoration 86.1 → 86.5. Equivalence: 0 divergences; holes 2061 → 2833,
all in fxdao-oracle, executed for the first time.

### Fixed — a `let` that shadows a dead binding no longer reads a value that is gone (issue #80)

- The optimizer drops a `let` nothing reads, counting reads up to the next
  `let` of the same name. That `let`'s own value is evaluated before its
  binding exists, so a read of the name there is a read of the dropped
  binding (`let v = q.current; let v = Quota { current: v, .. }`). Once the
  first `let` was gone, the read named whatever else codegen called that
  local. It is a hole now, unless the dropped value reads only parameters
  (`quota.current`): nothing can change that, so the read is that value.
- fxdao-oracle's `set_quota` stored `require_auth()`'s `()` as the quota
  count; it now stores the `quota` it was given, field by field, as the
  contract does.
  phoenix's token-symbol helpers called `push_back` on a `String`, band's
  `relay` pushed a datum built from the vector it was pushed onto, and
  blend's reserve-queue check read `unlock_time` off a `c_factor`. Those
  values are holes.

Corpus errors 190 → 179 (aqua-amm −2, aqua-rewards −3, band −1, blend ×2
−1 each, fxdao-oracle −1, phoenix −2). Restoration 86.1 → 86.1 (phoenix
87.9 → 87.4, band 80.2 → 79.8, fxdao-vault 85.2 → 85.6). Equivalence
unchanged (0 divergences, 2061 holes).

### Fixed — a loop body's guarded block leaves the locals it wrote unknown (issue #80)

- Inside a loop, a `block` whose `br_if` tests a real condition lifts as
  `if !c { body }`. The locals the body wrote were then dropped: after the
  `if`, each read as its value from before the body, which is its value
  only on the path where `c` left the block. Such a local is now unknown,
  unless the body always leaves the loop and nothing else in it branches to
  the block's end.
- band's `relay` read each rate that way: the whole `(Symbol, u64)` tuple
  where the `u64` rate goes, and a pair read before its key was written.
  They are holes now, and two loop exits that had folded to an
  unconditional `break` are `if todo!() { break }`.
- Found under #149: lightecho's iterator `next()` leaves its status and
  its element in one local this way, so the element read as the status.

Corpus errors 195 → 190 (band 13 → 8, the five wrong reads). Restoration
86.2 → 86.1 (band 80.8 → 80.2). Equivalence unchanged (0 divergences, 2061
holes).

### Fixed — SDK 30's `v.first()` returned as an `Option` is recovered (issue #162)

- soroban-sdk 30 lays out `Vec<T>::first()` returned as `Option<T>` by
  setting `None` first, then, when the vec is not empty, overwriting it with
  the front element decoded as `T` and encoded again. The SDK 26 recognizer
  took the other layout, so the return was a `todo!()`. It is now
  `a.b.first()`. Accepted only when the decoder and encoder name `T`'s field
  keys, only words move between them, and a failed decode traps.
- `tests/fixtures/sdk30/test_udt.wasm` is rs-soroban-sdk v30.0.0's
  `tests/udt`; it decompiles with no holes and compiles against SDK 30.
  Corpus and the other fixtures decompile byte-identically.

### Fixed — events are matched by their spec topics; single-value events are read back (issue #162)

- An event was found only by comparing a publish's first topic symbol with
  the struct name in lower case. `#[contractevent(topics = ["map_values"])]`
  on `MapValues` did not match, so the publish stayed in the legacy
  `env.events().publish(topics, data)` form, and a map-format event's data
  rendered as `MapValues { a, b }` without its `#[topic]` field (E0063). The
  spec records each event's prefix topics, and those are now what a publish
  is matched by; the match must be unique.
- A `data_format = "single-value"` event publishes its one data field as the
  data itself, or `()` when it has none. Those are now read back as the
  event struct too, and a map-format publish must name exactly the event's
  data fields.
- `tests/fixtures/sdk30/test_events.wasm` is rs-soroban-sdk v30.0.0's
  `tests/events`. Corpus and the other fixtures decompile byte-identically.

### Changed — soroban 30.0.0 (protocol 30); generated Rust targets SDK 30 (issues #76, #77)

The decompiler now builds against soroban-spec, soroban-meta and
soroban-spec-rust 30.0.0 and stellar-xdr 30.0.0. The equivalence harness
runs on soroban-sdk 30.0.0 (soroban-env-host 30.0.1).

**Supported input:** contracts built with soroban-sdk 20 to 30, protocol 20
to 30. Measured on 20.0.3 to 26.0.1 (the mainnet corpus and fixtures) and on
30.0.0 (the new `tests/fixtures/sdk30/` rebuilds and the SDK's own test
contracts).

**Output:** the generated Rust compiles against soroban-sdk 30.0.0. The
compile-back and equivalence verify crates pin `=30.0.0` and build with
`STELLAR_CLI_VERSION` set, which the 30 SDK requires. SDK 28 changed how
events and structs are encoded, and the output follows:

- SDK 28+ map events leave a `None` field out of their data unless declared
  `sparse = false`, and the spec does not say which. The SDK calls
  `sparse_map_new_from_linear_memory` only for sparse map events, so a
  contract that never imports it (every contract from an SDK before 28
  included) gets `sparse = false` on each map event. One that imports it and
  has one map event keeps the default. With more than one, an event with an
  `Option` data field carries a doc line saying its packing was not
  recovered. Vec and single-value events carry their `data_format`.
- `#[contractevent]` no longer takes `export`, so it is not emitted. A
  `topics = ["x"]` is collapsed only when `x` is the default topic, the
  snake_case struct name.
- A struct decoded from a map reads a missing `Option` field as `None` and
  ignores unknown keys under SDK 28+ (`sparse_map_unpack_to_linear_memory`).
  There is no opt-out, so a
  recompiled pre-28 contract can accept a map the original rejected. This
  is a known semantic delta.

**Protocol 27 to 30 in the lift:**

- Every host function in the protocol 30 `env.json` now resolves by name.
  33 were missing, 22 of them already in protocol 25/26: poseidon, BN254
  field ops and MSM, on-curve checks, u256/i256 checked ops,
  `extend_*_ttl_v2`, muxed-address strkeys. Those with no SDK method to
  lower to (ML-DSA signature checks, delegated account auth, executable
  tags and refs, and the others) render as a named hole that keeps every
  operand.
- The sparse map host functions decode like their non-sparse forms.
- Val tag 79 (`ExecutableTagObject`) is a genuine type tag.
- SDK 30 writes fully qualified spec type names. They are reduced the way
  stellar-cli does before the spec is read.
- SDK 28+ keeps a spec-shaking marker alive with a volatile `i32.load8_u`
  of an `SpEcV1` record next to error panics and event publishes. The
  parser drops those reads; left in, they cut guard conditions apart.

There are no new spec entry kinds or type definitions. Spec consistency
stays at 0 dropped or extra functions and 0 arity mismatches, on the
fixtures and the corpus.

The five `tests/fixtures-src` contracts rebuilt with SDK 30 decompile the
same as their 26.x builds, and `test_sub_u64` now names its own error enum.
`scripts/build-fixtures-sdk.sh` rebuilds them. The SDK's own v30.0.0 test
contracts scored 97.2% accuracy against 98.0% for their 26.x builds; the
lifter gaps are tracked in #162, and the events and `first()` ones are fixed
by the entries above.

### Fixed — a condition comparing two constants is a hole (issue #80)

- 131 conditions in aqua-amm, aqua-rewards and soroban-domains compared
  two constants (`if 0 != 5 { .. }`, `if 2 != 69`, `if 0 <= 10000000`).
  None is a test the contract wrote: each reads a decode status at a frame
  slot's value from before the helper that writes it ran. Read as a
  constant, it decided the branch for every call with no `todo!()` showing.
  Such a compare in a condition is now `todo!()`; a compare with a variable
  side is kept, and so is the rest of an `&&` or `||`.

Corpus errors 196 → 195. That is not a fix: a missing `mut` in
aqua-rewards now sits behind `if todo!()`, which rustc does not
borrow-check. Restoration 86.3 → 86.2 (aqua-amm 90.6 → 89.0, aqua-rewards
89.1 → 87.4): holes now stand where constants did. Equivalence is
unchanged (0 divergences, 2061 holes).

### Fixed — a call written into a merged local is the local's new value (issue #80)

- After an `if` or `match` merges a local's values, the lift skipped every
  later write to it, so reads after the write saw the value from before.
  A host call whose result goes straight into such a local now assigns it
  (`var = call(..)`), and copies that still name the old value become
  holes.
- soroswap's `create_pair` deployed the pair twice, the second time with
  the token pair as the salt. It now deploys once, with the `sha256` salt,
  and the `TotalPairs` increment is recovered. The deployed wasm hash is a
  hole: its read is not recovered yet.
- aqua-rewards' `expired_at` vectors are built with `Vec::new` and
  `push_back` again, where they read as stale copies of other host values.
  blend-backstop's stale timestamp comparison, soroban-domains' `SaleOffer`
  built from the wrong fields, and a soroswap comparison of a vector
  against `16` are holes now.
- A call written into such a local whose result was not just emitted
  leaves the local unknown, not stale.

Corpus errors 227 → 196 (aqua-rewards 63 → 35, soroswap 13 → 10).
Equivalence holds at 0 divergences and the hole count does not rise.
Restoration 86.3, unchanged.

### Fixed — arb-bot compiles; its `init` refuses a second call (issues #73, #80)

- A read copied into another binding (`let b = a;`) was kept as the
  `Option` of `get` whatever `b` was used as. It is one now only where `b`
  is used as one, so `yeet`'s reads of its call tuples' fields are the
  fields (`t.2`), not `t.get(2)`.
- With that type error gone, the `u32` loop length `len` was seen assigned
  a `Val` field of the call tuple: the lift wrote one wasm local's two uses
  under one name. A local bound once to `.len()` and assigned a value the
  function declares as no integer is now assigned a hole.
- arb-bot then compiled, and the equivalence gate ran it: `init` set the
  admin a second time where the contract refuses. With the guard kept
  (above), its condition was a hole, as every trap-branch guard's is. The
  one exact form, the host's `has(k)` tested against `true`, is now kept,
  so `init` reads `if has(&ADMIN) { panic!() }`.

Corpus errors 229 → 227 and arb-bot is the sixth contract that compiles,
executed with 0 divergences (138 of 196 executed functions match on a
value). Restoration 86.2 → 86.3.

### Fixed — `if has(&k) { panic!("..") }` is kept, and not read as `get(&k).unwrap()` (issue #80)

`panic!("msg")` calls `core::panicking::panic_fmt`, which builds the message
and never returns. The lift took only a bare trap, a trap-only function or
`fail_with_error` for a guard's failing path, so a check that ends in a
message panic vanished with no `todo!()`: an `init` written
`if has(&Admin) { panic!("already initialized") }` could run twice, and
`if !has(&Count) { panic!("no count") }` became an unconditional write. A
call of that kind to a helper that never returns (no control flow, ending
in a trap or in a call to such a helper) now ends a guard's failing path in
the exported function: a `br_if` skipping it, a `br_if` several blocks out to it, and a
block whose success path returns before it. Once kept, the optimizer read
the bare `if has(k) { panic!() }` as `get(k).unwrap()`, the opposite check;
it now keeps one the lift emitted, and folds only one that the passes left
bare (a read cut short at its decode's trap); when the lift emitted both
shapes for the key, the condition is a hole. Only the exact `panic!("msg")` call is taken:
`panic_fmt(msg, (len << 1) | 1, &LOCATION)` with constant arguments and the
message readable in the data section. rustc's own panics (overflow,
division by zero, `unwrap`, bounds) go through such helpers too, but pass
only a location or runtime values; taken as guards they turned the
liquidity pool's recovered checked arithmetic into holes. New fixture
`tests/fixtures/test_has_guard.wasm`. The mainnet corpus is unchanged: its
contracts were built by a rustc that drops panic messages.

### Fixed — a collection mutated in place and stored stores the collection, not `()` (issue #80)

The host's `map_put(m, k, v)` returns the new map, and the SDK's
`m.set(k, v)` stores it back into `m`. The lift rendered the host's result
as the method call, so a statement that stores the updated collection
stored the call: comet's `gulp` wrote `&vp.set(t, rec)`, which compiles
(`()` is a `Val`) and writes void where the contract writes its records.
aqua-rewards stored `&gauges.remove(token)` (the removed entry) and
`&expired_at.set(..)`. Such a value is now the collection: the receiver,
when the same call already ran as a statement with nothing written in
between, or else the call runs as a statement just before, when the value
is exactly what is stored or returned and the receiver is not read after.
aqua-rewards' gauge-count check reads `gauges.len()`. The ratchet drops
232 → 229.

### Fixed — an arm that ends a `()` function keeps what follows the `if` off its path (issue #80)

At a function's top level a wasm `return` emits no statement; the function's
value is read off the final stack. In a `()` function nothing is, so an
`if` arm ending in `return` fell through to the code after the `if`, and the
usual shape `if ok { …; return } panic_with_error!(E)` rendered as a function
that always panics. That was comet `gulp` and `join_pool`, blend-backstop
`add_reward`, blend-emitter `queue_swap_backstop`, `cancel_swap_backstop` and
`swap_backstop`, ybx-claim `initialize` and `set_distribution`, and the
aqua-amm/aqua-rewards role and voting-share checks. The rest of the block now
goes in the other arm. It is done when no branch the lift drops lands at the
`if`'s own end: a branch out to a trap (comet's failed decodes) skips that
code too. The ratchet holds at 232.

### Fixed — a bare `get(&key)` is not the plain value a getter returns (issue #80)

A storage read without `.unwrap()` is an `Option`. Seven getters returned
one where the bytecode returns a value computed from it, which the lift had
lost: comet `get_swap_fee() -> i128` (`get(..).unwrap_or(0)`: the helper
stores `0` when the key is missing), `get_spot_price` (a price computed from
both tokens' records and the fee), and `decimals`/`name`/`symbol` (fields of
the stored metadata struct); reflector `last_timestamp() -> u64` (the read
divided by 1000) in both deployments. Each now keeps the read as a statement
and returns `todo!()`. A getter that does return an `Option`
(`history_retention_period -> Option<u64>`) keeps the read as its value.
The ratchet drops 239 → 232.

### Fixed — a constant key index builds the key its constructor's bytecode builds (issue #80)

aqua-amm builds its access-control keys through a constructor that maps a
`Role` index to a name by a `br_table` (`0` → `"Admin"`, …). `Role` is not
in the contract spec, so the lift matched the index against the one spec
union with enough variants: `init_admin` stored the admin under
`WASMDataKey::TokenHash`, the upgrade deadline read the same key, the future
WASM read `TokenFutureWASM`, and `get_privileged_addrs` keyed its map with
`WASMDataKey::StableSwapPoolHash`. A constant index now runs the
constructor's bytecode, and the key is the one it builds: `"Admin"`,
`"UpgradeDeadline"`, `"FutureWASM"`, `"EmergencyPauseAdmin"`. In aqua-rewards
the same evaluation reads 21 `TotalShares` keys that read `TokenShare`, and
removes the bare `panic!()` that the walked constructor's trap left behind,
which had cut the rest of those functions off. The ratchet holds at 239.

### Fixed — `env.ledger().timestamp()` is one value, not a `return` (issue #80)

The SDK reads the time through a helper that decodes the host's `u64` `Val`
and returns early on its object arm. Inlined, that early `return` became the
caller's own: six aqua-rewards `u128` getters (`get_total_accumulated_reward`,
`get_user_reward`, …) and the upgrade paths of both aqua contracts rendered
`return env.ledger().timestamp();` behind two holes. The helper is now a known
SDK shape and lowers to the timestamp as one `u64`, which also brings back the
deadline checks it hid (`if env.ledger().timestamp() < deadline { … }`). An
unsigned compare of a decoded `u64` against a negative constant now renders
the constant's `u64` value (`timestamp <= 18446744073709292415`, not
`<= -259201`). The ratchet rises from 235 to 239: an honest unmask of errors
already in those functions, which the fake returns' type errors had hidden.

### Fixed — an event with one symbol topic publishes a one-element tuple (issue #73)

The host takes an event's topics as a `Vec`. A contract that publishes one
symbol topic builds that `Vec` from the symbol alone, and the lift folds the
one-element vector to the symbol. Rendered as
`env.events().publish(Symbol::new(&env, "kill_claim"), ())`, the symbol is
no `Topics`: 17 hard errors in aqua-rewards and aqua-amm. A lone symbol topic
now renders as the one-element tuple `(sym,)`. The ratchet falls from 250 to
235. Two errors the type errors had hidden now show: a `() == i32` in
aqua-amm and a map written through an immutable binding in aqua-rewards.

### Fixed — a tuple's element read by a constant index is its field (issue #73)

A tuple is a `Vec` of its elements to the host, and the SDK reads field `N`
as `vec_get(t, N)`. Lifted, that rendered as `t.get_unchecked(N)`, which
no Rust tuple has: 17 hard errors across aqua-amm's swap chains, aqua-rewards'
reward config, arb-bot's calls, band's symbol rates and blend-emitter's list.
Where the receiver is known to be a tuple (a parameter, the element of a
`Vec` parameter, a tuple's field, or a `let` bound to one) and `N` is a
constant within it, the read is now `t.N`. The ratchet falls from 261 to
250. band's three reads now show what the lift compares them with (a
`Symbol` against `0`), errors the missing method had hidden.

### Fixed — a `Result` whose `Err` arm the lift loses is not read as `Ok` (issue #80)

soroswap's library math (`quote`, `get_amount_out`, `get_amount_in`) and the
router's copies of it return a validation error as well as a value:
`InsufficientAmount` for `amount_a <= 0`, `InsufficientLiquidity` for an
empty reserve, and so on. All six rendered as just the formula, for example
`Ok(amount_a * reserve_b / reserve_a)`, with no `todo!()` anywhere. The
helper writes its `Result` through an output pointer and the SDK's
`Result<i128, E>` `IntoVal` encodes it. The walk dropped the encoder's `Err`
branch, and the husk drop after the checked i128 helper seeded the
discriminant as `Ok`. The encoder is now a known SDK shape: it is the `Ok`
value only under a proven `0` discriminant, and otherwise unknown. The seed
is gone. The six functions are holes until the out-pointer join (#149) can
recover their guards. soroswap's restoration falls from 79.1% to 49.1%
(overall 87.9% to 86.7%): the formulas were being scored as restored.

### Fixed — a `Result` of a tuple returns a tuple (issue #73)

A contract returns a tuple as a `Vec` of its elements, and the decompiler
already renders that `Vec` as a tuple where the function returns one. It did
not where the function returns a `Result` whose ok value is a tuple:
soroswap's `remove_liquidity` and `sort_tokens` rendered
`Ok(vec![&env, a, b])` under `Result<(i128, i128), _>` and
`Result<(Address, Address), _>`, two hard errors. They now render
`Ok((a, b))`.

### Fixed — a key variant chosen by a constant flag is the one the bytecode names (issue #73)

aqua-rewards builds its unit `DataKey`s through one helper that picks the
variant's name by a flag, with a symbol builder in each arm:

```
block
  if flag & 1 { name = "TotalShares"; br 1 }
  name = "TokenShare"
end
```

Every call passes the flag as a constant. The block was not rewritten as an
`if`/`else` (its arms call functions), so the walk ran both arms and kept
the last name: every such key read `TokenShare`. `estimate_working_balance`
read its total shares as a `u128` under the share token's key, and
`gauges_claim` tested `RewardGaugesMap` where it checks its kill switch
(`IsKilledGaugesClaim`).

- A block left early from an `if` whose arms call only symbol builders is
  rewritten as `if c { A } else { rest }`, but only when `c` tests a
  parameter that every call in the module passes as a constant
  (`param_always_literal`). That keeps the reads and writes of one key
  consistent: they name the variant their bytecode names, or none of them
  change.
- After such an `if`, a constant condition picks its arm's symbol, both as
  the `if`'s value and in a frame slot the arms wrote.

21 keys in aqua-rewards now read `TotalShares`, and one reads
`IsKilledGaugesClaim`. No other contract changes. soroban-domains' key
encoder (`RecordKeys::Record` vs `SubRecord`) is not covered: its getter
receives a decoded discriminant, so its keys keep the walked `SubRecord`.

### Fixed — an outer `else` is not taken by an inner one-armed `if`

`if a { if b { x } } else { y }; z` puts the inner `if`'s `end` right
before the outer `else`. When the structurizer finished an `if`'s then arm,
it read any `else` that came next as that `if`'s own. The inner `if` took
the outer `else`: `y` ran where `a && !b`, and the outer `if` got an empty
else arm with `z` inside its then arm. An `if` now gets an else arm only
where its then arm stopped at an `else`. None of the 24 mainnet contracts
has this shape (LLVM emits `block`/`br_if`), so the corpus output does not
change.

### Fixed — a sorted pair is not read unsorted; a call is not run twice for its value (issue #80)

soroswap sorts a token pair through a helper that writes the pair one way
where `token_a < token_b` and the other way where not:

```
block
  if a > b { out.0 = b; out.1 = a; br 1 }
  out.0 = a; out.1 = b
end
```

The `br` out of a block with no value was dropped, so the second pair of
writes ran on every path. Every reader saw the tokens in the order they
were given: `sort_tokens` returned them unsorted, the router derived each
pair's address from an unsorted salt, and the factory created pairs and
published `NewPairEvent`s with `token_0`/`token_1` as given. Three changes
fix it:

- A block with no value left early from an `if` (`block { pre; if c { A;
  br 1 } rest }`) is lifted as `if c { A } else { rest }`, as a block with
  a value already was.
- When both arms of an `if` write a frame slot and both fall through, the
  slot is `select(c, then, else)` if `c` reads the same anywhere, and
  unknown otherwise. It used to keep the else arm's value, a guess on the
  then path. This includes a then arm that stores the slot's starting value
  back, which counted as no write. An arm that leaves its value on only
  some of its paths (a store in a nested one-armed `if` or a loop, which
  still carries that write's taint when the arm ends) makes the slot
  unknown, even where the two values agree. A slot only the else arm writes
  keeps the else value: its reads are the ones the else path guards (a
  payload read where its decode succeeded).
- The SDK's `Ord` for objects returns `select(r < 0, -1, r != 0)` of
  `r = obj_cmp(a, b)`. That byte is now kept as a value, and its tests
  against `255` and `0` read as `r < 0` and `r == 0`. `obj_cmp` of values
  that read the same anywhere reads the same anywhere, like a comparison.

The sorted pair is valid only where the tokens differ. A later read on the
non-error path does not know that yet, so it is a hole (`sort_tokens` is
`Ok(vec![todo!(), todo!()])`), not the wrong order.

A call with a hole in its arguments is not given a name, since the hole
may stand for different calls. Its later copies were left as written, so
each one rendered as a second run of the call: aqua-amm invoked `deposit`
again in its own result test, and soroswap's factory ran the new pair's
`initialize` twice. Every copy reads a call that already ran (each run is
a statement of its own), so the copies are now holes. A single use in the
next statement, past nothing but call-free traps, still has the call
folded into it.

Four contracts change (soroswap ×2, aqua-amm, blend-backstop). Ratchet
265 → 263 (aqua-amm 44 → 42); equivalence 0 divergences, holes unchanged.
Restoration 88.7 → 88.4: the soroswap router 86.3 → 79.1 and factory
86.1 → 85.5, holes where the token order was wrong.

### Fixed — ybx-claim compiles: `refund` returns the balance it moved (issue #73)

`refund` read as "always panic with `DeadlineError`". Three things were
lost:

- `env.ledger().sequence()` comes back from the host as a `U32Val`, and the
  `>> 32` that decodes it made it unknown. It (and
  `max_live_until_ledger()`) is now the read itself, so the deadline test
  is `sequence() > deadline`.
- The token's `balance` result goes through an out-of-line `i128` decode
  that writes `[disc@0, lo@8, hi@16]` (a build that aligns `i128` to 8
  bytes, its high limb stored through `out + 16`). That layout is now
  recognised (`I128Packed` / `U128Packed`, by the store addresses the
  helper computes), along with the caller's trap on a failed decode (a
  branch to a block that `unreachable` follows). The call is typed
  `invoke_contract::<i128>`, which makes that trap itself.
- An `if` arm that ends in the function's `return` returned nothing outside
  a restructured function, so the arm fell into the code after the `if`.
  The arm's value is now an explicit `return`, read through the one binding
  of a call the arm made (`return balance`, not a second call). A
  restructured function is lifted twice (rewritten and original shape), and
  only the kept lift's recorded returns are counted against its body. Only where
  no branch leaves the arm unrecorded: the generic lift drops such
  branches, and band's `is_relayer` traps on a missing admin first, so its
  value stays a hole rather than a clean `has(..)` with the guard gone.

Two fixes the corpus review turned up:

- The optimizer folded `a == a` / `a != a` even when `a` held a hole, so
  `todo!() != todo!()` was `false`. aqua-rewards syncs its reserves when the
  ledger sequence differs from the last synced one, and that whole block
  was deleted; reflector and soroswap lost loop conditions the same way.
  A comparison of two holes is now kept.
- A void helper whose out-slots hold a clean `i128` after the call had its
  guards dropped as checked-arithmetic husks. Blend's constructor stores
  its decoded `min_collateral` into the pool config and passes it to the
  validator, which only reads it: the `InvalidPoolConfigArgs` guards
  vanished once the decode was recognised. The slots must now have been
  written by the helper.

A storage read assigned to a variable nothing reads, which only ever holds
reads or a hole, takes `Val` like a discarded read (ybx-claim's `claim`
fell back to `!`, a hard error).

ybx-claim compiles (5 clean contracts) and the equivalence gate executes
it: 10 functions, 136 cases, 0 divergences, no holes; it joins the
contracts the gate must execute. The ratchet goes 264 → 265: ybx-claim
1→0, and each blend pool +1, where the known sequence turns an `if
todo!()` into a comparison with a read whose key is lost (left untyped on
purpose). Restoration 88.5 → 88.7; unknown-oracle 84.0 → 83.0, where an
`Ok(())` tail that also covered the already-initialised path is now a hole.

### Fixed — a collection element read used as the element is `get_unchecked` (issue #73)

The host's `vec_get` / `map_get` trap when the element is missing. The
lift rendered them as the SDK's `get`, which returns an `Option`, so a read
used as the element (a call argument, a field, a key) did not compile
(`expected Address, found Option<Address>`). A read that is used as the
element is now `get_unchecked`, which is the same trapping read
(`unchecked_element_reads`). A read that is used as an `Option` keeps
`get`. That covers reads that are discarded, returned, tested, matched,
compared with `None`/`Some`, the receiver of an `Option` method, or aliased
by a binding used that way.

The ratchet goes 283 → 264: band 19→13, aqua-rewards 82→77, aqua-amm
45→44, lightecho 7→6, soroswap-CAG5 4→2, and fxdao-llp 4→0. fxdao-llp
compiles, so the equivalence gate executes it for the first time: 12
functions, 2360 cases, **0 divergences**. That needed the two fixes above
first; before them, its pool guards were dropped and 216 cases diverged.
924 of its cases reach a hole in seven functions: unread conditions, and
the structs it writes back. The hole ceilings rise with that reason
recorded (1137 → 2061 cases, 17 → 24 functions), and fxdao-llp joins the
contracts the gate must execute. Restoration is unchanged.

### Fixed — an `Option` getter's niche tag is read as `!has(key)` (issue #80)

The SDK's `Option<Pool>` getter in fxdao-llp stores its tag in the byte of
the pool's `bool` field. The tag is `2` where no pool is stored. Where a
pool is stored, it holds the decoded flag, and a byte that decodes to `2`
traps first (`br_if` to an `unreachable`). The previous fix made the tag
unknown after the getter's `if`, so every `PoolDoesntExist` guard was a hole.
The lift now proves the found arm cannot leave `2` (`niche_proof_arms`:
`local.tee l; i32.const k; i32.eq; br_if 1` to a block followed by
`unreachable`, and nothing later in the arm writes `l`). It then joins the
tag as `select(c, flag, niche 2)`, and a test of that against `2` reads back
`!c`. Each guard is now the contract's own
`if !has(Pool(asset)) { panic_with_error!(PoolDoesntExist) }`. The proof
holds only where every path through the arm passes the trap: a branch
before it that leaves the arm other than to the trap (`leaves_but_to_trap`)
would reach the join with `l` still `k`, and there is no proof.

The read of a key that a later `if` tests for presence again is no longer
unwrapped (`unwrap_reads_only_where_missing_traps`, run before optimizing).
The code goes on where the key is missing, so folding `if has(k) {
get(k).unwrap() }` into an unconditional unwrap made it trap there.
fxdao-llp's `set_pool` makes a new pool where none is stored. The SDK's
`get(k).unwrap_or(..)` reads in aqua-amm, aqua-rewards and comet take the
same shape.

Five contracts change. fxdao-vault gains `if !has(CoreState) { panic!() }`,
the `unwrap` of its missing state. The ratchet holds at 283, and
equivalence is unchanged (0 divergences). Restoration is 88.4 → 88.5:
fxdao-llp 87.4 → 89.2, fxdao-vault 87.9 → 88.7.

### Fixed — an `if` the lift cannot join leaves its locals unknown, not as they were before it (issue #80)

After an `if` whose two arms leave a local with different values, the lift
keeps a variable for the local only when one of the values is something
it names (a parameter, a call's result, a comparison). For any other value
it kept the local as it was before the `if`. fxdao-llp's pool getter starts
its `Option` tag at `2` (no pool) and sets it to the pool's decoded flag
where the pool exists. Every caller's `tag == 2` check read `2 == 2`, so
the `PoolDoesntExist` guard was either dropped or folded into an
unconditional panic. `withdraw` stopped there and lost the rest of its
body, and blend-backstop wrote its `Backfill` flag on every path. The local
is now unknown after such an `if`: the guards are honest holes, and
`withdraw` keeps its deposit checks and its rewards transfer.

Three smaller fixes come with it:

- `r.is_ok() == 0`, which a `try_call` status test negated for a `br_if`
  past the failure, is `!r.is_ok()`. `is_ok`/`is_err` are known to return
  `bool`, like `contains_key`.
- `if has(k) { get(k).unwrap() }` folds to `get(k).unwrap()` on the
  assumption that a missing key traps. Where the next statement raises a
  contract error, the missing path goes on to that check instead. The read
  is no longer unwrapped there (fxdao-llp's `clone_pool`, aqua-amm's
  `ok_or(ValueNotInitialized)` reads), so it cannot trap first.
- `block (result t) { pre; if c { A; br 1 } rest }` is lifted as
  `if c { A } else { rest }` when nothing in it calls and nothing else
  branches. Lifted as written, the `br` was no exit and `rest` ran after
  `A` on every path. fxdao-llp's `set_pool` now writes the pool under its
  own asset rather than under a key read back from storage. soroswap's
  `pair_for` returned an address built from the unsorted tokens; it is now a
  hole.

Four contracts change. The ratchet holds at 289, and equivalence is
unchanged (0 divergences). Overall restoration does not change. Three
contracts score lower because guards that were silently gone are now holes:
fxdao-llp 88.7 → 87.4, soroswap-CAG5 86.8 → 86.3, blend-backstop 88.5 →
88.4. `set_pool` still reads the stored pool unconditionally where the
getter found none. Reading the getter's tag as `!has(key)` is what would
fix that.

### Fixed — a `block` in a loop body that returns to the loop header keeps the loop's labels (issue #139)

Inside a loop body, a plain `block` is one more label for the branches in
it. The loop lifter lifted the block as if its labels were the loop's own.
band's relayer loops (`for r in relayers { remove(Relayer(r)) }`) jump
back to the header from inside such a block, and they rendered as
`loop { if .. { panic!() } break; ..remove(..); break }`. The per-element
write sat behind the `break` and was unreachable, and in `add_relayers` it
was keyed by the wrong slot (`DataKey::Admin`).

A block that branches back to the loop header is now rewritten by the
exact restructure pass into branch-free `if`s. A branch out of the block
becomes a `br` that counts the labels from where it lands. The loop lifter
takes the tree in the block's place. The rewrite is used only when the tree
is flat, with no `block` or `loop` left in it, and only for blocks that
continue the loop.

Four contracts change: band (both relayer loops and `transfer_admin`), blend
fixed and yieldblox (`new_auction` gains the bid map its sibling arm
already had), and lightecho. lightecho's `remove_assets` was already wrong:
a `return` in its loop body is dropped and the exit path's storage write is
spliced in (issue #140). It used to render an unconditional
`set("assets", Vec::new())` before the filter, and now renders only its
reads. A loop-body `if` now passes on the local writes of the arms that
reach its end, as one arm's value or the arms' common value, or as a hole
where they differ. Before, it dropped them, so code after it read stale
values. Overall restoration falls 88.5 → 88.4. band falls 84.8 → 83.4,
since its loops are now visible with their holes. lightecho rises 93.9 → 94.2
only because `remove_assets` lost code. Equivalence holds at 0 divergences.
Corpus hard errors rise 286 → 289. band gains three `Option<Address>`
mismatches where the loop's element read (`Vec::get`) is used as an
`Address`, and loses one. lightecho's orphaned `Vec` binding can no longer
be typed.

A call result an arm binds (`let var_n = call()`) is out of scope after the
`if`, where `var_n` names an outer binding of the same local. A local or
frame slot an arm left reading such a binding is now a hole, as is the local
the arm rebound. Blend's fixed and yieldblox pools read a map through such a
binding (`map.set(..).len()`); those are holes now, and the ratchet falls
289 → 283 (12 → 9 in each pool).

### Fixed — a wasm `loop` leaves at its end, and an `if` arm's branch back to its header continues (issue #136)

A wasm `loop` repeats only when a branch returns to its label. When control
reaches the end of the body, the loop exits. The decompiled Rust `loop`
does the opposite: it repeats when it reaches the end. The lifter never
added the exit, so any loop it could not simplify rendered as an infinite
loop. In aqua-rewards, 26 functions (`get_unused_reward`,
`checkpoint_reward`, ..) contained `loop { if todo!() { continue } }`, and
the code after it was lost.
Inside an `if` arm in a loop body, every label is also one deeper. The
`br 1` that returns to the loop header rendered as `break`, so loops like
band's per-symbol removal or fxdao's `migrate_deposits` ran their body
once.

Each `if` arm now counts as one more label, so a branch to the header is a
`continue` and a branch past the loop's label is a `break`. A body that can
reach its end gets a trailing `break`. The SDK's buffer-fill loops, whose
stores are not rendered, are then loops of nothing but control flow. Each
condition is built only from values, comparisons and arithmetic, with no
call at any depth. The optimizer drops these loops, as it already did for
`loop { if c { break } }`. A `br_if 0` that closes an arm reaches only that
arm's end, so the rest of the arm runs under `if !c { .. }`. A
`loop { ..; break }` is flattened into straight-line code only when it has
no earlier `break` or `continue`. Before, an earlier exit was lost when the
loop was inlined.

Eighteen contracts change, and restoration rises 87.8 → 88.5. Corpus hard
errors rise 213 → 284, all from code that used to be hidden:

| Contract | Errors |
|---|---|
| aqua-rewards | 23 → 82 |
| aqua-amm | 31 → 45 |
| soroban-domains | 30 → 28 |

The new errors are mostly `.set` or `.get` on a receiver the lifter lost,
the lost-map class of issue #34. Equivalence holds at 0 divergences.
blend-emitter's re-stored `Swap` now takes its `unlock_time` from the
stored swap instead of the wrong field.

### Fixed — an `if` value the lifter cannot join still takes its stack slot (issue #80)

A value-producing `if` whose two arms leave different values that no join
can express pushed nothing. Every operand below it moved up one place, so
the instruction that consumed the result read the wrong values. In
fxdao-liquidity-locking-pool, the deposit getter's `if found { 1 } else { 0 }`
store wrote nothing to the found flag. `deposit`'s `DepositAlreadyExists`
guard and `migrate_deposits`'s `DepositDoesntExist` guard then tested the
pool's `asset` field. The `if` now leaves an unknown value, and both guards
are holes.

The aligned stack exposed three more wrong shapes, each now fixed:

- **An inlined `if c { ..; return v } panic!()`** spliced its `return` into
  the caller as the caller's own, ending comet's `join_pool` in `panic!()`.
  It is now `if !c { panic!() }` followed by the arm's statements, with `v`
  as the call's value. This applies only to straight-line statements before
  the `return`.
- **A multiply's sixth pointer is its overflow flag.** When the flag's store
  is not the exact window that proves it (comet's `__muloti4` computes it in
  a value-`if`), the product's low limb was written there. The flag then
  read as the product, rendering `if amount * 100000000000 != 0 { panic!() }`.
  The flag is now unknown.
- **A comparison of two constants in a loop body** reads a local the body
  updates at its entry value, because the body is lifted once. It is now a
  hole, as the loop's `block` + `br_if` arm already treated it. The example
  is blend's `[u8; 16]` decode loop, which rendered `if 0 != 16`.

Other recoveries, as recorded in the corpus outputs:

- reflector's `protocol_update` key is a `String`.
- aqua-amm's `TokensSetPools` key holds its token hash. The hash was
  previously stored as the value.
- comet's `exit_pool` body is lifted past the point where it used to stop.
- band's `ReferenceDatum { rate: resolve_time, .. }` was built from shifted
  operands and is now a hole.

Corpus hard errors 216 → 213:

| Contract | Errors |
|---|---|
| fxdao | 6 → 4 |
| band | 19 → 17 |
| comet | 13 → 14 |

comet rises by one `E0282` because more of its body is lifted. Overall
restoration falls 88.0 → 87.8, because wrong values became holes in fxdao,
band, comet, blend and reflector. Equivalence holds at 0 divergences.

A loop of only control flow, `loop { if c { continue } break }`, was deleted
as unobservable. Deleting it also deleted the chance that it never ends, so
a function that hangs or runs out of budget there rendered as one that goes
on. Such a loop is now dropped only where the wasm proves it counts: a local
stepped by a constant every pass and tested by the loop's branch (the
compiler's copy, fill and power loops). Others stay as loops, among them
character walks, symbol encoding and a Euclid step in aqua, fxdao, phoenix,
reflector and blend-backstop. Overall restoration falls 88.5 → 88.2.

blend-fixed-pool's and blend-yieldblox-pool's `flash_loan` lifted a counted
decode loop followed by an unconditional `panic!()` that cut the rest of the
body. Dropping the proven loop when it is lifted removes that panic, and the
body after it is recovered: the `Positions` read and its TTL extension. Its
unannotated `Map::new` adds one `E0283` in each, so corpus hard errors go
284 → 286. Equivalence holds at 0 divergences.

### Fixed — a `try_*` call's status test is `.is_err()` (issue #80)

The SDK's `try_*` helper for a contract call (a token's `try_transfer`)
stores a status at its result pointer: one value when `try_call` returns an
`Error`, another for any other result. fxdao-liquidity-locking-pool's
`if token.try_transfer(..).is_err() { panic_with_error!(..) }` compiles to a
test of that status against the second value, `2`. It rendered as the call
compared with `2`, an E0369, with the call made a second time as a statement
before it.

The status the helper stores on success is now read off its bytecode. The
whole shape is required: the result pointer's store of a value block that
holds one `try_call` and an `Error` tag test, and whose every exit carries a
different status. A test against that status is `.is_ok()` or `.is_err()` on
the call's result, and the call is made once.

Corpus hard errors 219 → 216, all three in fxdao-liquidity-locking-pool, and
no other contract's output changes. Its restoration rises 88.9 → 89.1.

### Fixed — a call through the SDK's argument array keeps its arguments (issue #80)

The SDK builds a contract call's arguments in a `[Val; N]`: a loop fills the
array with `Void`, and its exit, at `i == N * 8`, copies the arguments in and
makes the call. Lifted once from the loop's entry, the exit ran with the
counter at 0, so the copy moved one word. fxdao-liquidity-locking-pool's and
soroban-domains's token `transfer`s were rendered as `[from, to, from]`, with
the amount being the sender's address. Every such call also sat inside a
`loop { if todo!() { .. } else { break } }` that was never in the contract.

- **Fill-then-exit loops.** When the counter provably enters at 0 (set to 0,
  or a declared local nothing before the loop writes) and the buffer is a
  tracked frame, the loop is lifted as the fill, run to the end, followed by
  its exit. The exit may hold only memory loops, never calls, and must not
  branch out of the loop.
- **Argument copies.** A copy loop written `while i != N` is modelled like
  the `if i == N { break }` form, but only when its counter enters at 0. Its
  direction is now read off the load instead of guessed from the smaller
  offset; the guess copied aqua-amm's `deposit` arguments backwards.
- **Helper returns.** An inlined helper whose `return value;` is followed only
  by the bare trap of the SDK's type check on that value now returns the
  value. Before, the `return` was spliced into the caller as the caller's own
  return: phoenix's `simulate_swap` returned its pool lookup, and soroswap's
  router `add_liquidity` returned `Ok(todo!())` right after `pair_exists`.

The amounts the transfers fabricated are now `todo!()`: the copy reads a
frame word the lifter does not know. Eleven contracts change, and 34 one-pass
loops and their `todo!()` conditions go away. Corpus hard errors hold at 219,
and the equivalence gate is unchanged (0 divergences). Restoration rises in
aqua-amm (91.0 → 91.2), blend-emitter (91.4 → 91.8), comet (94.2 → 94.4),
soroswap's router (86.7 → 86.8) and ybx-claim (92.9 → 93.5). It falls in
fxdao-liquidity-locking-pool (89.4 → 88.9) and soroban-domains (78.5 → 78.4),
whose fabricated amounts are now holes, and in phoenix (88.6 → 87.9), whose
`swap` now shows its call to the pool, with holes for most arguments.

### Fixed — a tuple payload is built as a tuple (issue #73)

A `contracttype` tuple is encoded as the `Vec` of its elements, so the
lifter sees a union variant's tuple payload as the vector it was built from.
fxdao-liquidity-locking-pool's `DepositsStorageKeys::Deposit((Address,
Address))` keys rendered as `Deposit(vec![&env, asset, caller])`, an E0308
at each of its reads and writes. A variant whose spec payload is a tuple, built
from a `vec!` of as many elements, is now built from that tuple, which
encodes to the same value. A parameter moved into more than one such tuple
is cloned, as it already was for other variant payloads.

Corpus hard errors 222 → 219, all three in fxdao-liquidity-locking-pool, and
no other contract's output changes. Its restoration rises 89.2 → 89.4.

### Fixed — a loop index read at its entry value is a hole (issue #80)

A loop body is lifted once, starting from the locals' values on entry. A
local the body writes holds that value only on the first pass, but a read of
it before the body's write was rendered as the entry value. The index of a
`Vec` walk became the literal `0`: fxdao's `migrate_deposits` rendered
`depositors.get(0)` for every depositor, and band's `relay` read
`symbol_rates.get(0)` on every pass. It compiled nowhere only because an
`.unwrap()` was missing; with one, every pass would have read element 0.

Each loop body now knows which locals it writes (other than recovered
loop-carried variables) and their entry values. When a `vec_get`'s index is
pushed by plain register arithmetic (`local.get L`, its `U32Val` encoding
`(L << 32) | 4`, `L ± K`), and it reads such a local that still holds its
entry value, the index is `todo!()`. In a nested loop, a local both loops
write is checked against what it held when the inner loop was entered, so an
outer body that resets the index before an inner walk is caught too. Nothing
else in the loop changes:
poisoning every loop-written local broke the SDK's own fill and
symbol-building loops, which have no host call.

Rendered `.get(0)` indexes that become holes: arb-bot 4, band 8,
fxdao-liquidity-locking-pool 4, lightecho 2, reflector 1 each, aqua-amm 3
(the swap-chain walk), blend-emitter 1 (a read used in several places
renders at each). Corpus hard errors stay 222, and no
contract's count moves. Restoration drops where a
fabricated `0` became a hole: arb-bot 97.3 → 95.8, band 86.3 → 85.1,
fxdao-liquidity-locking-pool 89.8 → 89.2, lightecho 94.4 → 93.9, aqua-amm
91.1 → 91.0, blend-emitter 91.7 → 91.4, overall 88.1 → 88.0.

### Fixed — soroswap factory's `fees_enabled` returns its stored flag (issue #80)

`fees_enabled` rendered a discarded read and a `todo!()` return. Its value
block carries a constant out on each early exit: the `NotInitialized` error,
then `false` when the flag was never stored. The rest of the block is the
SDK's `bool` decode of the read, which leaves to a trap when the stored value
is not a `bool`. The lifter handled only the first exit and holed the rest,
since a further exit made the block's value depend on the path. Now each
later exit that carries a constant of the return type (the contract's error,
or an `Ok` `bool`, `u32` or `i32`) is `if cond { return <constant> }`.
The decode is folded to a `bool`-typed read, whose `TryFromVal` makes the
same tag check, but only when the decode is the exact SDK sequence and the
label its `br_if 1` leaves to only traps:

```rust
if !env.storage().instance().has(&DataKey::FeesEnabled) {
    return Ok(false);
}
Ok(env.storage().instance().get::<_, bool>(&DataKey::FeesEnabled).unwrap())
```

Only soroswap factory's output changes. Corpus hard errors stay at 222, and
soroswap factory's restoration goes 85.3% → 86.1%. The contract does not
build (its 13 errors are all in `create_pair`), so the equivalence gate does
not run it; the recovered body was checked against the bytecode by hand.

### Fixed — a storage read whose fields are read is typed as that struct (issue #73)

`env.storage().persistent().get(&k).unwrap().asset` (or a `let` of the
read whose fields are read later) left the get's value type unknown, since
a field read does not tell rustc which struct (E0282). A field read is only
valid on a struct that has the field, so when exactly one struct of the
contract's spec has every field read, the get is annotated with it:
`get::<_, Pool>(&k)`. If no struct has them, or two do, the get is left
alone. A name bound more than once or reassigned is also left alone. So
is a read whose key holds a hole, or whose key the contract proves holds
another type: the lifter may have keyed that read wrongly, and typing it
would make a wrong read compile (blend's `ResConfig(todo!())` read whose
fields are `AuctionData`'s stays untyped).

This is a type annotation only. Corpus hard errors drop 226 → 222:
- 8 E0282 errors are gone (blend ×2: 1 each; fxdao-liquidity-locking-pool:
  4; fxdao-vault: 2).
- 4 errors surface that the unknown type was hiding (blend ×2: 1 each;
  fxdao-liquidity-locking-pool: 2). Each is a wrong field read already in
  the output: blend reads `.unlock_time` of a `u32`, and
  fxdao-liquidity-locking-pool compares a pool's `asset` with `0` and tests
  it as a `bool`. fxdao-vault's typed `CoreState` reads also let the
  struct-slot rebind below fire there (`vp = core_state.clone()`).

### Fixed — an unsigned range check renders its bounds (issue #73)

rustc compiles `lo <= x && x <= hi` on an unsigned `x` to one wrapping
subtract and one unsigned compare. The lifter rendered that as plain
arithmetic: blend's `max_positions < 2 || max_positions > 60` check read
`max_positions - 61 < -59`. That is a checked subtract that traps for every
`max_positions < 61`, compared against a negative bound no `u32` holds
(E0600). The compare `x + c <u k` holds exactly for `x` in `[-c, -c + k)`
modulo `2^n`, so it is now rendered as those bounds:
`max_positions >= 61 || max_positions < 2`. `<=u` is `< k + 1`, and `>u` /
`>=u` are the complements. This applies only when `x` is a parameter whose
spec type is the unsigned integer of the compare's width (`u32` for `i32`,
`u64` for `i64`), where the bounds are exact. A signed or untyped operand
keeps the raw compare.

Corpus hard errors drop 232 → 226: the 6 E0600 errors in blend's two pools
are gone (constructor and `update_pool` `max_positions`, `new_auction`
`percent`), and no error surfaces.

### Fixed — a local that holds a stored struct is the struct, not its first field (issue #73)

The SDK decodes a stored struct into memory, and the local's slot holds the
whole struct. The lifter rendered that copy as the struct's first field:

```rust
let mut vp = CoreDataKeys::CoreData;
if env.storage().instance().has(&CoreDataKeys::CoreData) {
    let core_data = env.storage().instance().get::<_, CoreData>(..).unwrap();
    vp = core_data.adm;
}
let col_asset = vp.col_asset; // a field of `CoreData`, not of an `Address`
```

When every use of the local reads a field of that struct, the assignment is
now `vp = core_data` (`core_data.clone()` when it is read elsewhere). This
is right whichever half the lifter got wrong: if the slot did hold the
field, `vp.adm` on the struct is still that field. The key left in the slot
before the read (`CoreDataKeys::CoreData`, the wrong type for the value)
becomes a hole.

This applies only when all of the following hold:
- the struct comes from one annotated `get::<_, S>(..).unwrap()`;
- the assigned field is not itself a struct;
- the local is never used bare;
- every other value it takes is a hole, a self-read `vp = vp.f`
  (dropped), or that key.

Each `let` is judged over its own scope; a nested `let` of the same name
starts another variable.

Corpus hard errors drop 239 → 232, and no error surfaces. The 7 removed
errors (6 E0609, 1 E0308) are in blend-emitter (`swap_backstop`) and
soroban-domains (`set_record` and `set_offer`, each reading `CoreData`).
soroban-domains restoration dips 78.6 → 78.5 for the key default that is
now a hole.

### Fixed — a storage read whose value is only discarded compiles (issue #73)

The SDK's "get, bump the TTL, hand the value back" idiom lifted as

```rust
if env.storage().persistent().has(&k) {
    let value = env.storage().persistent().get(&k).unwrap();
    env.storage().persistent().extend_ttl(&k, ..);
    value;
} else {
    0;
}
```

The `get`'s value type was never fixed: the binding's only reader,
`value;`, throws the value away. rustc rejected it (E0284). A get whose
binding is never read was already annotated `get::<_, Val>`; a read that is
a bare discarded statement outside tail position now counts as no read
either. A tail statement can be the function's return, so it still
counts.

This is a type annotation only; no value changes. Corpus hard errors drop
250 → 239: 11 E0284 errors across aqua-amm, comet, blend-backstop and
ybx-claim, and no new error elsewhere.

### Fixed — xycloans's `borrow` and `borrow_erc` return `LoanNotRepaid` (issue #73)

When the loan's repayment (`try_invoke_contract(token, "transfer_from",
..)`) failed, both functions still updated the dust and fee totals,
published the `borrow` event, and returned `Ok(())`. The original returns
`Err(Error::LoanNotRepaid)` and does none of that.

The repayment helper both functions inline sets its result code to `4`,
tests whether the call returned `Void`, and only then makes the updates
and sets the code to `7`. The caller returns `table[code]` unless the code
is `7`. Four changes, which only work together:

- **The tag of a `try_call` result stays known** inside an inlined helper.
  The test `(r & 0xFF) == 2` becomes `result == Ok(Ok(()))` on
  `try_invoke_contract::<(), _>`, which holds exactly when the host
  returned `Void`. The call is bound once (`let transfer_from = ..`) so the
  test reads its result rather than calling again.
- **A helper's result code joins as a select.** A local preset to one
  constant, set to another by a guarded body, and returned becomes
  `select(c, 4, 7)` instead of either constant.
- **The caller's test reads the condition back:** `select(c, 4, 7) != 7`
  is `c`. Inside `if c`, a local holding `select(c, x, y)` is `x` (and `y`
  in the `else`), so the failing arm reads `table[4]`, `LoanNotRepaid`.
  Only a condition built from bindings, parameters and constants is
  assumed this way, never one that would call the host again.
- **The return tail reaches past a counted copy** whose counter the arm
  sets again afterwards. `borrow_erc`'s failing arm still holds its
  argument-copy loop, whose counter is the result-code local; the
  repayment code overwrites it, so the shared `return table[code]` can be
  copied into that arm too.

Only xycloans's output changes, and only these two functions.

### Fixed — xycloans's `borrow_erc` returns `Ok(())` on success (issue #73)

`borrow_erc` ended in `Err(Error::AlreadyInitialized)` on every path that
reached its end, the success path included.

Its `[Val; 4]` buffer for `exec_op`'s arguments is filled by a loop rustc
rotated: the rest of the function sits in the loop's exit arm, and the
loop counter is reused to hold the function's result code, which the
shared `return table[code]` reads after the loop. The lift ran the loop
body once and left the counter at its first value, `0`, the index of
`AlreadyInitialized`.

- **A rotated fill is unrolled** when its counter starts at a constant and
  steps exactly to the limit, the fill stores a constant, and the exit arm
  never falls through, never returns to the fill or the loop head, and
  reuses the counter to carry a value to a join after the loop. The fill
  becomes its stores and the exit arm runs once with the counter at the
  limit. Fills whose exit arm returns, or does not reuse the counter, keep
  their loop model: unrolling those made two fixtures' output worse.
- **rustc's counted copy loop**, `block { loop { .. br_if 1 .. br 0 } }`,
  leaves only to the end of its own block. Inside a rewritten join region
  it is now kept whole as one instruction, as a loop with no exit already
  is. Wrapping it as an exact loop read `exec_op`'s copied arguments one
  slot off.

Only xycloans's output changes: `borrow_erc`'s last line. Not changed
here: `borrow`'s `exec_op` arguments are still lost. (The repayment check
both functions inline, `LoanNotRepaid`, is recovered in a later entry.)

### Fixed — xycloans's reads default to `0` and its errors are returned (issue #73)

xycloans compiled for the first time in the previous change, and the
equivalence gate found 491 cases where it behaved differently from its
bytecode. It now behaves the same in every case the gate compares (0
divergences; 72 of its 1120 cases reach a hole and are not compared), and
its per-contract ceiling is gone.

```rust
// decompiled, before                        // now
// shares
let _ = persistent.get::<_, Val>(&k)         if persistent.has(&k) {
    .unwrap();  // traps when absent             persistent.extend_ttl(&k, ..);
persistent.extend_ttl(&k, ..);               }
todo!("decompiled return value")             persistent.get::<_, i128>(&k).unwrap_or(0)
// deposit
from.require_auth();                         if amount > 0 {
..                                               from.require_auth();
.set(&DataKey::TotSupply, todo!());              ..
Ok(())  // also when amount <= 0                 .set(&DataKey::TotSupply, &(tot_supply + amount));
                                                 return Ok(());
                                             }
                                             return Err(Error::InvalidAmount);
```

- **The SDK's `i128` getters, proven by execution.** A getter that reads
  `0` when the key is absent, traps when the stored value is not an `i128`,
  and (persistent storage) bumps the key's lifetime when present is lowered
  to `get::<_, i128>(&key).unwrap_or(0)` with the bump under `has`. The
  `Option<i128>` getter under it is lowered to its `get`, its `is_some()` and
  its value. Both are recognized only when executing the helper yields
  exactly those paths and stores.
- **A decoded `i128` or `u64` argument** is the argument: the SDK decoder's
  output cells hold its limbs. A join region that branches on such an
  argument (`amount <= 0`) is the contract's own code and is rewritten into
  an exact `if`/`else`, like one that branches on a user call's result.
- **`invoke_contract::<()>`**, known by the SDK wrapper's exact shape (the
  call, then a trap unless the result is `Void`), is a unit call, not a call
  followed by `panic!()`.
- **A `Result` returned through the SDK's table of `Val`s** (the code each
  path writes, then `table[code]` after the frame epilogue) is read from the
  table: `Err(Error::AlreadyInitialized)`, `Err(Error::InvalidAmount)`, …
  A guard block that keeps the preset error code returns it.
- **A function's return tail is copied into exact arms** that end without
  one, so an arm that falls through to the shared `return table[code]`
  returns its own code instead of the last one written.

xycloans: 491 → 0 divergences, 93.6 % of its cases match (38.3 % before),
holes 200 → 72 cases. Equivalence: 4443 of 5580 cases match (68.5 % →
79.6 %), hole cases 1265 → 1137 (ceiling lowered). Corpus ratchet unchanged
at 250; restoration 87.9 % → 88.1 % (xycloans 93.6 % → 97.3 %); no other
contract's output changes. Known remaining, unchanged by this change:
`borrow_erc` ends `Err(Error::AlreadyInitialized)` on success (a stale index
after a loop the restructure pass declines) and `borrow` calls `exec_op`
with its arguments lost (`vec![&env]`).

### Fixed — xycloans's calls carry what its bytecode passes (issue #73)

Four places where xycloans's output said something its bytecode does not:

```rust
// decompiled, before                       // now
env.try_invoke_contract(&token_id,          env.try_invoke_contract(&token_id,
    &var_3,  // a lost loop's leftover          &Symbol::new(&env, "transfer_from"),
    ..);                                        ..);
exec_op(self, self, token_id, ..)           exec_op(self, token_id, todo!(), todo!())
pub fn shares(..) -> i128 { .. 11 }         pub fn shares(..) -> i128 { .. todo!() }
.set(&FeePerShareParticular(a), &267)       .set(&FeePerShareParticular(a), todo!())
```

- **`Symbol::new` of a long name.** A name longer than a small symbol (9
  characters) is built by the SDK with `symbol_new_from_linear_memory`. The
  call is now executed on its static string, and only a result that is the
  symbol of exactly that string is taken.
- **An argument array copied into the call's buffer** is read from the copy,
  in address order, in the frame the loop's pointer points into. An unknown
  source word is unknown in the copy too. `exec_op` read its arguments one
  slot off.
- **The SDK's `i128`/`u128` encoder**, known by its exact compiled shape,
  encodes exactly the value its two limbs make up. Its small-value branch
  returns first, and the lift took `(lo << 8) | 11` as the result: `11` is
  the encoding of a leftover `0`, `267` of a leftover `1`. The result is now
  the value when both limbs are proven halves of it, otherwise a hole. A
  constant pair is not proof. fxdao-oracle's stored
  `AssetRecord { price: 8796093547275, .. }` was the same leftover.
- **A symbol literal bound to a local** no longer replaces the statement
  before it. A literal is emitted as no statement, so that statement belongs
  to something else: aqua-rewards lost an `extend_ttl`, and blend-backstop a
  `current_contract_address()` call.

xycloans now compiles (corpus ratchet 251 -> 250, 3 of 24 contracts clean).
That means the equivalence gate runs it for the first time: 9 functions,
1120 cases, 38.3% match. It finds **491 divergences** that the compile error
had hidden:

- 378 cases lose a guard: `amount <= 0` (error 6) and `balance < amount`
  (error 2);
- 88 cases trap where the original returns (`shares`, `matured`,
  `update_fee_rewards`);
- 16 `initialize` cases return where the original fails with error 0;
- 5 `withdraw_matured` cases trap instead of failing with error 3.

They count against a ceiling of xycloans's own (`KNOWN_DIVERGENT_CONTRACTS`,
491, to be lowered as they are fixed); every other contract stays at 0.
Behavioral match overall falls to 68.5% (from 76.1%). Holes rise to 1265
cases in 17 functions. Restoration: xycloans 96.2% -> 93.6%, fxdao-oracle
91.5% -> 91.2%, overall 88.0% -> 87.9%.

Not done: the `i128` arguments `amount` and `fee` stay holes. The decoded
`amount` is known, but xycloans's balance and supply getters still read a
leftover `0` or `1`, and the two together would make wrong sums
(`1 + amount`).

### Fixed — a lost call argument or stored value is a hole, not a guessed parameter (issue #73)

When the value passed to a cross-contract call, or written to storage, was
lost to a Val-encoding artifact, the pipeline filled it with a function
parameter the body never read. That was a guess, and it was wrong whenever the
value was computed:

```rust
// source (test_constructor)            // decompiled, before
env.storage().persistent()              env.storage().persistent()
    .set(&DataKey::Persistent(init_key),    .set(&DataKey::Persistent(init_key),
         &(init_value * 2));                     &init_value);
```

The same guess sent `amount` where xycloans' flash loan pays back
`amount + fee`. Both now read `todo!("unknown value")`. The output is less
complete and no longer wrong:

- restoration falls in 7 mainnet contracts (overall 88.3% -> 88.0%), the
  largest in xycloans (98.8% -> 96.2%) and the two reflector builds
  (82.5% -> 81.5%);
- the equivalence gate's behavioral match falls (79.4% -> 76.1%): the
  `test_import_contract` calls and the `test_constructor` constructor now stop
  at a hole instead of being compared. A constructor that stops at a hole
  while registering is counted as a hole case, like any other function,
  rather than as a divergence;
- the corpus ratchet holds at 251.

### Fixed — a validation guard no longer disappears from a small contract (issue #80)

A user-written `panic_with_error!` guard vanished from the decompiled output,
leaving no `todo!()` marker — the output simply did not have the check:

```rust
// source                              // decompiled, before
pub fn check(env: Env, decimals: u32)   pub fn check(decimals: u32) -> u32 {
    -> u32 {                                7
    if decimals != 7 {                  }
        panic_with_error!(
            &env, Error::BadDecimals);
    }
    decimals
}
```

`check(8)` fails in the original and returns `7` in the recompiled output, so
this is a silent-wrong of the worst kind: the guard is user logic, not SDK
marshalling the host re-inserts.

The cause is not the guard classifiers but the two recognizers that decide
whether a branch target is a contract-error tail. Both were written against the
shape a LARGE contract emits, where the SDK's error path is inlined flat. A
small contract has nothing to inline into, so the same `panic_with_error!`
lowers to a longer chain:

- `Env::fail_with_error` survives as a two-level wrapper
  (`Env::fail_with_error` -> `Guest::fail_with_error` -> the import), and both
  recognizers tested only ONE level with `function_calls_host`.
- It takes `&self`, so the receiver operand is frame-pointer arithmetic
  (`local.get <fp>; i32.const <off>; i32.add`), and its `Val` return is
  `drop`ped — making the tail seven nodes of shapes neither allowlist admitted.

Fixed in both (`pattern::lifter`): follow the wrapper chain
(`function_calls_host_in_chain`, new `FAIL_WRAPPER_CHAIN_DEPTH`), accept
`i32.add`/`i32.sub` over the operand leaves, accept the `drop` after the call,
and raise each `MAX_TAIL_LEN` from 6 to 8. All of it is still gated on reaching
`fail_with_error`, which remains the load-bearing test.

- **The guarded value reads as a number, not a raw `Val`.** With the guard back,
  `if decimals != 7` would have printed as `if decimals != 30064771072` (`7 <<
  32`), because the `I64And` arm dropped the proven tag-clearing mask for a
  parameter and the compare arm could then not decode it. That part is no longer
  this entry's: the masked-`u32`-argument decode landed separately on main
  (`is_masked_u32_operand`), and this change now just depends on it. A wrong
  value is as unfaithful as a dropped guard, so the guard recovery is only worth
  having with that decode in place.
- **A multi-guard constructor recovers too.** Several guards before a storage
  write, each a `br_if` to a different block depth, had collapsed into two
  panics with mismatched errors and no write. All the guards, their correct
  errors, and the write are now restored. Fixing the tail recognizers exposed
  two further defects that the mangling had hidden; both are fixed here.
- **A panic guard keeps the contract's own polarity.** `invert_guard_clauses`
  used to "restore" a guard whose condition read `Le`/`Ge`, on the theory that
  the lifter had emitted `if Not(Gt) { panic }` and the constant folder had
  degraded it. It had not: `Not(Gt)` IS `Le`, so the fold was exact and
  flipping it back negated the guard — `if name.len() <= 0 { panic }` rendered
  as `if name.len() > 0 { panic }`, firing on the complement of the contract's
  own check. Stripping an explicit `Not` wrapper was wrong for the same reason.
  The panic-guard inversion is gone; the sound early-return inversion stays.
- **An inlined error tail no longer survives as an unconditional panic.**
  Layer B inlines a tail at each branch site and leaves the original in place
  for downstream passes, which only drop a stray panic that still has live work
  after it. A tail at the END of a level therefore survived and rendered as a
  `panic_with_error!` after the recovered body, making the function always
  fail. New `pattern::lifter::drop_unreachable_fail_tails` removes it as the
  dead code it is: the tail is reachable only by a branch to the block's exit
  depth (`branch_targets_depth` scans for any surviving `br`/`br_if`/`br_table`
  with WASM depth bookkeeping) or by falling out of the block's end
  (`diverges_at_end` requires `return` or a dead end). With both ruled out the
  tail is unreachable in the original wasm too.
- **New fixtures** `tests/fixtures/test_guard_panic.wasm`
  (`tests/fixtures-src/guard_panic`), covering the guarded value both returned
  and unused, and `tests/fixtures/test_guard_multi.wasm`
  (`tests/fixtures-src/guard_multi`), covering guards at different branch
  depths followed by a storage write. Kept as separate contracts so both stay
  small enough that the SDK has nothing to inline the error paths into.

Six mainnet contracts change, all of them toward honesty:

- **A mainnet fee guard was inverted.** aqua-rewards'
  `set_protocol_fee_fraction` read `if new_fraction < 42953967927296 { panic
  FeeOutOfBounds }`, the exact inverse of the contract's own bound (that
  constant is `10001 << 32`). It now reads `>=`. Its `token_a` relay recovers
  too, once a stray panic stops truncating the body.
- **Fabricated unconditional failures are gone.** Leftover tails across
  aqua-amm, aqua-rewards, fxdao-liquidity-locking-pool, fxdao-oracle and
  phoenix-amm each duplicated the error of the guard right above them and made
  the enclosing body always fail. Removing them also surfaces host calls the
  truncation had hidden (fxdao-oracle's quota read).
- **Restoration drops 89.0% -> 88.8%, which is the real number.** reflector's
  `expires` rendered as `panic_with_error!(&env, Error::AssetMissing)` — a body
  that claimed the function always fails. The claim was the leftover tail, and
  it was the whole body, so removing it leaves `todo!("decompiled function
  body")`: one function moves from partial to logic-lost. A visible hole is
  worth more than a confident wrong answer.

Still open for this contract shape: an `i128` `<= 0` sign test lifts as `== 0`,
losing the negative case, and an ordered compare against `N << 32` keeps its
raw Val-space constant. Both unrelated to the guard recovery and tracked under
issue #80.

Gates, measured after merging stage 3d (which lowered the ratchet to 330) and
the masked-`u32`-argument decode: compile-back 37/38 non-skipped (97%,
`test_liquidity_pool` as on main), corpus ratchet 330 unchanged, equivalence 0
divergences (150/152 functions, 3824 cases), 724 lib + 79 integration tests, no
snapshot drift.

### Fixed — a slot whose values do not fit one name (campaign stage 3d)

Stage 3c gave every value of a reused wasm local its own name where a rename was
enough. It cannot rename a slot whose two values sit in the same scope with
incompatible types: one Rust variable has one type, and rendering both values
under it is an `E0308` that names the two.

A census of the corpus measured the class before anything was built. 124 of the
358 hard errors were `E0308`, and **23 of those sit on a local that is both
bound and written** — the slot class. Every one was proven at IR level, and the
class turned out to be dominated not by two real values of different types but
by **a slot that carries a storage KEY and then the value read under that key**
(15 of the 23). That is not a live-range problem; it is the key-adopted default
the lifter already knows how to hole, in the shapes it was missing.

- **A read bound to a local of its own in several places still proves the
  adoption**, as long as every one of them reads the same key. soroban-domains'
  `update_tlds` and `set_node_rate` inline the `CoreData` read into two sibling
  branches, each binding a `core_data`; the earlier "a name bound twice is
  ambiguous" rule dropped them both, so three slots kept the read's own key as
  their value:

  ```rust
  let mut vp = CoreDataKeys::CoreData;              // the KEY, as a value
  if env.storage().instance().has(&CoreDataKeys::CoreData) {
      let core_data = ...get::<_, CoreData>(&CoreDataKeys::CoreData).unwrap();
      vp = core_data.adm;                           // an Address — E0308
  }
  ```

  Both branches name the same key, so the init is the lost default arm either
  way, and it is an honest `todo!()`.
- **A `String` key is adopted exactly as a symbol one is.** reflector keys its
  instance storage with `String::from_str(&env, "cache")`.
- **A returned local every value of which is a literal the return type cannot
  hold is wholly fabricated**, so each of those values is a hole
  (`ir::correctness::husk_wholly_fabricated_returned_locals`). reflector's
  `base()` fills one slot with the key `"base_asset"` and then a `1`, and
  returns it as an `Asset` — which holds neither. What makes this provable
  without a live-range analysis is that the slot's **whole** value set is wrong:
  no range of it carries the real value, so which range a given read belongs to
  stops mattering. One real value anywhere — a matching literal, an expression,
  a read — and the pass does nothing. Numeric against numeric never fires, so a
  recovered constant return is never touched.
- **A slot every live range of which has become a hole needs no name at all.**
  The husk that collapses reads of an all-`!` local now runs again at the end of
  the pipeline, after the passes that hole a union read's decode fragments, a
  key-adopted default and a literal a proven type contradicts. soroban-domains
  read one such slot as the `BytesN<32>` key of `RecordKeys::SubRecord` and then
  for the `Record` fields `.node`, `.owner`, `.collateral`, `.exp_date`,
  `.snapshot` — an `E0609` on whichever of the two types rustc picked. There was
  no value in the slot to name, so each read is the hole it is.

| wrong value | contract | was | now |
|---|---|---|---|
| the read's own key, as the lost default of the read that fills the slot | soroban-domains `update_tlds`, `set_node_rate` | `let mut vp = CoreDataKeys::CoreData` | `let mut vp = todo!("unknown value")` |
| the read's own `String` key, same adoption | reflector ×2 `price` | `let mut var_3_2 = String::from_str(&env, "cache")` | `let mut var_3_2 = todo!("unknown value")` |
| a key and a `1` returned as an `Asset` | reflector ×2 `base` | `String::from_str(&env, "base_asset")` / `var_2 = 1` | both `todo!("unknown value")` |
| a `Symbol` event topic returned as the declared type | blend-fixed-pool, blend-yieldblox-pool `set_status`; aqua-amm | `Symbol::new(&env, "set_status")` as a `u32` | `todo!("unknown value")` |
| `Record` fields read off an all-hole slot rustc had typed `BytesN<32>` | soroban-domains ×5 functions | `var_3_4.node`, `var_3_4.owner`, … | `todo!("unknown value")` |

Corpus hard errors 358 → 330: soroban-domains 56→35 (E0609 −20, E0308 −2, and
the one rise, E0277 +1 — with the field reads collapsed rustc can see that
`owner` carries a hole and a `u64` `min_duration` and is compared against an
`Address`, a slot conflict the E0609 had hidden), reflector ×2 10→8 each
(E0308 −3, E0282 +1 each: the fabricated `String` key init had been pinning the
`V` of an un-inferable read, which is honestly un-inferable now), aqua-amm
62→61, blend-fixed-pool and blend-yieldblox-pool 15→14 each. Clean contracts
still 2 of 24.

Not addressed: **the general live-range split has no provable target in this
corpus, and is refused rather than forced.** Every slot whose key is read
*through* the slot has more than one write — aqua-amm and aqua-rewards have two
`if has(&vp) { vp = get(&vp) }` blocks and the second reads the slot after the
first write, and soroswap's `create_pair` writes a key, an error sentinel and a
lost value — so no range's end can be bounded without a store the lifter
dropped. The cheap alternative was measured as well: rendering a hole-valued
shadow that stage 3c's merge guard refuses as a write to the **home** binding
instead of a second binding, which is strictly closer to the wasm (a binding's
scope ends with its block, a slot's write does not). It costs +1 error — it
moves soroban-domains' `E0609`s onto the other of the slot's two types without
recovering anything — so it is not taken. Also untouched: a slot pinned by a
consumer rather than by its return type (xycloans writes `0` into the local it
later passes as a `try_invoke_contract` function name), and soroban-domains'
`vp = vp.adm` followed by `node = vp.col_asset`, where the read after the write
wants the struct the slot held before it — provable only against the spec
registry, which the optimizer does not have.

### Fixed — every value of a reused wasm local gets its own name (campaign stage 3c)

A wasm local is a slot, not a variable: it carries several values over a
function's life, and the lifter emits a binding for each of them under the
slot's own name. Two of them in nested scopes were rendered under one name, so
the inner `let` shadowed the outer binding:

```rust
let mut vp = CoreDataKeys::CoreData;              // slot 3: the storage key
if env.storage().instance().has(&CoreDataKeys::CoreData) {
    let vp = env.storage().instance()
        .get::<_, CoreData>(&CoreDataKeys::CoreData).unwrap();   // slot 3: the struct
    vp = vp.adm;                                  // slot 3: the admin
}
```

The write hit the immutable inner binding (E0384) across types (E0308), and
later reads of the slot took the wrong value. 19 sites in four contracts.

- **Each binding gets its own name** (`ir::optimizer::split_shadowed_bindings`,
  a new pass before name propagation). The reads inside a shadow's region point
  at the shadow; a write keeps going to the slot's **home** binding — the one an
  enclosing scope declared, and so the one a reader after the block sees. The
  example above becomes `let core_data = get::<_, CoreData>(..).unwrap(); ..;
  vp = core_data.adm;`.
- **Two guards keep it to what it can prove.** A `Loop`/`For` in the region that
  assigns the slot reads the previous iteration's value, which lives in the home
  binding, so that slot is left alone. So is a region that writes the slot from
  inside a block and then reads it again: that read wants the merge of two
  incoming values, the shadow's and the written one, and only one mutable
  variable models it (soroswap's `create_pair` builds the `PairWasmHash` key in
  the slot, writes an error sentinel over it when the key is absent, then reads
  the slot as its own read's key). The merge guard is lifted only when **both**
  incoming values are holes, because a read that follows the write lands on the
  home binding, which offers the home's value in place of the shadow's: exact
  when both are holes, a fabricated value when the home holds a vec, a literal
  or a field read. 37 of the corpus's 45 merge-guarded shadows have a hole on
  both sides and split; the other 8 keep today's rendering.
- **blend-emitter's swap functions read the right fields now.**
  `queue_swap_backstop`, `cancel_swap_backstop` and `swap_backstop` published
  `Swap { new_backstop, new_backstop_token: new_backstop.new_backstop_token,
  unlock_time: new_backstop.new_backstop }` — the fields read off the `Address`
  field that had taken the struct's name (issue #80, class B).
- **A key-adopted default is holed through a bound read.** Stage 4m6 accepted
  only a read assigned straight to the local; it now follows the read through a
  binding of its own and a field projection, so `let mut vp =
  CoreDataKeys::CoreData` is the honest `todo!()` it already was for the direct
  form. The key itself loses nothing — every use of it renders inline.
- **A literal written into a typed local is a hole.** soroban-domains reads the
  oracle address and then writes `oracle = 10` on a branch whose real value the
  lifter lost. An `Address` holds no integer, so the write was fabricated and a
  guaranteed error at once; it is now `todo!()`
  (`ir::correctness::husk_type_mismatched_assignments`, one corpus site).
- **A rename now reaches into every expression.** `rename_in_expr` ended in a
  catch-all `other => other`, so it returned `Shl`, `Some`, `Try`, `SretResult`,
  `ValTag` and `VecTryIterFold` unvisited: a rename reached the binding but not
  a read inside one of those, which left the read on the old name. The match is
  exhaustive now, so the compiler names the next variant that is added. It also
  recovers four values that were holes, among them blend-backstop's second
  `try_invoke_contract` target inside a `.get_tag()` (`todo!()` → `&emitter`).

Corpus hard errors 371 → 358: soroban-domains 63→56, blend-emitter 16→11,
fxdao-vault 5→3, and one rise — soroswap-CA4HEQTL 8→9, where refusing the
merge-guarded shadow restores the `E0308` that names the slot's two types, the
honest diagnosis of the live-range split below. `x = x.field` 19 → 1, the one
left being the merge the guard protects. Clean contracts still 2 of 24.
Equivalence:
147 functions, 3724 cases, **0 divergences**, hole cases 918 in 12 functions
(unchanged). Compile-back 97 %, only `test_liquidity_pool` failing, as on main
(#74). Restoration 89.6 → 89.4: the split brings back statements the merged
name had made dead (soroban-domains' `key.get(i)` parameter reads, 223 → 253
artifacts) and replaces adopted keys with holes, while soroswap (44 → 36
artifacts) and arb-bot (97.4 → 97.8 %, an invoke function symbol recovered)
improve. fxdao-vault's one clean function was clean only because its lost
default arm was rendered as the storage key: it is now a hole, and the function
is graded partial. Part of soroban-domains' artifact count is bookkeeping, not
recovery: once a read resolves to its binding, a hole that had been inlined at
each use is one named hole (`SubRecord(todo!())` → `SubRecord(var_3_4)`, where
`var_3_4` holds a hole), and 15 empty `if todo!() { } else { }` husks drop out.
Baseline refreshed.

Not addressed: a `let` may still shadow a function **parameter**
(`let min_duration = core_data.min_duration;` in soroban-domains' `init`). The
collision is minted by name propagation, whose first run deliberately passes no
reserved names so that parameter spills collapse onto the parameter; reserving
them there breaks that. One slot reused for values of different types in one
scope (soroban-domains' `node = caller` followed by `snapshot: node`) needs a
live-range split, not a rename.

### Fixed — storage reads get the type the contract writes (campaign stage 3b)

`env.storage().<kind>().get(&key)` is generic over the value type. Where the
lifter saw no typed use of the result, rustc could not infer it (E0282 /
E0283 / E0284); where the result flowed into a context of another type,
rustc inferred that type, and the recompiled contract decoded the stored
value as something it is not.

- **Reads are annotated `get::<_, T>(&key)`** when every typed write to the
  key in the contract (a parameter of a spec type, a struct or enum literal)
  stores the same `T`, and no decode of a read or typed consumer of the key
  disagrees. Keys compare by shape: an enum variant regardless of payload,
  or a bare symbol. A write whose key is unknown cancels the entries of its
  storage kind unless a decode confirms them. A write to the key whose value
  type is not proven (a lost value, a literal, a `Val`) cancels the key's
  entry outright: it may have stored anything. A decode of a read alone never
  types a key: the struct it names is what the original reads, but inside
  inlined helpers the lifter can attach the wrong key to the read (blend
  pools decode an auction under a key rendered `ResConfig`, blend-backstop a
  user balance under `PoolBalance`). New module `ir::stored_types`.
- **Wrong values this exposed are holes.** fxdao-oracle `resolution()` and
  `decimals()` returned the whole stored `CoreData` as their `u32`, and
  `base() -> Asset` / `assets() -> Vec<Asset>` the whole `AssetsData` (the
  bytecode returns one field, which the lifter lost): the read stays, the
  returned value is `todo!()`. All four were graded fully recovered. A read of a union followed by
  `.get(i)` is the SDK decoding the union's vec encoding, not a value
  (soroban-domains, 34 sites): the read stays, the value is `todo!()`. blend
  pools `accept_admin` started the admin from the storage key
  `symbol_short!("PropAdmin")`; that default is now a hole, as it already
  was for enum keys.
- **Moved values.** Struct-literal fields count as moves for the existing
  clone repair (comet's allowance key builds `AllowanceDataKey { from,
  spender }` twice).
- An annotation imports every type it names (`Vec<Address>`, `Symbol`, ..),
  not only its head.

Corpus hard errors 379 → 371: fxdao-oracle 12→5, phoenix 8→5, comet 19→17,
band 12→11, blend-fixed-pool and yieldblox 16→15 each. soroban-domains rose
56→63: its untyped reads had stopped type checking in those functions, and
typing them unmasked 10 `vp = vp.adm` (a second value reusing a binding, the
next step) and assignments that were already wrong (`oracle = 10` to an
`Address`). Equivalence: 0 divergences, unchanged. Still 2 of 24 contracts
compile. Restoration 90.0 → 89.6 (fxdao-oracle 98.4 → 91.4: the four
getters above; soroban-domains 88.5 → 87.2: the union decode fragments);
baseline refreshed.

### Fixed — wrong values that only showed up as compile errors (campaign stage 3a)

Each of these failed to type-check, so the corpus soundness gate counted it
as a compile error. Once the errors around them were fixed they would have
compiled and been silently wrong.

- **A storage key called as a contract.** The SDK's `storage.get` helper,
  monomorphised as `(sret, key)` writing `{present, value}`, is now lowered
  at the call to the call it is: `let b_token = get::<_, Address>(&key);`,
  with the flag read as `b_token.is_some()` and the value as
  `b_token.clone().unwrap()`. The typed read keeps the helper's stored-type
  check even where a caller only looks at the flag. Inlining it lost the
  stored value where the "absent" and "present" paths join and kept the key
  in the value slot, so blend-emitter rendered
  `invoke_contract(&symbol_short!("BToken"), ..)`, and the blend pools did
  the same with `BLNDTkn`. They now call the address stored under that key,
  read once. Three blend-backstop guards that were `if todo!() { panic!() }`
  are now `if !u_s_d_c_tkn.is_some() { panic!() }` on the typed read.
- **The contract's own address compared with an integer.**
  `if env.current_contract_address() != 0 { panic!() }` (15 sites in each
  blend pool) is a Val tag check whose operand was lost. The condition is
  now a hole and the panic is kept, as was already done for an `Address`
  parameter.
- **A literal returned where no literal can type.** `return 0` in
  `-> Address` and symbol literals returned from a `-> Map<..>` function
  (inlined helper returns, aqua-amm and aqua-rewards) are now holes. This
  extends the existing rule for scalar `Result` ok-types to `Address`,
  collections, user types, `Symbol`, `String` and `Bytes`.
- **A Val-encoded constant in a TTL argument.** fxdao-vault builds
  `extend_to` in Val space; it rendered as `sequence() + 2078076976496644`
  and is now `sequence() + 483840`.
- Corpus hard errors 433 → 379, no contract's count rose (blend-emitter
  28 → 16, blend-fixed-pool and yieldblox 30 → 16 each, aqua-amm 73 → 62,
  aqua-rewards 31 → 28). Mean restoration 90.1 % → 90.0 %: the fabricated
  values are now counted holes.

### Changed — the recovery report stops calling incomplete functions recovered (#81)

No decompiler output changes; only how it is graded and counted.

- **`todo!("decompiled return value")` is counted.** `ArtifactCounts` has a
  new `return_value` field, included in `total` and in `--report` under
  `holes`. The corpus has 89 of these markers, uncounted until now.
- **A function ending in that marker is not recovered.** The grader uses the
  same condition codegen uses to append it, so the two cannot drift. The lost
  value counts as one unknown node. If the function also writes, authorizes,
  publishes, calls and returns nothing, it is `LogicLost`: it does nothing
  and then traps.
- **Two signs of a truncated body with no marker at all** make a function
  `Partial`, each counted as one unknown node: a parameter that is never read
  (names starting with `_` are exempt), and a `Result<T, E>` whose every exit
  is an error.
- **The report says why.** `FnRecovery::incomplete` (and `incomplete` per
  function in `--report`) lists the signs in plain words, for example
  ``"parameter `amount` is never read"``.
- **Effect on the corpus numbers** (24 contracts, 481 functions):

  | | Before | After |
  |---|---:|---:|
  | Functions graded fully recovered | 189 | 151 |
  | Functions graded logic lost | 0 | 18 |
  | Holes counted | 1994 | 2083 |
  | Mean restoration | 92.7 % | 90.1 % |

  Of the 38 functions no longer graded fully recovered, 19 never read a
  parameter, 12 end in the lost-return-value marker, 6 show both, and 1
  (`phoenix-amm::accept_admin`) can only return an error. 8 of them are now
  `LogicLost`, as are 10 functions that were already `Partial`. The largest
  per-contract moves are unknown-oracle (6 → 1 fully recovered), lightecho
  (18 → 12) and blend-backstop (9 → 4). `benchmark-data/baseline.json` is
  refreshed; the lower number is the accurate one.
- A new test checks, on every corpus contract and fixture, that no function
  graded fully recovered has a `todo!` in its emitted body.

### Changed — the equivalence gate compares what a call does, not only what it returns

- **Effects.** A case now matches only if the return outcome and the call's
  effects are equal: the contract events published, the ledger afterwards
  (every entry of every contract), the lifetime of every entry, and under
  mocked auth the recorded authorizations. Effects are compared when both
  sides return a value; a failed call is rolled back by the host. A
  divergence names the part that differs (`events`, `storage`, `lifetime`,
  `auth`) and shows the first differing item from each side.
  Code entries count too: the lifetime of the code under test is compared
  under a name that does not depend on which code is installed, and a callee
  that is a copy of the contract under test gets its own code entry, so that
  extending one contract's code cannot extend the other's on one side only.
- **What the comparison covered** is reported and floored, so "effects are
  compared" cannot quietly mean "two empty lists were equal": a ledger write
  in 9 functions (85 matching cases), an authorization in 8 (30 cases). No
  matching case publishes an event or changes only a lifetime; see below.
- **What it found** (100 diverging cases in 3 functions, every one of which
  matched on its return value):
  - *A stored `true` / `false` was written as the integer `1` / `0`.*
    `test_errors::hello` stored an `i32` where the original stores a `bool`.
    A pipeline pass turned every stored bool constant into an integer; that
    is only right where the constant reaches the write through a wrapper
    that takes the value before encoding it (one fixture). A constant handed
    to `put_contract_data` is a `Val`, where 0 and 1 are `false` and `true`
    and nothing else. Fixed; six corpus outputs now store the bool the
    original stores (aqua-rewards kill switches, blend `Backfill` and
    `IsInit`, phoenix `MULTIHOP`, ybx `Final`).
  - *`transfer` published `to_muxed_id: None` for a muxed address.* The
    original publishes `to.id()`. In `test_events` the SDK's two-way
    argument switch (plain or muxed address) was walked as straight-line
    code and the plain-address result kept; in `test_events_ref` the value
    was simply unknown, and an unknown value in an `Option` field was
    rendered as `None`. Both are now an honest `todo!()`. Along the way an
    unknown event field is no longer filled with a parameter that already
    fills another field (`to_muxed_id: amount`).
- **Numbers.** 147 of 149 functions, 3724 cases, 0 divergences. Matching
  cases 3094 → 2806, on a returned value 1490 → 1298; functions matching on a
  value 129 → 127. Cases reaching a hole 630 → 918, in 12 functions (was 9):
  the two `transfer`s, and `test_events_ref::failed_transfer`, whose correct
  `None` came from the same guess. Both events fixtures leave the list of
  fixtures without a `todo!()`.
- **Open.** Recovering the muxed id (a value assigned under one arm of a
  switch) would bring the event comparison back onto matching cases.

### Changed — the equivalence gate runs functions against real state

- **States.** Every function now also runs in up to three states the original
  contract reaches, not only on a freshly registered instance. A state is
  found by calling the original: a call that returns a value and changes the
  ledger builds the next one (digicus: `config` → `add_repos` → `add_issues`).
  The recompiled contract is then put in the original's place in that same
  ledger, so a hole in a recompiled setter does not stop its getters from
  being compared against real data. Values stored by those calls are offered
  first as later arguments.
- **Callees and constructors.** A contract is registered behind the first
  `Address` candidate (a second copy of the original, or the fixture named
  in the gate's `CALLEES` table), so cross-contract calls complete. A
  constructor that needs arguments gets generated ones (`test_constructor`
  is executed for the first time).
- **Numbers.** 147 of 149 functions, 3724 cases, 0 divergences. Functions
  that match on a returned value: 118 → 129; 15 of them in a built state.
  Cases reaching a hole: 262 → 630 (the same functions, now in every state)
  in 9 functions (was 6). New limits: at most 9 functions may reach a hole,
  and at least 15 must match on a value in a built state.
- **What it found** (17 diverging cases in 3 functions, all fixed or holed):
  - *A guard whose error path is skipped by a branch was dropped.* digicus
    `config` accepted a second initialisation; the original fails with
    `AlreadyInitialized`. Fixed in the lifter. The same fix restores guards
    in eleven other outputs, where the panic was unconditional or missing
    (for example aqua `if em_pause_admins.first_index_of(admin).is_none()
    { panic_with_error!(Unauthorized) }`, reflector `AlreadyInitialized`).
  - *A getter returning one field of a stored struct was rebuilt as a read
    of that field's type.* unknown-oracle `get_price` and `get_admin` failed
    on every stored value. They keep the missing-key error; the value is an
    honest hole.
- Corpus errors stay at 433 (no per-contract change). Mean restoration
  92.8 % → 92.7 %: recovered guards whose condition is not recovered add
  `todo!()` conditions.
- Not done: comparing events and resulting storage (stage 1d); a token
  contract behind an address (no contract in the gate takes one yet).

### Changed — the equivalence gate executes every function, and what it found

- **Gate.** The equivalence harness generates arguments of every spec type
  (addresses, wide integers, bytes, strings, symbols, collections, tuples,
  options, and the contract's own structs and enums built from its spec) and
  runs each case with authorization enforced and mocked. Functions executed:
  74 → 146 of the 149 in contracts that recompile. Case selection now covers
  every candidate of every parameter instead of truncating the product.
- **Holes are visible at run time.** A `todo!()` in the recompiled contract
  fails with a reserved error code, so a case that reaches a hole is counted
  as unverified ("reached a hole": 262 cases in 6 functions), neither a match
  nor a divergence. The gate also reports how many matches returned a value
  (1287) as opposed to failing identically.
  Both numbers are gated: at most 262 cases may reach a hole, and at least
  118 functions must match on a returned value, so a change that replaces
  working bodies with holes fails the gate.
- **Getters keep their lifetime extension.** A rebuilt fallible getter
  dropped the `extend_ttl` the original performs on a successful read. The
  extension now goes in front of the rebuilt read
  (`if has(&key) { extend_ttl(..) }`), and a value-returning rebuild that
  cannot account for every extension in the body is declined.
- **What it found.** The first run had 404 diverging cases in 11 functions
  the integer-only gate had reported as matching. Divergences are back to 0,
  by fixing the cause or leaving an honest hole:
  - A `br_table` arm that leaves the switch was dropped when the default
    target was a case body, sending its discriminant to the default's code
    (`errors::hello`; role checks in the aqua contracts were unconditional
    panics).
  - An inlined helper's `return` was read as the caller returning, deleting
    whatever followed the call. It is now removed when state-changing code
    follows it.
  - A value block with two exits kept one exit's constant, folding real
    conditions away. That constant is now an unknown.
  - The whole-body fallible-getter rebuild also fired on setters; it is now
    limited to functions that only read.
  - A `try_invoke_contract` result used as a value is a hole instead of a
    fixed `.unwrap()` mapping, which panicked where the original returned an
    error. `import_contract` therefore carries two holes.
  - Unlowered `*_linear_memory` host calls and `require_auth` on a
    non-address render as holes; tuple structs are constructed positionally.
- **Honest numbers.** Corpus hard errors 303 → 433 and clean contracts 4 → 2:
  `fxdao-oracle` and `soroswap-CA4HEQTL` compiled cleanly only because their
  bodies had been truncated. The deleted code is back, partly unrecovered.
  `unknown-oracle` stays clean with holes in its four admin-gated setters
  where it used to return `Ok(())`.

### Changed — gate tooling and CI housekeeping

- The equivalence gate prints every skipped function with its reason, naming
  the parameter types that blocked it, and a count of functions blocked per
  type; `SOROBAN_RET_EQUIV_REPORT=<path>` writes the run as JSON. No change to
  what is executed (74 of 175 functions in the contracts that recompile).
- `SOROBAN_RET_ERRORS_DIR=<dir>` makes the corpus-soundness and compile-back
  scripts save each contract's generated source and compiler errors.
- CI: the macOS job moves to `macos-15` (the `macos-14` label is no longer
  accepted and the job never started); the job that pushed a refreshed
  baseline to protected `main` is replaced by a check that fails a PR whose
  committed `benchmark-data/baseline.json` is stale. The PR benchmark table
  now compares against the base commit's baseline, so a PR that refreshes the
  file still shows what it changed.
- Baseline refreshed: soroban-domains restoration 91.5 → 91.7 %, left behind
  by the #87 review fixes.

### Fixed — equivalence gate at zero divergences (#69)

- SDK `for x in vec.iter()` loops are rebuilt as `for i in 0..v.len()` from
  the proven iterator protocol. Each exit goes where the bytecode puts it: a
  failure inside the loop stays inside it, and the code on the exhaustion
  path (for example a size-limit check) runs once after it. The generic loop
  lift mapped every exit to `break`, which made in-loop failures
  unconditional.
- Loop-carried collections become `let mut` bindings updated in place
  (`m.set(k, v)`, `m.remove(k)`); a functional update stored directly is
  hoisted to the mutator followed by the store.
- The defaulting collection getter (`get(&KEY).unwrap_or(Map::new(&env))`) is
  enabled, typed from the contract's own signature where an export returns it.
- A guard whose body is only `return <value>` keeps its guard.
- `Map` accessors clone a by-value key that is used again.
- digicus: all four mutation loops recovered with no holes; equivalence
  divergences **2 → 0**. Corpus hard errors unchanged at 303.
- Review hardening: the loop is not rebuilt when anything but the frame
  pointer names the iterator's frame; carried locals are written as one
  parallel assignment (a swap stays a swap); a stored update is hoisted in
  place only when the binding has no other reader, else applied to a clone,
  and never when the storage key reads the collection. The optimizer no
  longer inlines a binding past a reassignment of a variable it reads (two
  corpus contracts keep such reads in their original order).

### Added — iterator-protocol proofs, stage 1 of loop recovery (#69)

- The evaluator can summarize a helper with all parameters symbolic (loads
  and stores through pointer parameters included). Two summaries are
  classified: the SDK `Vec` iterator `next` and the `Option` unwrap adapter
  that follows it. No decompiled output changes yet; this is the proof layer
  the `for`-loop recovery will consume.
- `DBG_ITER=1` lists the proven helpers and their in-loop call sites.

### Fixed — two of the four digicus divergences (#69)

- A zero-parameter export that is a pure computation over static data
  (digicus `version()` parses a version string in nested loops) is executed
  and rendered as its constant.
- Getter recovery by execution now covers `String::from_str` storage keys and
  the auth guard `get::<_, Address>(&KEY).unwrap_or_else(|| panic_with_error!(..))
  .require_auth()`. digicus `clear_repos` keeps its `Unauthorized` error and
  the storage write that was being dropped; fxdao-liquidity's `NotStarted`
  manager guards are recovered (15 → 10 errors).
- An empty `Map`/`Vec` stored directly pins its element types to `Val`.
- Equivalence divergences **4 → 2** (99.6 % match); corpus hard errors
  **304 → 303**. The remaining two (`get_repos`, `get_repos_and_issues`) need
  the proven empty-map default, which is withheld until the loops that mutate
  that map lift correctly.

### Fixed — soroswap factory compiles and matches the original (#80)

- `Result`-returning exports keep their error path. The SDK lowers
  `if ok { Ok(v) } else { Err(E) }` three ways (a tail value-`if`, an error
  preset in a local, an error carried out of a block by `br_if`); each now
  renders an explicit `Err(E)` return instead of silently falling through to
  the success path. Where the success value is path-dependent and unproven it
  is an explicit hole, never a guessed constant.
- Descriptor-pointer storage keys are resolved by executing the key
  constructor. The body-order string shortcut picked the wrong variant when the
  constructor's arms are not in discriminant order: soroswap factory read
  `TotalPairs` as `PairAddressesNIndexed`, and fxdao-oracle's `AssetsData`
  keys rendered as `AssetRecord`.
- A `.len()` compared against a raw `U32Val` constant decodes to the u32
  length (`len() != 32`, was `!= 137438953472`); 30 sites corpus-wide.
- `publish` with a lost (`todo!()`) topic or data pins the type rustc was
  falling back to, which a deny-by-default lint rejected.
- The `u32` getter that defaults on a missing key recovers as
  `get::<_, u32>(&KEY).unwrap_or(d)` (was `.unwrap()` or a hole).
- Clean-compiling corpus contracts **3 → 4**; the factory runs under the
  equivalence gate with 11 cases at 100 % match. Divergences stay at 4.

### Added — plain `.unwrap()` storage getters recovered by execution (#66)

- The getter classifier from #67 also accepts the protocol whose absent-key
  path is a bare trap, and renders it as one bound, typed
  `get::<_, T>(&KEY).unwrap()`. Soroswap factory's setter guard is now
  `get::<_, Address>(&DataKey::FeeToSetter).unwrap().require_auth()` (was
  `DataKey::PairWasmHash.require_auth()`, #80); blend-emitter, comet, ybx-claim
  and xycloans getters recover their values the same way.
- Corpus soundness ratchet **318 → 304** hard errors.

### Added — fallible storage getters recovered by execution (#67)

- The micro-evaluator has a protocol mode: storage `has`/`get` results are
  symbolic, `fail_with_error` and `unreachable` are path terminals, and every
  path of a helper is enumerated. A helper call is rewritten to
  `get::<_, T>(&KEY).unwrap_or_else(|| panic_with_error!(&env, E))` only when
  its complete path set is exactly that protocol. This recovers the aquarius
  `StorageError::ValueNotInitialized` getters in the shapes the window
  detector missed (selector- and descriptor-keyed `Address` getters, the `u32`
  fee getter): the lost `if todo!("unknown value") { panic_with_error!(..) }`
  guard and the lost value both come back as one typed, bound read.
- `DBG_PROTO=1` prints the path set of every constant-argument helper call
  that reads storage, as a census tool for the remaining guard classes (#66).

### Fixed — storage key rendered in place of the stored value (#67, #80)

- The key-constructor folds also claimed storage *getters*, so a call to the
  getter was replaced by its own key (`vec![&env, Symbol::new(&env,
  "RewardToken")]` where the stored `Address` belongs) with no `todo!()`. They
  now refuse any target that does more than build a value.
- A trapping getter read wrapped in a type annotation was treated as pure, so
  an unused one was deleted together with its panic-on-missing.
- Corpus soundness ratchet **326 → 318** hard errors (aqua-amm 55 → 46;
  aqua-rewards 24 → 25 is an audited unmask of a pre-existing render gap).
  Soroswap factory's four key-as-value sites are now honest holes: its getter
  uses plain `.unwrap()` and is not yet recovered.

### Added — per-contract recovery signals

- New public `soroban_ret::recovery` module: per-function recovery verdicts
  (`FnStatus::{Clean, Partial, LogicLost, Trivial, Missing}`) and
  unresolved-hole counts by category, computed from the contract in front of
  you with no corpus baseline involved. Surfaced on `DecompileResult::recovery`
  and `DecompileIR::recovery` (both `#[non_exhaustive]`, so this is additive),
  and as JSON via the new `soroban-ret --report` CLI flag. Intended for UIs that
  display decompiled source and need an honest per-contract confidence signal:
  the project's corpus-wide figures are corpus means and do not describe an
  individual contract.
- `soroban_ret::VERSION`, and an optional `serde` feature deriving
  `Serialize`/`Deserialize` on the recovery types.
- The report is `None` under `DecompileOptions::spec_only`, which skips body
  lifting: grading those empty bodies would report a fully-recovered contract
  as mostly "logic lost". `--report` rejects `--spec-only` for the same reason.
  An unmeasured result must not be mistakable for a measured one.
- The library now owns the canonical artifact counter. `soroban-ret-bench` and
  `soroban-ret-accuracy` each kept their own copy; both now delegate.

### Fixed — deceptively-clean function grading

- `FnStatus::Trivial` no longer covers a function whose empty body must still
  return a value. Codegen renders such a body as
  `todo!("decompiled function body")`, which traps at runtime, so grading it
  "fully recovered" was the deceptively-clean bug class. Two corpus functions
  were affected — `aqua-rewards::get_pools_plane` and `digicus::version`, the
  latter independently recorded by the equivalence harness as diverging
  (original returns `U32(0)`, recompiled traps). Both are now `LogicLost`.
  Corpus mean restoration moves **92.8 % → 92.4 %** with **no change to any
  decompiled output** (`artifacts_total` is identical for all 24 contracts);
  `benchmark-data/baseline.json` refreshed accordingly.

### Documentation

- `README.md` and `docs/pattern-coverage.md` re-measured against `main`: the
  compile-back gate is **38/39 = 97 %**, not the previously documented 38/38 =
  100 % (`test_liquidity_pool` regressed to 3 hard errors); the 4 equivalence
  divergences are `digicus`, not `test_alloc::num_list` (closed in #64). Added
  the corpus-soundness gate, refreshed every stale count, and replaced rotted
  line-number code references with greppable symbol names.

## [0.0.4] - 2026-07-26

The correctness-first release: two multi-tranche programs — memory-SSA-style
value recovery (#34, 16 tranches) and loop-structure recovery (#38, 7
tranches) — landed end to end, driving the mainnet-corpus hard-error ratchet
**1042 → 326** (−68%) and closing the behavioral-equivalence story to **4
divergences / 99.2% match**, every one an honest `todo!()` panic, none a
silently wrong value.

### Fixed — fabrication classes eliminated

- Lost `Map`/`Vec` values are no longer fabricated as empty collections;
  unrecoverable collections surface as honest holes (#36, #39).
- Symbol-builder loops no longer fabricate tag-only `SymbolSmall` keys: the
  DkEval const-loop evaluator recovers the **real** encoded symbols
  (`Symbol::new(&env, "AssetRecord")`, real invoke symbols) at lift time
  (#61, #62).
- `blend-backstop`'s `user_balance` recovered from a bare `panic!()` collapse
  to its real storage protocol (#33).
- Never-type (`!`) rooted values render so the panic semantics are exact and
  the output compiles — operators, reference args, and generic storage ops
  no longer produce guaranteed type errors (#54).
- Compiler-internal size arithmetic renders wrapping-exact (`count << 2`
  instead of `count * 4`) and dead vestigial counters are eliminated, so
  recompiled output no longer traps on overflow inputs where the original
  wrapped (#64).

### Added — recovery capabilities

- Storage-getter recovery classes: defaulting u128 getters, fallible struct
  getters with proven multi-field layouts and TTL protocols, value-returning
  getters (`.unwrap_or_else(|| panic_with_error!(..))`), and defaulting
  `Map`/`Vec` getters (#41–#47).
- Keyed `DataKey` recovery through frame-built descriptors: DkEval executes
  the real constructor bytecode against provenance-checked frame state, so
  wrong bare unit keys become true keyed variants
  (`Positions(user)`, `ResConfig(asset.clone())`) (#50, #51).
- Fallible storage-decode discriminants modeled (`OptionDecodeDisc`), folding
  re-encoded `.unwrap()` None-arms instead of leaving opaque scrutinees (#40).
- Loop-structure program (#57–#60, #62–#64): carried-seed admissibility,
  helper statement adoption, functional vec-accumulator recovery
  (`let mut vec = Vec::new(&env); … vec.push_back(x)`), const-loop
  evaluation, and the populate→push value relay — `test_alloc`'s `num_list`
  now decompiles **hole-free** and behaviorally matches the original on
  every generated input, including overflow cases.
- Reaching-definition groundwork: append-only slot-def journal with
  unique-def fill, if-result value joins, sound-join read poisoning backed by
  a corpus-measured taint census (#41, #48, #49).

### Changed

- Corpus soundness ratchet (hard compile errors across the 24-contract
  mainnet corpus): **1042 → 326**, with every intermediate rise an audited,
  documented honesty unmask. Three contracts now decompile to cleanly
  compiling Rust (digicus, fxdao-oracle, unknown-oracle).
- Codegen soundness sweep: registry-typed construct-field admissibility,
  adopted defaults, construct arity, semantic recoveries
  (`first_index_of(x) == 2` → `.is_none()`, `Bytes` append chains) (#52–#56).
- The functional-equivalence gate itemizes every divergence with inputs and
  both outcomes; ceiling ratcheted 8 → 6 → 4 across the loop program.

## [0.0.3] - 2026-07-02

The verification-infrastructure release: every later correctness claim is
backed by gates introduced here.

### Added

- `soroban-ret-equiv`: functional-equivalence gate — decompile → recompile →
  run both contracts in `soroban-env-host` → diff outcomes per input (#28).
- Mainnet corpus (24 deployed contracts) with restoration benchmark,
  structural-plausibility ratchet, and corpus soundness (hard-compile-error)
  ratchet (#22, #23, #25).
- Accuracy framework for IR-level assertions (#18).
- Checked-arithmetic recovery: `a.checked_add(b).ok_or(err)` restored from
  the overflow-unsafe `Ok(a + b)` collapse (behavioral match 82.3% → 87.3%)
  (#29).
- Fallible storage-getter recovery:
  `env.storage().<dur>().get::<_, T>(&key).ok_or(Error::V)` rebuilt from
  helper bytecode, error codes included (match 87.3% → 99.2%) (#30).
- Big-contract recovery batch: enum variants, i128 soft-arithmetic
  reconstruction, `Symbol`-from-linear-memory builders, router token-list
  validation, cross-contract invoke return types (aquarius −85% todos).

### Changed

- Correctness-first corpus compilation: host-call lowering, lost-value tail
  completion, correctness-guard husk passes (ratchet 1318 → 1042)
  (#26, #27, #31).

## [0.0.2] - 2026-05-29

### Added

- WASM-level CFG analysis distinguishing compiler safety-net `unreachable`
  traps from real panics (#13).
- Linear-memory points-to modeling of the shadow stack (#9).
- Iterative fixpoint dataflow over loops (#6).
- Guard-chain shadowing recovery (#10) and broader `Val` type support (#4).
- Base decompilation pipeline hardening and expanded test coverage (#3, #5).

## [0.0.1] - 2026-04-30

### Added

- Initial release: WASM parsing, Soroban spec/type recovery, base
  decompilation pipeline, CI workflows, and the publish process.

[Unreleased]: https://github.com/Inferara/soroban-ret/compare/v0.0.5...HEAD
[0.0.5]: https://github.com/Inferara/soroban-ret/compare/v0.0.4...v0.0.5
[0.0.4]: https://github.com/Inferara/soroban-ret/compare/v0.0.3...v0.0.4
[0.0.3]: https://github.com/Inferara/soroban-ret/compare/v0.0.2...v0.0.3
[0.0.2]: https://github.com/Inferara/soroban-ret/compare/v0.0.1...v0.0.2
[0.0.1]: https://github.com/Inferara/soroban-ret/releases/tag/v0.0.1
