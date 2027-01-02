[![Build](https://github.com/Inferara/soroban-ret/actions/workflows/build.yml/badge.svg)](https://github.com/Inferara/soroban-ret/actions/workflows/build.yml)
[![codecov](https://codecov.io/gh/Inferara/soroban-ret/branch/main/graph/badge.svg?token=U1F2477BLC)](https://codecov.io/gh/Inferara/soroban-ret)
[![soroban-ret on crates.io](https://img.shields.io/crates/v/soroban-ret.svg?label=soroban-ret)](https://crates.io/crates/soroban-ret)
[![soroban-ret-cli on crates.io](https://img.shields.io/crates/v/soroban-ret-cli.svg?label=soroban-ret-cli)](https://crates.io/crates/soroban-ret-cli)

# Reverse-engineering tool for Stellar Soroban smart contracts

## Status

Early development. The full five-stage pipeline is implemented. Small and
mid-size contracts — arithmetic, storage, custom types, events, auth,
cross-contract calls — decompile end-to-end into Rust that compiles back for
`wasm32v1-none` and behaves identically to the original under the Soroban host
(38 of the 39 fixtures compile back; `test_liquidity_pool` is the current
exception, and every executed fixture matches the original's behavior). Large
mainnet contracts recover correct interfaces but only partial bodies.

**Read the output as a reconstruction, not as the original source.** Two parts
of it carry very different confidence:

- **Signatures, types, error enums and events are recovered, not inferred.**
  They come from the contract's own `contractspecv0` metadata section, which
  the SDK embeds at build time. Cross-checked on every contract by the
  spec-consistency gate.
- **Function bodies are inferred from bytecode.** Where a value cannot be
  proven, the decompiler emits a `todo!("unknown value")` hole rather than a
  guess. Fabricating plausible stand-ins — empty collections, invented storage
  keys, tag-only symbols — is treated as a **bug class**, not a nicety: see
  [#36](https://github.com/Inferara/soroban-ret/issues/36) and the v0.0.4
  entries in [`CHANGELOG.md`](CHANGELOG.md). A hole is honest; a wrong value
  that compiles is not.

**Supported SDKs.** Contracts built with soroban-sdk 20 through 30 (protocol
up to 30) are read; the gates measure builds from SDK 20.0.3 to 26.0.1 (the
mainnet corpus and fixtures) and 30.0.0 (the `tests/fixtures-src` rebuilds).
The spec and meta parsers are soroban-spec/soroban-meta 30.0.0, every
protocol-30 host function import is named, and SDK 28+ build artifacts
(spec-shaking marker reads, sparse map host functions, fully qualified spec
type names) are handled. The generated Rust targets
**soroban-sdk 30** and is compile- and equivalence-checked against it; it
needs `stellar contract build` (stellar-cli 30+) to build a deployable wasm.
SDK 28 changed two behaviours the source cannot opt out of or that it must
opt out of explicitly: a `#[contracttype]` struct now unpacks tolerantly
(missing `Option` fields read as `None`, unknown keys are ignored), and a
map-format `#[contractevent]` leaves void fields out unless declared
`sparse = false`. The output writes `sparse = false` when the contract never
imports the sparse map constructor (every SDK before 28 included), keeps the
default when it does and has one map event, and otherwise marks an event with
an `Option` field as not recovered.

Stages:

- **Stage 1** — WASM parsing: sections, imports, exports, function bodies, data segments, custom sections (`contractspecv0`, `contractmetav0`, `contractenvmetav0`).
- **Stage 2** — Spec extraction: typed lookup tables for functions, structs, unions, enums, error enums, and events from the contract's `contractspecv0` XDR; SEP-41 / Stellar Asset standard-interface detection; SDK version from `contractmetav0`.
- **Stage 3** — Pattern matcher: host-call lifting, control-flow structurization, dispatch peeling, wrapper detection, loop-structure recovery (carried-seed admissibility, vec accumulators, const-loop evaluation).
- **Stage 4** — IR optimizer + post-optimization passes: constant folding, has/get fusion, storage-key recovery (including `DataKey` constructors evaluated against real frame state), fallible/defaulting storage-getter recovery, checked-arithmetic restoration, enum-key construction, event-publish recovery, auth/cross-contract repair, dead-code elimination.
- **Stage 5** — Rust source emitter: type definitions via `soroban-spec-rust`, function bodies, module assembly with `#[contract]`/`#[contractimpl]`, formatting via `prettyplease`.

## Browser Usage

Most parts of the Reverse Engineering Tool can be accessed directly via the [Stellar Security Portal](https://stellarsecurityportal.com/dev-tools).

## Install

The library and CLI are published as separate crates.

```bash
# Use as a library
cargo add soroban-ret

# Install the CLI (provides the `soroban-ret` binary)
cargo install soroban-ret-cli
```

## CLI usage

```bash
# Print decompiled Rust to stdout
soroban-ret path/to/contract.wasm

# Write decompiled Rust to a file
soroban-ret path/to/contract.wasm -o lib.rs

# Print only type definitions and function signatures
soroban-ret path/to/contract.wasm --spec-only

# Print contract metadata (SDK version, function/type counts, signatures)
soroban-ret path/to/contract.wasm --info

# Force generic WASM mode (no Soroban assumptions)
soroban-ret path/to/contract.wasm --generic

# Decompile a deployed contract by its address, or by a link to it
soroban-ret CCQXWMZV...
soroban-ret https://stellar.expert/explorer/public/contract/CCQXWMZV...

# Explore a file or a deployed contract in the terminal
soroban-ret tui path/to/contract.wasm
soroban-ret tui CCQXWMZV...

# Or pick from the contracts built in this project and those opened before
soroban-ret tui
```

Flags:

| Flag | Purpose |
|---|---|
| `-o, --output <FILE>` | Write decompiled source to a file instead of stdout |
| `--spec-only` | Emit only type definitions and function signatures |
| `-O, --pre-optimize` | Pre-optimize the WASM with `wasm-opt` before decompilation (requires binaryen) |
| `--info` | Print contract metadata (SDK version, functions, types, events) and exit |
| `--report` | Emit per-contract recovery signals as JSON and exit (see [below](#per-contract-recovery-signals)); incompatible with `--spec-only` |
| `--generic` | Force generic WASM mode (no Soroban assumptions) |
| `-n, --network <NETWORK>` | Network to download a contract address from: `mainnet` or `testnet`. Without it, mainnet is tried first and then testnet |
| `--rpc-url <URL>` | Stellar RPC server to use instead of the network's default one |
| `-v, --verbose` | Enable debug logging |

`--info` short-circuits before decompilation, so it cannot be combined with
`--spec-only`, `--generic` or `--report`.

A downloaded contract is kept in `~/.soroban-ret`, by the hash of its code. The
next time, only a small request asks whether the contract was upgraded, and new
code is downloaded only then. The explorer does not even wait for that: it opens
the saved copy at once, and the title says so if the contract has newer code or
if that could not be checked. The folder can be deleted at any time.

### Terminal explorer

`soroban-ret tui` shows the decompiled Rust and the bytecode side by side, with
a list of functions and how much of each was recovered. Moving in one side
scrolls the other to the matching code. Press `?` for the keys, or `:` for a
command line in the style of vim (`:fn transfer`, `:w contract.rs`, `:q`, `:wq`).

To look at another contract without leaving, type `:load` and a `.wasm` file,
a contract address or a link to it on stellar.expert (`:load C... testnet`
names the network). `:load` alone lists the contracts built in the project and
those opened before.

Press `o` for what the contract is: its code hash, to compare with a block
explorer, its SDK version, and what each function does as far as its host calls
show: whether it requires authorization, which kind of storage it writes,
whether it publishes events, calls other contracts or can replace the
contract's code. Functions that change the contract's data or code without
requiring authorization, and those that can replace its code, are listed first,
and functions that change nothing are listed apart. Press `s` for the storage map: every entry, grouped into instance,
persistent and temporary, with the functions that write or delete the chosen
entry on its left and those that read it on its right, joined to it by lines.
An entry that nothing writes, or nothing reads, says so. The arrow keys move
between entries and functions, and Enter goes to that place in the Rust.

How far to trust the two: what each function does is read from the bytecode, so
it does not depend on how much Rust was recovered. Checked against the published
source of five mainnet contracts (Soroswap factory, Phoenix multihop, Blend
emitter and pool factory, XycLoans pool; 45 functions), every authorization,
write, call and deployment matched. It cannot show what another contract
requires when it is called, and it says so where a function is chosen while
running. The storage list is read from the recovered Rust, so it is only as
complete as that: an entry is listed as "a key that was not recovered" where
the Rust has a gap, and the overview names the writes that the bytecode has and
the list lacks. The overview ends with this, and with what the words mean.

The decompiler does not record which instructions a Rust line came from, so the
explorer matches the two by the order of their host calls (storage, auth,
events, errors). `●` marks a call with only one possible place, `○` one of
several. A line with no host call has no match, and the explorer says so. Treat
the marks as a reading aid, not as proof.

Names in the Rust and the bytecode can be followed: types, fields, functions,
variables and, in the bytecode, functions, locals, globals and block labels. The
name that the keys act on is underlined, and the status line says what it is
once you choose it with `Left` and `Right` or a click.

| Key | Command | Does |
|---|---|---|
| `gd`, `F12` | `:def NAME` | Goes to the definition. A second click on a name does too |
| `gr`, `Shift+F12` | `:refs NAME` | Lists everywhere the name is used |
| `K` | | Shows what the name is, with the code that defines it |
| `Ctrl+O`, `Backspace` | `:back` | Goes back to where you jumped from |

A name whose meaning is not certain, such as a method of an unknown type, is
left out.

The colors are chosen for contrast, for a dark or a light terminal, which the
explorer tells by asking the terminal for its background. `:colors dark` and
`:colors light` choose for yourself, and `:colors terminal` uses the terminal's
own colors, as the explorer also does when `NO_COLOR` is set or the terminal
shows fewer than 256 colors.

The explorer remembers which panes are shown, whether lines wrap, and where you
were in each contract, and opens the same way next time, even if you closed the
terminal's window without quitting.

Bodies are decompiled in the background. A large contract can take a while, and
its bytecode and signatures can be read meanwhile.

#### Research and AI

| Key | Command | Does |
|---|---|---|
| `K` | `:doc NAME` | Explains the host function on the line, and the chosen name. In the bytecode it first says in plain words what the line does to the stack, to memory or to where the code goes next, and what a number stands for as a Soroban value. Works offline |
| `a` | `:ask QUESTION` | Opens a chat with Claude Code or Codex beside the code |
| | `:claude QUESTION`, `:codex QUESTION` | Asks the one you name |
| | `:new`, `:full` | Starts a new conversation, or goes on with it in the agent's full interface |
| `p` | `:portal WORDS` | Searches audit findings on the [Stellar Security Portal](https://stellarsecurityportal.com) |

The chat runs the Claude Code or Codex installed on your computer, with your
own account. The agent is told which contract you are reading and where you are
in it, and reads the rest with the tools of `soroban-ret mcp`. Press `Esc` to
stop an answer, or to go back to the code. The conversation is kept with the
contract, on your computer.

The chat uses the login, model and effort that Claude Code or Codex are set up
with. Its border shows them, such as "Max subscription" or "API key", and each
answer keeps them below it. With `ANTHROPIC_API_KEY` set, Claude Code uses that
key here even if you are signed in with a subscription, and so does Codex with
`CODEX_API_KEY`. What an agent does not tell, such as the effort in some versions
of Codex, is left out.

While the agent works, the chat lists what it reads. Lines and functions that an
answer names are underlined: click one to see it in the code, or step through
them from the keyboard.

| Key in the chat | Does |
|---|---|
| `Ctrl+N`, `Ctrl+P` | Shows the next or previous place that an answer names |
| `Up`, `Down` | Goes through your earlier questions, and suggested ones |
| `Enter` | Asks. While an answer comes in, the question waits until it is there |
| `Alt+Enter` | Starts a new line |
| `PgUp`, `PgDn` | Scrolls the conversation |
| `Ctrl+O` | Shows or hides every step that led to an answer |
| `Ctrl+Y`, `:copy` | Copies the last answer, if the terminal allows programs to |
| `Ctrl+F`, `:only chat` | Gives the chat the whole window |

Nobody can approve an action from the chat, so an agent is refused what it would
have to ask for. Claude Code may use the contract, portal and Raven tools and
what your own settings allow; Codex runs in its read-only sandbox. Agents work in a folder of the explorer's own, so
settings and tools of the project you are in do not apply. `:full` asks you to
trust that folder the first time.

The portal needs an API key, which you create on the API keys tab of your
profile there. Type `:portal key` in the explorer to save it once: it is asked for on the
status line, where what you type or paste is not shown, and Esc cancels. `:portal off` removes it. Outside the explorer,
`soroban-ret portal-key` does the same, and `SOROBAN_RET_PORTAL_KEY` is read
too.

A search sends only the words you type. With a key saved, the agent in the chat
also gets the portal's own MCP server.

[Raven](https://raven.stellar.org), Stellar's assistant, answers from Stellar's
documentation and live network data. Type `:raven` in the explorer to turn it on
for the chat: the explorer hands the terminal to your agent for the sign-in in
the browser, which is needed once. In Claude Code, choose `stellar-raven` in the
list that opens, then Authenticate, and leave with `/exit`; Codex opens the
browser by itself. `:raven off` turns it off again. If you already added Raven
to Claude Code for all your projects, or to Codex, the chat has it without this.

`:mcp` shows the tools the chat has (this contract, the portal, Raven), whether
each is on, whether it was connected for the last answer, and how to turn it on.

#### From Rex

In the [Rex](https://www.superlogical.com/rex) terminal, the explorer can open
from the command palette:

```bash
soroban-ret rex-setup
rex config check && rex config reload
```

"Explore Soroban Contract" then lists the contracts you opened before and the
`.wasm` files built in the focused pane's repository. Pick one, or type an
address or a file, and the explorer opens in a new window. To give it a key, add
a line to Rex's `init.lua`:

```lua
rex.bind("shift+cmd+e", "explore_contract")
```

`rex do -s SESSION explore_contract contract=CCQXWMZV... network=mainnet` does
the same from a script. `rex-setup` writes `soroban-ret.lua` beside `init.lua`
and adds one line there that loads it. Run it again if you move `soroban-ret`;
to undo it, delete that line and the file.

### For coding agents (MCP)

`soroban-ret mcp` gives Claude Code, Codex and other MCP clients the same view
of a contract as the explorer. Add it once:

```bash
claude mcp add soroban-ret -- soroban-ret mcp
codex mcp add soroban-ret -- soroban-ret mcp
```

| Tool | Returns |
|---|---|
| `contract_overview` | SDK version, standard interfaces, and each function's recovery status |
| `read_rust` | Decompiled Rust with line numbers and the bytecode lines it was matched to |
| `read_bytecode` | The bytecode of one function, which may be a helper, and the Rust lines it was matched to |
| `list_holes` | What could not be recovered, by function |
| `explain_host_function` | What a host function does, by name |

The others take the path of a `.wasm` file, or a contract address with its network.
The server changes nothing but its own saved copies in `~/.soroban-ret`. A call waits up to 20 seconds for a large contract, then
says that it is still decompiling. The server runs the binary it was started
with, so reconnect it after rebuilding `soroban-ret`.

## Library usage

```rust
use soroban_ret::{decompile, decompile_with_options, DecompileOptions};

let wasm = std::fs::read("contract.wasm")?;

// Simple: WASM bytes → formatted Rust source.
let source: String = decompile(&wasm)?;
println!("{source}");

// With options + metadata.
let mut options = DecompileOptions::default();
options.spec_only = true;
let result = decompile_with_options(&wasm, &options)?;
println!("SDK version: {:?}", result.sdk_version);
println!("Standard interfaces: {:?}", result.standard_interfaces);
for diag in &result.validation.diagnostics {
    eprintln!("diag: {diag}");
}
```

For lower-level inspection (raw parsed WASM, typed spec registry, validation
diagnostics) the stage-1 / stage-2 APIs are still public:

```rust
use soroban_ret::{TypeRegistry, WasmModule};
use soroban_ret::wasm::validate::validate_soroban;

let module = WasmModule::parse(&wasm)?;
let registry = TypeRegistry::from_wasm(&wasm)?;

// Diagnostics for non-Soroban-compliant constructs (floats, reference types,
// multi-memory, `call_indirect`, …). `parse_diagnostics` is a public *field*
// carrying what stage 1 noticed while parsing; `validate_soroban` runs the
// full check over an already-parsed module.
for diag in &module.parse_diagnostics {
    eprintln!("parse: {diag}");
}
let report = validate_soroban(&module);
println!("soroban-compliant: {}", report.is_soroban_compliant());
```

To measure how much of a contract was recovered, use `decompile_to_ir`, which
exposes the lifted module before codegen:

```rust
let ir = soroban_ret::decompile_to_ir(&wasm)?;
for func in &ir.contract_module.functions {
    // An empty body plus `had_host_calls` means real logic was lost during
    // lifting — not an identity passthrough.
    if func.body.is_empty() && func.had_host_calls {
        eprintln!("logic lost: {}", func.name);
    }
}
```

### Per-contract recovery signals

Every decompile carries a [`RecoveryReport`](crates/soroban-ret/src/recovery.rs)
answering "how much of *this* contract came back?" — computed from the contract
in front of you, with no corpus or baseline involved:

```rust
let result = soroban_ret::decompile_with_options(&wasm, &options)?;

// `None` under `spec_only`, which skips body lifting — there is nothing to
// measure, so no report is produced rather than a zeroed one.
if let Some(r) = &result.recovery {
    println!("{}", r.summary());        // "38 of 75 functions fully recovered · 379 unresolved holes"
    println!("holes: {}", r.holes());   // total todo!()/var_N markers
    println!("lost:  {}", r.lost());    // functions whose logic is gone

    for f in r.lost_functions() {
        // Surface these loudly: the body on screen does not represent on-chain behavior.
        eprintln!("  {} [{}]", f.name, f.status.label());
    }
}
```

The same data is available from the CLI as JSON, for UIs that shell out:

```bash
soroban-ret contract.wasm --report
```

It reports **counts, not a "recovered %"** — deliberately. The corpus figures in
[Validation](#validation) are corpus means and do not describe any individual
contract, so a per-contract percentage derived from them would overstate.
`"38 of 75 functions fully recovered · 379 unresolved holes"` is checkable
against the source beside it.

These counts grade **completeness, not correctness**: a function reported as
fully recovered has no unrecovered node, returns its value, reads every
parameter and has a non-error exit, which does not make its logic right. A
function that falls short lists why in `incomplete`. Pair them with an "experimental / reconstruction" caveat. Enable the
`serde` feature to serialize the types.

## Build from source

Requires a stable Rust toolchain (MSRV 1.95.0, declared in the workspace
`Cargo.toml`). The three heavy gates additionally need the
`wasm32v1-none` target (`rustup target add wasm32v1-none`), since they compile
decompiled output back into a real contract.

```bash
git clone https://github.com/Inferara/soroban-ret.git
cd soroban-ret

cargo build --workspace
cargo test --workspace
cargo run -p soroban-ret-cli -- path/to/contract.wasm
```

Note the CLI binary is built from `soroban-ret-cli`, not `soroban-ret` —
`cargo build -p soroban-ret` will not refresh it.

## Validation

`cargo test --workspace` runs the fast gates by default:

- **Accuracy** — interface similarity vs the SDK reference sources: **98.3 %** over 37 scored contracts (2 skipped for lacking a reference source).
- **Spec-consistency** — generated signatures/types vs each contract's own `contractspecv0`, across all 63 contracts including the mainnet corpus, which has no reference source: **0** dropped/extra functions, **0** arity mismatches, mean signature similarity **98.9 %**.
- **Structural plausibility** — a ratchet on per-contract recovery vs `benchmark-data/baseline.json` (corpus mean restoration **88.1 %**).

Three heavier gates compile decompiled output back for `wasm32v1-none` and are opt-in via env var (also run in CI):

```bash
# ≥95% of fixtures recompile (cargo check) — currently 38/38 = 100% (4 with holes skipped)
SOROBAN_RET_COMPILE_BACK=1 cargo test -p soroban-ret --test compile_back

# mainnet corpus hard-error ratchet — currently 250 errors, 3 of 24 clean
SOROBAN_RET_CORPUS_SOUNDNESS=1 cargo test -p soroban-ret --test corpus_soundness

# functional equivalence: recompile to wasm, run BOTH the original and
# recompiled contract through soroban-env-host, and diff their outputs
# — currently 0 divergences (cases that stop at a `todo!()` hole are
# counted apart, as unverified)
SOROBAN_RET_EQUIV=1 cargo test -p soroban-ret-equiv --test equivalence
```

These three are **error-count ratchets pinned to rustc 1.95.0**
(`RUSTUP_TOOLCHAIN`, as in CI): rustc diagnostics drift across floating
`stable` releases, so numbers measured on another toolchain are not comparable.

> **These are corpus metrics, not per-contract guarantees.** 88.1 % is an
> equal-weight mean across 24 mainnet contracts, and it is *correctness-blind* —
> it grades how much lifted to concrete Rust, not whether the result is right.
> "0 divergences" covers the slice the equivalence harness can actually
> execute (return value, events, ledger and authorizations of single calls, as
> registered and in a few states the original reaches, on contracts whose
> output recompiles — 3 of the 24 corpus contracts today), and cases that
> reach a `todo!()` are not compared. Neither figure transfers to
> an arbitrary contract; for a per-contract signal use
> [`DecompileResult::recovery`](#per-contract-recovery-signals), which is
> computed from that contract alone.

No function the harness can execute diverges. xycloans compiled for the
first time in issue #73 and brought 491 diverging cases that the compile
error had hidden (lost guards, getters that trap); they were fixed in the
same issue. See [`docs/pattern-coverage.md`](docs/pattern-coverage.md)
for each gate's scope, methodology and current baseline.

## Roadmap

| Stage | Scope | Status |
|---|---|---|
| 1 | WASM parser | done |
| 2 | Spec extractor + standard-interface detector | done |
| 3 | Pattern matcher: host-call lifting, control-flow structurization, wrapper detection | done (partial) |
| 4 | IR optimizer + post-optimization passes | done (partial) |
| 5 | Rust source emitter | done (partial) |

"Partial" no longer means missing patterns — the sixteen tracked patterns are
implemented and tested. It means **lost dataflow**: on large mainnet contracts
the lifter cannot always prove where a value came from, so it emits a hole
instead of a guess. The frontier is tracked as open issues:

- [#34](https://github.com/Inferara/soroban-ret/issues/34) — no memory-SSA /
  reaching-definitions: values lost across branches, calls and deep helpers
  (the master lever).
- [#66](https://github.com/Inferara/soroban-ret/issues/66) — lost guard
  conditions, the `if todo!("unknown value")` class (about 620 sites).
- [#68](https://github.com/Inferara/soroban-ret/issues/68) — `aqua-rewards`
  checkpoint/derivation math.

Allowance / balance helper recovery is shipped but **not yet validated** — no
fixture exercises it. Trait-based contracts are recovered as a flat
`impl Contract`, which is not a gap but a limit of the format: `contractspecv0`
carries no trait entry, so the trait shape is erased at compile time and cannot
be recovered from bytecode.

A per-pattern audit of code, fixtures, and explicit assertions lives in
[`docs/pattern-coverage.md`](docs/pattern-coverage.md).

## Acknowledgements

This project is funded by the [Stellar Community Fund](https://communityfund.stellar.org/).

`soroban-ret` reverse-engineers Soroban contracts back into readable Rust source, giving developers and auditors on [Stellar](https://stellar.org/) the ability to inspect, review, and verify on-chain code that ships only as compiled WASM.

![SCF banner](assets/scf_banner.png)

## Contributing

Contributions are welcome!

## License

This project is licensed under the Apache License 2.0. See [LICENSE](./LICENSE) for details.
