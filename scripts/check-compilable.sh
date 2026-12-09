#!/usr/bin/env bash
#
# Compile-back gate: decompile every fixture, then `cargo check` the generated
# Rust against soroban-sdk for the wasm32 contract target. Reports per-fixture
# PASS/FAIL/SKIP and a final tally.
#
# The verify crate lives outside the repo (in $HOME/.cache) so Cargo workspace
# auto-discovery doesn't pull it into the soroban-ret workspace, and so the
# soroban-sdk build artifacts are cached across runs.
#
# Usage: scripts/check-compilable.sh [fixture-glob ...]
#   default globs: tests/fixtures/test_*.wasm tests/fixtures/sdk*/test_*.wasm
#
# Set SOROBAN_RET_ERRORS_DIR=<dir> to save, for each FAILing fixture, the
# generated source (<name>.rs) and the compiler's error lines
# (<name>.errors.txt).
set -u

REPO_DIR="$(cd "$(dirname "$0")/.." && pwd)"
# The soroban-sdk the generated code targets. The verify directory is named
# after it, so a checkout on another pin never rewrites this one's Cargo.toml.
VERIFY_SDK="30.0.0"
VERIFY_DIR="$HOME/.cache/soroban-ret-verify-sdk${VERIFY_SDK%%.*}"
# soroban-sdk 30's build script refuses a wasm build that `stellar contract
# build` did not start, which it reads from STELLAR_CLI_VERSION. The CLI's part
# of a build is shaking and renaming the spec, which a type check never needs.
export STELLAR_CLI_VERSION="$VERIFY_SDK"
# Default: the fixtures and their rebuilds with newer SDKs (tests/fixtures/sdk*/).
GLOBS=("$@")
if [ "${#GLOBS[@]}" -eq 0 ]; then
    GLOBS=("tests/fixtures/test_*.wasm" "tests/fixtures/sdk*/test_*.wasm")
fi
BIN="$REPO_DIR/target/debug/soroban-ret"

mkdir -p "$VERIFY_DIR/src"
cat > "$VERIFY_DIR/Cargo.toml" << TOML
[package]
name = "soroban-ret-verify"
version = "0.0.0"
edition = "2021"

[dependencies]
soroban-sdk = "=${VERIFY_SDK}"

[lib]
crate-type = ["cdylib"]

[workspace]
TOML

# Build the CLI once up front.
cargo build -q -p soroban-ret-cli --manifest-path "$REPO_DIR/Cargo.toml" || exit 2

PASS=0; FAIL=0; SKIP=0
FAILED_NAMES=()

# Collect into an array so a checkout path with spaces stays one word: only
# the glob itself is left unquoted, to expand.
WASMS=()
for g in "${GLOBS[@]}"; do
    for wasm in "$REPO_DIR"/$g; do
        WASMS+=("$wasm")
    done
done

for wasm in "${WASMS[@]}"; do
    [ -e "$wasm" ] || continue
    name=$(basename "$wasm" .wasm)
    case "$wasm" in */fixtures/sdk*/*) name="$(basename "$(dirname "$wasm")")/$name" ;; esac
    "$BIN" "$wasm" 2>/dev/null > "$VERIFY_DIR/src/lib.rs"

    if grep -q 'todo!' "$VERIFY_DIR/src/lib.rs"; then
        echo "SKIP $name (empty/stub body)"
        SKIP=$((SKIP + 1))
        continue
    fi

    out=$( cd "$VERIFY_DIR" && cargo check --target wasm32v1-none --message-format=short --color never 2>&1 )
    if [ $? -eq 0 ]; then
        echo "PASS $name"
        PASS=$((PASS + 1))
    else
        echo "FAIL $name"
        if [ -n "${SOROBAN_RET_ERRORS_DIR:-}" ]; then
            mkdir -p "$SOROBAN_RET_ERRORS_DIR"
            cp "$VERIFY_DIR/src/lib.rs" "$SOROBAN_RET_ERRORS_DIR/${name//\//_}.rs"
            LC_ALL=C grep -aE 'error' <<<"$out" > "$SOROBAN_RET_ERRORS_DIR/${name//\//_}.errors.txt" || true
        fi
        FAILED_NAMES+=("$name")
        FAIL=$((FAIL + 1))
    fi
done

TOTAL=$((PASS + FAIL + SKIP))
echo ""
echo "Results: $PASS pass, $FAIL fail, $SKIP skip ($TOTAL total)"
if [ "$FAIL" -gt 0 ]; then
    echo "Failed: ${FAILED_NAMES[*]}"
fi
COMPILABLE=$((PASS + FAIL))
if [ "$COMPILABLE" -gt 0 ]; then
    PCT=$((PASS * 100 / COMPILABLE))
    echo "Compile success (of non-skipped): ${PCT}%"
fi
