#!/usr/bin/env bash
#
# Rebuild the `tests/fixtures-src` contracts with another soroban-sdk and write
# the wasm under `tests/fixtures/sdk<major>/` (`sdk<major>_<minor>/` for a
# minor release, e.g. `sdk30_1/` for 30.1.0), next to the committed builds
# (which stay as regression inputs for the SDK they were built with).
#
# Each crate is copied to a scratch directory, its `soroban-sdk` pin rewritten
# and its lockfile dropped, so the sources in `tests/fixtures-src` are not
# touched. soroban-sdk 30 builds a contract only under `stellar contract build`
# from a stellar-cli of the same or a newer major: the CLI shakes the spec and
# shortens its type names, so a plain cargo build does not produce the wasm a
# user would deploy. `STELLAR` names the CLI binary (default: `stellar`).
#
# stellar-cli 30.1 runs its own `wasm-opt` pass on a build. With `WASM_OPT`
# set to a binaryen `wasm-opt` binary, the CLI builds without that pass and
# the binary is run on the result with `WASM_OPT_LEVEL` (default `-O3`): the
# layout of a contract optimized outside the CLI.
#
# Usage: scripts/build-fixtures-sdk.sh <sdk-version> [fixture ...]
#   e.g. scripts/build-fixtures-sdk.sh 30.0.0   -> tests/fixtures/sdk30/
#        scripts/build-fixtures-sdk.sh 30.1.0   -> tests/fixtures/sdk30_1/
set -euo pipefail

SDK="${1:?usage: $0 <sdk-version> [fixture ...]}"
shift
REPO_DIR="$(cd "$(dirname "$0")/.." && pwd)"
STELLAR="${STELLAR:-stellar}"
MAJOR="${SDK%%.*}"
REST="${SDK#*.}"
MINOR="${REST%%.*}"
# A minor release gets its own directory, so its builds do not replace the
# `<major>.0` ones.
if [ "$MINOR" = "0" ] || [ "$MINOR" = "$SDK" ]; then
    DIR="sdk$MAJOR"
else
    DIR="sdk${MAJOR}_$MINOR"
fi
OUT="$REPO_DIR/tests/fixtures/$DIR"
# A fresh private directory, so nothing another user put under a shared /tmp
# decides where the crates are copied or what `rm -rf` removes.
WORK="$(mktemp -d "${TMPDIR:-/tmp}/soroban-ret-fixtures-$DIR.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

if [ "$#" -gt 0 ]; then
    FIXTURES=("$@")
else
    FIXTURES=()
    for d in "$REPO_DIR"/tests/fixtures-src/*/; do
        FIXTURES+=("$(basename "$d")")
    done
fi

"$STELLAR" --version
mkdir -p "$OUT"

for name in "${FIXTURES[@]}"; do
    src="$REPO_DIR/tests/fixtures-src/$name"
    dst="$WORK/$name"
    mkdir "$dst"
    cp -r "$src/Cargo.toml" "$src/src" "$dst/"
    sed -i.bak -E "s/^soroban-sdk = \"=?[^\"]+\"/soroban-sdk = \"=$SDK\"/" "$dst/Cargo.toml"
    rm -f "$dst/Cargo.toml.bak"
    grep -q "^soroban-sdk = \"=$SDK\"" "$dst/Cargo.toml" || {
        echo "error: could not repin soroban-sdk in $name" >&2
        exit 1
    }
    crate="$(sed -nE 's/^name = "([^"]+)"/\1/p' "$dst/Cargo.toml" | head -n1)"
    if [ -n "${WASM_OPT:-}" ]; then
        (cd "$dst" && "$STELLAR" contract build --out-dir "$dst/out" --optimize=false)
        "$WASM_OPT" "${WASM_OPT_LEVEL:--O3}" "$dst/out/$crate.wasm" -o "$OUT/$crate.wasm"
    else
        (cd "$dst" && "$STELLAR" contract build --out-dir "$dst/out")
        cp "$dst/out/$crate.wasm" "$OUT/$crate.wasm"
    fi
    echo "built $OUT/$crate.wasm"
done
