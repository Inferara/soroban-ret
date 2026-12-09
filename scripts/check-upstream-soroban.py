#!/usr/bin/env python3
"""Compare the soroban crates this repo builds against with crates.io.

Reads the resolved versions of the upstream soroban-rs crates from Cargo.lock
(the versions the tool is actually built and tested with), asks the crates.io
sparse index for every published version of each, and reports any release
newer than the one pinned: the latest stable release, and the latest
pre-release when it is newer than both the pin and the latest stable.

Writes a Markdown report to stdout (or to --body-file). Exit status: 0 when
nothing newer exists, 10 when something newer exists, anything else on error.
The weekly upstream-release-watch workflow turns a 10 into a tracking issue.

Usage:
    scripts/check-upstream-soroban.py [--lock Cargo.lock] [--index-dir DIR]
                                      [--body-file FILE]

--index-dir reads `<DIR>/<crate>` files in the sparse-index format instead of
fetching them, for testing the script offline.
"""

import argparse
import json
import re
import sys
import urllib.request

# The upstream crates that define what soroban-ret understands: the spec and
# meta readers, the SDK the generated code targets, and the host the
# equivalence harness runs contracts on.
CRATES = ["soroban-spec", "soroban-meta", "soroban-sdk", "soroban-env-host"]

NEWER = 10

SEMVER = re.compile(r"^(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?(?:\+.*)?$")


def parse(version):
    m = SEMVER.match(version)
    if not m:
        return None
    major, minor, patch, pre = m.groups()
    return int(major), int(minor), int(patch), pre


def sort_key(version):
    """Semver precedence: a release sorts after its own pre-releases, and
    pre-release identifiers compare numerically when numeric."""
    major, minor, patch, pre = parse(version)
    if pre is None:
        return (major, minor, patch, 1, ())
    idents = tuple(
        (0, int(p), "") if p.isdigit() else (1, 0, p) for p in pre.split(".")
    )
    return (major, minor, patch, 0, idents)


def locked_versions(lock_path, crates):
    """The version of each crate in Cargo.lock. A crate locked at more than
    one version reports the highest."""
    found = {}
    name = None
    with open(lock_path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line == "[[package]]":
                name = None
            elif line.startswith("name = "):
                name = line.split('"')[1]
            elif line.startswith("version = ") and name in crates:
                version = line.split('"')[1]
                if parse(version) and (
                    name not in found or sort_key(version) > sort_key(found[name])
                ):
                    found[name] = version
    return found


def index_path(crate):
    if len(crate) <= 2:
        return f"{len(crate)}/{crate}"
    if len(crate) == 3:
        return f"3/{crate[0]}/{crate}"
    return f"{crate[0:2]}/{crate[2:4]}/{crate}"


def published_versions(crate, index_dir=None):
    if index_dir:
        with open(f"{index_dir}/{crate}", encoding="utf-8") as f:
            text = f.read()
    else:
        req = urllib.request.Request(
            f"https://index.crates.io/{index_path(crate)}",
            headers={"User-Agent": "soroban-ret-upstream-release-watch"},
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            text = resp.read().decode("utf-8")
    versions = []
    for line in text.splitlines():
        if not line.strip():
            continue
        entry = json.loads(line)
        if not entry.get("yanked") and parse(entry["vers"]):
            versions.append(entry["vers"])
    return versions


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lock", default="Cargo.lock")
    ap.add_argument("--index-dir")
    ap.add_argument("--body-file")
    args = ap.parse_args()

    pinned = locked_versions(args.lock, CRATES)
    missing = [c for c in CRATES if c not in pinned]
    if missing:
        print(f"not in {args.lock}: {', '.join(missing)}", file=sys.stderr)
        return 2

    rows = []
    newer = False
    for crate in CRATES:
        pin = pinned[crate]
        versions = published_versions(crate, args.index_dir)
        stable = [v for v in versions if parse(v)[3] is None]
        latest_stable = max(stable, key=sort_key) if stable else None
        latest_any = max(versions, key=sort_key) if versions else None
        latest_pre = (
            latest_any
            if latest_any and parse(latest_any)[3] is not None
            else None
        )
        stable_newer = latest_stable and sort_key(latest_stable) > sort_key(pin)
        pre_newer = (
            latest_pre
            and sort_key(latest_pre) > sort_key(pin)
            and (not latest_stable or sort_key(latest_pre) > sort_key(latest_stable))
        )
        if stable_newer or pre_newer:
            newer = True
        if stable_newer:
            status = "newer stable release"
        elif pre_newer:
            status = "newer pre-release"
        else:
            status = "up to date"
        rows.append((crate, pin, latest_stable or "-", latest_pre or "-", status))

    lines = [
        "<!-- upstream-release-watch -->",
        "The weekly upstream release watch found soroban-rs releases newer than "
        "the versions soroban-ret is built with (`Cargo.lock` on the default branch).",
        "",
        "| Crate | Locked here | Latest stable | Latest pre-release | Status |",
        "|---|---|---|---|---|",
    ]
    for crate, pin, stable, pre, status in rows:
        lines.append(f"| `{crate}` | `{pin}` | `{stable}` | `{pre}` | {status} |")
    lines += [
        "",
        "To catch up: bump the pins, fix any API breakage, rebuild the "
        "`tests/fixtures-src` contracts with the new SDK, re-measure every gate, "
        "and cut a compatible release. See the compatibility tracker, #75.",
        "",
        "This issue is updated in place by `.github/workflows/upstream-release-watch.yml` "
        "while newer releases exist, and closed by it once the pins catch up.",
    ]
    body = "\n".join(lines) + "\n"
    if args.body_file:
        with open(args.body_file, "w", encoding="utf-8") as f:
            f.write(body)
    else:
        sys.stdout.write(body)
    return NEWER if newer else 0


if __name__ == "__main__":
    sys.exit(main())
