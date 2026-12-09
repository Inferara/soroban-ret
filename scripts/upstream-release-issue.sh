#!/usr/bin/env bash
#
# Keep ONE open `upstream-release` issue in step with
# scripts/check-upstream-soroban.py: create it when a newer soroban-rs release
# exists and none is open, rewrite its body when one is, and close it once
# nothing newer is left.
#
# Usage: scripts/upstream-release-issue.sh <newer:true|false> <body-file>
#
# Needs `gh` authenticated for the repository (GH_TOKEN in CI). Set DRY_RUN=1
# to print the gh commands that would change anything instead of running them.
set -euo pipefail

NEWER="$1"
BODY="$2"
LABEL="upstream-release"
TITLE="Newer soroban-rs release available"

run() {
    if [ "${DRY_RUN:-0}" = "1" ]; then
        printf 'DRY_RUN:'
        printf ' %q' "$@"
        printf '\n'
    else
        "$@"
    fi
}

# Either label may not exist yet in a fresh repository or fork, and
# `gh issue create --label` fails on a missing one.
labels="$(gh label list --limit 500 --json name --jq '.[].name')"
ensure_label() {
    if ! grep -qx "$1" <<<"$labels"; then
        run gh label create "$1" --color "0366d6" --description "$2"
    fi
}
ensure_label "$LABEL" "A newer upstream soroban-rs release than the pinned one exists"
ensure_label dependencies "Pull requests that update a dependency file"

# Oldest first. Should more than one be open (say, from before the workflow
# serialised its runs), the oldest is kept and the rest are closed.
open_issues="$(gh issue list --state open --label "$LABEL" --limit 100 --json number --jq 'sort_by(.number) | .[].number')"
existing="$(head -n 1 <<<"$open_issues")"
for dup in $(tail -n +2 <<<"$open_issues"); do
    echo "Closing duplicate issue #$dup"
    run gh issue close "$dup" --comment "Duplicate of #$existing. Closed by the upstream release watch."
done

if [ "$NEWER" = "true" ]; then
    if [ -n "$existing" ]; then
        echo "Updating issue #$existing"
        run gh issue edit "$existing" --title "$TITLE" --body-file "$BODY"
    else
        echo "Opening a new issue"
        run gh issue create --title "$TITLE" --body-file "$BODY" \
            --label "$LABEL" --label dependencies
    fi
elif [ -n "$existing" ]; then
    echo "Pins caught up; closing issue #$existing"
    run gh issue close "$existing" \
        --comment "Cargo.lock now matches the latest soroban-rs releases. Closed by the upstream release watch."
else
    echo "Nothing newer upstream and no open issue."
fi
