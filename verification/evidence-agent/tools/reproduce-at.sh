#!/usr/bin/env bash
# Run a stage verification script on a clean checkout of an exact revision.
# Stage scripts copy sources from the checkout they are given, so running them in a working
# tree would also check uncommitted edits. This wrapper always checks committed content only.
# Usage: tools/reproduce-at.sh <revision> <script path relative to the repository root>
#   tools/reproduce-at.sh e0a-w3-accepted verification/evidence-agent/reviews/w3/reproduce.sh
set -euo pipefail
rev=${1:?usage: reproduce-at.sh <revision> <script>}
script=${2:?usage: reproduce-at.sh <revision> <script>}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
sha=$(git -C "$root" rev-parse --verify "$rev^{commit}")

tmp=$(mktemp -d)
checkout=$tmp/checkout
trap 'git -C "$root" worktree remove --force "$checkout" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
git -C "$root" worktree add --quiet --detach "$checkout" "$sha"
test -f "$checkout/$script" || { echo "No $script at $sha" >&2; exit 1; }

command -v rocq >/dev/null || eval "$(opam env)"
echo "Revision $rev = $sha"
start=$(date +%s)
bash "$checkout/$script" "$checkout"
echo "Finished in $(( $(date +%s) - start ))s"
