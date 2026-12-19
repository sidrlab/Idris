#!/usr/bin/env bash
# Run a stage verification script on a clean checkout of an exact revision.
# Stage scripts copy sources from the checkout they are given, so running them in a working
# tree would also check uncommitted edits. This wrapper always checks committed content only.
# Usage: tools/reproduce-at.sh <revision> <script path relative to the repository root>
#   tools/reproduce-at.sh e0a-w3-accepted verification/evidence-agent/reviews/w3/reproduce.sh
#   tools/reproduce-at.sh --record N [revision]  # save a successful local candidate run
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
if [[ ${1:-} == --record ]]; then
  [[ $# -ge 2 && $# -le 3 && $2 =~ ^[1-9][0-9]*$ ]] ||
    { echo "usage: reproduce-at.sh --record N [revision]" >&2; exit 2; }
  sha=$(git -C "$root" rev-parse --verify "${3:-HEAD}^{commit}")
  script=verification/evidence-agent/reviews/w$2/reproduce.sh
  dir=$root/verification/evidence-agent/reviews/w$2-review
  log=$dir/LOCAL-$sha.log
  [[ ! -e $log ]] || { echo "Log already exists: $log" >&2; exit 1; }
  run=$(mktemp)
  if ! bash "$here/reproduce-at.sh" "$sha" "$script" >"$run" 2>&1; then
    echo "Run failed at $sha. See $run" >&2
    exit 1
  fi
  printf 'LOCAL PASS %s %s\n' "$sha" "$script" >>"$run"
  mkdir -p "$dir"
  mv "$run" "$log"
  echo "Local run at $sha recorded in $log"
  exit 0
fi
rev=${1:?usage: reproduce-at.sh <revision> <script>}
script=${2:?usage: reproduce-at.sh <revision> <script>}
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
