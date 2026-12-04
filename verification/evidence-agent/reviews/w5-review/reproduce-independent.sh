#!/usr/bin/env bash
# Independent final review of W5 (A1-r5 §§12.2, 13.3). Run from any checkout that
# contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w5-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW5Final.v comes from this folder. Nothing in the candidate changes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=798199e37966dcab75013a296ed066f0f2599f58
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" cat-file -e "$candidate^{commit}"
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cp "$here/IndependentW5Final.v" "$work/$src/"
cd "$work/$src"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable)([^A-Za-z0-9_]|$)' IndependentW5Final.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW5Final.v 2>&1 | tee IndependentW5Final.log
test "$(grep -c '^Print Assumptions' IndependentW5Final.v)" = 11
test "$(grep -c '^Closed under the global context$' IndependentW5Final.log)" = 11
rocq check -o -silent -Q . Idris Idris.IndependentW5Final > check.log 2>&1 || { cat check.log; exit 1; }
grep -qxF -- '* Axioms: <none>' check.log
echo 'IndependentW5Final: 11/11 closed, rocq check PASS, no axioms'
