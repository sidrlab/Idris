#!/usr/bin/env bash
# Independent W6 definitions review (A1-r5 §12.1, §13.4). Run from any checkout
# that contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w6-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW6.v comes from this folder. Nothing in the candidate changes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=e64257426929b6f2a1ad0de0cb6ff06681196653
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" cat-file -e "$candidate^{commit}"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

# 1. HiQSpec compiles with only the carriers and the spec modules it names.
closure="Types TextSpec ManifestSpec BoundarySpec PolicyTypes W2Types InputSpec ViewSpec HiQSpec"
mkdir "$work/isolated"
for m in $closure; do
  git -C "$root" show "$candidate:$src/$m.v" > "$work/isolated/$m.v"
done
(cd "$work/isolated" && for m in $closure; do
   rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
 done)
echo "HiQSpec: compiles with only $closure"

# 2. Candidate library and IndependentW6.v on top of it.
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cp "$here/IndependentW6.v" "$work/$src/"
cd "$work/$src"
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable)([^A-Za-z0-9_]|$)' \
    IndependentW6.v HiQSpec.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW6.v 2>&1 | tee IndependentW6.log
test "$(grep -c '^Print Assumptions' IndependentW6.v)" = 14
test "$(grep -c '^Closed under the global context$' IndependentW6.log)" = 14
rocq check -o -silent -Q . Idris Idris.IndependentW6 Idris.HiQSpec > check.log 2>&1 ||
  { cat check.log; exit 1; }
grep -qxF -- '* Axioms: <none>' check.log
echo 'IndependentW6: 14/14 closed, rocq check PASS, no axioms'
