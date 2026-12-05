#!/usr/bin/env bash
# Independent W7 definitions review (A1-r5 §13.5). Run from any checkout
# that contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w7-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW7.v comes from this folder. Nothing in the candidate changes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=84628f807fdc24834645eac162babbaeb612863d
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" cat-file -e "$candidate^{commit}"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

# 0. Accepted sources unchanged; only the two new modules and _CoqProject.
test "$(git -C "$root" diff --name-only e0a-w6-accepted "$candidate" -- "$src" | grep '\.v$' | sort | tr '\n' ' ')" = \
  "$src/NonVacuityA.v $src/NonVacuitySpec.v "
test "$(git -C "$root" rev-parse "$candidate:research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md")" = \
  ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5

# 1. NonVacuitySpec compiles with only the carriers it names.
closure="Types PolicyTypes W2Types TextSpec NonVacuitySpec"
mkdir "$work/isolated"
for m in $closure; do
  git -C "$root" show "$candidate:$src/$m.v" > "$work/isolated/$m.v"
done
(cd "$work/isolated" && for m in $closure; do
   rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
 done)
echo "NonVacuitySpec: compiles with only $closure"

# 2. Candidate library and IndependentW7.v on top of it.
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cp "$here/IndependentW7.v" "$work/$src/"
cd "$work/$src"
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable)([^A-Za-z0-9_]|$)' \
    IndependentW7.v NonVacuitySpec.v NonVacuityA.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW7.v > IndependentW7.log 2>&1 ||
  { cat IndependentW7.log; exit 1; }
test "$(grep -c '^Print Assumptions' IndependentW7.v)" = 12
test "$(grep -c '^Closed under the global context$' IndependentW7.log)" = 12
rocq check -o -silent -Q . Idris Idris.IndependentW7 Idris.NonVacuitySpec Idris.NonVacuityA \
  > check.log 2>&1 || { cat check.log; exit 1; }
grep -qxF -- '* Axioms: <none>' check.log
echo 'IndependentW7: 12/12 closed, rocq check PASS, no axioms'
