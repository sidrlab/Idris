#!/usr/bin/env bash
# Independent W13 definitions review (T4r, A1-r5 §§9.2, 10). Run from any
# checkout that contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w13-review/reproduce-independent.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW13.v comes from this folder. Nothing in the candidate changes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=08781f46fcc8425af927909e827afcb6be643e7c
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
git -C "$root" cat-file -e "$candidate^{commit}"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
echo "Candidate $candidate; $(rocq --version | head -1)"

# 0. Accepted sources unchanged: one new module, one line at the end of
# _CoqProject; frozen A1-r5 and the agreed T4R revision.
test "$(git -C "$root" rev-parse e0a-w10-accepted^{commit})" = 75e9b268ef3c64e85f0b79964bd5cd0bfd21785b
test "$(git -C "$root" diff --name-only e0a-w10-accepted "$candidate" -- "$src" | grep '\.v$' | tr '\n' ' ')" = \
  "$src/FirstFailureSpec.v "
test "$(git -C "$root" diff e0a-w10-accepted "$candidate" -- "$src/_CoqProject" | grep '^[-+][^-+]')" = '+FirstFailureSpec.v'
test "$(git -C "$root" show "$candidate:$src/_CoqProject" | tail -n 1)" = FirstFailureSpec.v
test "$(git -C "$root" rev-parse "$candidate:research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md")" = \
  ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5
test "$(git -C "$root" rev-parse e0a-a1-r5-frozen:research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md)" = \
  ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5
test "$(git -C "$root" rev-parse f2a22e54f3bda6df878f4c7d63aed42b68da1e9d:research/evidence-agent/T4R.md)" = \
  0e7be15d7b1715000be36a034b372499659b753c
git -C "$root" merge-base --is-ancestor f2a22e54f3bda6df878f4c7d63aed42b68da1e9d "$candidate"
echo 'Sources: only FirstFailureSpec.v and its _CoqProject line are new; A1-r5 and T4R blobs match'

# 1. FirstFailureSpec compiles with only its declarative closure.
closure="Types GenericSpec OrderInstances PolicyTypes W2Types TextSpec ManifestSpec \
BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA FirstFailureSpec"
mkdir "$work/isolated"
for m in $closure; do
  git -C "$root" show "$candidate:$src/$m.v" > "$work/isolated/$m.v"
done
(cd "$work/isolated" && for m in $closure; do
   rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
 done
 test ! -s FirstFailureSpec.log
 if ls ./*.v | grep -E 'Alg\.v$|Refl\.v$|/GateA|/GateB'; then exit 1; fi)
echo "FirstFailureSpec: compiles with only $(echo $closure | wc -w) modules, none *Alg, *Refl, GateA*, GateB*"

# 2. Candidate library and IndependentW13.v on top of it.
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cp "$here/IndependentW13.v" "$work/$src/"
cd "$work/$src"
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
rocq dep -Q . Idris FirstFailureSpec.v | grep -oE '[A-Za-z0-9_]+\.vo' | sort -u > deps.txt
if grep -E '(Alg|Refl)\.vo$|^GateA|^GateB' deps.txt; then exit 1; fi
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable|Context)([^A-Za-z0-9_]|$)' \
    IndependentW13.v FirstFailureSpec.v; then
  exit 1
fi
if grep -nE 'Require.*(Alg|Refl|GateA|GateB)' IndependentW13.v; then exit 1; fi
rocq compile -q -Q . Idris IndependentW13.v > IndependentW13.log 2>&1 ||
  { cat IndependentW13.log; exit 1; }
test "$(grep -c '^Print Assumptions' IndependentW13.v)" = 29
test "$(grep -c '^Closed under the global context$' IndependentW13.log)" = 29
rocq check -o -silent -Q . Idris Idris.IndependentW13 Idris.FirstFailureSpec \
  > check.log 2>&1 || { cat check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo "IndependentW13: 29/29 closed, rocq check -o PASS, no axioms ($(( $(date +%s) - began )) s)"
