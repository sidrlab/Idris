#!/usr/bin/env bash
# W8 repeat review (candidate-2): independent test of the section 1.11 closure
# check of reviews/w8/reproduce.sh. Not part of the candidate.
#   bash closure-mutations-2.sh [SHA]   (default 1589c2224d7188bd80e9b547e44ee14ceac761e0)
# Extracts the candidate at SHA into a temporary directory outside the
# repository, builds _CoqProject, cuts the closure block out of the candidate's
# own reproduce.sh (from "names() {" to the "Section 1.11:" report) and runs it:
#   1. on the pristine AUDIT.md — must pass;
#   2. with Set Printing All in Statements.v and in the printed bodies — must
#      pass (implicit arguments hide no unlisted name);
#   3. on AUDIT.md with one name removed from or added to section 1.11 — must
#      fail in the closure block itself. The comparison with AuditE0a, which
#      would fail first in the scenario, is made non-fatal here.
set -euo pipefail
sha=${1:-1589c2224d7188bd80e9b547e44ee14ceac761e0}
repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
command -v rocq >/dev/null || eval "$(opam env --switch=default --set-switch)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
git -C "$repo" archive "$sha" verification/evidence-agent | tar -x -C "$tmp"
ea=$tmp/verification/evidence-agent; w8=verification/evidence-agent/reviews/w8
build=$tmp/build; mkdir "$build"
cp "$ea"/rocq/*.v "$ea"/rocq/_CoqProject "$ea"/reviews/w8/Statements.v "$build"/
(cd "$build" && rocq makefile -f _CoqProject -o Makefile.rocq >/dev/null &&
  make -f Makefile.rocq -j"$(nproc)" > build.log 2>&1)
echo "Built $(grep -cE '^[A-Za-z0-9_]+\.v$' "$build/_CoqProject") modules of $sha"
{ echo 'set -euo pipefail'; echo 'root=$1; w8='"$w8"; echo 'cd "$2"'
  echo 'mapfile -t project < <(grep -E "^[A-Za-z0-9_]+\.v$" _CoqProject | sed "s/\.v$//")'
  awk '/^names\(\) \{/ { on = 1 } on { print } on && /^echo "Section 1.11:/ { getline; print; exit }' \
    "$ea/reviews/w8/reproduce.sh" |
    sed 's/^cmp audit.names e0a.audited$/cmp audit.names e0a.audited || echo "(AuditE0a differs: non-fatal here)"/'
} > "$tmp/closure.sh"
grep -q 'Section 1.11:' "$tmp/closure.sh"
run() { (bash "$tmp/closure.sh" "$tmp" "$build" 2>&1) | tail -n 3; return "${PIPESTATUS[0]}"; }
echo '-- 1. pristine'; run
echo '-- 2. Set Printing All'
sed 's/^Set Printing Width 100\.$/Set Printing Width 100. Set Printing All./' "$build/Statements.v" > "$build/StatementsAll.v"
sed -i -e 's/ Statements.v > statements.raw/ StatementsAll.v > statements.raw/' \
  -e 's/^cmp statements.txt .*$/echo "(no cmp under Printing All)"/' \
  -e "s/echo 'Set Printing Width 100.'/echo 'Set Printing Width 100. Set Printing All.'/" "$tmp/closure.sh"
run
sed -i -e 's/ StatementsAll.v > statements.raw/ Statements.v > statements.raw/' "$tmp/closure.sh"
audit=$tmp/$w8/AUDIT.md; cp "$audit" "$tmp/AUDIT.orig"
violate() {
  cp "$tmp/AUDIT.orig" "$audit"
  sed -i "/rocq-names: definitions/,/\/rocq-names/ $2" "$audit"
  ! cmp -s "$audit" "$tmp/AUDIT.orig" || { echo "$1: edit not applied"; exit 1; }
  if out=$(run); then echo "$1: NOT rejected"; echo "$out"; exit 1; fi
  echo "$1: rejected — $(echo "$out" | grep -v 'non-fatal' | tr '\n' ' ')"
}
echo '-- 3. violations of section 1.11'
violate 'remove ManifestSpec.K3' 's/`ManifestSpec.K3`, //'
violate 'remove Types.AnchorStatus' 's/`Types.AnchorStatus`, //'
violate 'remove BoundarySpec.BoundaryStatus' 's/`BoundarySpec.BoundaryStatus`, //'
violate 'remove GateA.gate_a' 's/`GateA.gate_a`, //'
violate 'remove PolicyAlg.leaseQ' 's/`PolicyAlg.leaseQ`, //'
violate 'remove ViewSpec.isolate_balanced_iff' 's/`ViewSpec.isolate_balanced_iff`, //'
violate 'remove OrderInstances.IdOrder' 's/, `OrderInstances.IdOrder` |/ |/'
violate 'add W2Types.Allowed' 's/`W2Types.TStA` |/`W2Types.TStA`, `W2Types.Allowed` |/'
violate 'add goal TextRefl.L2_2' 's/`TextAlg.slice` |/`TextAlg.slice`, `TextRefl.L2_2` |/'
echo 'CLOSURE CHECK REVIEW PASS'
