#!/usr/bin/env bash
set -euo pipefail
root=$(realpath "${1:-.}")
candidate=5d7f13cd73c1db1ba99dd4f59d2b6066358fd704
src=verification/evidence-agent/rocq
review=verification/evidence-agent/reviews/w2-architecture
git -C "$root" merge-base --is-ancestor "$candidate" HEAD
test -z "$(git -C "$root" diff --name-only "$candidate" HEAD -- "$src" research/evidence-agent docs/architecture-v0.2/DECISION.md)"
echo "Independent review candidate $candidate; review $(git -C "$root" rev-parse HEAD)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/$src/"*.v "$root/$src/_CoqProject" "$root/$review/IndependentW2.v" "$work"/
cd "$work"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
while IFS= read -r f; do
  case "$f" in *.v) rocq compile -q -Q . Idris "$f" >"${f%.v}.log" 2>&1 || { cat "${f%.v}.log"; exit 1; } ;; esac
done < _CoqProject
rocq compile -q -Q . Idris IndependentW2.v 2>&1 | tee independent.log
test "$(grep -c '^Closed under the global context$' independent.log)" = 4
rocq check -silent -Q . Idris Idris.IndependentW2 Idris.AuditW2
echo 'INDEPENDENT BASELINE PASS'
cp GateA.v GateA.original
mutation() {
  local name=$1 expr=$2 expected=$3 start end line
  cp GateA.original GateA.v
  sed -i "$expr" GateA.v
  ! cmp -s GateA.original GateA.v
  rocq compile -q -Q . Idris GateA.v
  if rocq compile -q -Q . Idris IndependentW2.v >"$name.log" 2>&1; then
    echo "MUTANT ESCAPED: $name"; exit 1
  fi
  cat "$name.log"
  start=$(grep -n "^Example $expected " IndependentW2.v | cut -d: -f1)
  end=$(awk -v n="$start" 'NR>n && /^Example / { print NR; exit }' IndependentW2.v)
  line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' "$name.log" | head -1)
  test "$line" -ge "$start" && test "$line" -lt "$end"
  echo "MUTANT REJECTED: $name at $expected"
}
mutation omit_anchor_lease 's/| Some p => used m pi t rv (requested_fac p) start len/| Some p => []/' independent_fallback_lease
mutation bypass_display 's/permission_reason (eval pi rqD)/permission_reason Allow/' independent_no_display
echo 'INDEPENDENT W2 REVIEW TEST PASS'
