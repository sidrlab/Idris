#!/usr/bin/env bash
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
candidate=7872a909ecc2bc48386e81fa8ad9e794e0c9c472
base=01e179825912ef14ee047519d26e9f121e1c835e
src=verification/evidence-agent/rocq
rev=verification/evidence-agent/reviews
audit=$rev/w3-independent
test "$(git -C "$root" merge-base HEAD "$candidate")" = "$candidate"
test "$(git -C "$root" merge-base "$candidate" "$base")" = "$base"
# Review-only additions are allowed; all other paths must be untouched.
git -C "$root" diff --exit-code "$candidate" HEAD -- . ":(exclude)$audit/**" ":(exclude).github/workflows/rocq-w3-independent.yml"
git -C "$root" diff --exit-code HEAD -- . ":(exclude)$audit/**"
test "$(git -C "$root" rev-parse "$candidate:research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md")" = ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" archive "$candidate" "$src" "$rev/w1-remediation" "$rev/w2-architecture" "$rev/w2-final" | tar -x -C "$work"
cp "$root/$audit/IndependentW3.v" "$work/$src/"
cp "$work/$rev/w1-remediation/IndependentW1R5.v" "$work/$rev/w2-architecture/IndependentW2.v" "$work/$rev/w2-final/RunAnchor.v" "$work/$rev/w2-final/FinalCases.v" "$work/$src/"
cd "$work/$src"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
while IFS= read -r file; do
  case "$file" in *.v) echo "Compile $file"; rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log";; esac
done < _CoqProject
test "$(grep -c '^Closed under the global context$' AuditW3.log)" = 78
for f in IndependentW1R5 IndependentW2 RunAnchor FinalCases IndependentW3; do
  echo "Independent compile $f"
  rocq compile -q -Q . Idris "$f.v" 2>&1 | tee "$f.log"
done
test "$(grep -c '^Closed under the global context$' IndependentW3.log)" = 10
rocq check -silent -Q . Idris Idris.AuditW3 Idris.ExamplesA Idris.AuditW2 Idris.IndependentW1R5 Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases Idris.IndependentW3
echo 'INDEPENDENT CLEAN BUILD PASS: 78 candidate + 10 review assumptions, kernel check and inherited regressions.'
