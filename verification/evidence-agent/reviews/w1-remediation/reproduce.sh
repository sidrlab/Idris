#!/usr/bin/env bash
set -euo pipefail
root=${1:-$(pwd)}
src="$root/verification/evidence-agent/rocq"
work=$(mktemp -d)
mut=$(mktemp -d)
trap 'rm -rf "$work" "$mut"' EXIT
cp "$src"/*.v "$src"/_CoqProject "$root/verification/evidence-agent/reviews/w1-remediation/IndependentW1R5.v" "$work"/
cd "$work"
rocq --version
if grep -nE '(^|[[:space:]])(Axiom|Axioms|Parameter|Parameters|Admitted|admit|Classical|FunctionalExtensionality|ProofIrrelevance)([[:space:].]|$)' *.v; then exit 1; fi
rocq dep -Q . Idris *.v
while IFS= read -r f; do
  case "$f" in *.v) printf 'REMEDIATION compiling %s\n' "$f"; rocq compile -q -Q . Idris "$f" 2>&1 | tee "${f%.v}.log";; esac
done < _CoqProject
rocq compile -q -Q . Idris IndependentW1R5.v 2>&1 | tee IndependentW1R5.log
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 IndependentW1R5:3; do
  test "$(grep -c '^Closed under the global context$' "${pair%:*}.log")" = "${pair#*:}"
done
rocq check -Q . Idris Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.IndependentW1R5
echo 'REMEDIATION baseline PASS'
cp -a "$work"/. "$mut"/
cd "$mut"
sed -i 's/then Deny RuleDenied/then Deny Revoked/' PolicyAlg.v
grep -q 'deny_matchb r q) (rules p) then Deny Revoked' PolicyAlg.v
rocq compile -q -Q . Idris PolicyAlg.v
if rocq compile -q -Q . Idris PolicyRefl.v > mutant-reason.log 2>&1; then
  echo 'ERROR: reason mutant escaped full reflection'; exit 1
fi
cat mutant-reason.log
# Require failure in the new theorem, not an unrelated compilation error.
line=$(grep -oE 'line [0-9]+' mutant-reason.log | head -1 | cut -d' ' -f2)
begin=$(grep -n '^Theorem eval_result_ref' PolicyRefl.v | cut -d: -f1)
end=$(grep -n '^Corollary eval_allow_ref' PolicyRefl.v | cut -d: -f1)
test "$line" -ge "$begin" && test "$line" -lt "$end"
echo 'REMEDIATION reason mutant: full reflection rejects'
cd "$work"
sed -i 's/flat_map (rule_times p q) (rules p) ++ times_for (rq_obj q) (rvo p)./flat_map (rule_times p q) (rules p)./' PolicyAlg.v
grep -Fq 'flat_map (rule_times p q) (rules p).' PolicyAlg.v
rocq compile -q -Q . Idris PolicyAlg.v
if rocq compile -q -Q . Idris PolicyRefl.v > mutant-chg.log 2>&1; then
  echo 'ERROR: missing object-revocation time escaped reflection'; exit 1
fi
cat mutant-chg.log
line=$(grep -oE 'line [0-9]+' mutant-chg.log | head -1 | cut -d' ' -f2)
begin=$(grep -n '^Lemma chg_times_ref' PolicyRefl.v | cut -d: -f1)
end=$(grep -n '^Lemma chgk_times_ref' PolicyRefl.v | cut -d: -f1)
test "$line" -ge "$begin" && test "$line" -lt "$end"
echo 'REMEDIATION Chg mutant: reflection rejects'
