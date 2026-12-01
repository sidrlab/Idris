#!/usr/bin/env bash
set -euo pipefail
root=${1:-$(pwd)}
src="$root/verification/evidence-agent/rocq"
review="$root/verification/evidence-agent/reviews/w1"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/*.v "$src"/_CoqProject "$review"/IndependentW1.v "$work"/
cd "$work"
rocq --version
if grep -nE '(^|[[:space:]])(Axiom|Axioms|Parameter|Parameters|Admitted|admit|Classical|FunctionalExtensionality|ProofIrrelevance)([[:space:].]|$)' *.v; then exit 1; fi
rocq dep -Q . Idris *.v
while IFS= read -r f; do
  case "$f" in *.v) printf 'REVIEW compiling %s\n' "$f"; rocq compile -q -Q . Idris "$f" 2>&1 | tee "${f%.v}.log";; esac
done < _CoqProject
rocq compile -q -Q . Idris IndependentW1.v 2>&1 | tee IndependentW1.log
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:6 IndependentW1:2; do
  test "$(grep -c '^Closed under the global context$' "${pair%:*}.log")" = "${pair#*:}"
done
rocq check -Q . Idris Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.IndependentW1
echo 'REVIEW baseline and independent tests PASS'
# Mutants use an isolated temporary copy; no source-tree edits.
mut=$(mktemp -d)
trap 'rm -rf "$work" "$mut"' EXIT
cp -a "$work"/. "$mut"/
cd "$mut"
sed -i 's/then Deny RuleDenied/then Deny Revoked/' PolicyAlg.v
grep -q 'deny_matchb r q) (rules p) then Deny Revoked' PolicyAlg.v
rocq compile -q -Q . Idris PolicyAlg.v
rocq compile -q -Q . Idris PolicyRefl.v
if rocq compile -q -Q . Idris IndependentW1.v > mutant-reason.log 2>&1; then
  echo 'ERROR: reason mutant escaped independent tests'; exit 1
fi
cat mutant-reason.log
grep -q 'Unable to unify' mutant-reason.log
echo 'REVIEW reason mutant: reflection survives; independent test rejects'
cd "$work"
sed -i 's/flat_map (rule_times p q) (rules p) ++ times_for (rq_obj q) (rvo p)./flat_map (rule_times p q) (rules p)./' PolicyAlg.v
grep -Fq 'flat_map (rule_times p q) (rules p).' PolicyAlg.v
rocq compile -q -Q . Idris PolicyAlg.v
if rocq compile -q -Q . Idris PolicyRefl.v > mutant-chg.log 2>&1; then
  echo 'ERROR: missing object-revocation time escaped reflection'; exit 1
fi
cat mutant-chg.log
echo 'REVIEW Chg mutant: reflection rejects'
