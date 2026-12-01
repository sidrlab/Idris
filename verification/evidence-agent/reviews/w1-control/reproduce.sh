#!/usr/bin/env bash
set -euo pipefail
root=${1:-$(pwd)}
src="$root/verification/evidence-agent/rocq"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/*.v "$src"/_CoqProject "$root/verification/evidence-agent/reviews/w1-remediation/IndependentW1R5.v" "$root/verification/evidence-agent/reviews/w1-control/Control.v" "$work"/
cd "$work"
rocq --version
if grep -nE '(^|[[:space:]])(Axiom|Axioms|Parameter|Parameters|Admitted|admit|Classical|FunctionalExtensionality|ProofIrrelevance)([[:space:].]|$)' *.v; then exit 1; fi
rocq dep -Q . Idris *.v
while IFS= read -r f; do
 case "$f" in *.v) echo "CONTROL compiling $f"; rocq compile -q -Q . Idris "$f" 2>&1 | tee "${f%.v}.log";; esac
done < _CoqProject
for f in IndependentW1R5 Control; do rocq compile -q -Q . Idris "$f.v" 2>&1 | tee "$f.log"; done
test "$(grep -h '^Closed under the global context$' *.log | wc -l)" = 53
rocq check -Q . Idris Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.IndependentW1R5 Idris.Control
echo 'CONTROL baseline PASS'
for mutant in reason chg priority; do
  mkdir "$work/$mutant"
  cp "$work"/*.v "$work"/*.vo "$work/$mutant/"
  (
    cd "$work/$mutant"
    case "$mutant" in
      reason) sed -i 's/then Deny RuleDenied/then Deny Revoked/' PolicyAlg.v;;
      chg) sed -i 's/flat_map (rule_times p q) (rules p) ++ times_for (rq_obj q) (rvo p)./flat_map (rule_times p q) (rules p)./' PolicyAlg.v;;
      priority) sed -i 's/then Deny RuleDenied/then Allow/' PolicyAlg.v;;
    esac
    ! cmp -s PolicyAlg.v "$work/PolicyAlg.v"
    rocq compile -q -Q . Idris PolicyAlg.v
    if rocq compile -q -Q . Idris PolicyRefl.v > failure.log 2>&1; then
      echo "ERROR mutant escaped: $mutant"; exit 1
    fi
    cat failure.log
    line=$(grep -oE 'line [0-9]+' failure.log | head -1 | cut -d' ' -f2)
    case "$mutant" in
      reason) start=$(grep -n '^Theorem eval_result_ref' PolicyRefl.v|cut -d: -f1); end=$(grep -n '^Corollary eval_allow_ref' PolicyRefl.v|cut -d: -f1);;
      chg) start=$(grep -n '^Lemma chg_times_ref' PolicyRefl.v|cut -d: -f1); end=$(grep -n '^Lemma chgk_times_ref' PolicyRefl.v|cut -d: -f1);;
      priority) start=$(grep -n '^Theorem L5_1' PolicyRefl.v|cut -d: -f1); end=$(grep -n '^Theorem L5_6' PolicyRefl.v|cut -d: -f1);;
    esac
    test "$line" -ge "$start" && test "$line" -lt "$end"
    echo "CONTROL rejected $mutant in expected theorem"
  )
done
