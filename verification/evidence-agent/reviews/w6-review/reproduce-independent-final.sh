#!/usr/bin/env bash
# Independent final review of W6 (A1-r5 §12.1, §13.1(f), §13.3(b), §13.4, §13.6).
# Run from any checkout that contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w6-review/reproduce-independent-final.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW6Final.v comes from this folder. Nothing in the candidate changes.
# Part 2 applies six further mutants to copies of GateA.v and ViewSpec.v in the
# temporary directory; each must be rejected inside the named candidate proof.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" cat-file -e "$candidate^{commit}"
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cp "$here/IndependentW6Final.v" "$work/$src/"
cd "$work/$src"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

# 1. Candidate library and IndependentW6Final.v on top of it.
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable)([^A-Za-z0-9_]|$)' \
    IndependentW6Final.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW6Final.v 2>&1 | tee IndependentW6Final.log
test "$(grep -c '^Print Assumptions' IndependentW6Final.v)" = 14
test "$(grep -c '^Closed under the global context$' IndependentW6Final.log)" = 14
rocq check -o -silent -Q . Idris Idris.IndependentW6Final > check.log 2>&1 || { cat check.log; exit 1; }
grep -qxF -- '* Axioms: <none>' check.log
echo 'IndependentW6Final: 14/14 closed, rocq check PASS, no axioms'

# 2. Further mutants of the candidate definitions, rejected inside the target proof.
probe() {
  local module=$1 old=$2 new=$3 witness=$4 target=$5 dep
  shift 5
  test "$(grep -cF -- "$old" "$module.v")" = 1
  cp "$module.v" "$module.original"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$module.original" > "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  for dep in "$@"; do rocq compile -q -Q . Idris "$dep.v"; done
  if rocq compile -q -Q . Idris "$witness.v" > probe.log 2>&1; then
    echo "Escaped mutant: $module / $target"; exit 1
  fi
  if grep -q 'inconsistent assumptions' probe.log; then
    echo "Inconsistent library is not a rejection: $target"; exit 1
  fi
  local line found
  line=$(awk '/^File / { location=$0 } /^Error:/ { print location; exit }' probe.log |
    sed -n 's/^File .*line \([0-9]*\),.*/\1/p')
  found=$(awk -v l="$line" 'NR<=l && /^(Example|Lemma|Theorem) / {n=$2} END {print n}' "$witness.v")
  test "$found" = "$target" || { echo "Rejected in $found, expected $target"; exit 1; }
  mv "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  for dep in "$@"; do rocq compile -q -Q . Idris "$dep.v"; done
  rocq compile -q -Q . Idris "$witness.v"
  echo "Rejected mutant $module in $witness at line $line ($target)"
}
# Q withheld when H is not empty (A1R-15): T7.
probe GateA '| PlannedQ id d => mkItem id KQ d' \
  '| PlannedQ id d => mkItem id KQ (match env_h e with [] => d | _ => DW permission_denied end)' \
  TheoremsT7 T7
# A unit-level check reads the payload (Decision 7.2): T7.
probe GateA 'match preflight p m pi c t sk with' \
  'match (match pay u with [] => preflight p m pi c t sk | _ => Some invalid_unit end) with' \
  TheoremsT7 T7
# The deadline of T without q.vu: rejected in admitT_out, on the STAB_a path.
probe GateA '(Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q))' \
  '(Nat.min (lease pi rqT) (lease pi rqD))' StabA admitT_out
# The deadline of Q without the lease of the citation request: STAB_a_Q.
probe GateA '(leaseQ pi rq (eid e) ids)' \
  '(future_min t (iss pi + ttl pi) (chgk_times pi (eid e) ids))' StabA STAB_a_Q
# The header keeps time 0 instead of t: STAB_a.
probe GateA 'UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)' \
  'UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c 0)' StabA STAB_a
# The tail of a group drops withheld T (the pid list of the tail changes): T7_view.
probe ViewSpec '(map b (filter (refers_to (item_pid i)) items))' \
  '(map b (filter (fun j => refers_to (item_pid i) j && match item_dec j with DW _ => false | _ => true end) items))' \
  TheoremsT7 T7_view HiQSpec
echo 'IndependentW6Final: 6/6 further mutants rejected inside the target proofs'
