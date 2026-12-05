#!/usr/bin/env bash
# Independent final review of W7 (A1-r5 §13.5). Run from any checkout that
# contains the candidate commit and this review folder:
#   bash verification/evidence-agent/reviews/w7-review/reproduce-independent-final.sh
# Candidate sources are taken with git archive from the fixed SHA; only
# IndependentW7Final.v and IndependentW7FinalLink.v come from this folder.
# Nothing in the candidate changes: the mutated copies GateAM1.v … GateAM5.v
# are new modules in the temporary directory, GateA.v stays pristine.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=2b549c32d711cdad83f9b09984fb609d51863401
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" cat-file -e "$candidate^{commit}"
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
git -C "$root" show "$candidate:verification/evidence-agent/reviews/w7/reproduce.sh" > "$work/candidate-reproduce.sh"
cp "$here/IndependentW7Final.v" "$here/IndependentW7FinalLink.v" "$work/$src/"
cd "$work/$src"
command -v rocq >/dev/null || eval "$(opam env)"
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

# 1. Candidate library and IndependentW7Final.v on top of it.
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis|Variable)([^A-Za-z0-9_]|$)' \
    IndependentW7Final.v IndependentW7FinalLink.v; then
  exit 1
fi
rocq compile -q -Q . Idris IndependentW7Final.v > IndependentW7Final.log 2>&1 ||
  { cat IndependentW7Final.log; exit 1; }
test "$(grep -c '^Print Assumptions' IndependentW7Final.v)" = 15
test "$(grep -c '^Closed under the global context$' IndependentW7Final.log)" = 15
echo 'IndependentW7Final: 15/15 closed'

# 2. The five text mutants of the candidate script as separate modules.
# Each string must occur in the candidate script and once in GateA.v.
mutant() {
  local k=$1 old=$2 new=$3
  grep -qF -- "$old" "$work/candidate-reproduce.sh"
  test "$(grep -cF -- "$old" GateA.v)" = 1
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' GateA.v > "GateAM$k.v"
  test "$(diff GateA.v "GateAM$k.v" | grep -c '^<')" = 1
  test "$(diff GateA.v "GateAM$k.v" | grep -c '^>')" = 1
  rocq compile -q -Q . Idris "GateAM$k.v"
  echo "GateAM$k compiled"
}
oracle_only() {
  printf 'match BoundarySpec.boundary_oracle (gp_gbw p) e %s with Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk end' "$1"
}
grep -qF "printf 'match BoundarySpec.boundary_oracle (gp_gbw p) e %s with Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk end'" "$work/candidate-reproduce.sh"
grep -qF "\"boundary_failure (\$(oracle_only off)) (\$(oracle_only '(off + len)'))\"" "$work/candidate-reproduce.sh"
for s in "new='(wf_unit (gp_scheme p) (pred (gp_nmax p)) sk)'" \
    "'if negb (wf_K (gp_scheme p) (gp_gbw p) m && forallb (fun e => match att e with [] => true | _ => false end) (entries m)) then Some invalid_snapshot'" \
    "'| Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)'" \
    "'(start len : nat) (preq : option PageRequest) : option PageSt := let preq := @None PageRequest in'"; do
  grep -qF -- "$s" "$work/candidate-reproduce.sh"
done
mutant 1 '(wf_unit (gp_scheme p) (gp_nmax p) sk)' '(wf_unit (gp_scheme p) (pred (gp_nmax p)) sk)'
mutant 2 'boundary_failure (bstat (gp_gbw p) e off) (bstat (gp_gbw p) e (off + len))' \
  "boundary_failure ($(oracle_only off)) ($(oracle_only '(off + len)'))"
mutant 3 'if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot' \
  'if negb (wf_K (gp_scheme p) (gp_gbw p) m && forallb (fun e => match att e with [] => true | _ => false end) (entries m)) then Some invalid_snapshot'
mutant 4 '| Some (ps, ids) => Some (Verified f ps ids)' \
  '| Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)'
mutant 5 '(start len : nat) (preq : option PageRequest) : option PageSt :=' \
  '(start len : nat) (preq : option PageRequest) : option PageSt := let preq := @None PageRequest in'

# 3. The mutated components of GateAM1 … GateAM5 are the arguments of gate_x
# in G1 … G5 of IndependentW7Final (reflexivity), and differ from GateA.
rocq compile -q -Q . Idris IndependentW7FinalLink.v > IndependentW7FinalLink.log 2>&1 ||
  { cat IndependentW7FinalLink.log; exit 1; }
test "$(grep -c '^Closed under the global context$' IndependentW7FinalLink.log)" = 6
echo 'IndependentW7FinalLink: 6/6 closed, G1…G5 are the script mutants'
rocq check -o -silent -Q . Idris Idris.IndependentW7Final Idris.IndependentW7FinalLink \
  > check.log 2>&1 || { cat check.log; exit 1; }
grep -qxF -- '* Axioms: <none>' check.log
echo 'IndependentW7Final: rocq check PASS, no axioms; mutated statements 1–5 refuted'
