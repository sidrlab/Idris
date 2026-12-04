#!/usr/bin/env bash
# Independent W4 review (T1′, A1-r5 §13.1). Run on the exact review commit:
#   verification/evidence-agent/tools/reproduce-at.sh <review SHA> \
#     verification/evidence-agent/reviews/w4-review/reproduce-independent.sh
# Sources of the candidate are taken with git archive from its fixed SHA; only
# IndependentW4.v comes from the review commit. Nothing in the candidate changes.
#  1. IndependentW4.v on top of the candidate library: closed, rocq check.
#  2. Extra mutants beyond the candidate's twelve: expected outcome for each.
#  3. Self-tests of the candidate harness: reject_mutant must fail on a wrong
#     target and on an escaped mutant; reproduce.sh must fail fast on a changed
#     accepted file, a plain Axiom, a forbidden import and a changed frozen spec.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
candidate=0652fdb6a5b1f6a56be6b77f13688a81a0237d61
src=verification/evidence-agent/rocq
rev=verification/evidence-agent/reviews
audit=$rev/w4-review
test "$(git -C "$root" merge-base HEAD "$candidate")" = "$candidate"
# Review-only additions: every other path equals the candidate.
git -C "$root" diff --exit-code "$candidate" HEAD -- . ":(exclude)$audit/**"
test "$(git -C "$root" rev-parse "$candidate:research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md")" = ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" archive "$candidate" "$src" "$rev/w4/reproduce.sh" | tar -x -C "$work"
cp "$root/$audit/IndependentW4.v" "$work/$src/"
lib=$work/$src
cd "$lib"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

# 1. Candidate library and the independent module.
while IFS= read -r file; do
  case "$file" in *.v) rocq compile -q -Q . Idris "$file" > "${file%.v}.log" 2>&1 ||
    { cat "${file%.v}.log"; exit 1; };; esac
done < _CoqProject
echo "Candidate library compiled: $(grep -c '\.v$' _CoqProject) modules"
test "$(grep -c '^Closed under the global context$' AuditW4.log)" = 54
rocq compile -q -Q . Idris IndependentW4.v 2>&1 | tee IndependentW4.log
test "$(grep -c '^Print Assumptions' IndependentW4.v)" = 11
test "$(grep -c '^Closed under the global context$' IndependentW4.log)" = 11
rocq check -silent -Q . Idris Idris.IndependentW4 Idris.AuditW4
echo 'IndependentW4: 11/11 closed, rocq check PASS'

# 2. Extra mutants. probe <id> <module> <old> <new> <expected>, where expected is
# the declaration of T1Admissible.v holding the first error, or ESCAPED.
decl_at() {
  awk -v L="$2" 'NR<=L && /^(Lemma|Theorem|Example|Definition|Corollary) / {n=$2} END {print n}' "$1"
}
probe() {
  local id=$1 module=$2 old=$3 new=$4 expected=$5 outcome line
  test "$(grep -cF -- "$old" "$module.v")" = 1 || { echo "$id: pattern not unique"; exit 1; }
  cp "$module.v" "$module.pristine"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print }' "$module.pristine" > "$module.v"
  if cmp -s "$module.pristine" "$module.v"; then echo "$id: no change"; exit 1; fi
  if [[ $module == AdmissibleA ]]; then
    rocq compile -q -Q . Idris AdmissibleA.v || { echo "$id: mutant does not compile"; exit 1; }
  fi
  if rocq compile -q -Q . Idris T1Admissible.v > probe.log 2>&1; then
    outcome=ESCAPED
  else
    if grep -q 'inconsistent assumptions' probe.log; then echo "$id: inconsistent library"; exit 1; fi
    line=$(awk '/^File / {loc=$0} /^Error:/ {print loc; exit}' probe.log |
      sed -n 's/^File .*line \([0-9]*\),.*/\1/p')
    outcome=$(decl_at T1Admissible.v "$line")
  fi
  mv "$module.pristine" "$module.v"
  if [[ $module == AdmissibleA ]]; then rocq compile -q -Q . Idris AdmissibleA.v; fi
  rocq compile -q -Q . Idris T1Admissible.v
  echo "Mutant $id: expected $expected, got $outcome"
  test "$outcome" = "$expected"
}
probe X01 AdmissibleA 'In e (entries m) /\ eid e = ev /\' 'In e (entries m) /\ True /\' T1_a_of_AQ1
probe X02 AdmissibleA 'length y = off /\ length (q_txt q) = len.' 'length y = off /\ True.' T1_c_of_AQ
probe X03 AdmissibleA 'q_off q = off /\ q_len q = len /\' 'q_off q = off /\ True /\' T1_d_of_AQ
probe X04 AdmissibleA 'q_rev q = erev e /\ q_obj q' 'True /\ q_obj q' T1_d_of_AQ
probe X05 AdmissibleA 'q_ppid q = policy_id pi.' 'True.' T1_d_of_AQ
probe X06 AdmissibleA 'h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))' 'h = mkHeader (h_uid h) (gp_kid p (env_m e)) (policy_id (env_policy e))' T1_admissible
probe X07 AdmissibleA 'WF_K (gp_scheme p) (gp_gbw p) m /\' 'True /\' T1_admissible
probe X08 AdmissibleA 'WF_Policy (gp_scheme p) pi /\ Fresh pi t /\' 'WF_Policy (gp_scheme p) pi /\ True /\' T1_admissible
probe X09 AdmissibleA '| None => pg = NoClaim' '| None => True' T1_g_of_AQ8
probe X10 AdmissibleA '(exists ps ids, pg = Verified f ps ids /\ C /\' '(exists f0 ps ids, pg = Verified f0 ps ids /\ C /\' T1_g_of_AQ8
probe X11 AdmissibleA 'PagesRel m pi t rv f s n ps /\' 'True /\' T1_g_of_AQ8
probe X12 AdmissibleA 'CanonSet AnchorLt ids (UsedSet m pi t rv f s n)) \/' 'True) \/' T1_g_of_AQ8
probe X13 T1Admissible '  q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->' '  q_len q1 = q_len q2 ->' T1_h_admissible
probe X14 T1Admissible 'q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->' 'q_rev q1 = q_rev q2 -> q_len q1 = q_len q2 ->' "T1_h'_admissible"
# X15 drops one t from the page clause of (h). The proof script breaks, but the
# mutated statement stays true: IndependentW4.independent_h_pages_any_t (W4-R-03).
probe X15 T1Admissible '  (env_policy env1 = env_policy env2 -> env_t env1 = env_t env2 ->' '  (env_policy env1 = env_policy env2 ->' T1_h_admissible
# X16: AQ5 (c.sel) is not a clause of §13.1; T1′ does not use it.
probe X16 AdmissibleA 'c_sel c = None \/ c_sel c = Some (erev e).' 'True.' ESCAPED
echo 'Extra mutants: outcomes as expected'

# 3a. The candidate reject_mutant must fail on a wrong target and on an escape.
sed -n '/^reject_mutant() {$/,/^}$/p' "$work/$rev/w4/reproduce.sh" > harness.sh
test "$(grep -c . harness.sh)" -gt 20
self_test() {
  local name=$1; shift
  cp AdmissibleA.v AdmissibleA.keep; cp T1Admissible.v T1Admissible.keep
  local status=0
  # A separate bash process, so that errexit inside the harness is not suppressed.
  bash -euo pipefail -c 'source ./harness.sh; reject_mutant "$@"' self "$@" > self.log 2>&1 ||
    status=$?
  test "$status" -ne 0 || { echo "Harness self-test $name: candidate harness accepted a bad mutant"; exit 1; }
  mv AdmissibleA.keep AdmissibleA.v; mv T1Admissible.keep T1Admissible.v
  rm -f AdmissibleA.original T1Admissible.original
  rocq compile -q -Q . Idris AdmissibleA.v
  rocq compile -q -Q . Idris T1Admissible.v
  echo "Harness self-test $name: rejected as it should be"
}
self_test wrong-target AdmissibleA '/\ ~ RevE pi ev t.' '/\ True.' T1Admissible T1_c_of_AQ
# The first error lies in T1_a_of_AQ1 (lines 80–86), before T1_c_of_AQ: only the
# location check can have stopped the harness.
grep -q 'File "./T1Admissible.v", line 85,' self.log
if grep -qE 'Escaped mutant|Rejected mutant|inconsistent assumptions' self.log; then
  echo 'Harness self-test wrong-target: unexpected reason'; exit 1
fi
self_test escaped AdmissibleA 'c_sel c = None \/ c_sel c = Some (erev e).' 'True.' T1Admissible T1_a_of_AQ1
grep -q 'Escaped mutant' self.log

# 3b. reproduce.sh must stop before compilation on each violation.
clone=$work/clone
git clone -q "$root" "$clone"
negative() {
  local name=$1 file=$2 text=$3 pattern=$4 status=0
  git -C "$clone" checkout -q -f --detach "$candidate"
  git -C "$clone" clean -fdq
  printf '%s\n' "$text" >> "$clone/$file"
  timeout 300 bash "$clone/$rev/w4/reproduce.sh" "$clone" > "$work/negative.log" 2>&1 || status=$?
  test "$status" -ne 0 || { echo "Negative test $name: script passed"; exit 1; }
  test "$status" -ne 124 || { echo "Negative test $name: script did not stop early"; exit 1; }
  if [[ -n $pattern ]]; then grep -qE -- "$pattern" "$work/negative.log"; fi
  echo "Negative test $name: reproduce.sh failed with status $status"
}
negative accepted-file "$src/AdmissibleA.v" '(* review *)' 'Changed accepted file .*AdmissibleA\.v'
negative plain-axiom "$src/T1Admissible.v" 'Axiom w4_review_cheat : False.' 'Axiom w4_review_cheat'
negative forbidden-import "$src/T1Admissible.v" 'From Idris Require Import GateA.' 'Forbidden dependency T1Admissible'
negative frozen-spec research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ' ' ''
grep -q 'Frozen research/evidence-agent/A1_SPECIFICATION.md' "$work/negative.log"
if grep -q 'Frozen research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md' "$work/negative.log"; then
  echo 'Negative test frozen-spec: R5 blob accepted'; exit 1
fi

# Restored library still checks.
for f in AdmissibleA.v T1Admissible.v; do
  cmp "$f" <(git -C "$root" show "$candidate:$src/$f")
done
for f in TheoremsA.v ExamplesW4.v AuditW4.v IndependentW4.v; do
  rocq compile -q -Q . Idris "$f" > "restored-${f%.v}.log" 2>&1 || { cat "restored-${f%.v}.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' restored-AuditW4.log)" = 54
test "$(grep -c '^Closed under the global context$' restored-IndependentW4.log)" = 11
rocq check -silent -Q . Idris Idris.AuditW4 Idris.IndependentW4
echo 'INDEPENDENT W4 REVIEW PASS: 11 closed review results, 16 extra mutants as expected, harness and script self-tests'
