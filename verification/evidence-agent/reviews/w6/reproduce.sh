#!/usr/bin/env bash
# W6 clean reproduction (hiQ, A1-r5 §12.1; shape, Lemma 13.4.1, T7 and T7-view,
# §13.4; STAB_a, §13.6; the full T1′, §13.1(f), and T5(b), §13.3). Run on an exact
# revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w6/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a
# temporary directory, so the working tree of the caller is never read.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=80198977b072ba00effa975a5b3cc199d8d71ed9   # W6 authorization (DECISION §18)
src=verification/evidence-agent/rocq
reviews=verification/evidence-agent/reviews
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" log -1 --format='W6 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
echo "Changes since the W6 base:"
git -C "$root" diff --stat "$base" HEAD

# Frozen specifications.
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' 'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
# Accepted proofs of W0–W5 at their accepted SHAs; at the W6 base also every
# accepted review file, reviews/w5-review/* included (added after the W5
# candidate tag). Each baseline must exist and give its known nonzero count
# (W4-R-04).
check_blobs() {
  local baseline=$1 pattern=$2 expected=$3 n=0 header path
  git -C "$root" cat-file -e "$baseline^{commit}"
  while IFS=$'\t' read -r header path; do
    if [[ "$path" =~ $pattern ]]; then
      test "$(git hash-object --no-filters "$root/$path")" = "${header##* }" ||
        { echo "Changed accepted file $path (baseline $baseline)"; exit 1; }
      n=$((n+1))
    fi
  done < <(git -C "$root" ls-tree -r "$baseline" verification/evidence-agent)
  test "$n" -gt 0
  test "$n" = "$expected" || { echo "Expected $expected accepted blobs at $baseline, found $n"; exit 1; }
  echo "Verified $n accepted blobs at $baseline"
}
for row in 7550847ab4341efd8b2a69c15acb567bc766a079:18 728d45831f35dae51e6232565ab7f8a16fd1baa3:31 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704:49 7872a909ecc2bc48386e81fa8ad9e794e0c9c472:59 0652fdb6a5b1f6a56be6b77f13688a81a0237d61:64 798199e37966dcab75013a296ed066f0f2599f58:72; do
  check_blobs "${row%:*}" '\.v$' "${row#*:}"
done
check_blobs "$base" "(\\.v\$|^$reviews/)" 120
# The W6 definitions review (FINDINGS-definitions.md and the reviewer files).
check_blobs 1955ce82e731a9dc2543cd1d8328c1fbe6a75d0f "^$reviews/w6-review/" 4
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -

cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cp "$root/$reviews/w1-remediation/IndependentW1R5.v" "$root/$reviews/w2-architecture/IndependentW2.v" \
  "$root/$reviews/w2-final/RunAnchor.v" "$root/$reviews/w2-final/FinalCases.v" \
  "$root/$reviews/w3-independent/IndependentW3.v" "$root/$reviews/w4-review/IndependentW4.v" \
  "$root/$reviews/w5-review/IndependentW5.v" "$root/$reviews/w5-review/IndependentW5Final.v" \
  "$root/$reviews/w6-review/IndependentW6.v" "$work/"
cd "$work"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
# Assumption keywords, also after attributes and Local/Global (W4-R-02);
# Variable, Hypothesis and Context only inside a section. rocq check -o below
# also lists every axiom of the checked libraries, used or not.
if grep -nE '^[[:space:]]*(#\[[^]]*\][[:space:]]*)*((Local|Global|Polymorphic|Monomorphic|Private|Program)[[:space:]]+)*(Axioms?|Parameters?|Conjectures?|Admitted|admit|Declare ML Module|Unset (Guard|Universe|Positivity) Checking)([[:space:].]|$)' *.v; then
  exit 1
fi
if grep -nE '(^|[^A-Za-z0-9_])(admit|Admitted)([^A-Za-z0-9_]|$)' *.v; then
  exit 1
fi
for file in *.v; do
  awk -v file="$file" '
    /^[[:space:]]*Section[[:space:]]/ { depth++ }
    /^[[:space:]]*End[[:space:]]/ { if (depth > 0) depth-- }
    depth == 0 && /^[[:space:]]*(#\[[^]]*\][[:space:]]*)*((Local|Global|Polymorphic|Monomorphic)[[:space:]]+)*(Variables?|Hypothes(is|es)|Context)([[:space:]]|$)/ {
      print file ":" NR ": declaration outside a section: " $0; bad = 1
    }
    END { exit bad }' "$file"
done
if grep -nE 'Require.*(Classical|FunctionalExtensionality|ProofIrrelevance)' *.v; then
  exit 1
fi
rocq dep -Q . Idris *.v > dependencies.log
# W3 guard, unchanged: the declarative layer stays independent of Alg/Refl/GateA.
# It covers every *Spec module, ViewSpec included.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, origin, d) {
  if (n ~ /(Alg|Refl)$/ || n == "GateA" || n == "GateASound" || n == "GateANegative") {
    print "Forbidden dependency",origin,n > "/dev/stderr"; exit 1
  }
  if (origin == "AdmissibleA" && !allowed[n]) {
    print "Non-whitelisted dependency",origin,n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("AdmissibleA Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec OrderInstances", a, " ")
  for (i in a) allowed[a[i]]=1
  if (!nodes["AdmissibleA"]) exit 1
  for (n in nodes) if (n ~ /Spec$/ || n == "W2Types" || n == "AdmissibleA") {
    for (k in seen) delete seen[k]; walk(n,n)
  }
  print "W3 transitive dependency guard passed"
}' dependencies.log
# W4 guard, unchanged: T1′ is derived from Admissible_a, not from the gate algorithm.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, d) {
  if (n ~ /^(GateA|GateARefl|GateASound|GateANegative|AdmissibleAUnique|W3GateCases|Examples.*|Audit.*)$/) {
    print "Forbidden dependency T1Admissible",n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d)
}
END {
  if (!nodes["T1Admissible"] || !edges["T1Admissible","AdmissibleA"]) exit 1
  walk("T1Admissible")
  print "W4 dependency guard passed: T1Admissible does not reach the gate algorithm"
}' dependencies.log
# W5 guards. The §12.2 definitions reach only the listed declarative modules;
# the view clauses (T5View) reach neither Admissible_a nor any algorithm; T5 is
# derived from Admissible_a (T5Admissible), not from the gate algorithm.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, origin, d) {
  if (origin == "ViewSpec" && !spec[n]) {
    print "Non-whitelisted dependency ViewSpec",n > "/dev/stderr"; exit 1
  }
  if (origin == "T5View" && !(spec[n] || n == "T5View")) {
    print "Non-whitelisted dependency T5View",n > "/dev/stderr"; exit 1
  }
  if (origin == "T5Admissible" &&
      n ~ /^(GateA|GateARefl|GateASound|GateANegative|AdmissibleAUnique|W3GateCases|TheoremsA|TheoremsT5|Examples.*|Audit.*)$/) {
    print "Forbidden dependency T5Admissible",n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("ViewSpec Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec InputSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["T5View","ViewSpec"] || !edges["T5Admissible","AdmissibleA"] ||
      !edges["T5Admissible","T5View"] || !edges["TheoremsT5","T5Admissible"]) exit 1
  split("ViewSpec T5View T5Admissible", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W5 dependency guards passed: ViewSpec and T5View declarative, T5Admissible without the gate algorithm"
}' dependencies.log

# W6 guards. The §12.1 and §13.4 definitions reach only the listed declarative
# modules. T7, Lemma 13.4.1 and T7-view (TheoremsT7) and STAB_a (StabA) are
# derived from the gate algorithm and accepted lemmas without T4, Admissible_a
# and the W4/W5 theorem modules; in particular STAB_a does not reach the full
# T1′ (TheoremsW6), which is derived from it (PROOF_PLAN §3). The full T1′ is
# derived from TheoremsA.T1' and STAB_a.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, origin, d) {
  if (origin == "HiQSpec" && !spec[n]) {
    print "Non-whitelisted dependency HiQSpec",n > "/dev/stderr"; exit 1
  }
  if ((origin == "StabA" || origin == "TheoremsT7") &&
      n ~ /^(TheoremsW6|GateARefl|GateASound|GateANegative|AdmissibleA|AdmissibleAUnique|W3GateCases|T1Admissible|TheoremsA|T5View|T5Admissible|TheoremsT5|Examples.*|Audit.*)$/) {
    print "Forbidden dependency",origin,n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("HiQSpec ViewSpec Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec InputSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["TheoremsT7","GateA"] || !edges["TheoremsT7","HiQSpec"] || !edges["StabA","GateA"] ||
      !edges["TheoremsW6","StabA"] || !edges["TheoremsW6","TheoremsA"]) exit 1
  split("HiQSpec TheoremsT7 StabA", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W6 dependency guards passed: HiQSpec declarative; TheoremsT7 and StabA without T4, Admissible_a and the full T1′"
}' dependencies.log

while IFS= read -r file; do
  case "$file" in
    *.v)
      echo "Compiling $file"
      rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log";;
  esac
done < _CoqProject
# IndependentW5Final.v is the regression of the W5 final review (W5-R-01),
# IndependentW6.v that of the W6 definitions review.
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v IndependentW3.v IndependentW4.v \
    IndependentW5.v IndependentW5Final.v IndependentW6.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 AuditW3:78 AuditW4:54 AuditW5:73 \
    IndependentW1R5:3 IndependentW2:4 IndependentW3:10 IndependentW4:11 IndependentW5:7 \
    IndependentW5Final:11 IndependentW6:14; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}" ||
    { echo "Unexpected assumption count in $module"; exit 1; }
done
echo 'Inherited assumption audits W0–W5 and review regressions: expected counts'
# Every lemma, theorem and example of the W6 modules is audited, together with
# the §12.1 and §13.4 functions, and nothing else.
{ grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" HiQSpec.v TheoremsT7.v StabA.v \
    TheoremsW6.v ExamplesW6.v | awk '{print $2}'
  printf '%s\n' hi_item hiQ pid_of shape; } | sort > w6.declared
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW6.v | sort > w6.audited
cmp w6.declared w6.audited
for name in L13_4_1 T7 T7_view STAB_a STAB_a_Q STAB_a_T f_interval "T1'_full" T5_b_full_gate \
    T5_full shape_iff_T5View T7_fixed_O_admits_withhold_by_response \
    T7_admits_quote_reading_neighbor stab_for_withheld_refuted; do
  grep -qx -- "$name" w6.audited
done
expected=$(wc -l < w6.audited)
actual=$(grep -c '^Closed under the global context$' AuditW6.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W6 assumption audit: %s/%s closed\n' "$actual" "$expected"
# T7-view is stated with the §13.4 shape of HiQSpec, not T5View.shape (W6-D-01).
grep -qF 'HiQSpec.shape (view (gate_a p (mkEnv M Pi H1 O1 c t) u1)) =' TheoremsT7.v
grep -qx 'Constant Idris.HiQSpec.shape' AuditW6.log
roots="Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.AuditW2 Idris.AuditW3
  Idris.AuditW4 Idris.AuditW5 Idris.AuditW6 Idris.ExamplesA Idris.ExamplesW3 Idris.W3GateCases
  Idris.ExamplesW4 Idris.TheoremsA Idris.ExamplesW5 Idris.TheoremsT5 Idris.ExamplesW6
  Idris.TheoremsT7 Idris.StabA Idris.TheoremsW6 Idris.IndependentW1R5
  Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases Idris.IndependentW3 Idris.IndependentW4
  Idris.IndependentW5 Idris.IndependentW5Final Idris.IndependentW6"
# shellcheck disable=SC2086
rocq check -o -silent -Q . Idris $roots > check.log 2>&1 || { cat check.log; exit 1; }
sed -n '/^CONTEXT SUMMARY/,$p' check.log
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log || { echo "rocq check: $item not empty"; exit 1; }
done
echo 'rocq check: PASS, no axioms in the checked libraries'

# Mutation tests run after the pristine build. A definition mutant changes one
# line of HiQSpec, ViewSpec or GateA; it must compile, the listed intermediate
# modules must still compile, and the witness must then fail inside the target
# proof. A statement mutant changes STAB_a in StabA itself. The last argument
# names the example of ExamplesW6 that refutes the mutated statement, so each
# rejection is semantic (W3-I-04); it must be audited closed above.
reject_mutant() {
  local module=$1 old=$2 new=$3 witness=$4 target=$5 refutation=$6
  shift 6
  grep -qx -- "$refutation" w6.audited || { echo "No refutation $refutation"; exit 1; }
  test "$(grep -cF -- "$old" "$module.v")" = 1
  cp "$module.v" "$module.original"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$module.original" > "$module.v"
  if cmp -s "$module.original" "$module.v"; then echo "Mutant changes nothing: $target"; exit 1; fi
  if [[ "$module" != "$witness" ]]; then
    rocq compile -q -Q . Idris "$module.v"
  fi
  local dep
  for dep in "$@"; do rocq compile -q -Q . Idris "$dep.v"; done
  if rocq compile -q -Q . Idris "$witness.v" > mutant.log 2>&1; then
    echo "Escaped mutant: $module / $target"; exit 1
  fi
  cat mutant.log
  if grep -q 'inconsistent assumptions' mutant.log; then
    echo "Inconsistent library is not a rejection: $target"; exit 1
  fi
  local line begin end
  line=$(awk '/^File / { location=$0 } /^Error:/ { print location; exit }' mutant.log |
    sed -n 's/^File .*line \([0-9]*\),.*/\1/p')
  test "$(grep -cE "^(Example|Lemma|Theorem) $target([ :]|$)" "$witness.v")" = 1
  begin=$(grep -nE "^(Example|Lemma|Theorem) $target([ :]|$)" "$witness.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition) / {print NR; exit}' "$witness.v")
  end=${end:-$(($(wc -l < "$witness.v")+1))}
  test -n "$line"; test "$line" -ge "$begin"; test "$line" -lt "$end"
  mv "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  for dep in "$@"; do rocq compile -q -Q . Idris "$dep.v"; done
  echo "Rejected mutant $module at $target, refuted by $refutation"
}

# §12.1: hi does not erase the decision of T.
reject_mutant HiQSpec '| mkItem pid (KT qr) _ => mkHiItem pid (KT qr) None' '| mkItem pid (KT qr) d => mkHiItem pid (KT qr) (Some d)' TheoremsT7 T7 mutant_projection_keeps_T_refuted
# A1-F05: gate_a withholds Q by the content of a response in O. T7 with one
# fixed O lets it through (T7_fixed_O_admits_withhold_by_response).
reject_mutant GateA '| PlannedQ id d => mkItem id KQ d' '| PlannedQ id d => mkItem id KQ (if existsb (fun r => match rec_resp r with [] => false | _ => true end) (env_o e) then DW permission_denied else d)' TheoremsT7 T7 mutant_withhold_by_response_refuted
# The decision of Q depends on the payload.
reject_mutant GateA '| PlannedQ id d => mkItem id KQ d' '| PlannedQ id d => mkItem id KQ (match payload with [] => d | _ => DW malformed_payload end)' TheoremsT7 T7 mutant_quote_reads_payload_refuted
# Lemma 13.4.1: the decision of Q depends on another element of the unit; T7
# still holds for it (T7_admits_quote_reading_neighbor).
reject_mutant GateA '| PlannedQ id d => mkItem id KQ d' '| PlannedQ id d => mkItem id KQ (match qs with (_, DW w) :: _ => DW w | _ => d end)' TheoremsT7 L13_4_1 mutant_quote_reads_neighbor_refuted
# T7-view: the tail of a group follows the decision of T, not the kind.
reject_mutant ViewSpec '(map b (filter (refers_to (item_pid i)) items))' '(map b (filter (fun j => refers_to (item_pid i) j && match item_dec j with DT _ => true | _ => false end) items))' TheoremsT7 T7_view mutant_tail_by_decision_refuted HiQSpec
# STAB_a, Q: leaseQ without the revocations of the Anchor in as.
reject_mutant GateA '(leaseQ pi rq (eid e) ids)' '(future_min t (lease pi rq) (times_for (eid e) (rve pi)))' StabA STAB_a_Q mutant_lease_without_anchor_revocation_refuted
# STAB_a, Q: leaseQ without the revocation of the entry.
reject_mutant GateA '(leaseQ pi rq (eid e) ids)' '(future_min t (lease pi rq) (flat_map (fun a => times_for a (rva pi)) ids))' StabA STAB_a_Q mutant_lease_without_entry_revocation_refuted
# STAB_a, T: the deadline of T without vD, min vT q.vu.
reject_mutant GateA '(Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q))' '(Nat.min (lease pi rqT) (q_vu q))' StabA STAB_a_T mutant_trans_lease_without_display_refuted
# STAB_a on the closed interval t ≤ t′ ≤ vu.
reject_mutant StabA "forall t', t <= t' < vu ->" "forall t', t <= t' <= vu ->" StabA STAB_a mutant_stab_closed_interval_refuted
# The gate-level forms of the deadline mutants are refuted as well.
for name in mutant_lease_without_anchor_revocation_gate_refuted \
    mutant_lease_without_entry_revocation_gate_refuted mutant_trans_lease_without_display_gate_refuted; do
  grep -qx -- "$name" w6.audited
done

# The pristine sources are restored and still form a consistent library.
for file in HiQSpec.v ViewSpec.v GateA.v StabA.v TheoremsT7.v; do cmp "$file" "$root/$src/$file"; done
for file in HiQSpec.v TheoremsT7.v StabA.v TheoremsW6.v ExamplesW6.v AuditW6.v; do
  rocq compile -q -Q . Idris "$file" > "restored-${file%.v}.log" 2>&1 ||
    { cat "restored-${file%.v}.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' restored-AuditW6.log)" = "$expected"
rocq check -silent -Q . Idris Idris.AuditW6 Idris.TheoremsW6 Idris.ExamplesW6 Idris.AuditW5 Idris.AuditW4
echo 'Restored W6 library: compiled, audited and checked'
echo 'W6 MACHINE PASS (machine criteria only; semantic acceptance separate)'
