#!/usr/bin/env bash
# W5 clean reproduction (view, A1-r5 §12.2; T5, §13.3). Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w5/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a
# temporary directory, so the working tree of the caller is never read.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=176dab269868b67bfda7e508362e99f6b043256b   # W5 authorization (DECISION §16)
src=verification/evidence-agent/rocq
reviews=verification/evidence-agent/reviews
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" log -1 --format='W5 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
echo "Changes since the W5 base:"
git -C "$root" diff --stat "$base" HEAD

# Frozen specifications.
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' 'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
# Accepted proofs of W0–W4 at their accepted SHAs; at the W5 base also every
# accepted review file, reviews/w4-review/* included. Each baseline must exist
# and give its known nonzero count (W4-R-04).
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
for row in 7550847ab4341efd8b2a69c15acb567bc766a079:18 728d45831f35dae51e6232565ab7f8a16fd1baa3:31 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704:49 7872a909ecc2bc48386e81fa8ad9e794e0c9c472:59 0652fdb6a5b1f6a56be6b77f13688a81a0237d61:64; do
  check_blobs "${row%:*}" '\.v$' "${row#*:}"
done
check_blobs "$base" "(\\.v\$|^$reviews/)" 106
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -

cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cp "$root/$reviews/w1-remediation/IndependentW1R5.v" "$root/$reviews/w2-architecture/IndependentW2.v" \
  "$root/$reviews/w2-final/RunAnchor.v" "$root/$reviews/w2-final/FinalCases.v" \
  "$root/$reviews/w3-independent/IndependentW3.v" "$root/$reviews/w4-review/IndependentW4.v" \
  "$root/$reviews/w5-review/IndependentW5.v" "$work/"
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

while IFS= read -r file; do
  case "$file" in
    *.v)
      echo "Compiling $file"
      rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log";;
  esac
done < _CoqProject
# IndependentW5.v is the regression of the W5 definitions review.
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v IndependentW3.v IndependentW4.v \
    IndependentW5.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 AuditW3:78 AuditW4:54 IndependentW1R5:3 IndependentW2:4 IndependentW3:10 IndependentW4:11 IndependentW5:7; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}"
done
echo 'Inherited assumption audits W0–W4 and review regressions: expected counts'
# Every lemma, theorem and example of the W5 modules is audited, together with
# the §12.2 functions and the decision of inl, and nothing else.
{ grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" ViewSpec.v T5View.v T5Admissible.v \
    TheoremsT5.v ExamplesW5.v | awk '{print $2}'
  printf '%s\n' inline_safe_dec inl_of blk view flat view_t; } | sort > w5.declared
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW5.v | sort > w5.audited
cmp w5.declared w5.audited
for name in T5 T5_admissible T5_f_list T5_f0_list T5_f1_list T5_f2_list T5_f3_list \
    T5_f4_list T5_f5_list T5_f6_list T5_c_of_AT T5_d_of_AT T5_e_of_AT inl_of_spec \
    inl_of_inline_safeb; do
  grep -qx -- "$name" w5.audited
done
expected=$(wc -l < w5.audited)
actual=$(grep -c '^Closed under the global context$' AuditW5.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W5 assumption audit: %s/%s closed\n' "$actual" "$expected"
roots="Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.AuditW2 Idris.AuditW3
  Idris.AuditW4 Idris.AuditW5 Idris.ExamplesA Idris.ExamplesW3 Idris.W3GateCases
  Idris.ExamplesW4 Idris.TheoremsA Idris.ExamplesW5 Idris.TheoremsT5 Idris.IndependentW1R5
  Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases Idris.IndependentW3 Idris.IndependentW4
  Idris.IndependentW5"
# shellcheck disable=SC2086
rocq check -o -silent -Q . Idris $roots > check.log 2>&1 || { cat check.log; exit 1; }
sed -n '/^CONTEXT SUMMARY/,$p' check.log
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log || { echo "rocq check: $item not empty"; exit 1; }
done
echo 'rocq check: PASS, no axioms in the checked libraries'

# Mutation tests run after the pristine build. A definition mutant changes one
# line of ViewSpec or AdmissibleA; it must compile, the listed intermediate
# modules must still compile, and the witness must then fail inside the target
# proof. A statement mutant drops a premise of T5_f0_list in T5View itself.
# ExamplesW5 refutes every mutated statement (mutant_*_refuted), so each
# rejection is semantic (W3-I-04).
reject_mutant() {
  local module=$1 old=$2 new=$3 witness=$4 target=$5
  shift 5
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
  echo "Rejected mutant $module at $target"
}

# (f0), A1R-01: view loses the X groups.
reject_mutant ViewSpec 'KQ | KX _ => true | KT _ => false' 'KQ => true | KX _ | KT _ => false' T5View T5_f0_list
# (f0): view duplicates every head into its own tail.
reject_mutant ViewSpec '(map b (filter (refers_to (item_pid i)) items))' '(map b (i :: filter (refers_to (item_pid i)) items))' T5View T5_f0_list
# (f0), A1R-01: view shows WB with the same pid instead of the TB of an admitted T.
reject_mutant ViewSpec '(map b (filter (refers_to (item_pid i)) items))' '(map (fun j => match item_dec j with DT _ => WB (Some (item_pid j)) (Some (item_kind j)) invalid_record | _ => b j end) (filter (refers_to (item_pid i)) items))' T5View T5_f0_list
# (f0), (f2): T elements become heads of groups.
reject_mutant ViewSpec 'KQ | KX _ => true | KT _ => false' 'KQ | KX _ | KT _ => true' T5View T5_f0_list
# (f0) without unique pids.
reject_mutant T5View 'Theorem T5_f0_list : forall h items, NoDup (map item_pid items) -> RefsEarlierQ items ->' 'Theorem T5_f0_list : forall h items, RefsEarlierQ items ->' T5View T5_f0_list
# (f0) without references of KT elements to earlier KQ elements.
reject_mutant T5View 'Theorem T5_f0_list : forall h items, NoDup (map item_pid items) -> RefsEarlierQ items ->' 'Theorem T5_f0_list : forall h items, NoDup (map item_pid items) ->' T5View T5_f0_list
# (f3): lab(Unreviewed) := ReviewedBy ⟨⟩.
reject_mutant ViewSpec 'match st with Unreviewed => MachineUnreviewed end' 'match st with Unreviewed => ReviewedBy [] end' T5View T5_f3_list
# (f4): QB without the text of its element.
reject_mutant ViewSpec 'mkQBlock (q_pid q) (q_txt q)' 'mkQBlock (q_pid q) []' T5View T5_f4_list
# (f6): view_t deletes an expired block instead of XB.
reject_mutant ViewSpec 'Definition view_t (U : Unit) (td : Time) : View := view_with (blk_t td) U.' 'Definition view_t (U : Unit) (td : Time) : View := view_with (blk_t td) (match U with UnitOk h items => UnitOk h (filter (fun i => match blk_t td i with XB _ _ => false | _ => true end) items) | _ => U end).' T5View T5_f6_list
# (f6): a TB expires only when vu < t_d.
reject_mutant ViewSpec 'if tb_vu b <=? td' 'if tb_vu b <? td' T5View T5_f6_list
# (c): τ.vu without q.vu.
reject_mutant AdmissibleA '(Nat.min (Nat.min vT vD) (q_vu q)).' '(Nat.min vT vD).' T5Admissible T5_c_of_AT T1Admissible
# (c): the Q basis need not be earlier.
reject_mutant AdmissibleA 'j < i /\ nth_error items j = Some (mkItem qr KQ (DQ q)).' 'nth_error items j = Some (mkItem qr KQ (DQ q)).' T5Admissible T5_c_of_AT T1Admissible
# (d): no BoundaryOK at the left ends of segments.
reject_mutant AdmissibleA 'BoundaryOK (gp_gbw p) src (q_off q + seg_off g) /\' 'True /\' T5Admissible T5_d_of_AT T1Admissible
# (e): the record need not be unique in O.
reject_mutant AdmissibleA 'key_count rec_id (tp_proc tp) (env_o e) = 1 /\ In r (env_o e) /\' 'In r (env_o e) /\' T5Admissible T5_e_of_AT T1Admissible

# The pristine sources are restored and still form a consistent library.
for file in ViewSpec.v T5View.v AdmissibleA.v; do cmp "$file" "$root/$src/$file"; done
for file in ViewSpec.v T5View.v AdmissibleA.v T1Admissible.v T5Admissible.v TheoremsT5.v \
    ExamplesW5.v AuditW5.v; do
  rocq compile -q -Q . Idris "$file" > "restored-${file%.v}.log" 2>&1 ||
    { cat "restored-${file%.v}.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' restored-AuditW5.log)" = "$expected"
rocq check -silent -Q . Idris Idris.AuditW5 Idris.TheoremsT5 Idris.ExamplesW5
echo 'Restored W5 library: compiled, audited and checked'
echo 'W5 MACHINE PASS (machine criteria only; semantic acceptance separate)'
