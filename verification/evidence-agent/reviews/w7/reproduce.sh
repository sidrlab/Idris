#!/usr/bin/env bash
# W7 clean reproduction (NV-GB, NV-FR, NV-DEC, NV-SIG, 𝒲, 𝒫₀, NV_a(i)–(iv) and
# NV_sat, A1-r5 §13.5). Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w7/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a
# temporary directory, so the working tree of the caller is never read.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=27dfe8c7771c94badec765e1abd44777cf257f2e   # W7 authorization (DECISION §21)
w6=cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655     # e0a-w6-accepted
src=verification/evidence-agent/rocq
reviews=verification/evidence-agent/reviews
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" log -1 --format='W7 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
echo "Changes since the W7 base:"
git -C "$root" diff --stat "$base" HEAD

# Frozen specifications.
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' 'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
# Accepted proofs of W0–W6 at e0a-w6-accepted; at the W7 base also every
# accepted review file, reviews/w6-review/* included (added after the W6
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
check_blobs "$w6" '\.v$' 80
check_blobs "$base" "(\\.v\$|^$reviews/)" 135
# The W7 definitions review (FINDINGS-definitions.md and the reviewer files).
check_blobs 218d9d93e3c3be07a44cd9dda3dd520c74c30f02 "^$reviews/w7-review/" 4
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -

cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cp "$root/$reviews/w1-remediation/IndependentW1R5.v" "$root/$reviews/w2-architecture/IndependentW2.v" \
  "$root/$reviews/w2-final/RunAnchor.v" "$root/$reviews/w2-final/FinalCases.v" \
  "$root/$reviews/w3-independent/IndependentW3.v" "$root/$reviews/w4-review/IndependentW4.v" \
  "$root/$reviews/w5-review/IndependentW5.v" "$root/$reviews/w5-review/IndependentW5Final.v" \
  "$root/$reviews/w6-review/IndependentW6.v" "$root/$reviews/w7-review/IndependentW7.v" "$work/"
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
# It covers every *Spec module, ViewSpec and NonVacuitySpec included.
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
# W5 guards, unchanged.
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
# W6 guards, unchanged.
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

# W7 guards. The §13.5 definitions (NonVacuitySpec) reach only the listed
# declarative modules. NonVacuityA reaches GateA, and no other module on its
# path reaches GateA: NV_a is proved about the gate itself, not through T4,
# Admissible_a or the theorem modules, and a mutant of GateA rebuilds only
# GateA and NonVacuityA.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function reach(n, target, d) {
  if (n == target) return 1
  mark[n]=1
  for (d in nodes) if (edges[n,d] && !mark[d] && reach(d, target)) return 1
  return 0
}
function walk(n, origin, d, k) {
  if (origin == "NonVacuitySpec" && !spec[n]) {
    print "Non-whitelisted dependency NonVacuitySpec",n > "/dev/stderr"; exit 1
  }
  if (origin == "NonVacuityA" && n != "NonVacuityA" && n != "GateA") {
    for (k in mark) delete mark[k]
    if (reach(n, "GateA")) { print "NonVacuityA reaches GateA through",n > "/dev/stderr"; exit 1 }
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("NonVacuitySpec Types PolicyTypes W2Types TextSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["NonVacuityA","GateA"] || !edges["NonVacuityA","NonVacuitySpec"]) exit 1
  split("NonVacuitySpec NonVacuityA", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W7 dependency guards passed: NonVacuitySpec declarative; NonVacuityA reaches GateA only directly"
}' dependencies.log

while IFS= read -r file; do
  case "$file" in
    *.v)
      echo "Compiling $file"
      rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log";;
  esac
done < _CoqProject
# IndependentW6.v is the regression of the W6 definitions review, IndependentW7.v
# that of the W7 definitions review. IndependentW6Final.v is a W8 obligation
# (DECISION §19).
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v IndependentW3.v IndependentW4.v \
    IndependentW5.v IndependentW5Final.v IndependentW6.v IndependentW7.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 AuditW3:78 AuditW4:54 AuditW5:73 \
    AuditW6:77 IndependentW1R5:3 IndependentW2:4 IndependentW3:10 IndependentW4:11 IndependentW5:7 \
    IndependentW5Final:11 IndependentW6:14 IndependentW7:12; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}" ||
    { echo "Unexpected assumption count in $module"; exit 1; }
done
echo 'Inherited assumption audits W0–W6 and review regressions: expected counts'
# Every lemma, theorem and example of the W7 modules is audited, together with
# the §13.5 definitions, 𝒫₀ and the statements, and nothing else.
{ grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" NonVacuityA.v ExamplesW7.v | awk '{print $2}'
  printf '%s\n' NV_GB NV_FR NonVacuitySpec.sk1 NonVacuitySpec.sk2 NonVacuitySpec.sk3 \
    NonVacuitySpec.sk4 NonVacuitySpec.tp0 NonVacuitySpec.gs0 NV_DEC NV_SIG P0 HasQuote \
    NV_a_i NV_a_ii NV_a_iii NV_a_iv NV_sat; } | sort > w7.declared
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW7.v | sort > w7.audited
cmp w7.declared w7.audited
for name in NV_a_i_holds NV_a_ii_holds NV_a_iii_holds NV_a_iv_holds NV_sat_holds NV_a_P0 \
    NV_a_i_without_nmax_refuted NV_a_iii_without_NV_FR_refuted NV_a_iv_without_width_refuted \
    mutant_nmax_off_by_one_refuted gate_nm_id; do
  grep -qx -- "$name" w7.audited
done
expected=$(wc -l < w7.audited)
actual=$(grep -c '^Closed under the global context$' AuditW7.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W7 assumption audit: %s/%s closed\n' "$actual" "$expected"
# The theorems have the statement types of NonVacuityA.
for row in 'NV_a_i_holds NV_a_i' 'NV_a_ii_holds NV_a_ii' 'NV_a_iii_holds NV_a_iii' \
    'NV_a_iv_holds NV_a_iv' 'NV_sat_holds NV_sat'; do
  read -r thm stmt <<< "$row"
  grep -A1 -x -- "$thm" AuditW7.log | grep -qx -- "     : $stmt" ||
    { echo "Unexpected type of $thm"; exit 1; }
done
roots="Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy Idris.AuditW2 Idris.AuditW3
  Idris.AuditW4 Idris.AuditW5 Idris.AuditW6 Idris.AuditW7 Idris.ExamplesA Idris.ExamplesW3
  Idris.W3GateCases Idris.ExamplesW4 Idris.TheoremsA Idris.ExamplesW5 Idris.TheoremsT5
  Idris.ExamplesW6 Idris.TheoremsT7 Idris.StabA Idris.TheoremsW6 Idris.NonVacuitySpec
  Idris.NonVacuityA Idris.ExamplesW7 Idris.IndependentW1R5 Idris.IndependentW2 Idris.RunAnchor
  Idris.FinalCases Idris.IndependentW3 Idris.IndependentW4 Idris.IndependentW5
  Idris.IndependentW5Final Idris.IndependentW6 Idris.IndependentW7"
# shellcheck disable=SC2086
rocq check -o -silent -Q . Idris $roots > check.log 2>&1 || { cat check.log; exit 1; }
sed -n '/^CONTEXT SUMMARY/,$p' check.log
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log || { echo "rocq check: $item not empty"; exit 1; }
done
echo 'rocq check: PASS, no axioms in the checked libraries'

# Mutation tests run after the pristine build. A mutant changes one line of
# GateA; it must compile, and NonVacuityA must then fail inside the target
# theorem. Only GateA and NonVacuityA are rebuilt (W7 guard above). The last
# argument names the example of ExamplesW7 that refutes the mutated statement
# (W3-I-04), audited closed above; by the owner decision of DECISION §21 it is
# required for the first mutant only, the others give "-".
apply_mutant() {
  OLD="$2" NEW="$3" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$1"
}
reject_mutant() {
  local old=$1 new=$2 target=$3 refutation=$4 module=GateA witness=NonVacuityA
  if [[ "$refutation" != - ]]; then
    grep -qx -- "$refutation" w7.audited || { echo "No refutation $refutation"; exit 1; }
  fi
  test "$(grep -cF -- "$old" "$module.v")" = 1
  cp "$module.v" "$module.original"
  apply_mutant "$module.original" "$old" "$new" > "$module.v"
  if cmp -s "$module.original" "$module.v"; then echo "Mutant changes nothing: $target"; exit 1; fi
  rocq compile -q -Q . Idris "$module.v"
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
  echo "Rejected mutant $module at $target, refutation: $refutation"
}
# Text of a definition: from its header to the first empty line or the end.
definition() { awk -v h="Definition $2 " 'index($0,h)==1 {f=1} f && /^$/ {exit} f {print}' "$1"; }

# preflight: N_max shifted by one — NV_a(i). The mutated preflight and the
# unchanged gate_a are the copies preflight_nm and gate_nm of ExamplesW7 at
# nm = pred, which mutant_nmax_off_by_one_refuted refutes.
old='(wf_unit (gp_scheme p) (gp_nmax p) sk)'
new='(wf_unit (gp_scheme p) (pred (gp_nmax p)) sk)'
apply_mutant GateA.v "$old" "$new" > GateA.mutant
definition GateA.mutant preflight > mutant.preflight
definition ExamplesW7.v preflight_nm |
  sed -e 's/^Definition preflight_nm (nm : nat -> nat) /Definition preflight /' \
      -e 's/(nm (gp_nmax p))/(pred (gp_nmax p))/' | cmp mutant.preflight -
definition GateA.v gate_a > pristine.gate
definition ExamplesW7.v gate_nm |
  sed -e 's/^Definition gate_nm (nm : nat -> nat) /Definition gate_a /' \
      -e 's/preflight_nm nm p /preflight p /' | cmp pristine.gate -
test -s mutant.preflight; test -s pristine.gate
echo 'The first mutant is the copy at nm = pred (texts compared)'
reject_mutant "$old" "$new" NV_a_i_holds mutant_nmax_off_by_one_refuted
# QS3: the boundary by the oracle only, att ignored — NV_a(iii).
oracle_only() {
  printf 'match BoundarySpec.boundary_oracle (gp_gbw p) e %s with Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk end' "$1"
}
reject_mutant 'boundary_failure (bstat (gp_gbw p) e off) (bstat (gp_gbw p) e (off + len))' \
  "boundary_failure ($(oracle_only off)) ($(oracle_only '(off + len)'))" NV_a_iii_holds -
# preflight rejects a snapshot with a nonempty att, as the K7(a) typo
# «base ≤ p < base» would (§13.5) — NV_a(iii).
reject_mutant 'if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot' \
  'if negb (wf_K (gp_scheme p) (gp_gbw p) m && forallb (fun e => match att e with [] => true | _ => false end) (entries m)) then Some invalid_snapshot' \
  NV_a_iii_holds -
# page_claim: only the first page — NV_a(iv).
reject_mutant '| Some (ps, ids) => Some (Verified f ps ids)' \
  '| Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)' NV_a_iv_holds -
# page_claim ignores the page request, always NoClaim — NV_a(ii).
reject_mutant '(start len : nat) (preq : option PageRequest) : option PageSt :=' \
  '(start len : nat) (preq : option PageRequest) : option PageSt := let preq := @None PageRequest in' \
  NV_a_ii_holds -

# The pristine sources are restored and still form a consistent library.
for file in GateA.v NonVacuityA.v; do cmp "$file" "$root/$src/$file"; done
for file in NonVacuityA.v ExamplesW7.v AuditW7.v; do
  rocq compile -q -Q . Idris "$file" > "restored-${file%.v}.log" 2>&1 ||
    { cat "restored-${file%.v}.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' restored-AuditW7.log)" = "$expected"
rocq check -silent -Q . Idris Idris.AuditW7 Idris.NonVacuityA Idris.ExamplesW7 Idris.AuditW6
echo 'Restored W7 library: compiled, audited and checked'
echo 'W7 MACHINE PASS (machine criteria only; semantic acceptance separate)'
