#!/usr/bin/env bash
# W4 clean reproduction (T1′, A1-r5 §13.1). Run on an exact revision through
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w4/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a
# temporary directory, so the working tree of the caller is never read.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=2e9dfa61ad4d6774549aaae313ae1762ff70ba3d   # W4 authorization (DECISION §13)
src=verification/evidence-agent/rocq
reviews=verification/evidence-agent/reviews
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" log -1 --format='W4 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
echo "Changes since the W4 base:"
git -C "$root" diff --stat "$base" HEAD

# Frozen specifications.
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' 'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
# Accepted proofs of W0–W3 at their accepted SHAs; at the W4 base also every
# accepted review file (reviews/w2/OBLIGATIONS.md legitimately changed after W2).
check_blobs() {
  local baseline=$1 pattern=$2 n=0 header path
  while IFS=$'\t' read -r header path; do
    if [[ "$path" =~ $pattern ]]; then
      test "$(git hash-object --no-filters "$root/$path")" = "${header##* }" ||
        { echo "Changed accepted file $path (baseline $baseline)"; exit 1; }
      n=$((n+1))
    fi
  done < <(git -C "$root" ls-tree -r "$baseline" verification/evidence-agent)
  echo "Verified $n accepted blobs at $baseline"
}
for baseline in 7550847ab4341efd8b2a69c15acb567bc766a079 728d45831f35dae51e6232565ab7f8a16fd1baa3 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704 7872a909ecc2bc48386e81fa8ad9e794e0c9c472; do
  check_blobs "$baseline" '\.v$'
done
check_blobs "$base" "(\\.v\$|^$reviews/)"
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -

cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cp "$root/$reviews/w1-remediation/IndependentW1R5.v" "$root/$reviews/w2-architecture/IndependentW2.v" \
  "$root/$reviews/w2-final/RunAnchor.v" "$root/$reviews/w2-final/FinalCases.v" \
  "$root/$reviews/w3-independent/IndependentW3.v" "$work/"
cd "$work"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
if grep -nE '^[[:space:]]*(Axioms?|Parameters?|Admitted|admit|Declare ML Module|Unset (Guard|Universe|Positivity) Checking)([[:space:].]|$)' *.v; then
  exit 1
fi
if grep -nE 'Require.*(Classical|FunctionalExtensionality|ProofIrrelevance)' *.v; then
  exit 1
fi
rocq dep -Q . Idris *.v > dependencies.log
# W3 guard, unchanged: the declarative layer stays independent of Alg/Refl/GateA.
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
# W4 guard: T1′ is derived from Admissible_a, not from the gate algorithm.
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

while IFS= read -r file; do
  case "$file" in
    *.v)
      echo "Compiling $file"
      rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log";;
  esac
done < _CoqProject
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v IndependentW3.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 AuditW3:78 IndependentW1R5:3 IndependentW2:4 IndependentW3:10; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}"
done
echo 'Inherited assumption audits W0–W3 and review regressions: unchanged counts'
# Every lemma, theorem and example of the W4 modules is audited, and nothing else.
grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" T1Admissible.v TheoremsA.v ExamplesW4.v |
  awk '{print $2}' | sort > w4.declared
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW4.v | sort > w4.audited
cmp w4.declared w4.audited
for name in "T1'" "T1'_h" "T1'_h'" T1_admissible T1_h_admissible "T1_h'_admissible"; do
  grep -qx -- "$name" w4.audited
done
expected=$(wc -l < w4.audited)
actual=$(grep -c '^Closed under the global context$' AuditW4.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W4 assumption audit: %s/%s closed\n' "$actual" "$expected"
rocq check -silent -Q . Idris Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy \
  Idris.AuditW2 Idris.AuditW3 Idris.AuditW4 Idris.ExamplesA Idris.ExamplesW3 \
  Idris.W3GateCases Idris.ExamplesW4 Idris.TheoremsA Idris.IndependentW1R5 \
  Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases Idris.IndependentW3
echo 'rocq check: PASS'

# Mutation tests run after the pristine build. An AdmissibleA mutant weakens one
# source condition of T1′; it must compile, and T1Admissible must then fail
# inside the clause lemma that needs the condition. A statement mutant drops a
# premise of (h)/(h′) in T1Admissible itself. ExamplesW4 refutes every mutated
# statement (mutant_*_refuted), so each rejection is semantic (W3-I-04).
reject_mutant() {
  local module=$1 old=$2 new=$3 witness=$4 target=$5
  test "$(grep -cF -- "$old" "$module.v")" = 1
  cp "$module.v" "$module.original"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$module.original" > "$module.v"
  ! cmp -s "$module.original" "$module.v"
  if [[ "$module" != "$witness" ]]; then
    rocq compile -q -Q . Idris "$module.v"
  fi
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
  echo "Rejected mutant $module at $target"
}

# (a) ¬RevE: a revoked entry.
reject_mutant AdmissibleA '/\ ~ RevE pi ev t.' '/\ True.' T1Admissible T1_a_of_AQ1
# (b) 1 ≤ len: an empty span.
reject_mutant AdmissibleA '1 <= len /\ off + len <= length (txt e).' 'True /\ off + len <= length (txt e).' T1Admissible T1_b_of_AQ
# (b), (d) M1.2: aoff := off.
reject_mutant AdmissibleA 'q_aoff q = base e + off /\' 'q_aoff q = off /\' T1Admissible T1_b_of_AQ
# (c) forged text of the same length.
reject_mutant AdmissibleA 'txt e = y ++ q_txt q ++ z /\' 'length (txt e) = length (y ++ q_txt q ++ z) /\' T1Admissible T1_c_of_AQ
# (d) q.kid = 𝒫.kid(M).
reject_mutant AdmissibleA 'q_kid q = gp_kid p m /\' 'True /\' T1Admissible T1_d_of_AQ
# (e) M1.1: no check at the left end.
reject_mutant AdmissibleA 'BoundaryOK (gp_gbw p) e off /\ BoundaryOK (gp_gbw p) e (off + len).' 'True /\ BoundaryOK (gp_gbw p) e (off + len).' T1Admissible T1_e_of_AQ
# (f) Permitted for citation.
reject_mutant AdmissibleA 'Permitted pi (citation_req c (erev e) t).' 'True.' T1Admissible T1_f_of_AQ
# (f) t < q.vu: the lease measured from time 0 instead of t.
reject_mutant AdmissibleA 'LeaseQOK pi (citation_req c (erev e) t) ev' 'LeaseQOK pi (citation_req c (erev e) 0) ev' T1Admissible T1_f_of_AQ
# (g) TextOnly without fallback.
reject_mutant AdmissibleA '(pg = TextOnly f /\ fallback pr = true /\ ~ C)' '(pg = TextOnly f /\ ~ C)' T1Admissible T1_g_of_AQ8
# (g), (h) M1.6: Verified without PgCoh.
reject_mutant AdmissibleA '(exists ps ids, pg = Verified f ps ids /\ C /\' '(exists ps ids, pg = Verified f ps ids /\ Covered m pi t rv f s n /\' T1Admissible T1_g_of_AQ8
# (h) without q₁.rev = q₂.rev.
reject_mutant T1Admissible 'env_m env1 = env_m env2 -> q_rev q1 = q_rev q2 ->' 'env_m env1 = env_m env2 ->' T1Admissible T1_h_admissible
# (h′) M1.5: without K4 on the union.
reject_mutant T1Admissible 'entries (env_m env2) -> K4 mu ->' 'entries (env_m env2) ->' T1Admissible "T1_h'_admissible"

# The pristine sources are restored and still form a consistent library.
for file in AdmissibleA.v T1Admissible.v; do cmp "$file" "$root/$src/$file"; done
for file in T1Admissible.v TheoremsA.v ExamplesW4.v AuditW4.v; do
  rocq compile -q -Q . Idris "$file" > "restored-${file%.v}.log" 2>&1 ||
    { cat "restored-${file%.v}.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' restored-AuditW4.log)" = "$expected"
rocq check -silent -Q . Idris Idris.AuditW4
echo 'Restored W4 library: compiled, audited and checked'
echo 'W4 MACHINE PASS (machine criteria only; semantic acceptance separate)'
