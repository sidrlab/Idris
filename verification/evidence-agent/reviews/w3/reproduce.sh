#!/usr/bin/env bash
# W3 clean reproduction; no inherited logs are counted as W3 execution.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=01e179825912ef14ee047519d26e9f121e1c835e
src=verification/evidence-agent/rocq
reviews=verification/evidence-agent/reviews
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$root" log -1 --format='W3 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' 'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
for baseline in 7550847ab4341efd8b2a69c15acb567bc766a079 728d45831f35dae51e6232565ab7f8a16fd1baa3 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704 "$base"; do
  n=0
  while IFS=$'\t' read -r header path; do
    case "$path" in
      *.v|"$reviews"/w2-architecture/*|"$reviews"/w2-final/*)
        test "$(git hash-object --no-filters "$root/$path")" = "${header##* }"
        n=$((n+1));;
    esac
  done < <(git -C "$root" ls-tree -r "$baseline" verification/evidence-agent)
  echo "Verified $n accepted proof/review blobs at $baseline"
done
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -
cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cp "$root/$reviews/w1-remediation/IndependentW1R5.v" "$root/$reviews/w2-architecture/IndependentW2.v" "$root/$reviews/w2-final/RunAnchor.v" "$root/$reviews/w2-final/FinalCases.v" "$work/"
cd "$work"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
if grep -nE '^[[:space:]]*(Axioms?|Parameters?|Admitted|admit|Declare ML Module|Unset (Guard|Universe|Positivity) Checking)([[:space:].]|$)' *.v; then
  exit 1
fi
rocq dep -Q . Idris *.v | tee dependencies.log
# Check actual transitive local dependencies of the independent spec.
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
while IFS= read -r file; do
  case "$file" in
    *.v)
      echo "Compiling $file"
      rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
      if [[ "$file" == GateANegative.v ]]; then
        cat > W3CoreAudit.v <<'CORE'
From Idris Require Import AdmissibleAUnique GateASound GateANegative.
Print Assumptions L11_2_Q.
Print Assumptions L11_2_T.
Print Assumptions T4.
Print Assumptions N_U.
Print Assumptions N_Q.
Print Assumptions N_X.
Print Assumptions N_T.
CORE
        rocq compile -q -Q . Idris W3CoreAudit.v 2>&1 | tee W3CoreAudit.log
        test "$(grep -c '^Closed under the global context
  esac
done < _CoqProject
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 IndependentW1R5:3 IndependentW2:4; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}"
done
expected=$(grep -c '^Print Assumptions ' AuditW3.v)
actual=$(grep -c '^Closed under the global context$' AuditW3.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W3 assumption audit: %s/%s closed\n' "$actual" "$expected"
rocq check -silent -Q . Idris Idris.AuditW3 Idris.ExamplesW3 Idris.W3GateCases Idris.AuditW2 Idris.ExamplesA Idris.IndependentW1R5 Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases

# Mutation tests run only after the pristine build. A mutant must itself
# compile, and the designated independent witness must fail in its proof.
# Rebuild the pristine module after each mutation.
reject_mutant() {
  local module=$1 old=$2 new=$3 witness=$4 testname=$5
  cp "$module.v" "$module.original"
  grep -Fq "$old" "$module.v"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$module.original" > "$module.v"
  grep -Fq "$new" "$module.v"
  ! cmp -s "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  if rocq compile -q -Q . Idris "$witness.v" > mutant.log 2>&1; then
    echo "Escaped mutant: $module / $testname"; exit 1
  fi
  cat mutant.log
  local line begin end
  line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' mutant.log | head -1)
  begin=$(grep -nE "^(Example|Lemma|Theorem) $testname([ :]|$)" "$witness.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition) / {print NR; exit}' "$witness.v")
  end=${end:-$(($(wc -l < "$witness.v")+1))}
  test -n "$line"; test "$line" -ge "$begin"; test "$line" -lt "$end"
  mv "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  echo "Rejected mutant $module at $testname"
}

# Weaken the independent relation itself: these witnesses must fail even if
# a weakened semantic predicate would otherwise make gate soundness easier.
reject_mutant AdmissibleA 'txt e = y ++ q_txt q ++ z /\' 'True /\' ExamplesW3 forged_text_rejected
reject_mutant AdmissibleA 'q_aoff q = base e + off /\' 'True /\' ExamplesW3 shifted_absolute_coordinate_rejected
reject_mutant AdmissibleA 'key_count fst id payload = 1' '0 < key_count fst id payload' ExamplesW3 duplicate_payload_semantic
reject_mutant AdmissibleA 'key_count rec_id (tp_proc tp) (env_o e) = 1' '0 < key_count rec_id (tp_proc tp) (env_o e)' ExamplesW3 duplicate_record_semantic
reject_mutant AdmissibleA 'Permitted (env_policy e) rqD /\' 'True /\' ExamplesW3 AT7_requires_derived_display
reject_mutant AdmissibleA 'Nat.min (Nat.min vT vD) (q_vu q)' 'Nat.min vT vD' ExamplesW3 AT8_inherits_quote_lease
reject_mutant AdmissibleA 'j < i' 'j <= i' ExamplesW3 non_earlier_basis_semantic
reject_mutant AdmissibleA 'id_nat x < id_nat y' 'id_nat x <= id_nat y' ExamplesW3 duplicate_canonical_ids_rejected
reject_mutant AdmissibleA 'Some pr => UsedSet m pi t rv (requested_fac pr) s n' 'Some pr => fun _ => False' ExamplesW3 fallback_anchor_set_keeps_conflicting_anchor
reject_mutant GateA 'match permission_reason (eval pi rqD) with' 'match (None : option Reason) with' ExamplesA provider_denial_and_missing_derived_display
reject_mutant GateA 'Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q)' 'Nat.min (lease pi rqT) (lease pi rqD)' ExamplesA quote_lease_can_bind_translation
# Independently require the proof bridge itself to reject the two unsafe algorithms.
reject_mutant GateA 'match permission_reason (eval pi rqD) with' 'match (None : option Reason) with' GateASound finishT_sound
reject_mutant GateA 'Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q)' 'Nat.min (lease pi rqT) (lease pi rqD)' GateASound finishT_sound
# Shared primitive mutation: rebuild both the algorithm and the declarative
# relation, then require the independent series anchor and four-run example
# to reject the truncation. A shared-error T4/iff pass is not evidence against
# this mutation.
sed -i 's/\bcompress\b/compress_unbounded/g' GenericSpec.v
cat >> GenericSpec.v <<'MUTANT'
Definition compress {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  firstn 3 (compress_unbounded eqb l).
MUTANT
while IFS= read -r file; do
  case "$file" in
    *.v) rocq compile -q -Q . Idris "$file" > "shared-${file%.v}.log" 2>&1 ||
      { cat "shared-${file%.v}.log"; exit 1; };;
  esac
done < _CoqProject
rocq check -silent -Q . Idris Idris.AuditW3 Idris.ExamplesA
echo 'Shared compress mutation: W3 bridge and legacy checks still compile; independent anchors required'
for test in RunAnchor:compress_pages_run_starts FinalCases:four_page_runs; do
  module=${test%:*}; witness=${test#*:}
  if rocq compile -q -Q . Idris "$module.v" > "shared-$module.log" 2>&1; then
    echo "Shared compress escaped $module"; exit 1
  fi
  cat "shared-$module.log"
  line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' "shared-$module.log" | head -1)
  begin=$(grep -nE "^(Example|Lemma|Theorem) $witness([ :]|$)" "$module.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition) / {print NR; exit}' "$module.v")
  end=${end:-$(($(wc -l < "$module.v")+1))}
  test -n "$line"; test "$line" -ge "$begin"; test "$line" -lt "$end"
  echo "Rejected shared compress mutation at $witness"
done
echo 'W3 MACHINE PASS (machine criteria only; semantic acceptance separate)'
 W3CoreAudit.log)" = 7
        rocq check -silent -Q . Idris Idris.W3CoreAudit
        echo 'W3 core assumptions and kernel audit: 7/7 closed'
      fi
      ;;
  esac
done < _CoqProject
for file in IndependentW1R5.v IndependentW2.v RunAnchor.v FinalCases.v; do
  echo "Regression $file"
  rocq compile -q -Q . Idris "$file" 2>&1 | tee "${file%.v}.log"
done
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18 IndependentW1R5:3 IndependentW2:4; do
  module=${pair%:*}
  test "$(grep -c '^Closed under the global context$' "$module.log")" = "${pair#*:}"
done
expected=$(grep -c '^Print Assumptions ' AuditW3.v)
actual=$(grep -c '^Closed under the global context$' AuditW3.log)
test "$expected" = "$actual"
test "$actual" -gt 0
printf 'W3 assumption audit: %s/%s closed\n' "$actual" "$expected"
rocq check -silent -Q . Idris Idris.AuditW3 Idris.ExamplesW3 Idris.W3GateCases Idris.AuditW2 Idris.ExamplesA Idris.IndependentW1R5 Idris.IndependentW2 Idris.RunAnchor Idris.FinalCases

# Mutation tests run only after the pristine build. A mutant must itself
# compile, and the designated independent witness must fail in its proof.
# Rebuild the pristine module after each mutation.
reject_mutant() {
  local module=$1 old=$2 new=$3 witness=$4 testname=$5
  cp "$module.v" "$module.original"
  grep -Fq "$old" "$module.v"
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$module.original" > "$module.v"
  grep -Fq "$new" "$module.v"
  ! cmp -s "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  if rocq compile -q -Q . Idris "$witness.v" > mutant.log 2>&1; then
    echo "Escaped mutant: $module / $testname"; exit 1
  fi
  cat mutant.log
  local line begin end
  line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' mutant.log | head -1)
  begin=$(grep -nE "^(Example|Lemma|Theorem) $testname([ :]|$)" "$witness.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition) / {print NR; exit}' "$witness.v")
  end=${end:-$(($(wc -l < "$witness.v")+1))}
  test -n "$line"; test "$line" -ge "$begin"; test "$line" -lt "$end"
  mv "$module.original" "$module.v"
  rocq compile -q -Q . Idris "$module.v"
  echo "Rejected mutant $module at $testname"
}

# Weaken the independent relation itself: these witnesses must fail even if
# a weakened semantic predicate would otherwise make gate soundness easier.
reject_mutant AdmissibleA 'txt e = y ++ q_txt q ++ z /\' 'True /\' ExamplesW3 forged_text_rejected
reject_mutant AdmissibleA 'q_aoff q = base e + off /\' 'True /\' ExamplesW3 shifted_absolute_coordinate_rejected
reject_mutant AdmissibleA 'key_count fst id payload = 1' '0 < key_count fst id payload' ExamplesW3 duplicate_payload_semantic
reject_mutant AdmissibleA 'key_count rec_id (tp_proc tp) (env_o e) = 1' '0 < key_count rec_id (tp_proc tp) (env_o e)' ExamplesW3 duplicate_record_semantic
reject_mutant AdmissibleA 'Permitted (env_policy e) rqD /\' 'True /\' ExamplesW3 AT7_requires_derived_display
reject_mutant AdmissibleA 'Nat.min (Nat.min vT vD) (q_vu q)' 'Nat.min vT vD' ExamplesW3 AT8_inherits_quote_lease
reject_mutant AdmissibleA 'j < i' 'j <= i' ExamplesW3 non_earlier_basis_semantic
reject_mutant AdmissibleA 'id_nat x < id_nat y' 'id_nat x <= id_nat y' ExamplesW3 duplicate_canonical_ids_rejected
reject_mutant AdmissibleA 'Some pr => UsedSet m pi t rv (requested_fac pr) s n' 'Some pr => fun _ => False' ExamplesW3 fallback_anchor_set_keeps_conflicting_anchor
reject_mutant GateA 'match permission_reason (eval pi rqD) with' 'match (None : option Reason) with' ExamplesA provider_denial_and_missing_derived_display
reject_mutant GateA 'Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q)' 'Nat.min (lease pi rqT) (lease pi rqD)' ExamplesA quote_lease_can_bind_translation
# Independently require the proof bridge itself to reject the two unsafe algorithms.
reject_mutant GateA 'match permission_reason (eval pi rqD) with' 'match (None : option Reason) with' GateASound finishT_sound
reject_mutant GateA 'Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q)' 'Nat.min (lease pi rqT) (lease pi rqD)' GateASound finishT_sound
# Shared primitive mutation: rebuild both the algorithm and the declarative
# relation, then require the independent series anchor and four-run example
# to reject the truncation. A shared-error T4/iff pass is not evidence against
# this mutation.
sed -i 's/\bcompress\b/compress_unbounded/g' GenericSpec.v
cat >> GenericSpec.v <<'MUTANT'
Definition compress {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  firstn 3 (compress_unbounded eqb l).
MUTANT
while IFS= read -r file; do
  case "$file" in
    *.v) rocq compile -q -Q . Idris "$file" > "shared-${file%.v}.log" 2>&1 ||
      { cat "shared-${file%.v}.log"; exit 1; };;
  esac
done < _CoqProject
rocq check -silent -Q . Idris Idris.AuditW3 Idris.ExamplesA
echo 'Shared compress mutation: W3 bridge and legacy checks still compile; independent anchors required'
for test in RunAnchor:compress_pages_run_starts FinalCases:four_page_runs; do
  module=${test%:*}; witness=${test#*:}
  if rocq compile -q -Q . Idris "$module.v" > "shared-$module.log" 2>&1; then
    echo "Shared compress escaped $module"; exit 1
  fi
  cat "shared-$module.log"
  line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' "shared-$module.log" | head -1)
  begin=$(grep -nE "^(Example|Lemma|Theorem) $witness([ :]|$)" "$module.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition) / {print NR; exit}' "$module.v")
  end=${end:-$(($(wc -l < "$module.v")+1))}
  test -n "$line"; test "$line" -ge "$begin"; test "$line" -lt "$end"
  echo "Rejected shared compress mutation at $witness"
done
echo 'W3 MACHINE PASS (machine criteria only; semantic acceptance separate)'
