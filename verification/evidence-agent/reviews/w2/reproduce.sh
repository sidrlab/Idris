#!/usr/bin/env bash
set -euo pipefail

root=$(realpath "${1:-.}")
src=verification/evidence-agent/rocq
frozen=research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
w0=7550847ab4341efd8b2a69c15acb567bc766a079
w1=728d45831f35dae51e6232565ab7f8a16fd1baa3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

git -C "$root" log -1 --format='W2 revision %H %s'
test "$(git hash-object --no-filters "$root/$frozen")" = ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5
for baseline in "$w0" "$w1"; do
  checked=0
  while IFS=$'\t' read -r header path; do
    [[ "$path" == *.v ]] || continue
    test "$(git hash-object --no-filters "$root/$path")" = "${header##* }"
    checked=$((checked + 1))
  done < <(git -C "$root" ls-tree -r "$baseline" "$src" verification/evidence-agent/reviews/w1-remediation)
  if [[ "$baseline" == "$w0" ]]; then test "$checked" = 18; else test "$checked" = 30; fi
  printf 'W2 verified %s accepted .v blobs at %s\n' "$checked" "$baseline"
done
git -C "$root" show "$w1:$src/_CoqProject" > "$work/baseline"
head -n "$(wc -l < "$work/baseline")" "$root/$src/_CoqProject" | cmp "$work/baseline" -
echo 'W2 frozen A1-r5 and accepted _CoqProject prefix verified'

cp "$root/$src/"*.v "$root/$src/_CoqProject" \
  "$root/verification/evidence-agent/reviews/w1-remediation/IndependentW1R5.v" "$work"/
cd "$work"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1

if grep -nE '(^|[[:space:]])(Axiom|Axioms|Parameter|Parameters|Admitted|admit|Classical|FunctionalExtensionality|ProofIrrelevance)([[:space:].]|$)' *.v; then
  exit 1
fi
rocq dep -Q . Idris *.v | tee dependencies.log
# Follow Rocq's .vo edges from each specification into local modules.
awk '
  {
    file = $1
    sub(/\.vo$/, "", file)
    active[file] = 1
    after_colon = 0
    for (i = 2; i <= NF; i++) {
      if ($i ~ /:$/) { after_colon = 1; continue }
      if (after_colon && $i ~ /\.vo$/ && $i !~ /^\//) {
        dep = $i
        sub(/^\.\//, "", dep)
        sub(/\.vo$/, "", dep)
        edges[file, dep] = 1
      }
    }
  }
  function walk(file, origin,   dep) {
    if (file ~ /Alg$/ || file == "GateA") {
      print "Forbidden dependency " origin " -> " file > "/dev/stderr"
      exit 1
    }
    seen[file] = 1
    for (dep in active)
      if (edges[file, dep] && !seen[dep]) walk(dep, origin)
  }
  END {
    for (file in active) if (file ~ /Spec$/) {
      for (key in seen) delete seen[key]
      walk(file, file)
    }
  }
' dependencies.log
echo 'W2 specification dependency guard passed'

while IFS= read -r f; do
  case "$f" in
    *.v)
      printf 'W2 compiling %s\n' "$f"
      rocq compile -q -Q . Idris "$f" 2>&1 | tee "${f%.v}.log"
      ;;
  esac
done < _CoqProject
rocq compile -q -Q . Idris IndependentW1R5.v 2>&1 | tee IndependentW1R5.log
for pair in Audit:20 AuditW1Boundary:4 AuditW1Policy:11 IndependentW1R5:3 AuditW2:18; do
  module=${pair%:*}
  closed=$(grep -c '^Closed under the global context$' "$module.log")
  test "$closed" = "${pair#*:}"
  printf 'W2 %s assumption audit: %s closed outputs\n' "$module" "$closed"
done
# Also check the standalone specification/reflection modules and both example suites.
rocq check -silent -Q . Idris Idris.Audit Idris.AuditW1Boundary Idris.AuditW1Policy \
  Idris.IndependentW1R5 Idris.AuditW2 Idris.ExamplesA

# L10.2 must reject ordinary sort, even when every page agrees.
sed -i 's/sort_uniq (IdOrder AnchorTag)/sort (IdOrder AnchorTag)/' PageAlg.v
grep -qE '^  sort \(IdOrder AnchorTag\)' PageAlg.v
rocq compile -q -Q . Idris PageAlg.v
if rocq compile -q -Q . Idris PageRefl.v > mutant-sort.log 2>&1; then
  echo 'ordinary sort escaped the proof'; exit 1
fi
cat mutant-sort.log
line=$(sed -n 's/^File .*line \([0-9]*\),.*/\1/p' mutant-sort.log | head -1)
begin=$(grep -n '^Lemma used_ref' PageRefl.v | cut -d: -f1)
end=$(grep -n '^Lemma pages_at_ref' PageRefl.v | cut -d: -f1)
test "$line" -ge "$begin" && test "$line" -lt "$end"
echo 'W2 ordinary-sort mutant rejected in used_ref'
echo 'W2 MACHINE PASS'
