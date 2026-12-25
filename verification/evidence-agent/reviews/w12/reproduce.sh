#!/usr/bin/env bash
# W12 clean reproduction: the pilot of Charon and Aeneas (rocq/W12_STATUS.md, "Задание").
# Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w12/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a temporary
# directory, so the working tree of the caller is never read.
# Only Rocq is needed. Not checked here, because CI has no Charon, Aeneas and Rust:
#   - that gen/ and mutants/*/gen are the translation of the Rust source
#     (refinement/regenerate.sh --check);
#   - that Rust gives the values of vectors/vectors.txt (refinement/build.sh);
#   - that admit_q.txt, which the tests of the crate read, has the outcomes of admit_q.v
#     (crates/evidence-core/tests/model/generate.sh --check).
# The regressions of the reviews of W0-W8 are not built: their modules are unchanged, and the
# scenario of W8 builds them.
# After the build the independent parts run at the same time, at most $jobs of them.
set -euo pipefail
shopt -s nullglob
export LC_ALL=C
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=193906ce025401d99fae18d4b20680bf39b50eee     # the last commit of p1 merged into the stage
accepted=34f4b7dce0afd70b010084e6d8554bf779b226ad # W0-W8, the source W of CORE_PLAN
slice=ae5e72f8fbaacdf70aab7b5b1c667277d629ccdb    # the Rust code of the pilot
ea=verification/evidence-agent
ref=$root/$ea/refinement
report=$root/$ea/reviews/w12/AUDIT.md
# Mutant, the file of proofs and the theorem that must reject it, the goal refuted.
mutants='lookup_last LookupProofs L2_holds L2_some
lookup_part_of_key LookupProofs L2_holds L2_some
quote_end_wrapping_add QuoteEndProofs Q1_holds Q1
quote_end_saturating_add QuoteEndProofs Q1_holds Q1
quote_end_strict_bound QuoteEndProofs Q1_holds Q1
slice_shortened SliceProofs S1_holds S1
slice_byte_offset SliceProofs S1_holds S1'
jobs=$(nproc); [ "$jobs" -le 8 ] || jobs=8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
stage() { printf '\n== %s (%ss)\n' "$1" "$(($(date +%s) - began))"; }
die() { echo "FAIL: $*" >&2; exit 1; }

stage 'Revision and environment'
git -C "$root" log -1 --format='W12 candidate %H %s'
git -C "$root" merge-base --is-ancestor "$base" HEAD || die "$base is not an ancestor"
# Output of tools is stored unedited.
git -C "$root" diff --check "$base" HEAD -- . ":!$ea/refinement/scout" \
  ":!$ea/refinement/gen" ":!$ea/refinement/mutants/*/gen" ":!*.patch"
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.3.1 || die 'Rocq 9.3.1 required'
echo "OCaml compiler: $(ocamlc -version 2>/dev/null || echo unknown)"
echo "Stdlib: $(opam list --installed --short --columns=version rocq-stdlib 2>/dev/null || echo unknown)"

stage 'Accepted files and inputs'
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' \
    'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<<"$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob" || die "$path is not the frozen one"
done
echo 'Frozen A1-r4 and A1-r5'
git -C "$root" cat-file -e "$accepted^{commit}" || die "no commit $accepted"
n=0
while IFS=$'\t' read -r header path; do
  [[ $path == *.v ]] || continue
  test "$(git hash-object --no-filters "$root/$path")" = "${header##* }" || die "$path differs from $accepted"
  n=$((n + 1))
done < <(git -C "$root" ls-tree "$accepted" "$ea/rocq/")
test "$n" = 78 || die "expected 78 accepted modules, found $n"
echo "The $n modules of W0-W8 at $accepted"
while read -r blob path; do
  test "$(git -C "$root" rev-parse "$slice:$path")" = "$blob" || die "blob of $path at $slice"
done < <(sed -n -E '/^[0-9a-f]{40} /p' "$ref/gen/MANIFEST.txt")
grep -qx "slice $slice" "$ref/gen/MANIFEST.txt" || die 'gen/ is of another slice'
grep -qx "slice $slice" "$ref/mutants/MANIFEST.txt" || die 'mutants/ are of another slice'
(cd "$ref/gen" && grep -E '^[0-9a-f]{64}  \./' MANIFEST.txt | sha256sum -c --quiet)
(cd "$ref/mutants" && grep -E '^[0-9a-f]{64}  \./' MANIFEST.txt | sha256sum -c --quiet)
diff <(cut -d' ' -f1 <<<"$mutants" | sort) <(cd "$ref/mutants" && ls -d -- */ | tr -d /)
echo "The Rust sources of the slice $slice; gen/ and mutants/ have the bytes of their MANIFEST.txt"

stage 'Build'
mkdir "$work"/{model,lib,gen,proofs,vectors,cases,reviews,parts}
cp "$root/$ea/rocq/"*.v "$work/model/"
for d in lib gen proofs vectors; do cp "$ref/$d/"*.v "$work/$d/"; done
cp "$root/$ea/reviews/w12-review/"*.v "$work/reviews/"
git -C "$root" show "$slice:crates/evidence-core/tests/model/admit_q.v" >"$work/cases/admit_q.v"
cd "$work"
own_paths=(-R lib IdrisRefinement -R gen IdrisRefinement -R cases IdrisRefinement -R proofs IdrisRefinement
  -R reviews IdrisRefinement)
paths=(-Q model Idris "${own_paths[@]}")
# The templates of the external files are axioms by design; nothing may load them.
rm gen/*_Template.v
own=(lib/*.v gen/*.v cases/*.v proofs/*.v reviews/*.v)
# Of the model only what the own files need. AuditW12 is compiled below, for its output.
mapfile -t files < <(rocq dep "${paths[@]}" -sort "${own[@]}" | tr ' ' '\n' | grep . | grep -v AuditW12)
{ printf '%s\n' '-Q model Idris' '-R lib IdrisRefinement' '-R gen IdrisRefinement' \
    '-R cases IdrisRefinement' '-R proofs IdrisRefinement' '-R reviews IdrisRefinement' "${files[@]}"; } >_CoqProject
rocq makefile -f _CoqProject -o Makefile.rocq >makefile.log 2>&1 || { cat makefile.log; exit 1; }
make -f Makefile.rocq -j"$jobs" >build.log 2>&1 || { cat build.log; exit 1; }
for f in "${files[@]}"; do test -s "${f%.v}.vo" || die "$f is not compiled"; done
echo "${#files[@]} modules, $(printf '%s\n' "${files[@]}" | grep -c '^model/') of them of the model"

# The library with the calls that only the mutants make.
mkdir calls
awk -v calls="$ref/mutants/MutantCalls.v" '
  $0 == "From Stdlib Require Import List." { $0 = "From Stdlib Require Import ZArith List."; n++ }
  $0 == "End IdrisEvidenceCore_FunsExternal." { while ((getline line < calls) > 0) print line; n++ }
  { print }
  END { exit n != 2 }' lib/IdrisEvidenceCore_FunsExternal.v >calls/IdrisEvidenceCore_FunsExternal.v
cp lib/{Primitives,IdrisEvidenceCore_TypesExternal}.vo gen/IdrisEvidenceCore_Types.vo calls/
rocq c -q -R calls IdrisRefinement calls/IdrisEvidenceCore_FunsExternal.v

# --- The parts. Each prints its report; a nonzero code is a failure.

audit() {
  # Every lemma, theorem and example of proofs/, and nothing else.
  local n
  grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" proofs/*.v | awk '{ print $2 }' | sort >parts/declared
  sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' proofs/AuditW12.v | sort >parts/audited
  diff parts/declared parts/audited
  n=$(wc -l <parts/audited)
  rocq c -q "${paths[@]}" proofs/AuditW12.v >parts/audit.out
  test "$(grep -c '^Closed under the global context$' parts/audit.out)" = "$n"
  test "$(wc -l <parts/audit.out)" = "$n"
  echo "Print Assumptions: $n of $n results of proofs/ closed under the global context"
}

review() { # FILE
  # A module of a reviewer. The build and `kernel` have it too; here is its output, from a copy,
  # so that `kernel` does not read a file that is being written.
  local f=$1 n out=parts/${1%.v}.out
  cp "$f" parts/reviews/
  n=$(grep -c '^Print Assumptions ' "$f")
  rocq c -q "${paths[@]}" "parts/$f" >"$out"
  test "$(grep -c '^Closed under the global context$' "$out")" = "$n"
  echo "Review ${f##*/}: $n of $n results closed under the global context"
}

goals() {
  # The table of goals of AUDIT.md: column 2 the statements of Goals.v, column 3 the theorem.
  # Rocq checks that the theorem has the conjunction of the statements for its type.
  local n
  awk -F'|' '
    /^<!-- rocq-names: goals -->$/ { on = 1; next }
    /^<!-- \/rocq-names -->$/ { on = 0 }
    on && /^\|/ && $3 ~ /`/ { print $3 "|" $4 }' "$report" | tr -d ' `' >parts/rows
  tr '|,' '\n\n' <parts/rows | grep '^Goals\.' | sed 's/^Goals\.//' | sort >parts/listed
  sed -n -E 's/^Definition ([A-Za-z0-9_]+) : Prop :=.*/\1/p' proofs/Goals.v | sort >parts/stated
  diff parts/stated parts/listed
  { echo 'Require Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs.'
    sed -E 's,^(.*)\|(.*)$,Check (\2 : \1).,; s,\,, /\\ ,g' parts/rows; } >parts/Rows.v
  rocq c -q "${paths[@]}" parts/Rows.v >parts/rows.out
  n=$(wc -l <parts/rows)
  test "$n" -gt 0; test "$(grep -c '^Check' parts/Rows.v)" = "$n"
  echo "Goals: the $(wc -l <parts/stated) statements of Goals.v are the types of $n theorems, as AUDIT.md says"
}

vectors() {
  rocq c -q "${paths[@]}" vectors/Vectors.v >parts/vectors.raw
  sed -e '1s/^ *= "//' -e '/^" *$/,$d' parts/vectors.raw >parts/vectors.txt
  diff "$ref/vectors/vectors.txt" parts/vectors.txt
  echo "Vectors: Rocq computes the $(wc -l <parts/vectors.txt) lines of vectors.txt"
}

nothing_assumed() { # LOG [ITEM]...
  local item log=$1
  shift
  for item in "$@" 'Constants/Inductives relying on type-in-type' \
      'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
    grep -qxF -- "* $item: <none>" "$log" || { cat "$log"; echo "rocq check: $item not empty"; return 1; }
  done
}

kernel() {
  # All own modules, not only what the audit names, with everything they depend on.
  local f roots=()
  for f in "${files[@]}"; do [[ $f == model/* ]] || { f=${f##*/}; roots+=("IdrisRefinement.${f%.v}"); }; done
  rocq check -o -silent "${paths[@]}" "${roots[@]}" >parts/check.log 2>&1 || { cat parts/check.log; return 1; }
  nothing_assumed parts/check.log Axioms
  echo "rocq check -o: ${#roots[@]} own modules with all they depend on, no axioms"
}

first_error_line() {
  awk '/^File / { location = $0 } /^Error:/ { print location; exit }' "$1" |
    sed -n 's/^File .*line \([0-9]*\),.*/\1/p'
}

mutant() { # NAME FILE THEOREM GOAL
  local name=$1 file=$2 theorem=$3 goal=$4 src=$ref/mutants/$1 d=mutant-$1 line begin end m built
  mkdir "$d"
  cp calls/*.vo proofs/{Repr,Values}.vo "$d/"
  cp "$src/gen/IdrisEvidenceCore_Funs.v" "$src/Refutation.v" "$d/"
  cp proofs/{Lookup,QuoteEnd,Slice,Repr}Proofs.v "$d/"
  if [ -e "$src/Goals.insert" ]; then
    awk -v text="$src/Goals.insert" '{ print }
      $0 == "Require Import Repr." { while ((getline line < text) > 0) print line; n++ }
      END { exit n != 1 }' proofs/Goals.v >"$d/Goals.v"
  else
    cp proofs/Goals.v "$d/"
  fi
  ! cmp -s "$d/IdrisEvidenceCore_Funs.v" gen/IdrisEvidenceCore_Funs.v || { echo "$name changes nothing"; return 1; }
  # Everything before the proof of the goal still compiles, the statements included.
  built=(IdrisEvidenceCore_Funs Goals ReprProofs)
  [ "$file" != SliceProofs ] || built+=(QuoteEndProofs)
  for m in "${built[@]}"; do
    rocq c -q -Q model Idris -R "$d" IdrisRefinement "$d/$m.v" >"$d/$m.log" 2>&1 || { cat "$d/$m.log"; return 1; }
  done
  if rocq c -q -Q model Idris -R "$d" IdrisRefinement "$d/$file.v" >"$d/reject.log" 2>&1; then
    echo "$name escaped: $file compiles"; return 1
  fi
  ! grep -q 'inconsistent assumptions' "$d/reject.log" || { cat "$d/reject.log"; return 1; }
  line=$(first_error_line "$d/reject.log")
  begin=$(grep -n "^Theorem $theorem " "$d/$file.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR > b && /^Qed\.$/ { print NR; exit }' "$d/$file.v")
  test -n "$line" && test "$line" -ge "$begin" && test "$line" -le "$end" ||
    { cat "$d/reject.log"; echo "$name: the error is not inside $theorem, lines $begin-$end"; return 1; }
  # The same statement is false for the mutant. Rocq checks that it is the one of Goals.v.
  rocq c -q -Q model Idris -R "$d" IdrisRefinement "$d/Refutation.v" >"$d/refuted.log"
  printf 'Require Goals Refutation.\nCheck (Refutation.refuted : ~ Goals.%s).\n' "$goal" >"$d/Refuted.v"
  rocq c -q -Q model Idris -R "$d" IdrisRefinement "$d/Refuted.v" >"$d/goal.log"
  test "$(cat "$d/refuted.log")" = 'Closed under the global context'
  # Only what is compiled here: the rest are copies of the modules that `kernel` checks. A
  # module that is not checked again counts with its sealed parts as an axiom, so the list may
  # name the standard library, but nothing of Idris.
  # shellcheck disable=SC2046
  rocq check -o -silent -Q model Idris -R "$d" IdrisRefinement \
    $(printf ' -norec IdrisRefinement.%s' IdrisEvidenceCore_FunsExternal "${built[@]}" Refutation) \
    >"$d/check.log" 2>&1 || { cat "$d/check.log"; return 1; }
  nothing_assumed "$d/check.log"
  ! grep -E '^ +Idris' "$d/check.log" || { echo "$name: an assumption of Idris"; return 1; }
  echo "Mutant $name: rejected at $file.v:$line inside $theorem; ~ $goal proved, closed under the global context"
}

stage "Audit, goals, vectors, kernel check, mutants: at most $jobs at a time"
# A part runs in a shell of its own with -e, outside of any condition, where -e has no effect.
names=()
part() { # NAME COMMAND...
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n || true; done
  local name=$1; shift
  { set +e; (set -e; "$@") >"parts/$name.log" 2>&1; echo $? >"parts/$name.code"; } &
  names+=("$name")
}
part kernel kernel
part audit audit
mkdir parts/reviews
for f in reviews/*.v; do part "review-$(basename "$f" .v)" review "$f"; done
part vectors vectors
part goals goals
while read -r name file theorem goal; do
  part "mutant-$name" mutant "$name" "$file" "$theorem" "$goal"
done <<<"$mutants"
wait
failed=0
for name in "${names[@]}"; do
  [ "$(cat "parts/$name.code")" = 0 ] || { echo "FAIL: $name"; failed=1; }
  cat "parts/$name.log"
done
[ "$failed" = 0 ] || exit 1
echo "W12 MACHINE PASS in $(($(date +%s) - began))s (machine criteria only; semantic acceptance separate)"
