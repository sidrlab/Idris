#!/usr/bin/env bash
# W14 clean reproduction: the proof of admit_q (rocq/W14_STATUS.md, "Задание").
# Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w14/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a temporary
# directory, so the working tree of the caller is never read.
# Only Rocq is needed. Not checked here, because CI has no Charon, Aeneas and Rust:
#   - that gen/ and mutants/*/gen are the translation of the Rust source
#     (refinement/admitq/regenerate.sh --check);
#   - that Rust gives the values of vectors/vectors.txt (refinement/admitq/build.sh).
# The proofs of W12 are those of the accepted commit, built here on the library and the
# translation of W14; the mutants and the examples of W12 are about its own translation, and the
# scenario of W12 checks them. The regressions of the reviews of W0-W8 are not built, as in W12.
# After the build the independent parts run at the same time, at most $jobs of them.
set -euo pipefail
shopt -s nullglob
export LC_ALL=C
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=310430438d9a2b77caa78699cf774313d348f198     # the last merge of p1 into the stage
accepted=34f4b7dce0afd70b010084e6d8554bf779b226ad # W0-W8
pilot=99d7b8e586d0cf7b4578504aa285b1ff22acc974    # W12, the tag e0a-w12-accepted
slice=d015723cf9fbbf006536469847f5191b4e285b3a    # the Rust code of admit_q
ea=verification/evidence-agent
ref=$root/$ea/refinement/admitq
jobs=$(nproc); [ "$jobs" -le 8 ] || jobs=8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
stage() { printf '\n== %s (%ss)\n' "$1" "$(($(date +%s) - began))"; }
die() { echo "FAIL: $*" >&2; exit 1; }

stage 'Revision and environment'
git -C "$root" log -1 --format='W14 candidate %H %s'
git -C "$root" merge-base --is-ancestor "$base" HEAD || die "$base is not an ancestor"
# Output of tools is stored unedited.
git -C "$root" diff --check "$base" HEAD -- . ":!$ea/refinement/admitq/gen" \
  ":!$ea/refinement/admitq/mutants/*/gen/*" ":!*.patch"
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
unchanged() { # COMMIT NUMBER PATH...: the .v and .txt files of the commit, as many as named
  local commit=$1 number=$2 n=0 header path
  shift 2
  git -C "$root" cat-file -e "$commit^{commit}" || die "no commit $commit"
  while IFS=$'\t' read -r header path; do
    [[ $path == *.v || $path == *.txt ]] || continue
    test "$(git hash-object --no-filters "$root/$path")" = "${header##* }" || die "$path differs from $commit"
    n=$((n + 1))
  done < <(git -C "$root" ls-tree -r "$commit" -- "$@")
  test "$n" = "$number" || die "expected $number accepted files, found $n"
}
unchanged "$accepted" 78 "$ea/rocq/"
echo "The 78 modules of W0-W8 at $accepted"
unchanged "$pilot" 19 "$ea"/refinement/{lib,proofs,vectors}/
echo "The 19 files of lib/, proofs/ and vectors/ of W12 at $pilot"
# Not "! diff | grep": with pipefail the code of diff, 1 for any difference, hides that of grep.
for f in "$ref"/../lib/*.v; do
  lost=$(diff "$f" "$ref/lib/${f##*/}" | grep '^<' || true)
  test -z "$lost" || die "lib/${f##*/} lost lines of W12: $lost"
done
echo 'The library of W14 has every line of the library of W12'
n=0
while read -r blob path; do
  test "$(git -C "$root" rev-parse "$slice:$path")" = "$blob" || die "blob of $path at $slice"
  n=$((n + 1))
done < <(sed -n -E '/^[0-9a-f]{40} /p' "$ref/gen/MANIFEST.txt")
test "$n" = 10 || die "expected 10 files of the slice, found $n"
for d in gen mutants; do
  grep -qx "slice $slice" "$ref/$d/MANIFEST.txt" || die "$d/ is of another slice"
  # Every stored output is named: a file that MANIFEST.txt leaves out would not be checked.
  diff <(cd "$ref/$d" && find . -path '*gen/*.v' -o -name '*.patch' -o -name 'IdrisEvidenceCore_*.v' | sort) \
    <(sed -n -E 's,^[0-9a-f]{64}  (\./.*),\1,p' "$ref/$d/MANIFEST.txt" | sort) || die "files of $d/MANIFEST.txt"
  (cd "$ref/$d" && grep -E '^[0-9a-f]{64}  \./' MANIFEST.txt | sha256sum -c --quiet)
done
echo "The $n files of the slice $slice; gen/ and mutants/ have the bytes of their MANIFEST.txt"

stage 'Build'
mkdir "$work"/{model,lib,gen,cases,w12,proofs,reviews,vectors,parts}
cp "$root/$ea/rocq/"*.v "$work/model/"
for d in lib gen proofs; do cp "$ref/$d/"*.v "$work/$d/"; done
# As in build.sh: the examples and the audit of W12 are about its own translation.
w12=(Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs Values)
for m in "${w12[@]}"; do cp "$ref/../proofs/$m.v" "$work/w12/"; done
cp "$ref/../vectors/Vectors.v" "$ref/vectors/VectorsAdmitQ.v" "$work/vectors/"
cp "$root/$ea"/reviews/{w12,w14}-review/*.v "$work/reviews/"
for m in admit_q admit_q_examples; do
  git -C "$root" show "$slice:crates/evidence-core/tests/model/$m.v" >"$work/cases/$m.v"
done
cd "$work"
paths=(-Q model Idris)
for d in lib gen cases w12 proofs reviews; do paths+=(-R "$d" IdrisRefinement); done
# The templates of the external files are axioms by design; nothing may load them.
rm gen/*_Template.v
own=(lib/*.v gen/*.v cases/*.v w12/*.v proofs/*.v reviews/*.v)
# Of the model only what the own files need. AuditW14 is compiled below, for its output.
mapfile -t files < <(rocq dep "${paths[@]}" -sort "${own[@]}" | tr ' ' '\n' | grep . | grep -v AuditW14)
{ printf -- '%s %s %s\n' "${paths[@]}"; printf '%s\n' "${files[@]}"; } >_CoqProject
rocq makefile -f _CoqProject -o Makefile.rocq >makefile.log 2>&1 || { cat makefile.log; exit 1; }
make -f Makefile.rocq -j"$jobs" --output-sync=target >build.log 2>&1 || { cat build.log; exit 1; }
for f in "${files[@]}"; do test -s "${f%.v}.vo" || die "$f is not compiled"; done
echo "${#files[@]} modules, $(printf '%s\n' "${files[@]}" | grep -c '^model/') of them of the model"
# The modules of the reviewers print the assumptions of their results. Whatever the build
# prints, every result is closed: anything else would be a list of axioms.
printed=$(cat "${files[@]}" | grep -c '^Print Assumptions ')
test "$(cat reviews/*.v | grep -c '^Print Assumptions ')" -gt 0
test "$(grep -c '^Closed under the global context$' build.log)" = "$printed" ||
  { grep -A5 '^Axioms:' build.log; die 'a result printed by the build is not closed'; }
echo "Reviews: $(ls reviews/*.v | wc -l) modules; $printed of $printed results printed by the build closed"

# --- The parts. Each prints its report; a nonzero code is a failure.

audit() {
  # admit_q, every lemma, theorem and example of proofs/ and w12/, and nothing else.
  local n
  { echo IdrisEvidenceCore_Funs.admit_admit_q
    grep -hoE "^ *(Local |Global |#\[[a-z]+\] )?(Lemma|Theorem|Example|Fact|Remark|Corollary|Proposition) [A-Za-z0-9_']+" \
      w12/*.v proofs/*.v | awk '{ print $NF }'; } | sort >parts/declared
  sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' proofs/AuditW14.v | sort >parts/audited
  diff parts/declared parts/audited
  n=$(wc -l <parts/audited)
  mkdir parts/audit
  cp proofs/AuditW14.v parts/audit/
  rocq c -q "${paths[@]}" parts/audit/AuditW14.v >parts/audit.out
  test "$(grep -c '^Closed under the global context$' parts/audit.out)" = "$n"
  test "$(wc -l <parts/audit.out)" = "$n"
  echo "Print Assumptions: admit_q and $((n - 1)) results of proofs/, W12 included, closed under the global context"
}

goals() { # STAGE STATEMENTS MODULE...
  # The table of goals of AUDIT.md of the stage: column 2 the statements of the module STATEMENTS,
  # column 3 the theorem. Rocq checks that the theorem has their conjunction for its type.
  local report=$root/$ea/reviews/$1/AUDIT.md statements=$2 d=parts/goals-$1 of=$1 file n
  shift 2
  mkdir "$d"
  for file in {w12,proofs}/"$statements.v"; do [ ! -e "$file" ] || break; done
  awk -F'|' '
    /^<!-- rocq-names: goals -->$/ { on = 1; next }
    /^<!-- \/rocq-names -->$/ { on = 0 }
    on && /^\|/ && $3 ~ /`/ { print $3 "|" $4 }' "$report" | tr -d ' `' >"$d/rows"
  tr '|,' '\n\n' <"$d/rows" | grep "^$statements\\." | sed 's/^[^.]*\.//' | sort >"$d/listed"
  sed -n -E 's/^Definition ([A-Za-z0-9_]+) : Prop :=.*/\1/p' "$file" | sort >"$d/stated"
  diff "$d/stated" "$d/listed"
  { echo "Require $statements $*."
    sed -E 's,^(.*)\|(.*)$,Check (\2 : \1).,; s,\,, /\\ ,g' "$d/rows"; } >"$d/Rows.v"
  rocq c -q "${paths[@]}" "$d/Rows.v" >"$d/rows.out"
  n=$(wc -l <"$d/rows")
  test "$n" -gt 0; test "$(grep -c '^Check' "$d/Rows.v")" = "$n"
  echo "Goals: the $(wc -l <"$d/stated") statements of $statements.v are the types of $n theorems, as AUDIT.md of $of says"
}

vectors() {
  # The string that Rocq prints, without the frame around it. VectorsAdmitQ uses Vectors of W12.
  local m expected
  for m in Vectors VectorsAdmitQ; do
    [ "$m" = Vectors ] && expected=$ref/../vectors/vectors.txt || expected=$ref/vectors/vectors.txt
    rocq c -q "${paths[@]}" -R vectors IdrisRefinement "vectors/$m.v" >"parts/$m.raw"
    sed -e '1s/^ *= "//' -e '/^" *$/,$d' "parts/$m.raw" >"parts/$m.txt"
    diff "$expected" "parts/$m.txt"
    echo "Vectors: Rocq computes the $(wc -l <"parts/$m.txt") lines of $m"
  done
}

kernel() { # NAME FILE...
  # The files with everything they depend on, checked again from the compiled modules.
  local name=$1 f log=parts/check-$1.log item roots=()
  shift
  for f in "$@"; do f=${f##*/}; roots+=("IdrisRefinement.${f%.v}"); done
  rocq check -o -silent "${paths[@]}" "${roots[@]}" >"$log" 2>&1 || { cat "$log"; return 1; }
  for item in Axioms 'Constants/Inductives relying on type-in-type' \
      'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
    grep -qxF -- "* $item: <none>" "$log" || { cat "$log"; echo "rocq check: $item not empty"; return 1; }
  done
  printf '%s\n' "$@" >"parts/kernel-$name.files"
  echo "rocq check -o, $name: $# modules with all they depend on, no axioms"
}

stage "Kernel check, audit, goals, vectors, mutants: at most $jobs at a time"
# A part runs in a shell of its own with -e, outside of any condition, where -e has no effect.
names=()
part() { # NAME COMMAND...
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n || true; done
  local name=$1; shift
  { set +e; (set -e; "$@") >"parts/$name.log" 2>&1; echo $? >"parts/$name.code"; } &
  names+=("$name")
}
# The kernel check is split where a module takes long; what they share is checked in each part.
mapfile -t rest < <(printf '%s\n' "${files[@]}" | grep -v '^model/\|^reviews/\|^cases/\|^proofs/ExamplesAdmitQ\.v$')
part kernel-review kernel review reviews/IndependentW1[34]*.v
part kernel-examples kernel examples cases/*.v proofs/ExamplesAdmitQ.v
part kernel-proofs kernel proofs "${rest[@]}"
part kernel-review-w12 kernel review-w12 reviews/IndependentW12*.v
part audit audit
# Mutants have processes of their own; half of the jobs leaves the rest to the parts above.
part mutants env REJECT_JOBS=$(((jobs + 1) / 2)) "$ref/mutants/reject.sh" "$work"
part vectors vectors
part goals goals w14 GoalsAdmitQ ReprAdmitQProofs PolicyProofs BoundaryProofs PageProofs AdmitQProofs
part goals-w12 goals w12 Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs
wait
failed=0
for name in "${names[@]}"; do
  [ "$(cat "parts/$name.code")" = 0 ] || { echo "FAIL: $name"; failed=1; }
  cat "parts/$name.log"
done
[ "$failed" = 0 ] || exit 1
# Together the parts of the kernel check name every own module once.
diff <(printf '%s\n' "${files[@]}" | grep -v '^model/' | sort) <(cat parts/kernel-*.files | sort) ||
  die 'a module is not in the kernel check'
echo "W14 MACHINE PASS in $(($(date +%s) - began))s (machine criteria only; semantic acceptance separate)"
