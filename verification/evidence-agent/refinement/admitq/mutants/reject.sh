#!/usr/bin/env bash
# W14: the proofs reject every mutant, and the goal that they fail at is false for it.
# For a mutant, everything that its theorem depends on compiles with the translation of the
# mutant in the place of gen/, the proof fails inside the theorem, and Refutation.v proves the
# negation of the goal, the statement being the one of GoalsAdmitQ.v.
# Usage: refinement/admitq/mutants/reject.sh BUILD [NAME]...
#   BUILD has model/, lib/, gen/, w12/ and proofs/ compiled: the directory that ../build.sh
#   prints or the one of reviews/w14/reproduce.sh. Nothing is written there.
#   Without a NAME all mutants, at most $jobs at a time: REJECT_JOBS, or the processors up to 8.
#   A module takes seconds; one that does not end in a minute is a failure, not a rejection.
# That mutants/*/gen is the translation of the mutant is checked by ../regenerate.sh.
set -euo pipefail
export LC_ALL=C
build=$(cd "${1:?usage: reject.sh BUILD [NAME]...}" && pwd)
shift
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# Mutant, the file of proofs and the theorem that must reject it, the goal refuted.
table='admit_late_revocation AdmitQProofs A2_holds A2
anchor_any_rev PageProofs Pag_holds Pag2
att_without_base BoundaryProofs Bnd2_holds Bnd2
eval_first_allow PolicyProofs Pol2_holds Pol2
lease_without_basis PolicyProofs Pol3_holds Pol3
page_first PageProofs Pag_holds Pag1
revoked_strict PolicyProofs Pol1_holds Pol1
window_sot_true BoundaryProofs Bnd1_holds Bnd1'
jobs=${REJECT_JOBS:-$(nproc)}; [ "$jobs" -le 8 ] || jobs=8

diff <(cut -d' ' -f1 <<<"$table") <(cd "$here" && ls -d -- */ | tr -d /) ||
  { echo "the table and the directories of mutants differ" >&2; exit 1; }
if [ $# -gt 0 ]; then
  for name in "$@"; do grep -q "^$name " <<<"$table" || { echo "no mutant $name" >&2; exit 1; }; done
  table=$(grep -E "^($(IFS='|'; echo "$*")) " <<<"$table")
fi
command -v rocq >/dev/null || eval "$(opam env)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# What does not depend on the functions of gen/ is taken compiled; `rocq dep` reads the sources.
mkdir "$work/fixed"
cp "$build"/lib/*.{v,vo} "$build"/gen/IdrisEvidenceCore_Types.{v,vo} "$build"/w12/{Repr,Values}.{v,vo} \
  "$build"/proofs/ReprAdmitQ.{v,vo} "$here/Cases.v" "$work/fixed/"
timeout 60 rocq c -q -Q "$build/model" Idris -R "$work/fixed" IdrisRefinement "$work/fixed/Cases.v"

first_error_line() {
  awk '/^File / { location = $0 } /^Error:/ { print location; exit }' "$1" |
    sed -n 's/^File .*line \([0-9]*\),.*/\1/p'
}

mutant() { # NAME FILE THEOREM GOAL
  local name=$1 file=$2 theorem=$3 goal=$4 d=$work/$1 f m line begin end order built=()
  local paths=(-Q "$build/model" Idris -R "$d" IdrisRefinement)
  mkdir "$d"
  cd "$d" # lia leaves its cache in the current directory
  cp "$work"/fixed/*.{v,vo} "$here/$name/gen/IdrisEvidenceCore_Funs.v" "$here/$name/Refutation.v" "$d/"
  ! cmp -s "$d/IdrisEvidenceCore_Funs.v" "$build/gen/IdrisEvidenceCore_Funs.v" ||
    { echo "$name changes nothing"; return 1; }
  for f in "$build"/{w12,proofs}/*.v; do
    [ -e "$d/${f##*/}" ] || cp "$f" "$d/"
  done
  # Everything before the file of the theorem still compiles, the statements included.
  order=$(rocq dep "${paths[@]}" -sort "$d/$file.v" "$d/Refutation.v" | tr ' ' '\n' |
    sed -n "s,^$d/\(.*\)\.v\$,\1,p")
  for m in $order; do
    [ ! -e "$d/$m.vo" ] && [ "$m" != "$file" ] && [ "$m" != Refutation ] || continue
    timeout 60 rocq c -q "${paths[@]}" "$d/$m.v" >"$d/$m.log" 2>&1 || { cat "$d/$m.log"; return 1; }
    built+=("$m")
  done
  if timeout 60 rocq c -q "${paths[@]}" "$d/$file.v" >"$d/reject.log" 2>&1; then
    echo "$name escaped: $file compiles"; return 1
  fi
  ! grep -q 'inconsistent assumptions\|Cannot find' "$d/reject.log" || { cat "$d/reject.log"; return 1; }
  line=$(first_error_line "$d/reject.log")
  begin=$(grep -n "^Theorem $theorem " "$d/$file.v" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR > b && /^Qed\.$/ { print NR; exit }' "$d/$file.v")
  test -n "$line" && test "$line" -ge "$begin" && test "$line" -le "$end" ||
    { cat "$d/reject.log"; echo "$name: the error is not inside $theorem, lines $begin-$end"; return 1; }
  # The same statement is false for the mutant. Rocq checks that it is the one of GoalsAdmitQ.v.
  timeout 60 rocq c -q "${paths[@]}" "$d/Refutation.v" >"$d/refuted.log" 2>&1 || { cat "$d/refuted.log"; return 1; }
  test "$(cat "$d/refuted.log")" = 'Closed under the global context' || { cat "$d/refuted.log"; return 1; }
  printf 'Require GoalsAdmitQ Refutation.\nCheck (Refutation.refuted : ~ GoalsAdmitQ.%s).\n' "$goal" >"$d/Refuted.v"
  timeout 60 rocq c -q "${paths[@]}" "$d/Refuted.v" >"$d/goal.log" 2>&1 || { cat "$d/goal.log"; return 1; }
  # Only what is compiled here; the rest are copies of the modules that reproduce.sh checks. A
  # module that is not checked again counts with its sealed parts as an axiom, so the list may
  # name the standard library, but nothing of Idris.
  # shellcheck disable=SC2046
  rocq check -o -silent "${paths[@]}" $(printf ' -norec IdrisRefinement.%s' Cases "${built[@]}" Refutation) \
    >"$d/check.log" 2>&1 || { cat "$d/check.log"; return 1; }
  for f in 'Constants/Inductives relying on type-in-type' \
      'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
    grep -qxF -- "* $f: <none>" "$d/check.log" || { cat "$d/check.log"; echo "$name: $f not empty"; return 1; }
  done
  ! grep -E '^ +Idris' "$d/check.log" || { echo "$name: an assumption of Idris"; return 1; }
  echo "Mutant $name: rejected at $file.v:$line inside $theorem; ~ $goal proved, closed under the global context"
}

# A mutant runs in a shell of its own with -e, outside of any condition, where -e has no effect.
while read -r name file theorem goal; do
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n || true; done
  { set +e; (set -e; mutant "$name" "$file" "$theorem" "$goal") >"$work/$name.log" 2>&1
    echo $? >"$work/$name.code"; } &
done <<<"$table"
wait
failed=0
while read -r name _; do
  [ "$(cat "$work/$name.code")" = 0 ] || { echo "FAIL: $name"; failed=1; }
  cat "$work/$name.log"
done <<<"$table"
[ "$failed" = 0 ]
