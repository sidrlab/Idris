#!/usr/bin/env bash
# The nine mutants of the W11 task, three at a time.
# Usage: run.sh LIBRARY [ID...]
# LIBRARY is the build directory of ../reproduce.sh with every module compiled.
# Each mutant has a directory of its own: the changed module and the ones after it
# are compiled anew, the modules before it are links to the library. Checked:
#   1. the modules between the change and the target compile;
#   2. <Id>.v refutes the changed formula on the example of the task without
#      assumptions, and does not compile against the library itself;
#   3. the target module fails, and its first error is inside the proof of the
#      named statement of W11.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
library=$(cd "$1" && pwd)
source "$here/../../rocq-9.3.1/port.sh"   # replace
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mapfile -t project < <(sed -n 's/\.v$//p' "$library/_CoqProject")
compile() {   # module log
  rocq compile -q -w -abstract-large-number -Q . Idris "$1.v" > "$2" 2>&1
}
must() {   # module: it has to compile
  compile "$1" "$1.log" || { echo "$1 does not compile"; cat "$1.log"; exit 1; }
}
refuted() {   # id: the refutation, on the mutant and against the library
  must "$1"
  test "$(grep -c '^Closed under the global context$' "$1.log")" = 1
  cp "$here/$1.v" "$work/control/"
  if (cd "$work/control" && compile "$1" "$1.log"); then
    echo "$1.v also compiles without the change"; exit 1
  fi
  echo "$1.v: the changed formula is refuted, closed; the original one is not"
}
rejected() {   # module statement: the first error is inside this proof
  local line start proof
  if compile "$1" "$1.log"; then echo "Escaped: $1 compiles"; exit 1; fi
  ! grep -q 'inconsistent assumptions' "$1.log" || { cat "$1.log"; exit 1; }
  line=$(awk '/^File / { l = $0 } /^Error:/ { print l; exit }' "$1.log" |
    sed -n "s/^File \"\.\/$1\.v\", line \([0-9]*\),.*/\1/p")
  test -n "$line" || { cat "$1.log"; exit 1; }
  start=$(grep -nE "^(Lemma|Theorem) $2( |:|\$)" "$1.v" | cut -d: -f1)
  proof=$(awk -v s="$start" 'NR >= s && /^Proof\./ { print NR; exit }' "$1.v")
  # The proof ends at its Qed, on a line of its own or at the end of a line.
  awk -v p="$proof" -v l="$line" 'NR >= p && /(^|[[:space:]])Qed\.$/ { exit !(l >= p && l <= NR) }' "$1.v" ||
    { echo "Failure at $1.v:$line, outside of the proof of $2"; cat "$1.log"; exit 1; }
  echo "$1.v:$line ($2) rejects it: $(sed -n "${line}s/^ *//p" "$1.v")"
}
change() {   # module old new: the only occurrence
  local source; source=$(cat "$1.v"; printf .)
  replace source "$2" "$3"
  printf %s "${source%.}" > "$1.v"
  echo "$1.v: $(diff "$library/$1.v" "$1.v" | grep -c '^>' || true) lines changed"
}
enter() {   # id module: a directory with links to the modules before this one
  mkdir "$work/$1"; cd "$work/$1"
  local m
  for m in "${project[@]}"; do
    [[ $m != "$2" ]] || break
    ln -s "$library/$m.vo" .
  done
  cp "$here/$1.v" "$here/CaseBase.v" .
}
chain() { local m; for m in "$@"; do [[ -e $m.v ]] || cp "$library/$m.v" .; must "$m"; done; }

SX() {
  enter SX CodecSpec; cp "$library/CodecSpec.v" .
  change CodecSpec '| SX pid g body => enc fFrame (g, (pid, body))' '| SX pid g body => enc fFrame (g, (pid, []))'
  chain CodecSpec CaseBase CodecAlg CodecRefl CodecTextRefl CodecTypesAlg
  refuted SX; cp "$library/CodecTypesRefl.v" .; rejected CodecTypesRefl laws_sitem
}
End() {
  enter End CodecAlg; cp "$library/CodecAlg.v" .
  change CodecAlg 'match p b with Some (v, []) => Some v' 'match p b with Some (v, _) => Some v'
  chain CodecAlg CaseBase
  refuted End; cp "$library/CodecRefl.v" .; rejected CodecRefl dec_c2
}
# The tests of the next two stay in the term without effect, so that the proof of
# C1 goes through and the proof of C2 has to reject the change.
Utf8() {
  enter Utf8 CodecAlg; cp "$library/CodecAlg.v" .
  change CodecAlg '&& beqb (utf8_scalar (sc_value h)) h' '&& (beqb (utf8_scalar (sc_value h)) h || true)'
  chain CodecAlg CaseBase CodecRefl
  refuted Utf8; cp "$library/CodecTextRefl.v" .; rejected CodecTextRefl pScalar_inv
}
Order() {
  enter Order CodecAlg; cp "$library/CodecAlg.v" .
  change CodecAlg 'pIf (incr lt) (pList p).' 'pIf (fun l => incr lt l || true) (pList p).'
  chain CodecAlg CaseBase CodecTypesAlg
  refuted Order; cp "$library/CodecRefl.v" .; rejected CodecRefl laws_set
}
Tag() {
  enter Tag CodecTypesAlg; cp "$library/CodecTypesAlg.v" .
  change CodecTypesAlg '=> Some (SQ pid ev off len preq)
    | None => None' '=> Some (SQ pid ev off len preq)
    | None => Some (SX pid g body)'
  chain CodecTypesAlg CaseBase
  refuted Tag; cp "$library/CodecTypesRefl.v" .; rejected CodecTypesRefl laws_sitem
}
Length() {
  enter Length CodecSpec; cp "$library/CodecSpec.v" .
  change CodecSpec 'mkFormat (fun v => be 8 (length v) ++ v) (fun v => bounded (length v)).' \
    'mkFormat (fun v => v) (fun v => bounded (length v)).'
  chain CodecSpec CaseBase CodecAlg
  refuted Length; cp "$library/CodecRefl.v" .; rejected CodecRefl laws_bytes
}
Label() {
  enter Label CodecSpec; cp "$library/CodecSpec.v" .
  change CodecSpec '| LInputH => "idris:e0:input-H"' '| LInputH => "idris:e0:input-O"'
  chain CodecSpec CaseBase CodecAlg CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl TheoremsCodec
  refuted Label; cp "$library/TheoremsObj.v" .; rejected TheoremsObj labels_distinct
}
# Both writing and reading are reversed. C1–C4 hold for this mutant.
Endian() {
  enter Endian CodecSpec; cp "$library/CodecSpec.v" "$library/CodecRefl.v" .
  change CodecSpec 'be j (n / 256) ++ [byte n]' 'byte n :: be j (n / 256)'
  change CodecSpec 'fold_left (fun a x => a * 256 + byte_nat x) b 0' \
    'fold_right (fun x a => a * 256 + byte_nat x) 0 b'
  local old; old=$(sed -n '/^Lemma be_length k/,/^Lemma pow256 k/p' CodecRefl.v | sed '$d')
  change CodecRefl "$old" "$(sed '1,/\*)$/d' "$here/EndianLemmas.v")"
  chain CodecSpec CaseBase CodecAlg CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl \
    TheoremsCodec TheoremsObj
  refuted Endian; cp "$library/TheoremsOrder.v" .; rejected TheoremsOrder be_order
}
# Only a copy of the gate is changed. The proof of the width of aoff is taken from
# TheoremsEncQ word for word: with the shift 0 it passes, with 2^64 it fails.
Aoff() {
  enter Aoff ''
  cp "$library/GateA.v" GateShift.v
  local gate shift name header proof
  gate=$(cat GateShift.v; printf .)
  replace gate 'let start := base e + off in' 'let start := shift + (base e + off) in'
  replace gate $'\nDefinition admitQ ' $'\nSection Shift.\nVariable shift : nat.\nDefinition admitQ '
  printf '%sEnd Shift.\n' "${gate%.}" > GateShift.v
  diff "$library/GateA.v" GateShift.v || true
  must GateShift; refuted Aoff
  header=$(sed -n '/^From Stdlib/,/^Local Opaque Nat.pow\.$/p' "$library/TheoremsEncQ.v")
  proof=$(sed -n '/^Lemma admitQ_aoff /,/^Qed\.$/p' "$library/TheoremsEncQ.v")
  replace proof 'admitQ p m pi c t' 'admitQ @ p m pi c t'
  for shift in 0 '(2 ^ 64)'; do
    name=Probe; [[ $shift != 0 ]] || name=Control
    printf '%s\nFrom Idris Require Import GateARefl GateShift.\n%s\n' "$header" "${proof/@/$shift}" > "$name.v"
  done
  must Control; echo "Control.v: the proof passes for GateShift with the shift 0"
  rejected Probe admitQ_aoff
}

mkdir "$work/control"
ln -s "$library"/*.vo "$work/control/"
cp "$here/CaseBase.v" "$work/control/"
(cd "$work/control" && must CaseBase)
ids=("${@:2}")
(( ${#ids[@]} )) || ids=(SX End Utf8 Order Tag Length Label Endian Aoff)
for id in "${ids[@]}"; do
  while (( $(jobs -rp | wc -l) >= 3 )); do wait -n || true; done
  (set -e; SECONDS=0; "$id"; echo "$id: PASS in ${SECONDS}s") > "$work/$id.out" 2>&1 &
done
wait || true
failed=0
for id in "${ids[@]}"; do
  printf -- '-- %s: %s\n' "$id" "$(sed -n '1s/^(\* \([^*]*[^ *]\).*/\1/p' "$here/$id.v")"
  cat "$work/$id.out"
  tail -n 1 "$work/$id.out" | grep -q "^$id: PASS" || { echo "$id: FAIL"; failed=1; }
done
exit "$failed"
