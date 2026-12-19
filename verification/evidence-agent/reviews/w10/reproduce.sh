#!/usr/bin/env bash
# W10. Run from the working tree, or via tools/reproduce-at.sh --record 10 <SHA>.
# All compilation and mutations take place in the temporary directory of W8.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
start10=d291f6b7de947f944f0c5fca71c7e229689594c1
accepted8=34f4b7dce0afd70b010084e6d8554bf779b226ad
ea=verification/evidence-agent
w10=$ea/reviews/w10
prior=$root/$ea/reviews/w8/reproduce.sh
git -C "$root" log -1 --format='W10 checkout %H %s'
git -C "$root" merge-base --is-ancestor "$accepted8" "$start10"
git -C "$root" merge-base --is-ancestor "$start10" HEAD
git -C "$root" diff --check "$start10" HEAD
git -C "$root" diff --stat "$start10" HEAD
test "$(git hash-object --no-filters "$prior")" = ff4a3d23c894c05d04ae94889be1d1553f96569e

# Extend the pinned cumulative scenario in memory. Keep its W8 base for its
# own source guards. Check whitespace since that base in evidence-agent
# (unrelated product files have since changed), and since W10 above globally.
# Include the new regression and audit in the same graph, build and kernel run.
cumulative=$(sed \
  -e 's/W8 candidate/W8 cumulative check at/' \
  -e '/diff --check "\$base" HEAD$/s/$/ -- "$ea"/' \
  -e '/diff --stat "\$base" HEAD$/s/$/ -- "$ea"/' \
  -e '/^check_blobs "\$w7"/a check_blobs "$accepted8" "[.]v$" 95\ncheck_blobs "$start10" "^$reviews/" 88' \
  -e 's@w8/LinkW8:19@w8/LinkW8:19 w8-review/IndependentW8:9@' \
  -e 's/AuditE0a:465/AuditE0a:465 AuditW10:44/' \
  -e 's/^roots=();/roots=(Idris.Statements);/' "$prior")
# shellcheck source=/dev/null
source /dev/stdin <<< "$cumulative"
test -s pristine.sha1
test "${expected_closed[IndependentW8]}" = 9
test "${expected_closed[AuditW10]}" = 44
test "${roots[0]}" = Idris.Statements

stage 'W10 project, signatures and audit tables'
git -C "$root" show "$accepted8:$src/_CoqProject" > w10.project
printf '%s\n' GateAComplete.v ExamplesW10.v OmissionsW10.v AuditW10.v >> w10.project
cmp w10.project _CoqProject
# Match declarations, the two lists of commands and all marked names in
# AUDIT.md. The W8 parser also rejects malformed qualified identifiers.
for m in GateAComplete ExamplesW10 OmissionsW10; do
  awk -v m="$m" '/^[[:space:]]*(Lemma|Theorem|Corollary|Example|Proposition|Fact|Remark)[[:space:]]/ {
    print m "." $2 }' "$m.v"
done | sort > w10.declared
sed -n 's/^Check @\(.*\)\.$/\1/p' AuditW10.v | sort > w10.checked
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW10.v | sort > w10.audited
(w8=$w10; names all) > w10.names
for list in w10.checked w10.audited w10.names; do diff -u w10.declared "$list"; done
sed -e '/^Closed under the global context$/d' -e 's/[[:space:]]*$//' AuditW10.log > w10.signatures
cmp "$root/$w10/STATEMENTS.txt" w10.signatures
echo "W10: $(wc -l < w10.declared) matching declarations, signatures, assumptions and table names"

stage 'W10 F-001: individual gate outputs'
# Compile the original source through the target's Qed with a Check that
# the refutation negates exactly the mutated type. Then change just the
# gate result in the statement. Never rebuild an accepted module here.
probe_output() {
  local part=$1 why=$2 target=T4c_$1 control=Control_$1 probe=Probe_$1
  local start proof end line log=$probe.log
  test "$(grep -c "^Theorem $target :" GateAComplete.v)" = 1
  start=$(grep -n "^Theorem $target :" GateAComplete.v | cut -d: -f1)
  proof=$(awk -v s="$start" 'NR>s && /^Proof\.$/ {print NR; exit}' GateAComplete.v)
  end=$(awk -v s="$proof" 'NR>s && /^Qed\.$/ {print NR; exit}' GateAComplete.v)
  sed -n "$start,$((proof-1))p" GateAComplete.v > "$probe.type"
  test "$(grep -cF 'gate_a p e u = UnitOk h items' "$probe.type")" = 1
  sed "s/gate_a p e u =/OmissionsW10.omit_$part $why (gate_a p e u) =/" \
    "$probe.type" > "$probe.changed"
  {
    head -n "$((start-1))" GateAComplete.v
    echo 'From Idris Require OmissionsW10.'
    sed -e "1s/^Theorem $target : /Check (OmissionsW10.refute_$part $why : ~ (/" \
        -e '$s/\.$/))./' "$probe.changed"
  } > "$probe.prefix"
  for copy in "$control" "$probe"; do
    {
      cat "$probe.prefix"
      if [[ $copy == "$control" ]]; then cat "$probe.type"; else cat "$probe.changed"; fi
      sed -n "$proof,${end}p" GateAComplete.v
    } > "$copy.v"
  done
  echo "-- $target: OmissionsW10.omit_$part $why"
  rocq compile -q -Q . Idris "$control.v" > "$control.log" 2>&1 ||
    { cat "$control.log"; exit 1; }
  grep -qF "OmissionsW10.refute_$part" "$control.log"
  echo "Control compiled and refutation type checked: OmissionsW10.refute_$part"
  expect_reject "$probe" "$target" "$log"
  # W8's declaration check also includes the statement. Here require the
  # first error to point into the proof itself, in this very file.
  line=$(first_error_line "$log")
  grep -qF "File \"./$probe.v\", line $line," "$log"
  proof=$(grep -n '^Proof\.$' "$probe.v" | tail -1 | cut -d: -f1)
  test "$line" -gt "$proof" && test "$line" -le "$(wc -l < "$probe.v")" ||
    { echo "Failure outside proof of $target"; exit 1; }
  echo "GateAComplete.v:$((start + line - $(grep -n "^Theorem $target :" "$probe.v" | cut -d: -f1))) ($target)"
}
probe_output unit invalid_unit
probe_output Q missing_entry
probe_output T missing_record
sha1sum --quiet -c pristine.sha1
echo "W10 MACHINE PASS in $(( $(date +%s) - began ))s (machine criteria only)"
