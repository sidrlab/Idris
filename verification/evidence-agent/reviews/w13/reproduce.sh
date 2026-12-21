#!/usr/bin/env bash
# W13. Run from the working tree or via tools/reproduce-at.sh --record 13 <SHA>.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
ea=verification/evidence-agent
w13=$ea/reviews/w13
prior10=$root/$ea/reviews/w10/reproduce.sh
accepted10=75e9b268ef3c64e85f0b79964bd5cd0bfd21785b
start13=b84cecdfee21720bb22826d97da8ad3c503a70f1
definitions13=c4448c278e174764d99ee3dc56faa47938f1d231
formula=f2a22e54f3bda6df878f4c7d63aed42b68da1e9d
t4r=research/evidence-agent/T4R.md
git -C "$root" log -1 --format='W13 checkout %H %s'
git -C "$root" merge-base --is-ancestor "$accepted10" "$formula"
git -C "$root" merge-base --is-ancestor "$formula" "$start13"
git -C "$root" merge-base --is-ancestor "$start13" "$definitions13"
git -C "$root" merge-base --is-ancestor "$definitions13" HEAD
git -C "$root" diff --check "$start13" HEAD
test "$(git hash-object --no-filters "$prior10")" = e5f5d19f38158f9499206b857bcc610f044e3bee
test "$(git -C "$root" rev-parse "$formula:$t4r")" = 0e7be15d7b1715000be36a034b372499659b753c
test "$(git hash-object --no-filters "$root/$t4r")" = bc08ec581f2885cb8dac5faf653ac194a72de9dc
echo "T4r: agreed formula $formula, tables and controls at W13 base"

# Line numbers refer to the pinned W2 gate. Each swap moves the actual
# checks, preserving the scopes of rq, rqT and rqD through the lease.
generate_w13() {
  test "$(git hash-object --no-filters GateA.v)" = bfddd52d88ed598ad52e5816a5f9e342c52fbc5a
  sed '177c\  if negb (wf_policy (gp_scheme p) pi) then Some invalid_policy
       178c\  else if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot' \
    GateA.v > GateW13G.v
  # Move QS5 ahead of QS2–QS4. The two closing ends are identical.
  {
    head -52 GateA.v
    sed -n '59,63p' GateA.v
    sed -n '53,58{s/else if (len/if (len/;58a\          else
      p;}' GateA.v
    tail -n +64 GateA.v
  } > GateW13Q.v
  sed '21{h;d;};22G' GateA.v > GateW13B.v
  generate GateA GateW13P '| [] => DW missing_payload' '| [] => DW malformed_payload'
  sed '103,104s/rqT/rqD/g;103s/translation None/derived_display (Some (rec_prov r))/
       107,108s/rqD/rqT/g;107s/derived_display (Some (rec_prov r))/translation None/' \
    GateA.v > GateW13T.v
  generate GateA GateW13X 'mkItem id (KX tag) (DW unsupported_type)' 'mkItem id (KX tag) (DW missing_payload)'
  generated+=(GateW13G GateW13Q GateW13B GateW13P GateW13T GateW13X)
}

# Extend the pinned W10 scenario and its W8 graph in memory. Exclude only
# the verbatim W10 log from historical whitespace checks. check_blobs
# verifies that file byte for byte. The W13 check above has no exclusions.
extend13() {
  sed \
    -e '/diff --check "\$base" HEAD/s@$@ ":(exclude)$ea/reviews/w10-review/LOCAL-$accepted10.log"@' \
    -e '/^check_blobs "\$w7"/a check_blobs "$accepted10" "[.]v$" 99\ncheck_blobs "$start13" "^$reviews/" 96\ncheck_blobs "$definitions13" "^$reviews/w13-review/" 4' \
    -e 's@w8-review/IndependentW8:9@& w10-review/IndependentW10:9 w13-review/IndependentW13:29 w13/LinkW13:12@' \
    -e '/^all=(/i generate_w13' \
    -e 's/AuditW10:44/& AuditW13:155/'
}
prior13=$(sed \
  -e '/diff --check "\$start10" HEAD$/s@$@ -- . ":(exclude)$ea/reviews/w10-review/LOCAL-$accepted10.log"@' \
  -e '/^source \/dev\/stdin/i cumulative=$(extend13 <<< "$cumulative")' \
  -e 's/^cmp w10.project _CoqProject$/head -n "$(wc -l < w10.project)" _CoqProject | cmp w10.project -/' \
  "$prior10")
# shellcheck source=/dev/null
source /dev/stdin <<< "$prior13"
test "${expected_closed[IndependentW10]}" = 9
test "${expected_closed[IndependentW13]}" = 29
test "${expected_closed[AuditW13]}" = 155
test "${expected_closed[LinkW13]}" = 12

stage 'W13 project and declarative closure'
modules13=(FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureG FirstFailureQ
  FirstFailureTStart FirstFailureTFinish FirstFailure ExamplesW13)
git -C "$root" show "$accepted10:$src/_CoqProject" > w13.project
printf '%s.v\n' "${modules13[@]}" AuditW13 >> w13.project
cmp w13.project _CoqProject
# W8 already forbids GateA*, *Alg, *Refl. Additionally compare the entire
# local closure with the one from the independent definitions review.
awk -F: '
  { deps[$1]=$2 }
  function walk(m, children, i, n) {
    if (seen[m]++) return
    print m
    n=split(deps[m],children," ")
    for (i=1;i<=n;i++) walk(children[i])
  }
  END {walk("FirstFailureSpec")}' graph.txt | sort > w13.closure
printf '%s\n' Types GenericSpec OrderInstances PolicyTypes W2Types TextSpec ManifestSpec \
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA FirstFailureSpec |
  sort | diff -u - w13.closure
echo "FirstFailureSpec: 15 declarative modules"

stage 'W13 F-002, conflicts and blind'
# Change only the gate expression in the final T4r statement. The exact
# negation must typecheck before the proof, in both copies. Keep T4r_item
# and the original T4r proof intact. Both files end with that proof.
probe13() {
  local id=$1 expr=$2 probe=Probe13_$1 control=Control13_$1
  local start proof end line file body
  read -r start end < <(declaration_range FirstFailure.v T4r)
  proof=$((start+1))
  test "$(sed -n "${proof}p" FirstFailure.v)" = Proof.
  end=$(awk -v p="$proof" 'NR>p && /^Qed\.$/ {print NR; exit}' FirstFailure.v)
  sed -n "${start}p" FirstFailure.v > "$probe.type"
  test "$(grep -cF '(gate_a p e u)' "$probe.type")" = 1
  sed "s/(gate_a p e u)/($expr)/" "$probe.type" > "$probe.changed"
  {
    head -n "$((start-1))" FirstFailure.v
    echo 'From Idris Require LinkW13.'
    sed -e "s/^Theorem T4r : /Check (LinkW13.refute_$id : ~ (/" \
        -e '$s/\.$/))./' "$probe.changed"
  } > "$probe.prefix"
  for file in "$control" "$probe"; do
    {
      cat "$probe.prefix"
      if [[ $file == "$control" ]]; then cat "$probe.type"; else cat "$probe.changed"; fi
      sed -n "$proof,${end}p" FirstFailure.v
    } > "$file.v"
  done
  echo "-- T4r: $expr"
  rocq compile -q -Q . Idris "$control.v" > "$control.log" 2>&1 ||
    { cat "$control.log"; exit 1; }
  grep -qF "LinkW13.refute_$id" "$control.log"
  echo "Control compiled and negation checked: LinkW13.refute_$id"
  expect_reject "$probe" T4r "$probe.log"
  line=$(first_error_line "$probe.log")
  grep -qF "File \"./$probe.v\", line $line," "$probe.log"
  body=$(grep -n '^Proof\.$' "$probe.v" | tail -1 | cut -d: -f1)
  test "$line" -gt "$body" && test "$line" -le "$(wc -l < "$probe.v")" ||
    { echo "Failure outside proof of T4r"; exit 1; }
  echo "FirstFailure.v:$((proof + line - body)) (T4r, $id)"
}
for id in G Q B P T X; do probe13 "$id" "GateW13$id.gate_a p e u"; done
probe13 blind 'IndependentW10.blind (gate_a p e u)'
sha1sum --quiet -c pristine.sha1

stage 'W13 signatures, assumptions and audit tables'
for m in "${modules13[@]}" LinkW13; do
  awk -v m="$m" '/^[[:space:]]*(Inductive|Record|Fixpoint|Definition|Lemma|Theorem|Corollary|Example|Proposition|Fact|Remark)[[:space:]]/ {
    print m "." $2 }' "$m.v"
done | sort > w13.declared
for kind in checked audited; do
  if [[ $kind == checked ]]; then pattern='(Check @|Print )'; else pattern='(Print Assumptions )'; fi
  {
    sed -nE "s/^$pattern([^ ]+)\.$/\2/p" AuditW13.v
    sed -nE "s/^$pattern([^ ]+)\.$/LinkW13.\2/p" LinkW13.v
  } | sort > "w13.$kind"
done
(w8=$w13; names all) > w13.names
for list in w13.checked w13.audited w13.names; do diff -u w13.declared "$list"; done
sed -e '/^Closed under the global context$/d' -e 's/[[:space:]]*$//' \
  AuditW13.log LinkW13.log > w13.signatures
diff -u "$root/$w13/STATEMENTS.txt" w13.signatures
echo "W13: $(wc -l < w13.declared) matching declarations, signatures, assumptions and table names"
echo "W13 MACHINE PASS in $(( $(date +%s) - began ))s (machine criteria only)"
