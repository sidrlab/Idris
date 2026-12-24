#!/usr/bin/env bash
# W11 on Rocq 9.3.1. Run on an exact revision:
#   tools/reproduce-at.sh --record 11 <SHA>
# The pinned scenario of W0–W13 on 9.3.1 is extended in memory: the modules, the
# regressions and the audits of W11 enter its graph, build and kernel check. The
# stages after it check what belongs to W11 alone. Needs python3 for the tables
# of CODEC.md.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
ea=verification/evidence-agent
w11=$ea/reviews/w11
review11=$ea/reviews/w11-review
codec=research/evidence-agent/CODEC.md
tables=research/evidence-agent/codec-review
accepted13=a4e955085ec2432b1278e67ee8618a8813c93f1a
approved=b1a13920a987207a06ab7b0733921e023399f95e      # CODEC.md, DECISION §59
start11=7433f0cd81a8c1f83de294fcffbb0e22ff1ecbe2       # DECISION §60
definitions11=1528583a1b259d1fc8a2f8393673623746fde91d # the reviewed CodecSpec
reviewed11=86db8018496ffa644175de62505b734dea4ac3ab    # both definitions reviews
# shellcheck source=../rocq-9.3.1/port.sh
source "$root/$ea/reviews/rocq-9.3.1/port.sh"

git -C "$root" log -1 --format='W11 checkout %H %s'
previous=$accepted13
for revision in "$approved" "$start11" "$definitions11" "$reviewed11" HEAD; do
  git -C "$root" merge-base --is-ancestor "$previous" "$revision"
  previous=$revision
done
# Recorded logs keep the trailing spaces of Rocq; they are compared as blobs.
git -C "$root" diff --check "$start11" HEAD -- . ":(exclude)$ea/reviews/*/LOCAL-*.log" \
  ":(exclude)$review11/VERIFICATION-*.log"
for file in "$codec" "$tables"/{CodecTables.v,CheckFormat.v,CheckGate.v,check_tables.py,reproduce.sh}; do
  test "$(git hash-object --no-filters "$root/$file")" = "$(git -C "$root" rev-parse "$start11:$file")" ||
    { echo "$file differs from the W11 base"; exit 1; }
done
# The approved text and the current one differ in the sentence about the status.
diff <(git -C "$root" show "$approved:$codec" | sed 3d) <(sed 3d "$root/$codec")
echo "CODEC.md: the text approved by DECISION §59 but line 3; tables as at the W11 base"
prior931=$root/$ea/reviews/rocq-9.3.1/reproduce.sh
test "$(git hash-object --no-filters "$prior931")" = 90747d2220f1896e5086a4a35a9ca3ab2e9d7155

modules11=(CodecSpec CodecAlg CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl
  TheoremsCodec TheoremsObj TheoremsOrder TheoremsArea TheoremsEnc TheoremsEncQ TheoremsEncT
  TheoremsExact ExamplesW11 ExamplesEnc ExamplesEncQ ExamplesEncT ExamplesTypes OmissionsW11)

# The tables of the analysis, for LinkW11.
generate_w11() {
  cp "$root/$tables/CodecTables.v" .
  generated+=(CodecTables)
}
# The first review was written for the formulas of 25a4499. Its regression is built
# as in reproduce-independent-2.sh of the second one: two proofs adapted, the
# corollary of the old Obj_codec left out. TablesW11 states every row of CODEC.md
# about CodecSpec.
port_W11() {   # in the build directory
  local source start
  source=$(cat IndependentW11.v; printf .)
  replace source 'split; [intros t _; apply K|intros t _; apply L].' 'split; [intros t _; apply K|exact L].'
  replace source 'Proof. intros L ds T F n I B H. apply C4_from_C3; auto. intro m. apply H. Qed.' \
    'Proof. exact C4_from_C3. Qed.'
  replace source $'Print Assumptions Obj_codec_holds.\n' ''
  start=${source%%Corollary Obj_codec_holds*}
  source=$start${source#*Corollary Obj_codec_holds*Qed.$'\n'}
  printf %s "${source%.}" > IndependentW11.v
  python3 -I "$root/$review11/tables_to_rocq.py" "$root/$codec" . > TablesW11.v
  regressions+=(TablesW11); expected_closed[TablesW11]=192
}
extend11() {   # the text of W8, extended by W10, W13 and 9.3.1
  replace cumulative 'check_blobs "$start931" "^$reviews/" 109' \
    'check_blobs "$start931" "^$reviews/" 109
check_blobs "$start11" "[.]v$" 113
check_blobs "$start11" "^$reviews/" 114
check_blobs "$reviewed11" "^$reviews/w11-review/" 10'
  replace cumulative 'w13-review/IndependentW13Final:7' 'w13-review/IndependentW13Final:7
  w11-review/IndependentW11:26 w11-review/IndependentW11Defs2:11 w11-review/IndependentW11Enc:3
  w11/LinkW11:58'
  replace cumulative $'\nport_IndependentW5\n' $'\nport_IndependentW5\nport_W11\n'
  replace cumulative $'\ngenerate_w13\n' $'\ngenerate_w13\ngenerate_w11\n'
  replace cumulative 'AuditW13:155' 'AuditW13:155 AuditW11:127 AuditW11Lemmas:193'
}
extend_scenario11() {   # the text of W13
  replace scenario 'cmp w13.project _CoqProject' \
    'head -n "$(wc -l < w13.project)" _CoqProject | cmp w13.project -'
}
prior11=$(cat "$prior931")
replace prior11 'logs='"'"'":(exclude)$ea/reviews/*/LOCAL-*.log"'"'" \
  'logs='"'"'":(exclude)$ea/reviews/*/LOCAL-*.log" ":(exclude)$ea/reviews/*/VERIFICATION-*.log"'"'"
replace prior11 '"$cumulative"); port8'"'" '"$cumulative"); port8; extend11'"'"
replace prior11 'source /dev/stdin <<< "$scenario"' 'extend_scenario11; source /dev/stdin <<< "$scenario"'
# shellcheck source=/dev/null
source /dev/stdin <<< "$prior11"
test "${expected_closed[LinkW11]}" = 58

# ---------- W11 ----------
stage 'W11 project, definitions and declarative closure'
git -C "$root" show "$accepted13:$src/_CoqProject" > w11.project
printf '%s.v\n' "${modules11[@]}" AuditW11 AuditW11Lemmas >> w11.project
cmp w11.project _CoqProject
# Since the second review only a comment of CodecSpec has changed.
uncommented() {
  awk 'BEGIN { RS = "\001" }
    { n = length($0); depth = quoted = 0
      for (i = 1; i <= n; i++) { two = substr($0, i, 2); one = substr($0, i, 1)
        if (!quoted && two == "(*") { depth++; i++; continue }
        if (!quoted && depth && two == "*)") { depth--; i++; continue }
        if (depth) continue
        if (one == "\"") quoted = !quoted
        printf "%s", one } }' | tr -s '[:space:]' ' '
}
diff <(git -C "$root" show "$definitions11:$src/CodecSpec.v" | uncommented) <(uncommented < CodecSpec.v)
awk -F: '
  { deps[$1]=$2 }
  function walk(m, children, i, n) {
    if (seen[m]++) return
    print m
    n=split(deps[m],children," ")
    for (i=1;i<=n;i++) walk(children[i])
  }
  END {walk("CodecSpec")}' graph.txt | sort > w11.closure
printf '%s\n' Types GenericSpec OrderInstances PolicyTypes W2Types TextSpec ManifestSpec \
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA CodecSpec |
  sort | diff -u - w11.closure
echo "CodecSpec: the reviewed definitions, 15 declarative modules"

stage 'W11 signatures, assumptions and audit tables'
for m in "${modules11[@]}" LinkW11; do
  awk -v m="$m" '/^[[:space:]]*(Inductive|Record|Fixpoint|Definition|Lemma|Theorem|Corollary|Example|Proposition|Fact|Remark)[[:space:]]/ {
    name = $2; sub(/[^A-Za-z0-9_'"'"'].*$/, "", name); print $1, m "." name }' "$m.v"
done > w11.declared
# Every lemma, theorem and example has its assumptions checked.
awk '$1 !~ /^(Inductive|Record|Fixpoint|Definition)$/ { print $2 }' w11.declared | sort > w11.proved
commands() {   # pattern: the names in the commands of the audits
  sed -nE "s/^$1([^ ]+)\.$/\2/p" AuditW11.v AuditW11Lemmas.v
  sed -nE "s/^$1([^ ]+)\.$/LinkW11.\2/p" LinkW11.v
}
commands '(Print Assumptions )' | sort | diff -u w11.proved -
# Every definition and every result is printed, and AUDIT.md names the same: all
# but the readers, and the lemmas it refers to.
commands '(Check @|Print )' | sort > w11.printed
(w8=$w11; names all) | diff -u w11.printed -
awk '$1 != "Lemma" && $2 !~ /^Codec(Types)?Alg\./ { print $2 }' w11.declared | sort |
  comm -23 - w11.printed > w11.missing
test ! -s w11.missing || { echo "Not in the audit:"; cat w11.missing; exit 1; }
sed -e '/^Closed under the global context$/d' -e 's/[[:space:]]*$//' \
  AuditW11.log LinkW11.log > w11.signatures
diff -u "$root/$w11/STATEMENTS.txt" w11.signatures
echo "W11: $(wc -l < w11.proved) proofs closed, $(wc -l < w11.printed) statements and definitions as saved"

stage 'W11 mutants'
bash "$root/$w11/mutants/run.sh" "$work"
sha1sum --quiet -c pristine.sha1

stage 'W11 tables of CODEC.md (outside of the kernel check)'
TMPDIR=$work bash "$root/$tables/reproduce.sh" "$root"
echo "W11 MACHINE PASS in $(( $(date +%s) - began ))s (machine criteria only)"
