#!/usr/bin/env bash
# W9 on Rocq 9.3.1, with the cumulative audit of E0. Run on an exact revision:
#   tools/reproduce-at.sh --record 9 <SHA>
# The pinned scenario of W0–W11 is extended in memory: the modules of W9, the
# regressions of its reviews and of the final review of W11 and the audit AuditE0
# enter its graph, build and kernel check. The stages after it check what
# belongs to W9 alone. Needs python3.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
ea=verification/evidence-agent
w9=$ea/reviews/w9
review9=$ea/reviews/w9-review
research=research/evidence-agent
analysis=$research/e0b-review
accepted11=96e73178828b7748bac425b7e263e31d5d25f9e5
start9=5c950378fe40bb0106ffb9ad447ec64b01d91d2a        # DECISION §65
definitions9=19cf40af8a5068e99b129312e231d2513cbd839e  # the reviewed definitions
reviewed9=6d791a1af427ac2b7db179f9fbaa8d3be4fad548     # the definitions review
# shellcheck source=../rocq-9.3.1/port.sh
source "$root/$ea/reviews/rocq-9.3.1/port.sh"

git -C "$root" log -1 --format='W9 checkout %H %s'
previous=$accepted11
for revision in "$start9" "$definitions9" "$reviewed9" HEAD; do
  git -C "$root" merge-base --is-ancestor "$previous" "$revision"
  previous=$revision
done
# Recorded runs and answers of the reviewers are kept as they are, with their spaces.
runs='":(exclude)$ea/reviews/*/VERIFICATION-*.log" ":(exclude)$analysis/independent-[23]/RUN.log" ":(exclude)$ea/reviews/w9-review/FINDINGS*.md"'
git -C "$root" diff --check "$start9" HEAD -- . ":(exclude)$ea/reviews/*/LOCAL-*.log" \
  ":(exclude)$review9/VERIFICATION-*.log" ":(exclude)$review9/FINDINGS*.md"
scenario11=$root/$ea/reviews/w11/reproduce.sh
test "$(git hash-object --no-filters "$scenario11")" = 3bff522a3279ff3ac8524bf566a8470dcc67f3a9

definitions=(ReviewSpec AdmissibleB CodecSpecB RegistrySpec ViewSpecB StatementsB)
modules9=("${definitions[@]}" T5AdmissibleB ReviewAlg ReviewRefl GateB RegistryAlg RegistryRefl
  TheoremsForce TheoremsStatus GateBSound FirstFailureB TheoremsCons TheoremsB
  CodecTypesAlgB CodecTypesReflB TheoremsEncB TheoremsRegistry NonVacuityB AuditE0
  ExamplesB ExamplesS8 ExamplesEncB OmissionsB PremisesB)

# RowsW9 states every row of the tables of E0B.md and CODEC.md about CodecSpecB, as
# in reproduce-independent.sh of the definitions review.
port_W9() {   # in the build directory
  # W9-R-05: the premises of ROT are about signed rows now. The proof of ROT_text gets one more
  # argument for each of them, which it does not use. Its statement is the reviewer's.
  test "$(grep -cE '^  - intros (x I [(]b & B & E & V[)]|b x B I)[.] apply in_app_iff' IndependentW9Final.v)" = 2
  sed -i -E 's/^  - intros (x I|b x B I)( [(]b & B & E & V[)])?[.] apply in_app_iff/  - intros \1 _\2. apply in_app_iff/' \
    IndependentW9Final.v
  # The search for forbidden constructs also reads comments. One comment of the reviewer has the
  # English verb "admit"; the copy says "accept", the rest of the file stays.
  test "$(grep -cw admit IndependentW9Final2.v)" = 1
  sed -i 's/ S8 does not admit such a row[.] [*])$/ S8 does not accept such a row. *)/' IndependentW9Final2.v
  python3 -B -I "$root/$review9/tables_b.py" "$root/$research/E0B.md" "$root/$research/CODEC.md" > RowsW9.v
  sed -nE 's/^Theorem ([^ ]+) .*/Print Assumptions \1./p' RowsW9.v > RowsW9.commands
  cat RowsW9.commands >> RowsW9.v
  regressions+=(RowsW9); expected_closed[RowsW9]=117
}
extend9() {   # the text of W8, extended by W10, W13, 9.3.1 and W11
  replace cumulative 'check_blobs "$reviewed11" "^$reviews/w11-review/" 10' \
    'check_blobs "$reviewed11" "^$reviews/w11-review/" 10
check_blobs "$start9" "[.]v$" 151
check_blobs "$start9" "^$reviews/" 144
check_blobs "$reviewed9" "^$reviews/w9-review/" 9'
  replace cumulative 'w11/LinkW11:58' 'w11/LinkW11:58 w11-review/IndependentW11Final:11
  w9-review/IndependentW9:34 w9-review/IndependentW9Unit:27 w9-review/IndependentW9Enc:14
  w9-review/IndependentW9EncB:5 w9-review/IndependentW9Final:57
  w9-review/IndependentW9Final2:22'
  replace cumulative $'\nport_W11\n' $'\nport_W11\nport_W9\n'
  # Two definition modules of W9 end in B. Their closure is compared below.
  replace cumulative 'x == "W2Types" || x == "OrderInstances") continue' \
    'x == "W2Types" || x == "OrderInstances" || x == "AdmissibleB" || x == "CodecSpecB") continue'
  replace cumulative 'AuditW11Lemmas:193' 'AuditW11Lemmas:193 AuditE0:433'
  # A mutant of W8 that the compiler rejects leaves a cut .glob beside the intact .vo.
  replace cumulative 'sha1sum -- *.vo > pristine.sha1' 'sha1sum -- *.vo > pristine.sha1
mkdir globs; cp -- *.glob globs/'
}
cumulative11=$(cat "$scenario11")
replace cumulative11 '":(exclude)$ea/reviews/*/VERIFICATION-*.log"' "$runs"
replace cumulative11 '":(exclude)$review11/VERIFICATION-*.log"' "$runs"
replace cumulative11 'port8; extend11' 'port8; extend11; extend9'
replace cumulative11 'cmp w11.project _CoqProject' \
  'head -n "$(wc -l < w11.project)" _CoqProject | cmp w11.project -'
# shellcheck source=/dev/null
source /dev/stdin <<< "$cumulative11"
test "${expected_closed[AuditE0]}" = 433

# ---------- W9 ----------
stage 'W9 project, definitions and declarative closure'
cp globs/*.glob .   # those of the build that the kernel has checked
git -C "$root" show "$accepted11:$src/_CoqProject" > w9.project
printf '%s.v\n' "${modules9[@]}" >> w9.project
cmp w9.project _CoqProject
# Since their review only the comments of the definitions have changed.
for m in "${definitions[@]}" T5AdmissibleB; do
  diff <(git -C "$root" show "$definitions9:$src/$m.v" | uncommented) <(uncommented < "$m.v")
done
closure() {   # modules: with everything they need, by graph.txt
  awk -F: -v roots="$*" '
    { deps[$1]=$2 }
    function walk(m, children, i, n) {
      if (seen[m]++) return
      print m
      n=split(deps[m],children," ")
      for (i=1;i<=n;i++) walk(children[i])
    }
    END { k=split(roots,r," "); for (j=1;j<=k;j++) walk(r[j]) }' graph.txt | sort
}
closure "${definitions[@]}" > w9.closure
printf '%s\n' Types GenericSpec OrderInstances PolicyTypes W2Types TextSpec ManifestSpec \
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA NonVacuitySpec CodecSpec \
  ViewSpec HiQSpec FirstFailureSpec "${definitions[@]}" | sort | diff -u - w9.closure
if closure T5AdmissibleB | grep -E '^(Gate|Theorems|Examples|Audit)'; then exit 1; fi
if closure ReviewRefl RegistryRefl CodecTypesReflB | grep -E '^(Gate|Theorems|Examples|Audit)'; then exit 1; fi
echo "Seven modules of definitions as reviewed, closure of six: $(wc -l < w9.closure) declarative modules"

stage 'W9 assumptions and statements'
# The lists of the compiler, with Local and attributes: every name W9 declares has
# its assumptions checked. The compiler lists an Example as a definition.
for m in "${modules9[@]}"; do
  sed -nE "s/^(prf|def|ind|rec) [0-9]+:[0-9]+ [^ ]+ ([^ ]+)$/\1 $m.\2/p" "$m.glob"
done > w9.declared
sed -nE 's/^(.*[[:space:]])?Example[[:space:]]+([A-Za-z0-9_'"'"']+).*/\2/p' "${modules9[@]/%/.v}" | sort -u > w9.examples
awk '{ print "Print Assumptions " $2 "." }' w9.declared > w9.requests
split -n l/2 -d w9.requests w9.requests.
# The definitions of the specification with gate_b, and every statement of W9 that
# AUDIT.md names.
{ echo 'Set Printing Width 100.'
  awk -v modules="${definitions[*]} T5AdmissibleB GateB" '
    BEGIN { n = split(modules, m, " "); for (i = 1; i <= n; i++) spec[m[i]] = 1 }
    FILENAME == "w9.examples" { example[$1] = 1; next }
    FILENAME == "-" { named[$1] = 1; next }
    { split($2, part, ".")
      if ($1 == "prf" || (part[2] in example)) { if ($2 in named) print "Check @" $2 "." }
      else if (part[1] in spec) print "Print " $2 "." }' \
    w9.examples - w9.declared < <(grep -oE '`[A-Z][A-Za-z0-9]*\.[A-Za-z_][A-Za-z0-9_'"'"']*`' "$root/$w9/AUDIT.md" |
      tr -d '`' | sort -u); } > w9.requests.stat
# No name of a module of W9 in AUDIT.md is out of date.
grep -oE '`[A-Z][A-Za-z0-9]*\.[A-Za-z_][A-Za-z0-9_'"'"']*`' "$root/$w9/AUDIT.md" | tr -d '`' | sort -u |
  awk -v modules="${modules9[*]}" 'BEGIN { n = split(modules, m, " "); for (i = 1; i <= n; i++) own[m[i]] = 1 }
    FILENAME == "w9.declared" { declared[$2] = 1; next }
    { split($1, part, "."); if ((part[1] in own) && !($1 in declared)) { print "Not declared: " $1; bad = 1 } }
    END { exit bad }' w9.declared -
for part in 00 01 stat; do
  { printf 'From Idris Require %s.\n' "${modules9[*]}"; cat "w9.requests.$part"; } > "Query$part.v"
done
rocq compile -q -Q . Idris Query00.v > Query00.log & first=$!
{ rocq compile -q -Q . Idris Querystat.v > Querystat.log 2> Querystat.err &&
  rocq compile -q -Q . Idris Query01.v > Query01.log; } & second=$!
wait "$first"; wait "$second"
test "$(cat Query0[01].log | sort -u)" = 'Closed under the global context'
test "$(cat Query0[01].log | wc -l)" = "$(wc -l < w9.declared)"
test ! -s Querystat.err || { cat Querystat.err; exit 1; }
sed 's/[[:space:]]*$//' Querystat.log > w9.statements
diff -u "$root/$w9/STATEMENTS.txt" w9.statements
echo "W9: $(wc -l < w9.declared) declarations closed under the global context," \
  "$(grep -cE '^(Check|Print) ' Querystat.v) statements and definitions as saved"

stage 'Cumulative audit of E0'
python3 -B -I "$root/$w9/audit.py" "$root" "$work"

stage 'W9 tables of the analysis (outside of the kernel check)'
cp "$root/$w9/TablesW9.v" .
rocq compile -q -Q . Idris TablesW9.v > TablesW9.log
python3 -B -I "$root/$w9/tables.py" "$root/$analysis/README.md" TablesW9.log
python3 -B -I "$root/$analysis/check_bytes.py" "$root/$research/CODEC.md" "$root/$research/E0B.md" TablesW9.log
python3 -B -I "$root/$analysis/check_rules.py" "$root/$analysis/README.md"

stage 'W9 mutants'
# The table of the places where the mutants fail names every mutant with its target.
diff <(sed -n '/^### 4\.5\. /,$p' "$root/$w9/AUDIT.md" | awk -F'|' '
    $2 ~ /^ `/ { gsub(/[ `]/, ""); n = split($4, id, ","); for (i = 1; i <= n; i++) print $3 "/" id[i], $2 }' | sort) \
  <(cd "$root/$w9/mutants" && awk '
    $1 == "target" && NF >= 3 { sub(/\.v$/, "", FILENAME); print FILENAME, $2 "." $3 }' ./*/*.v | sed 's#^\./##' | sort)
python3 -B -I "$root/$w9/mutants/run.py" "$work"

stage 'W11-R-01: the refutation of the aoff mutant fails with the shift 0'
# The mutant Aoff of W11 once more. Its file refutes the shift 2^64 and has to fail
# inside the proof of refuted when the copy of the gate adds nothing.
aoff=$(cat "$root/$ea/reviews/w11/mutants/run.sh")
replace aoff 'here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)' "here=$root/$ea/reviews/w11/mutants"
replace aoff 'must GateShift; refuted Aoff' 'must GateShift; refuted Aoff; unshifted'
replace aoff $'\nAoff() {\n' $'\nunshifted() {
  sed "s/(2 ^ 64)/0/g" "$here/Aoff.v" > Aoff0.v
  test "$(diff "$here/Aoff.v" Aoff0.v | grep -c "^>")" = 2
  rejected Aoff0 refuted
}
Aoff() {
'
bash -c "$aoff" run.sh "$work" Aoff

sha1sum --quiet -c pristine.sha1
echo "Restored library: $(wc -l < pristine.sha1) compiled libraries byte for byte as checked by the kernel"
echo "W9 MACHINE PASS in $(( $(date +%s) - began ))s (machine criteria only)"
