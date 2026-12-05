#!/usr/bin/env bash
# W8 clean reproduction: the cumulative audit of E0a, W0–W8 (PROOF_PLAN §3,
# §6.1, §6.3–6.4; DECISION §23). Run on an exact revision:
#   tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w8/reproduce.sh
# The argument is the checkout to verify; sources are copied from it into a
# temporary directory, so the working tree of the caller is never read.
# The obligations of DECISION §10.3, §11, §15, §17, §19 and §22 are marked
# with their section below. The mutants of W3–W7 are not repeated: the accepted
# modules are compared byte for byte and their accepted runs rejected them.
set -euo pipefail
root=$(git -C "${1:-.}" rev-parse --show-toplevel)
base=daae1bb96bcd8bf3cc8827c633c7fc5860b06337   # W8 authorization (DECISION §23)
w7=2b549c32d711cdad83f9b09984fb609d51863401     # e0a-w7-accepted
w2=5d7f13cd73c1db1ba99dd4f59d2b6066358fd704     # e0a-w2-accepted
ea=verification/evidence-agent
src=$ea/rocq
reviews=$ea/reviews
w8=$reviews/w8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
stage() { printf '\n== %s (%ss)\n' "$1" "$(( $(date +%s) - began ))"; }

stage 'Revision and environment'
git -C "$root" log -1 --format='W8 candidate %H %s'
test "$(git -C "$root" merge-base "$base" HEAD)" = "$base"
git -C "$root" diff --check "$base" HEAD
echo "Changes since the W8 base:"
git -C "$root" diff --stat "$base" HEAD
rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
echo "OCaml compiler: $(ocamlc -version 2>/dev/null || echo unknown)"
stdlib=$(opam list --installed --short --columns=version rocq-stdlib 2>/dev/null || true)
echo "Stdlib (opam package rocq-stdlib): ${stdlib:-unknown}"
echo "Stdlib library: $(rocq c -where)/user-contrib/Stdlib"

stage 'Frozen specification and accepted files'
for row in 'research/evidence-agent/A1_SPECIFICATION.md f549e4266778ed9e96235ba97fa9ad2c38f915f8' \
    'research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5'; do
  read -r path blob <<< "$row"
  test "$(git hash-object --no-filters "$root/$path")" = "$blob"
  echo "Frozen $path $blob"
done
# Each baseline must exist and give its known nonzero count (W4-R-04).
check_blobs() {
  local baseline=$1 pattern=$2 expected=$3 n=0 header path
  git -C "$root" cat-file -e "$baseline^{commit}"
  while IFS=$'\t' read -r header path; do
    if [[ "$path" =~ $pattern ]]; then
      test "$(git hash-object --no-filters "$root/$path")" = "${header##* }" ||
        { echo "Changed accepted file $path (baseline $baseline)"; exit 1; }
      n=$((n+1))
    fi
  done < <(git -C "$root" ls-tree -r "$baseline" "$ea")
  test "$n" -gt 0
  test "$n" = "$expected" || { echo "Expected $expected accepted files at $baseline, found $n"; exit 1; }
  echo "Verified $n accepted files at $baseline"
}
# The .v of W0–W7 at e0a-w7-accepted (74 in rocq/, 12 regressions).
check_blobs "$w7" '\.v$' 86
# Every file of reviews/ at the W8 base, reviews/w7-review/* included.
check_blobs "$base" "^$reviews/" 75
git -C "$root" show "$base:$src/_CoqProject" > "$work/accepted.project"
head -n "$(wc -l < "$work/accepted.project")" "$root/$src/_CoqProject" | cmp "$work/accepted.project" -
echo 'Accepted prefix of _CoqProject unchanged'

stage 'Sources, regressions and generated modules'
cp "$root/$src/"*.v "$root/$src/_CoqProject" "$work/"
cd "$work"
mapfile -t project < <(grep -E '^[A-Za-z0-9_]+\.v$' _CoqProject | sed 's/\.v$//')
test "${#project[@]}" -gt 0
# Every .v of rocq/ is a module of _CoqProject, and the other way round.
diff <(printf '%s\n' "${project[@]}" | sort) <(cd "$root/$src" && ls -- *.v | sed 's/\.v$//' | sort)
# Regressions of the reviews in build order, with the expected number of
# closed outputs. Those of the W7 scenario, and IndependentW6Final (W6-R-02),
# IndependentW7Final with IndependentW7FinalLink (W7-R-02) and LinkW8 (W6-R-05).
regression_list='w1-remediation/IndependentW1R5:3 w2-architecture/IndependentW2:4 w2-final/RunAnchor:0
  w2-final/FinalCases:0 w3-independent/IndependentW3:10 w4-review/IndependentW4:11
  w5-review/IndependentW5:7 w5-review/IndependentW5Final:11 w6-review/IndependentW6:14
  w6-review/IndependentW6Final:14 w7-review/IndependentW7:12 w7-review/IndependentW7Final:15
  w7-review/IndependentW7FinalLink:6 w8/LinkW8:19'
regressions=()
declare -A expected_closed
for row in $regression_list; do
  file=${row%:*}; module=${file##*/}
  cp "$root/$reviews/$file.v" "$work/"
  regressions+=("$module"); expected_closed[$module]=${row##*:}
done
cp "$root/$w8/Statements.v" "$work/"
# Text mutants as separate modules: the line old of the source becomes new,
# with the awk replacement of the scenarios; exactly one line differs.
generate() {
  local source=$1 out=$2 old=$3 new=$4
  test "$(grep -cF -- "$old" "$source.v")" = 1
  OLD="$old" NEW="$new" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$source.v" > "$out.v"
  test "$(diff "$source.v" "$out.v" | grep -c '^<')" = 1
  test "$(diff "$source.v" "$out.v" | grep -c '^>')" = 1
  echo "Generated $out from $source"
}
# W7-R-02: GateAM1…GateAM5 as in reviews/w7-review/reproduce-independent-final.sh,
# from the strings of reviews/w7/reproduce.sh.
oracle_only() {
  printf 'match BoundarySpec.boundary_oracle (gp_gbw p) e %s with Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk end' "$1"
}
w7_script=$root/$reviews/w7/reproduce.sh
grep -qF "printf 'match BoundarySpec.boundary_oracle (gp_gbw p) e %s with Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk end'" "$w7_script"
grep -qF "\"boundary_failure (\$(oracle_only off)) (\$(oracle_only '(off + len)'))\"" "$w7_script"
for s in "new='(wf_unit (gp_scheme p) (pred (gp_nmax p)) sk)'" \
    "'if negb (wf_K (gp_scheme p) (gp_gbw p) m && forallb (fun e => match att e with [] => true | _ => false end) (entries m)) then Some invalid_snapshot'" \
    "'| Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)'" \
    "'(start len : nat) (preq : option PageRequest) : option PageSt := let preq := @None PageRequest in'"; do
  grep -qF -- "$s" "$w7_script"
done
generate GateA GateAM1 '(wf_unit (gp_scheme p) (gp_nmax p) sk)' '(wf_unit (gp_scheme p) (pred (gp_nmax p)) sk)'
generate GateA GateAM2 'boundary_failure (bstat (gp_gbw p) e off) (bstat (gp_gbw p) e (off + len))' \
  "boundary_failure ($(oracle_only off)) ($(oracle_only '(off + len)'))"
generate GateA GateAM3 'if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot' \
  'if negb (wf_K (gp_scheme p) (gp_gbw p) m && forallb (fun e => match att e with [] => true | _ => false end) (entries m)) then Some invalid_snapshot'
generate GateA GateAM4 '| Some (ps, ids) => Some (Verified f ps ids)' \
  '| Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)'
generate GateA GateAM5 '(start len : nat) (preq : option PageRequest) : option PageSt :=' \
  '(start len : nat) (preq : option PageRequest) : option PageSt := let preq := @None PageRequest in'
# W6-R-05: the text mutants of reviews/w6/reproduce.sh (strings checked there),
# W6-R-02: Q withheld when H is not empty (the probe of the W6 final review),
# W5-R-01: (f2) refers_to negated, (f5) groups in reverse order.
w6_script=$root/$reviews/w6/reproduce.sh
mutant_q='| PlannedQ id d => mkItem id KQ d'
new_O='| PlannedQ id d => mkItem id KQ (if existsb (fun r => match rec_resp r with [] => false | _ => true end) (env_o e) then DW permission_denied else d)'
new_P='| PlannedQ id d => mkItem id KQ (match payload with [] => d | _ => DW malformed_payload end)'
new_N='| PlannedQ id d => mkItem id KQ (match qs with (_, DW w) :: _ => DW w | _ => d end)'
new_H='| PlannedQ id d => mkItem id KQ (match env_h e with [] => d | _ => DW permission_denied end)'
old_K='| mkItem pid (KT qr) _ => mkHiItem pid (KT qr) None'
new_K='| mkItem pid (KT qr) d => mkHiItem pid (KT qr) (Some d)'
old_T='(map b (filter (refers_to (item_pid i)) items))'
new_T='(map b (filter (fun j => refers_to (item_pid i) j && match item_dec j with DT _ => true | _ => false end) items))'
old_M='| KT qr => if id_eq_dec qr p then true else false'
new_M='| KT qr => if id_eq_dec qr p then false else true'
old_R='(filter is_head items))'
new_R='(rev (filter is_head items)))'
for s in "$mutant_q" "$new_O" "$new_P" "$new_N" "$old_K" "$new_K" "$old_T" "$new_T"; do
  grep -qF -- "$s" "$w6_script"
done
grep -qF -- "$new_H" "$root/$reviews/w6-review/reproduce-independent-final.sh"
generate GateA GateAW8O "$mutant_q" "$new_O"
generate GateA GateAW8P "$mutant_q" "$new_P"
generate GateA GateAW8N "$mutant_q" "$new_N"
generate GateA GateAW8H "$mutant_q" "$new_H"
generate HiQSpec HiQSpecW8K "$old_K" "$new_K"
generate ViewSpec ViewSpecW8T "$old_T" "$new_T"
generate ViewSpec ViewSpecW8M "$old_M" "$new_M"
generate ViewSpec ViewSpecW8R "$old_R" "$new_R"
generated=(GateAM1 GateAM2 GateAM3 GateAM4 GateAM5 GateAW8O GateAW8P GateAW8N GateAW8H
  HiQSpecW8K ViewSpecW8T ViewSpecW8M ViewSpecW8R)
# Build order: _CoqProject, the generated modules, the regressions.
all=("${project[@]}" "${generated[@]}" "${regressions[@]}")
files=(); for m in "${all[@]}" Statements; do files+=("$m.v"); done

stage 'Forbidden constructs'
# Assumption keywords at the start of a line, also after attributes and
# Local/Global (W4-R-02), and after "." in the same line (W5-R-04).
keywords='(#\[[^]]*\][[:space:]]*)*((Local|Global|Polymorphic|Monomorphic|Private|Program)[[:space:]]+)*(Axioms?|Parameters?|Conjectures?|Admitted|admit|Declare ML Module|Unset (Guard|Universe|Positivity) Checking)([[:space:].]|$)'
if grep -nE "^[[:space:]]*$keywords" "${files[@]}"; then exit 1; fi
if grep -nE "\.[[:space:]]+$keywords" "${files[@]}"; then exit 1; fi
if grep -nE '(^|[^A-Za-z0-9_])(admit|Admitted)([^A-Za-z0-9_]|$)' "${files[@]}"; then exit 1; fi
# Attributes that switch the guard, positivity or universe checks off (W8-R-04).
if grep -n 'bypass_check' "${files[@]}"; then exit 1; fi
# Variable, Hypothesis and Context only inside a section.
for file in "${files[@]}"; do
  awk -v file="$file" '
    /^[[:space:]]*Section[[:space:]]/ { depth++ }
    /^[[:space:]]*End[[:space:]]/ { if (depth > 0) depth-- }
    depth == 0 && /^[[:space:]]*(#\[[^]]*\][[:space:]]*)*((Local|Global|Polymorphic|Monomorphic)[[:space:]]+)*(Variables?|Hypothes(is|es)|Context)([[:space:]]|$)/ {
      print file ":" NR ": declaration outside a section: " $0; bad = 1
    }
    END { exit bad }' "$file"
done
# Imports of Classical, FunctionalExtensionality, ProofIrrelevance, also in a
# Require statement over several lines (PROOF_PLAN §1).
awk '/(^|[[:space:]])Require([[:space:]]|$)/ { r=1; s="" }
  r { s = s " " $0 }
  r && /\.[[:space:]]*$/ {
    if (s ~ /(Classical|FunctionalExtensionality|ProofIrrelevance)/) { print FILENAME ":" s; bad = 1 }
    r = 0 }
  END { exit bad }' "${files[@]}"
# Program Fixpoint, Function and well-founded or measure recursion (PROOF_PLAN §1).
if grep -nE '^[[:space:]]*(#\[[^]]*\][[:space:]]*)*((Local|Global)[[:space:]]+)*(Program|Function)[[:space:]]|\{[[:space:]]*(measure|wf)[[:space:]]' "${files[@]}"; then
  exit 1
fi
echo "No assumptions, admits, forbidden imports or non-structural recursion in ${#files[@]} files"

stage 'Dependency graph'
rocq dep -Q . Idris "${files[@]}" > dependencies.log
# The full graph: each module with its direct local dependencies.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
$1 ~ /\.vo$/ { n=name($1); d=""; for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) d=d " " name($i); print n ":" d }' \
  dependencies.log | tee graph.txt
printf '%s\n' "${all[@]}" Statements > order.txt
# Acyclic: each dependency precedes its module in the build order, which is
# _CoqProject for the project (PROOF_PLAN §2, §6.2).
awk -F: 'NR==FNR { pos[$1]=FNR; next }
  { if (!($1 in pos)) { print "Unknown module " $1; bad=1; next }
    n=split($2, d, " ")
    for (i=1;i<=n;i++) if (!(d[i] in pos) || pos[d[i]] >= pos[$1]) { print "Order violated: " $1 " needs " d[i]; bad=1 } }
  END { exit bad }' order.txt graph.txt
test "$(wc -l < graph.txt)" = "$(wc -l < order.txt)"
echo "Graph acyclic; _CoqProject, generated modules and regressions in topological order"
# Declarative modules reach no algorithm, gate or reflection module.
awk -F: '
  { n=split($2, d, " "); for (i=1;i<=n;i++) edge[$1, d[i]]=1; node[$1]=1 }
  function walk(m, origin,   x) {
    if (m != origin && (m ~ /(Alg|Refl)$/ || m ~ /^GateA/)) { print "Declarative " origin " reaches " m; bad=1 }
    seen[m]=1
    for (x in node) if (edge[m, x] && !seen[x]) walk(x, origin)
  }
  END {
    for (m in node) if (m ~ /Spec$/ || m == "Types" || m == "PolicyTypes" || m == "W2Types" || m == "AdmissibleA") {
      for (k in seen) delete seen[k]; walk(m, m); count++ }
    if (count < 10) { print "Too few declarative modules: " count; bad=1 }
    exit bad }' graph.txt
echo "Declarative modules (*Spec, Types, PolicyTypes, W2Types, AdmissibleA) reach no *Alg, GateA* or *Refl"
# A *Refl module imports only Spec, Alg and Refl modules of its own or an
# earlier section, and the carriers; PageRefl → GenericRefl (§6.2) is such an
# import. A section is the name without Spec/Alg/Refl; GateA is the algorithm
# of its section. Sections are ordered by their first module in _CoqProject.
awk -F: 'NR==FNR { s=$1; sub(/(Spec|Alg|Refl)$/, "", s); if (!(s in sec)) sec[s]=FNR; next }
  $1 ~ /Refl$/ {
    r=$1; sub(/Refl$/, "", r); n=split($2, d, " ")
    for (i=1;i<=n;i++) {
      x=d[i]
      if (x == "Types" || x == "PolicyTypes" || x == "W2Types" || x == "OrderInstances") continue
      s=x; sub(/(Spec|Alg|Refl)$/, "", s)
      if ((x !~ /(Spec|Alg|Refl)$/ && x != "GateA") || !(s in sec) || sec[s] > sec[r]) {
        print "Refl import out of order: " $1 " -> " x; bad=1 }
      else checked++
    } }
  END { print "Refl imports checked: " checked; exit bad }' <(printf '%s\n' "${project[@]}") graph.txt
# W3–W7 guards, unchanged from reviews/w7/reproduce.sh.
# W3 guard: the declarative layer stays independent of Alg/Refl/GateA.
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
# W4 guard: T1′ is derived from Admissible_a, not from the gate algorithm.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, d) {
  if (n ~ /^(GateA|GateARefl|GateASound|GateANegative|AdmissibleAUnique|W3GateCases|Examples.*|Audit.*)$/) {
    print "Forbidden dependency T1Admissible",n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d)
}
END {
  if (!nodes["T1Admissible"] || !edges["T1Admissible","AdmissibleA"]) exit 1
  walk("T1Admissible")
  print "W4 dependency guard passed: T1Admissible does not reach the gate algorithm"
}' dependencies.log
# W5 guards.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, origin, d) {
  if (origin == "ViewSpec" && !spec[n]) {
    print "Non-whitelisted dependency ViewSpec",n > "/dev/stderr"; exit 1
  }
  if (origin == "T5View" && !(spec[n] || n == "T5View")) {
    print "Non-whitelisted dependency T5View",n > "/dev/stderr"; exit 1
  }
  if (origin == "T5Admissible" &&
      n ~ /^(GateA|GateARefl|GateASound|GateANegative|AdmissibleAUnique|W3GateCases|TheoremsA|TheoremsT5|Examples.*|Audit.*)$/) {
    print "Forbidden dependency T5Admissible",n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("ViewSpec Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec InputSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["T5View","ViewSpec"] || !edges["T5Admissible","AdmissibleA"] ||
      !edges["T5Admissible","T5View"] || !edges["TheoremsT5","T5Admissible"]) exit 1
  split("ViewSpec T5View T5Admissible", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W5 dependency guards passed: ViewSpec and T5View declarative, T5Admissible without the gate algorithm"
}' dependencies.log
# W6 guards.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function walk(n, origin, d) {
  if (origin == "HiQSpec" && !spec[n]) {
    print "Non-whitelisted dependency HiQSpec",n > "/dev/stderr"; exit 1
  }
  if ((origin == "StabA" || origin == "TheoremsT7") &&
      n ~ /^(TheoremsW6|GateARefl|GateASound|GateANegative|AdmissibleA|AdmissibleAUnique|W3GateCases|T1Admissible|TheoremsA|T5View|T5Admissible|TheoremsT5|Examples.*|Audit.*)$/) {
    print "Forbidden dependency",origin,n > "/dev/stderr"; exit 1
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("HiQSpec ViewSpec Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec InputSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["TheoremsT7","GateA"] || !edges["TheoremsT7","HiQSpec"] || !edges["StabA","GateA"] ||
      !edges["TheoremsW6","StabA"] || !edges["TheoremsW6","TheoremsA"]) exit 1
  split("HiQSpec TheoremsT7 StabA", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W6 dependency guards passed: HiQSpec declarative; TheoremsT7 and StabA without T4, Admissible_a and the full T1′"
}' dependencies.log
# W7 guards.
awk '
function name(x) { sub(/^\.\//,"",x); sub(/\.vo$/,"",x); return x }
{
  if ($1 !~ /\.vo$/) next
  n=name($1); nodes[n]=1
  for (i=2;i<=NF;i++) if ($i ~ /\.vo$/ && $i !~ /^\//) edges[n,name($i)]=1
}
function reach(n, target, d) {
  if (n == target) return 1
  mark[n]=1
  for (d in nodes) if (edges[n,d] && !mark[d] && reach(d, target)) return 1
  return 0
}
function walk(n, origin, d, k) {
  if (origin == "NonVacuitySpec" && !spec[n]) {
    print "Non-whitelisted dependency NonVacuitySpec",n > "/dev/stderr"; exit 1
  }
  if (origin == "NonVacuityA" && n != "NonVacuityA" && n != "GateA") {
    for (k in mark) delete mark[k]
    if (reach(n, "GateA")) { print "NonVacuityA reaches GateA through",n > "/dev/stderr"; exit 1 }
  }
  seen[n]=1
  for (d in nodes) if (edges[n,d] && !seen[d]) walk(d,origin)
}
END {
  split("NonVacuitySpec Types PolicyTypes W2Types TextSpec", a, " ")
  for (i in a) spec[a[i]]=1
  if (!edges["NonVacuityA","GateA"] || !edges["NonVacuityA","NonVacuitySpec"]) exit 1
  split("NonVacuitySpec NonVacuityA", r, " ")
  for (i in r) { for (k in seen) delete seen[k]; walk(r[i], r[i]) }
  print "W7 dependency guards passed: NonVacuitySpec declarative; NonVacuityA reaches GateA only directly"
}' dependencies.log

stage 'Build'
for m in "${project[@]}"; do
  echo "Compiling $m.v"
  rocq compile -q -Q . Idris "$m.v" 2>&1 | tee "$m.log"
done
for m in "${generated[@]}"; do
  echo "Compiling generated $m.v"
  rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
for m in "${regressions[@]}"; do
  echo "Regression $m.v"
  rocq compile -q -Q . Idris "$m.v" 2>&1 | tee "$m.log"
done

stage 'Assumption audits'
# Every Audit* module of _CoqProject with its expected count; the count is also
# the number of its Print Assumptions commands. AuditGeneric and AuditText are
# included (W8 task).
audit_list='Audit:20 AuditGeneric:6 AuditText:3 AuditW1Boundary:4 AuditW1Policy:11 AuditW2:18
  AuditW3:78 AuditW4:54 AuditW5:73 AuditW6:77 AuditW7:57 AuditW8:34 AuditE0a:465'
for row in $audit_list; do expected_closed[${row%:*}]=${row##*:}; done
diff <(printf '%s\n' "${project[@]}" | grep '^Audit' | sort) \
  <(for row in $audit_list; do echo "${row%:*}"; done | sort)
for m in $(for row in $audit_list; do echo "${row%:*}"; done) "${regressions[@]}"; do
  closed=$(grep -c '^Closed under the global context$' "$m.log" || true)
  requests=$(grep -c '^Print Assumptions' "$m.v" || true)
  test "$closed" = "${expected_closed[$m]}" && test "$closed" = "$requests" ||
    { echo "Unexpected assumption count in $m: $closed closed, $requests requested, ${expected_closed[$m]} expected"; exit 1; }
  printf '%s: %s/%s closed\n' "$m" "$closed" "$requests"
done
# AuditW8 audits every lemma, theorem and example of the W8 modules, and nothing else.
grep -hoE "^(Lemma|Theorem|Example) [A-Za-z0-9_']+" ExamplesW8.v MutantCopiesW8.v | awk '{print $2}' |
  sort > w8.declared
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditW8.v | sort > w8.audited
cmp w8.declared w8.audited
echo "AuditW8 covers the $(wc -l < w8.audited) results of ExamplesW8 and MutantCopiesW8"
# W6 and W7 statement checks of the accepted scenarios.
grep -qF 'HiQSpec.shape (view (gate_a p (mkEnv M Pi H1 O1 c t) u1)) =' TheoremsT7.v
grep -qx 'Constant Idris.HiQSpec.shape' AuditW6.log
for row in 'NV_a_i_holds NV_a_i' 'NV_a_ii_holds NV_a_ii' 'NV_a_iii_holds NV_a_iii' \
    'NV_a_iv_holds NV_a_iv' 'NV_sat_holds NV_sat'; do
  read -r thm stmt <<< "$row"
  grep -A1 -x -- "$thm" AuditW7.log | grep -qx -- "     : $stmt" ||
    { echo "Unexpected type of $thm"; exit 1; }
done
echo 'Statements of T7-view and NV_a, NV_sat as accepted'

stage 'Goals of AUDIT.md and STATEMENTS.txt'
# Names of the marked regions of AUDIT.md: with "all", every `Module.name`;
# with a region name (goals, definitions), the column of names of its tables.
# Each must be a module of _CoqProject.
names() {
  awk -v mode="$1" '
    /^<!-- rocq-names: [a-z]+ -->$/ { region = $3; next }
    /^<!-- \/rocq-names -->$/ { region = ""; next }
    region == "" { next }
    mode != "all" && region != mode { next }
    { line = $0
      if (mode != "all") {
        if (line !~ /^\|/ || line ~ /^\|[-|]+\|$/) next
        split(line, f, "|"); line = f[3]
      }
      while (match(line, /`[^`]*`/)) {
        s = substr(line, RSTART + 1, RLENGTH - 2); line = substr(line, RSTART + RLENGTH)
        if (s ~ /^[A-Z][A-Za-z0-9]*\./) {
          if (s !~ /^[A-Z][A-Za-z0-9]*\.[A-Za-z_][A-Za-z0-9_'"'"']*$/) { print "Malformed name " s > "/dev/stderr"; bad = 1 }
          else print s
        }
      } }
    END { exit bad }' "$root/$w8/AUDIT.md" | sort -u
}
names all > audit.names
names goals > goals.names
names definitions > definitions.names
test -s goals.names && test -s definitions.names
test -z "$(comm -12 goals.names definitions.names)"
comm -23 <(cut -d. -f1 audit.names | sort -u) <(printf '%s\n' "${project[@]}" | sort) > foreign.modules
test ! -s foreign.modules || { echo "Names of modules outside _CoqProject:"; cat foreign.modules; exit 1; }
sed -n 's/^Print Assumptions \(.*\)\.$/\1/p' AuditE0a.v | sort > e0a.audited
cmp audit.names e0a.audited
echo "AUDIT.md tables and AuditE0a: $(wc -l < audit.names) names, the same lists"
sed -nE 's/^(Check @|Print )([^ ]*)\.$/\2/p' Statements.v | sort > statements.names
cmp goals.names statements.names
echo "Goal table and Statements.v: $(wc -l < goals.names) names, the same lists"
# Rocq ends some broken lines with a space; the saved file has none.
rocq compile -q -Q . Idris Statements.v > statements.raw 2> statements.err
test ! -s statements.err || { cat statements.err; exit 1; }
sed 's/[[:space:]]*$//' statements.raw > statements.txt
cmp statements.txt "$root/$w8/STATEMENTS.txt"
echo "STATEMENTS.txt regenerated: $(wc -l < statements.txt) lines, identical to the saved file"
# Section 1.11 closes the references of the statements (W8-R-01). The bodies of
# its declarative definitions are printed; every name of a module of
# _CoqProject in them and in STATEMENTS.txt is a goal, a definition of 1.11, or
# a constructor or projection of a type among them; every name of 1.11 occurs.
modules=$(printf '%s\n' "${project[@]}" | paste -sd'|')
references() {
  grep -ohE "(^|[^A-Za-z0-9_.'])($modules)\.[A-Za-z_][A-Za-z0-9_']*" "$@" | sed -E "s/^[^A-Z]//" | sort -u
}
require() { echo "From Idris Require $(cut -d. -f1 "$1" | sort -u | paste -sd' ')."; }
grep -E '^(Types|PolicyTypes|W2Types|AdmissibleA|[A-Za-z0-9]*Spec)\.' definitions.names > definitions.declarative
# Each body is followed by the output of "Check I." as a separator, so that a
# definition that mentions only itself (its header, the types of its
# constructors) does not count as referenced.
{ require definitions.declarative; echo 'Set Printing Width 100.'
  awk '{ print "Print " $0 "."; print "Check I." }' definitions.declarative; } > DefinitionsW8.v
rocq compile -q -Q . Idris DefinitionsW8.v > definitions.txt 2> definitions.err
test ! -s definitions.err || { cat definitions.err; exit 1; }
awk -v modules="$modules" '
  FNR == NR { owner[FNR] = $0; n = FNR; next }
  $0 == "I" { pending = 1; next }
  pending && $0 == "     : True" { pending = 0; b++; next }
  { pending = 0; line = $0
    while (match(line, "(^|[^A-Za-z0-9_.'"'"'])(" modules ")\\.[A-Za-z_][A-Za-z0-9_'"'"']*")) {
      s = substr(line, RSTART, RLENGTH); line = substr(line, RSTART + RLENGTH)
      sub(/^[^A-Z]/, "", s); if (s != owner[b + 1]) print s } }
  END { if (b != n) { print "Printed " b " of " n " definitions" > "/dev/stderr"; exit 1 } }' \
  definitions.declarative definitions.txt > body.references
sort -u <(references statements.txt) body.references > referenced.names
sort -u goals.names definitions.names > listed.names
comm -23 referenced.names listed.names > unlisted.names
: > parents.names
if [ -s unlisted.names ]; then
  { require unlisted.names; sed 's/^/About /; s/$/./' unlisted.names; } > UnlistedW8.v
  rocq compile -q -Q . Idris UnlistedW8.v > unlisted.about
  # name, kind (constructor, projection or other), type of a projection
  awk 'FNR == NR { want[$1] = 1; next }
    /^[A-Za-z0-9_.'"'"']+ :/ && ($1 in want) { cur = $1 }
    / is a projection of / && $1 == cur { kind[cur] = "projection"; parent[cur] = $NF }
    /^Expands to: Constructor / { kind[cur] = "constructor" }
    END { for (x in want) print x, (x in kind ? kind[x] : "other"), parent[x] }' \
    unlisted.names unlisted.about | sort > unlisted.kinds
  if awk '$2 == "other"' unlisted.kinds | grep .; then echo "Referenced, but neither a goal nor in section 1.11"; exit 1; fi
  # The type of a constructor: its module and the name of the printed inductive.
  awk '$2 == "constructor" { print $1 }' unlisted.kinds > constructors.names
  if [ -s constructors.names ]; then
    { require constructors.names; sed 's/^/Print /; s/$/./' constructors.names; } > ConstructorsW8.v
    rocq compile -q -Q . Idris ConstructorsW8.v > constructors.txt
    paste -d' ' constructors.names <(grep -E '^(Inductive|Variant|Record) ' constructors.txt | awk '{ print $2 }') |
      awk '{ split($1, m, "."); print m[1] "." $2 }' > parents.names
    test "$(wc -l < parents.names)" = "$(wc -l < constructors.names)"
  fi
  awk '$2 == "projection" { print $3 }' unlisted.kinds >> parents.names
  sort -u -o parents.names parents.names
  comm -23 parents.names listed.names > orphans.names
  test ! -s orphans.names || { echo "Constructors or projections of unlisted types:"; cat orphans.names; exit 1; }
fi
# Nothing extra: each name of 1.11 is referenced or is the type of a referenced
# constructor or projection.
sort -u referenced.names parents.names | comm -23 definitions.names - > unreferenced.names
test ! -s unreferenced.names || { echo "Names of section 1.11 nothing refers to:"; cat unreferenced.names; exit 1; }
echo "Section 1.11: $(wc -l < definitions.names) definitions, $(wc -l < referenced.names) referenced names;" \
  "the rest are constructors and projections of listed types: $(wc -l < unlisted.names)"

stage 'Kernel check'
roots=(); for m in "${all[@]}"; do roots+=("Idris.$m"); done
rocq check -o -silent -Q . Idris "${roots[@]}" > check.log 2>&1 || { cat check.log; exit 1; }
sed -n '/^CONTEXT SUMMARY/,$p' check.log
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log || { echo "rocq check: $item not empty"; exit 1; }
done
echo "rocq check -o: PASS for ${#roots[@]} libraries, no axioms"

stage 'Mutants'
# The pristine compiled library, to compare after the mutants.
sha1sum -- *.vo > pristine.sha1
# A mutant changes the source module; it must compile, the listed
# intermediate modules must still compile, and the witness must then fail
# inside the target declaration, not with an inconsistent library. The
# pristine module is restored and recompiled afterwards.
declaration_range() {   # file target → "begin end" of the declaration
  local begin end
  test "$(grep -cE "^(Example|Lemma|Theorem) $2([ :]|$)" "$1")" = 1
  begin=$(grep -nE "^(Example|Lemma|Theorem) $2([ :]|$)" "$1" | cut -d: -f1)
  end=$(awk -v b="$begin" 'NR>b && /^(Example|Lemma|Theorem|Definition|Fixpoint|Inductive|Record) / {print NR; exit}' "$1")
  echo "$begin ${end:-$(($(wc -l < "$1")+1))}"
}
first_error_line() {
  awk '/^File / { location=$0 } /^Error:/ { print location; exit }' "$1" |
    sed -n 's/^File .*line \([0-9]*\),.*/\1/p'
}
expect_reject() {   # witness target log
  local witness=$1 target=$2 log=$3 line range
  if rocq compile -q -Q . Idris "$witness.v" > "$log" 2>&1; then
    echo "Escaped mutant: $witness / $target"; exit 1
  fi
  cat "$log"
  if grep -q 'inconsistent assumptions' "$log"; then
    echo "Inconsistent library is not a rejection: $target"; exit 1
  fi
  line=$(first_error_line "$log")
  range=$(declaration_range "$witness.v" "$target")
  test -n "$line"; test "$line" -ge "${range% *}"; test "$line" -lt "${range#* }"
  echo "Rejected in $witness.v:$line ($target)"
}
mutate_str() {   # module old new
  test "$(grep -cF -- "$2" "$1.v")" = 1
  cp "$1.v" "$1.original"
  OLD="$2" NEW="$3" awk '
    { pos=index($0,ENVIRON["OLD"])
      if (pos) print substr($0,1,pos-1) ENVIRON["NEW"] substr($0,pos+length(ENVIRON["OLD"]))
      else print
    }' "$1.original" > "$1.v"
  if cmp -s "$1.original" "$1.v"; then echo "Mutant changes nothing: $1"; exit 1; fi
}
mutate_sed() {   # module expression
  cp "$1.v" "$1.original"
  sed "$2" "$1.original" > "$1.v"
  if cmp -s "$1.original" "$1.v"; then echo "Mutant changes nothing: $1"; exit 1; fi
}
restore() {   # module [dependents]
  local m=$1; shift
  mv "$m.original" "$m.v"
  rocq compile -q -Q . Idris "$m.v"
  for d in "$@"; do rocq compile -q -Q . Idris "$d.v"; done
}

# DECISION §10.3, PROOF_PLAN §6.4: the GateA mutants of the final W2 review
# (reviews/w2-final/reproduce.sh:207–218) on the current sources.
w2_final=$root/$reviews/w2-final/reproduce.sh
w2_final_mutant() {   # name expression target
  grep -qF -- "$1) expr='$2'; target=$3" "$w2_final"
  echo "-- W2 final mutant $1: $2"
  mutate_sed GateA "$2"
  rocq compile -q -Q . Idris GateA.v
  expect_reject FinalCases "$3" "w2-$1.log"
  restore GateA
}
w2_final_mutant absolute 's/(q_off q)) gs/(q_aoff q)) gs/' fragment_window_and_observed_response
w2_final_mutant response 's/gp_parseT p (rec_resp r)/gp_parseT p []/' fragment_window_and_observed_response
w2_final_mutant term 's/(q_vu q)))/(lease pi rqD)))/' evidence_revocation_caps_both_leases
# The GateA mutants of the W2 architecture review
# (reviews/w2-architecture/reproduce-independent.sh:40–41).
w2_arch=$root/$reviews/w2-architecture/reproduce-independent.sh
w2_arch_mutant() {   # name expression target
  grep -qF -- "mutation $1 '$2' $3" "$w2_arch"
  echo "-- W2 architecture mutant $1: $2"
  mutate_sed GateA "$2"
  rocq compile -q -Q . Idris GateA.v
  expect_reject IndependentW2 "$3" "w2-$1.log"
  restore GateA
}
w2_arch_mutant omit_anchor_lease 's/| Some p => used m pi t rv (requested_fac p) start len/| Some p => []/' \
  independent_fallback_lease
w2_arch_mutant bypass_display 's/permission_reason (eval pi rqD)/permission_reason Allow/' independent_no_display

# W6-R-02, DECISION §19: Q withheld when H is not empty — target T7. The
# mutated statement is refuted by rv_mutant_withhold_by_history_refuted
# (IndependentW6Final) and, for this text mutant, by LinkW8.T7_H_refuted.
grep -qx 'Example rv_mutant_withhold_by_history_refuted :' IndependentW6Final.v
grep -qx 'Lemma T7_H_refuted :' LinkW8.v
echo "-- W6-R-02 mutant: Q withheld when H is not empty"
mutate_str GateA "$mutant_q" "$new_H"
rocq compile -q -Q . Idris GateA.v
expect_reject TheoremsT7 T7 w6-H.log
restore GateA

# W5-R-01, DECISION §17: (f2) and (f5). The accepted T5View rejects both
# mutants first in T5_f0_list, by the form of its proof (W3-I-04, W5-R-02). The
# target proofs are therefore also checked in isolation: the imports of
# T5View.v and the declarations each target needs, copied verbatim and in
# order, compile against the pristine ViewSpec and fail inside the target
# against the mutant. The mutated statements are refuted by
# LinkW8.T5_f2_M_refuted and LinkW8.T5_f5_R_refuted through
# independent_mis_not_f2 and independent_rev_not_f5 of IndependentW5Final.
block() {   # file name: a definition up to its final ".", a proof up to "Qed."
  awk -v n="$2" '
    !f && ($1 == "Definition" || $1 == "Lemma" || $1 == "Theorem") {
      x = $2; sub(/[^A-Za-z0-9_'"'"'].*$/, "", x); if (x == n) { f = 1; kind = $1 } }
    f { print }
    f && kind == "Definition" && /\.[[:space:]]*$/ { exit }
    f && kind != "Definition" && /(^|[[:space:]])Qed\.[[:space:]]*$/ { exit }' "$1"
}
isolate() {   # module out names…
  local module=$1 out=$2 name; shift 2
  awk '{ print } /^Import ListNotations\.$/ { exit }' "$module.v" > "$out.v"
  for name in $(for name in "$@"; do
      test "$(grep -cE "^(Definition|Lemma|Theorem) $name([ :]|$)" "$module.v")" = 1
      printf '%s %s\n' "$(grep -nE "^(Definition|Lemma|Theorem) $name([ :]|$)" "$module.v" | cut -d: -f1)" "$name"
    done | sort -n | cut -d' ' -f2); do
    block "$module.v" "$name" > "$out.block"
    test -s "$out.block"
    cat "$out.block" >> "$out.v"; echo >> "$out.v"
  done
  rm -f "$out.block"
  echo "Isolated $out: $(wc -l < "$out.v") lines of $module.v ($*)"
}
isolate T5View T5ViewF2 T5_f2 TBases NoDup_map_inj view_group_in in_flat T5_f2_list
isolate T5View T5ViewF5 T5_f5 T5_f5_list
for m in T5ViewF2 T5ViewF5; do rocq compile -q -Q . Idris "$m.v"; done
echo 'Isolated targets compile against the pristine ViewSpec'
w5_mutant() {   # name old new witness target refutation
  grep -qx "Lemma $6 :" LinkW8.v
  echo "-- W5-R-01 mutant ($1): $3"
  mutate_str ViewSpec "$2" "$3"
  rocq compile -q -Q . Idris ViewSpec.v
  if rocq compile -q -Q . Idris T5View.v > "w5-$1-accepted.log" 2>&1; then
    echo "Escaped mutant in the accepted T5View: $1"; exit 1
  fi
  if grep -q 'inconsistent assumptions' "w5-$1-accepted.log"; then
    echo "Inconsistent library is not a rejection: $1"; exit 1
  fi
  echo "The accepted T5View rejects it at line $(first_error_line "w5-$1-accepted.log")"
  expect_reject "$4" "$5" "w5-$1.log"
  restore ViewSpec
  echo "Refutation of the mutated statement: LinkW8.$6"
}
w5_mutant f2 "$old_M" "$new_M" T5ViewF2 T5_f2_list T5_f2_M_refuted
w5_mutant f5 "$old_R" "$new_R" T5ViewF5 T5_f5_list T5_f5_R_refuted

# DECISION §10.3: the shared compress mutant (firstn 3) of the final W2 review
# (reviews/w2-final/reproduce.sh:221–234), in a separate copy of the W0–W2
# corpus (_CoqProject of e0a-w2-accepted) with the W1 and W2 regressions. Both
# sides of L10.2 and the earlier examples still compile; the independent lemma
# and the four-run example reject it.
grep -qF "sed -i 's/\\bcompress\\b/compress_unbounded/g' GenericSpec.v" "$w2_final"
grep -qF '  firstn 3 (compress_unbounded eqb l).' "$w2_final"
mkdir compress
mapfile -t legacy < <(git -C "$root" show "$w2:$src/_CoqProject" | grep -E '^[A-Za-z0-9_]+\.v$' | sed 's/\.v$//')
test "${#legacy[@]}" = 47
for m in "${legacy[@]}" IndependentW1R5 IndependentW2 RunAnchor FinalCases; do
  [[ " ${project[*]} ${regressions[*]} " == *" $m "* ]]
  cp "$m.v" compress/
done
(
  cd compress
  sed -i 's/\bcompress\b/compress_unbounded/g' GenericSpec.v
  cat >> GenericSpec.v <<'MUTANT'
Definition compress {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  firstn 3 (compress_unbounded eqb l).
MUTANT
  for m in "${legacy[@]}" IndependentW1R5 IndependentW2; do
    rocq compile -q -Q . Idris "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  done
  grep -q 'L10_2_some' PageRefl.v
  rocq check -silent -Q . Idris Idris.AuditW2 Idris.ExamplesA Idris.IndependentW2
  echo "Shared compress: ${#legacy[@]} W0–W2 modules and the W1, W2 regressions compile, kernel check passes"
  expect_reject RunAnchor compress_pages_run_starts compress-anchor.log
  expect_reject FinalCases four_page_runs compress-example.log
)

stage 'Restored library'
for m in GateA ViewSpec; do cmp "$m.v" "$root/$src/$m.v"; done
# Every compiled library is byte for byte the one that passed the kernel
# check above, so the check is not repeated.
sha1sum --quiet -c pristine.sha1
echo "Restored library: $(wc -l < pristine.sha1) compiled libraries byte for byte as before the mutants"
echo "W8 MACHINE PASS in $(( $(date +%s) - began ))s (machine criteria only; semantic acceptance separate)"
