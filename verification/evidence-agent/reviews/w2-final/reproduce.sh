#!/usr/bin/env bash
set -euo pipefail

root=$(git -C "${1:-.}" rev-parse --show-toplevel)
review="$root/verification/evidence-agent/reviews/w2-final"
src=verification/evidence-agent/rocq
arch=verification/evidence-agent/reviews/w2-architecture
w1review=verification/evidence-agent/reviews/w1-remediation
base=bf9bb8d1023534f1ba5d4c5e69c5a78a4bc1ac8a
candidate=5d7f13cd73c1db1ba99dd4f59d2b6066358fd704
architecture=990fecc62ef9d842bf38377a14ba5b6a9038d5b4
arch_ci=8824b85a0f97ca4b783a7a49c006149b341b2692
r5=474ea4e340b28c14b8a61ce51185461ad15be751
r4=8bb45d626aac07efe014a749483e55f020ecd716
w0=7550847ab4341efd8b2a69c15acb567bc766a079
w1=728d45831f35dae51e6232565ab7f8a16fd1baa3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

git_source() { git -C "$root" "$@"; }
printf 'Candidate %s\nArchitecture %s (CI source %s)\nApproved base %s\n' "$candidate" "$architecture" "$arch_ci" "$base"
test "$(git_source merge-base "$base" "$candidate")" = "$base"
test "$(git_source merge-base "$candidate" "$architecture")" = "$candidate"
git_source diff --check "$base" "$candidate"
git_source diff --stat "$base" "$candidate"
git_source diff --exit-code "$candidate" "$architecture" -- "$src" "$w1review" research/evidence-agent docs/architecture-v0.2/DECISION.md
git_source diff --exit-code "$arch_ci" "$architecture" -- "$src" "$arch/IndependentW2.v" "$arch/reproduce-independent.sh"

r5file=research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
r4file=research/evidence-agent/A1_SPECIFICATION.md
for info in "$r5 $r5file ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5" "$r4 $r4file f549e4266778ed9e96235ba97fa9ad2c38f915f8"; do
  read -r fixed file blob <<<"$info"
  for rev in "$fixed" "$base" "$candidate" "$architecture"; do
    test "$(git_source rev-parse "$rev:$file")" = "$blob"
  done
  printf 'Verified frozen %s %s %s\n' "$fixed" "$blob" "$file"
done

for info in "$w0 18" "$w1 30"; do
  read -r accepted expected <<<"$info"
  count=0
  while IFS=$'\t' read -r header path; do
    [[ "$path" == *.v ]] || continue
    for rev in "$base" "$candidate" "$architecture"; do
      test "$(git_source rev-parse "$rev:$path")" = "${header##* }"
    done
    count=$((count + 1))
  done < <(git_source ls-tree -r "$accepted" "$src" "$w1review")
  test "$count" = "$expected"
  printf 'Verified %d .v blobs at accepted %s\n' "$count" "$accepted"
done
git_source show "$w1:$src/_CoqProject" > "$work/accepted.project"
git_source show "$candidate:$src/_CoqProject" > "$work/candidate.project"
head -n "$(wc -l < "$work/accepted.project")" "$work/candidate.project" | cmp "$work/accepted.project" -
echo 'Verified accepted _CoqProject prefix'

rocq --version
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.1.1
printf 'Node %s\n' "$(node --version)"

git clone -q --shared --no-checkout "$root" "$work/checkout"
git -C "$work/checkout" checkout -q --detach "$candidate"
git -C "$work/checkout" worktree add -q --detach "$work/architecture" "$architecture"
archdir="$work/architecture/$arch"
bash "$work/checkout/verification/evidence-agent/reviews/w2/reproduce.sh" "$work/checkout" > "$work/developer.log" 2>&1 ||
  { cat "$work/developer.log"; exit 1; }
rg 'W2 (revision|verified|specification dependency|.*assumption audit|ordinary-sort|MACHINE PASS)|The Rocq Prover|compiled with OCaml' "$work/developer.log"

bash "$archdir/reproduce-independent.sh" "$work/architecture" > "$work/architect.log" 2>&1 ||
  { cat "$work/architect.log"; exit 1; }
cat "$work/architect.log"
node "$archdir/finite-model-check.js" > "$work/finite.json"
cmp "$work/finite.json" "$archdir/FINITE_MODEL_RESULTS.json"
python3 - "$work/finite.json" <<'PY'
import json
import sys

with open(sys.argv[1]) as stream:
    result = json.load(stream)
for kind in ("page", "segments"):
    section = result[kind]
    print(f"{kind}: {section['cases']} cases, {section['disagreements']} differences, "
          f"{sum(m['count'] > 0 for m in section['mutants'].values())} caught mutants")
print("Finite-model JSON identical to archived result")
PY

mkdir "$work/clean"
cp "$work/checkout/$src/"{*.v,_CoqProject} "$work/clean/"
cp "$work/checkout/$w1review/IndependentW1R5.v" "$archdir/IndependentW2.v" \
  "$review/RunAnchor.v" "$review/FinalCases.v" "$work/clean/"
cd "$work/clean"

mapfile -t project < <(rg '^\w+\.v$' _CoqProject)
printf '%s\n' "${project[@]}" | sort | cmp - <(find . -maxdepth 1 -name '*.v' -printf '%f\n' |
  sort | rg -v '^(IndependentW1R5|IndependentW2|RunAnchor|FinalCases)\.v$')
legacy=("${project[@]}" IndependentW1R5.v IndependentW2.v)
all=("${legacy[@]}" RunAnchor.v FinalCases.v)
if rg -n '^\s*(Axioms?|Parameters?|Admitted|admit|Declare ML Module|Unset (Guard|Universe|Positivity) Checking)\b' \
  "${all[@]}"; then
  exit 1
fi
echo 'Source guard passed'
rocq dep -Q . Idris "${all[@]}" > dependencies.log
python3 - "${all[@]}" <<'PY'
from pathlib import Path
import sys

nodes = [Path(p).stem for p in sys.argv[1:]]
edges = {}
for line in Path("dependencies.log").read_text().splitlines():
    targets, prerequisites = line.split(":", 1)
    target = next((x for x in targets.split() if x.endswith(".vo")), None)
    if target is not None:
        edges[Path(target).stem] = {
            Path(x).stem for x in prerequisites.split() if x.endswith(".vo")
        }
assert set(edges) == set(nodes)
position = {module: i for i, module in enumerate(nodes)}
assert all(position[d] < position[m] for m, deps in edges.items() for d in deps)

def closure(module):
    reachable = set()
    todo = list(edges[module])
    while todo:
        dep = todo.pop()
        if dep not in reachable:
            reachable.add(dep)
            todo.extend(edges[dep])
    return reachable

for spec in [name for name in nodes if name.endswith("Spec")] + ["W2Types"]:
    assert not {dep for dep in closure(spec) if dep.endswith(("Alg", "Refl")) or dep == "GateA"}
print(f"Dependency graph: {len(nodes)} nodes, {sum(map(len, edges.values()))} local edges; "
      "topological order and specification independence verified")
PY

compile() { rocq compile -q -Q . Idris "$1"; }
for file in "${all[@]}"; do
  printf 'Compile %s\n' "$file"
  compile "$file" > "${file%.v}.log" 2>&1 || { cat "${file%.v}.log"; exit 1; }
done
for audit in AuditGeneric:6 AuditText:3 Audit:20 AuditW1Boundary:4 AuditW1Policy:11 IndependentW1R5:3 AuditW2:18 IndependentW2:4; do
  module=${audit%:*}
  closed=$(rg -c '^Closed under the global context$' "$module.log")
  test "$closed" = "${audit#*:}"
  printf '%s: %d closed outputs\n' "$module" "$closed"
done

# Request assumptions for every public theorem/example and data/algorithm declaration.
{
  printf 'From Idris Require Import'
  printf ' %s' "${all[@]%.v}"
  printf '.\n'
  awk '
    $1 ~ /^(Lemma|Theorem|Example|Corollary|Fact|Proposition|Definition|Fixpoint|Record|Inductive)$/ {
      module = FILENAME
      sub(/\.v$/, "", module)
      name = $2
      sub(/[^[:alnum:]_].*$/, "", name)
      printf "Print Assumptions Idris.%s.%s.\n", module, name
    }' "${all[@]}"
} > FullAudit.v
compile FullAudit.v > FullAudit.log 2>&1 || { cat FullAudit.log; exit 1; }
audit_count=$(rg -c '^Print Assumptions' FullAudit.v)
test "$audit_count" = "$(rg -c '^Closed under the global context$' FullAudit.log)"
test "$audit_count" = "$(wc -l < FullAudit.log)"
printf 'Full assumption audit: %d closed outputs\n' "$audit_count"
printf 'Example declarations: candidate=%s architect=%s final=%s\n' \
  "$(rg -c '^Example ' ExamplesA.v)" "$(rg -c '^Example ' IndependentW2.v)" "$(rg -c '^Example ' FinalCases.v)"

roots=()
for file in "${all[@]}" FullAudit.v; do roots+=("Idris.${file%.v}"); done
rocq check -silent -Q . Idris "${roots[@]}"
printf 'rocq check: %d roots, exit 0\n' "${#roots[@]}"

verify_rejection() {
  local file=$1 target=$2 log=$3 line start end
  line=$(awk '
    /^File .*line [0-9]+,/ {
      line = $0
      sub(/^.*line /, "", line)
      sub(/,.*/, "", line)
    }
    /^Error:/ { print line; exit }
  ' "$log")
  start=$(rg -n "^(Example|Theorem) $target " "$file" | cut -d: -f1)
  end=$(awk -v n="$start" 'NR >= n && /(^|[[:space:]])Qed\.[[:space:]]*$/ { print NR; exit }' "$file")
  if [[ ! "$line" =~ ^[0-9]+$ || ! "$start" =~ ^[0-9]+$ || ! "$end" =~ ^[0-9]+$ ]] ||
     (( line < start || line > end )); then
    printf 'Unexpected rejection in %s at line %s (expected %s at %s–%s)\n' \
      "$file" "$line" "$target" "$start" "$end" >&2
    return 1
  fi
  printf 'Mutation rejected in %s:%s (%s)\n' "$file" "$line" "$target"
}

expect_reject() {
  local file=$1 target=$2 log=$3
  if compile "$file" > "$log" 2>&1; then
    printf 'Mutation escaped: %s (%s)\n' "$log" "$target"
    exit 1
  fi
  cat "$log"
  verify_rejection "$file" "$target" "$log"
}

cp GateA.v GateA.original
for name in absolute response term; do
  case "$name" in
    absolute) expr='s/(q_off q)) gs/(q_aoff q)) gs/'; target=fragment_window_and_observed_response ;;
    response) expr='s/gp_parseT p (rec_resp r)/gp_parseT p []/'; target=fragment_window_and_observed_response ;;
    term) expr='s/(q_vu q)))/(lease pi rqD)))/'; target=evidence_revocation_caps_both_leases ;;
  esac
  sed "$expr" GateA.original > GateA.v
  ! cmp -s GateA.v GateA.original
  compile GateA.v
  expect_reject FinalCases.v "$target" "$name.log"
done
cp GateA.original GateA.v

# Mutate the shared dependency in this temporary copy, then rebuild both sides of L10.2.
sed -i 's/\bcompress\b/compress_unbounded/g' GenericSpec.v
cat >> GenericSpec.v <<'MUTANT'
Definition compress {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  firstn 3 (compress_unbounded eqb l).
MUTANT
for file in "${legacy[@]}"; do
  compile "$file" > "shared-${file%.v}.log" 2>&1 ||
    { cat "shared-${file%.v}.log"; exit 1; }
done
rocq check -silent -Q . Idris Idris.AuditW2 Idris.ExamplesA Idris.IndependentW2
echo 'Shared compress cap: both L10.2 directions, all legacy examples and kernel check still pass'
expect_reject RunAnchor.v compress_pages_run_starts shared-anchor.log
expect_reject FinalCases.v four_page_runs shared-example.log
echo 'W2 FINAL REVIEW CHECKS PASS'
