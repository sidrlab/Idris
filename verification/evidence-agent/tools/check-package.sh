#!/usr/bin/env bash
# Local package checks only. Proofs run separately via reproduce-at.sh.
#   check-package.sh N [head] [base]   # HEAD, e0a-wN-base by default
#   check-package.sh --final [head]    # accepted E0 series before publication
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
cd "$root"
ea=verification/evidence-agent
die() { echo "FAIL  $*" >&2; exit 1; }
usage() { echo "usage: check-package.sh N [head] [base] | --final [head]" >&2; exit 2; }
[[ $# -ge 1 && $# -le 3 ]] || usage
head=$(git rev-parse --verify "${2:-HEAD}^{commit}")

# Recheck each package at its own acceptance, in the order of DECISION §50.
# The owner chooses the number for T4r. It is the stage between W10 and W11.
if [[ $1 == --final ]]; then
  [[ $# -le 2 ]] || usage
  t4r=
  for t in $(git tag --merged "$head" -l 'e0a-w*-base'); do
    [[ $t =~ ^e0a-w([0-9]+)-base$ ]] || continue
    k=${BASH_REMATCH[1]}
    [[ $k != 11 ]] || continue
    git merge-base --is-ancestor refs/tags/e0a-w10-accepted "$t" || continue
    git merge-base --is-ancestor "$t" refs/tags/e0a-w11-base || continue
    [[ -z $t4r ]] || die "multiple stages between W10 and W11"
    t4r=$k
  done
  [[ -n $t4r ]] || die "no T4r base between W10 and W11"
  previous=refs/tags/e0a-w8-accepted
  for n in 10 "$t4r" 11 9; do
    status=$ea/rocq/W${n}_STATUS.md
    base=refs/tags/e0a-w$n-base
    accepted=refs/tags/e0a-w$n-accepted
    git merge-base --is-ancestor "$previous" "$base" || die "W$n base precedes $previous"
    end=$(git log -1 --format=%H "$head" -- "$status")
    [[ -n $end ]] || die "missing $status"
    git merge-base --is-ancestor "$accepted" "$end" || die "missing or unrelated $accepted"
    if [[ $n == "$t4r" ]]; then
      summary=$(git show "$end:$status")
      [[ $summary == *T4r* ]] || die "$status does not identify T4r"
    fi
    git diff --quiet "$end" "$head" -- "$ea/reviews/w$n" "$ea/reviews/w$n-review" ||
      die "W$n review materials changed after acceptance"
    [[ $n != 9 ]] || end=$head
    bash "$here/check-package.sh" "$n" "$end"
    previous=$end
  done
  echo "FINAL PACKAGE OK: $head (proofs not checked)"
  exit 0
fi

n=$1
[[ $n =~ ^(0|[1-9][0-9]*)$ ]] || usage
base_tag=refs/tags/e0a-w$n-base
base=$(git rev-parse -q --verify "${3:-$base_tag}^{commit}") ||
  die "missing W$n base: use the authorization tag $base_tag or pass the base explicitly"
if git show-ref --verify --quiet "$base_tag"; then
  [[ $base == "$(git rev-parse "$base_tag^{commit}")" ]] || die "base differs from $base_tag"
fi
status=$ea/rocq/W${n}_STATUS.md
rdir=$ea/reviews/w$n-review
# Stages about the code of the core: their directory of refinement/ and the shared files that the
# owner's decisions and the task name. A new stage of this kind adds its row.
dir='' also='' former=''
case $n in
  12)
    dir=$ea/refinement/
    # Rocq 9.3.1 (rocq.yml, README.md, build.sh, REVIEW_PROMPT.md), the licence of refinement/lib,
    # UPSTREAM.md and its link, this script.
    also=".github/workflows/rocq.yml LICENSE-DATA.md docs/README.md $ea/README.md $ea/UPSTREAM.md
      $ea/REVIEW_PROMPT.md $ea/tools/build.sh $ea/tools/check-package.sh" ;;
  14)
    dir=$ea/refinement/admitq/
    # The licence of refinement/admitq/lib, this script and where it is described.
    also="LICENSE-DATA.md $ea/README.md $ea/STAGE_CYCLE.md $ea/tools/check-package.sh"
    # The number of the stage before DECISION §70 changed it: its base has the status under it.
    former=13 ;;
  15)
    dir=$ea/refinement/gatea/
    # The licence of refinement/gatea/lib, this script and where it is described.
    also="LICENSE-DATA.md $ea/README.md $ea/STAGE_CYCLE.md $ea/tools/check-package.sh" ;;
esac
[[ -z $former ]] || also+=" $ea/rocq/W${former}_STATUS.md"
fail=0 sec=0
ok() { echo "OK    $*"; }
bad() { echo "FAIL  $*"; fail=1; sec=1; }

tag=$(git tag -l "e0a-w$n-candidate*" --sort=v:refname | tail -n 1)
[[ $tag =~ ^e0a-w$n-candidate(-([2-9]|[1-9][0-9]+))?$ ]] || die "missing or malformed W$n candidate: $tag"
cand=$(git rev-parse "refs/tags/$tag^{commit}")
git merge-base --is-ancestor "$cand" "$head" || die "$tag is not an ancestor of $head"
git merge-base --is-ancestor "$base" "$cand" || die "$cand does not build on $base"
[[ $base != "$cand" ]] || die "the authorization commit cannot be the candidate"
accepted=refs/tags/e0a-w$n-accepted
if git show-ref --verify --quiet "$accepted"; then
  [[ $(git rev-parse "$accepted^{commit}") == "$cand" ]] || die "$accepted differs from $tag"
fi
ok "$base → $tag ($cand) → $head"
summary=$(git show "$head:$status" 2>/dev/null || true)
if [[ $summary == *"$cand"* ]]; then ok "$status names the candidate"; else bad "$status does not name $cand"; fi

# W0–W8, W12 and W14 used the former CI procedure and were accepted by the CI run of their
# candidate. Do not require new artifacts in their history.
if (( n < 9 || n == 12 || n == 14 )); then
  echo "INFO  W$n was accepted by CI: no local run required, the CI run is not checked here"
else
  script=$ea/reviews/w$n/reproduce.sh
  git cat-file -e "$cand:$script" || die "missing $script at candidate"
  log=$rdir/LOCAL-$cand.log
  git cat-file -e "$head:$log" || die "no local run for $cand in $head"
  git show "$head:$log" | awk -v sha="$cand" -v script="$script" '
    $0 == "Revision " sha " = " sha { revision = 1 }
    END { exit !(revision && $0 == "LOCAL PASS " sha " " script) }' ||
    die "wrong revision or incomplete local run: $log"
  [[ $(git rev-list --count "$head" -- "$log") == 1 ]] || die "$log was edited"
  ok "local run recorded for $cand"
fi

# Include repeated reviews. A deleted review is still part of the history.
git cat-file -e "$head:$rdir/FINDINGS.md" || die "missing $rdir/FINDINGS.md"
findings=$(git log --format= --name-only "$head" -- "$rdir/FINDINGS*.md" | sort -u)
while read -r p; do
  [[ -n $p ]] || continue
  count=$(git rev-list --count "$head" -- "$p")
  if [[ $count == 1 ]]; then ok "$p committed once"
  else bad "$p changed after it was recorded ($count commits)"; fi
  git cat-file -e "$head:$p" || { bad "$p was removed"; continue; }
  verdict=$(git show "$head:$p" | grep -m 1 -E 'Вердикт|Verdict' || true)
  echo "      ${verdict:0:160}"
done <<<"$findings"

# Frozen specification.
sec=0
for f in research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md research/evidence-agent/A1_SPECIFICATION.md; do
  want=$(git rev-parse "e0a-a1-r5-frozen:$f")
  for r in "$cand" "$head"; do
    [ "$(git rev-parse -q --verify "$r:$f" || true)" = "$want" ] || bad "$f differs from e0a-a1-r5-frozen at ${r:0:7}"
  done
done
[ $sec = 1 ] || ok "frozen A1-r4 and A1-r5 unchanged"

# Frozen E0b: always for W9, for other stages if their base contains the freeze.
# The tag must be the revision that the owner approved in DECISION.
sec=0
e0b=research/evidence-agent/E0B.md
freeze=refs/tags/e0b-frozen
if (( n == 9 )) || git merge-base --is-ancestor "$freeze" "$base" 2>/dev/null; then
  frozen=$(git rev-parse -q --verify "$freeze^{commit}") || die "missing e0b-frozen"
  git merge-base --is-ancestor "$frozen" "$base" || die "e0b-frozen is not in the W$n base"
  want=$(git rev-parse -q --verify "$frozen:$e0b") || die "no $e0b at e0b-frozen"
  decision=$(git show "$base:docs/architecture-v0.2/DECISION.md" 2>/dev/null |
    grep -F "$frozen" | grep -F "$want" || true)
  [[ $decision == *e0b-frozen* ]] ||
    bad "DECISION at the W$n base does not approve e0b-frozen ($frozen, blob $want)"
  for r in "$base" "$cand" "$head"; do
    [ "$(git rev-parse -q --verify "$r:$e0b" || true)" = "$want" ] || bad "$e0b differs from e0b-frozen at ${r:0:7}"
  done
  [ $sec = 1 ] || ok "frozen E0b unchanged, ${frozen:0:7} as approved in DECISION"
fi

# The base, not the number, determines the predecessors. Check both directions:
# no missing acceptance for a prior W and no change to any accepted source.
sec=0
statuses=$(git ls-tree --name-only "$base:$ea/rocq")
while read -r filename; do
  [[ $filename =~ ^W([0-9]+)_STATUS\.md$ ]] || continue
  k=${BASH_REMATCH[1]}
  [[ $k != "$n" && $k != "$former" ]] || continue
  git merge-base --is-ancestor "refs/tags/e0a-w$k-accepted" "$base" ||
    bad "W$k has no acceptance in the W$n base"
done <<<"$statuses"
tags=$(git tag --merged "$base" -l 'e0a-w*-accepted')
[[ -n $tags ]] || die "no accepted predecessors at $base"
for t in $tags; do
  [[ $t =~ ^e0a-w[0-9]+-accepted$ ]] || die "unexpected tag $t"
  for r in "$cand" "$head"; do
    changed=$(git diff --name-only --no-renames --diff-filter=MDT "$t" "$r" -- "$ea/*.v")
    [[ -z $changed ]] || bad "accepted sources from $t changed at $r: $changed"
  done
done
[ $sec = 1 ] || ok "accepted sources at the stage base unchanged"

# Changes since the stage base.
sec=0
while IFS=$'\t' read -r st path; do
  if [[ -n $dir ]] && [[ $path == "$dir"* || " ${also//$'\n'/ } " == *" $path "* ]]; then continue; fi
  case "$st:$path" in
    "A:$ea/rocq/"*|"A:$ea/reviews/w$n/"*|"A:$rdir/"*) ;;
    "M:$ea/rocq/_CoqProject"|"M:$status"|"M:docs/architecture-v0.2/DECISION.md"|"M:ROADMAP.md") ;;
    *) bad "unexpected change since base ${base:0:7}: $st $path" ;;
  esac
done < <(git diff --name-status --no-renames "$base" "$head")
b=$(git show "$base:$ea/rocq/_CoqProject" && printf .)
h=$(git show "$head:$ea/rocq/_CoqProject" && printf .)
b=${b%.}
[[ $h == "$b"* ]] || bad "_CoqProject: the base part changed"
[ $sec = 1 ] || ok "since base ${base:0:7}: only new stage files, appended _CoqProject, $status, DECISION, ROADMAP${dir:+, ${dir#"$ea/"}, the shared files of W$n}"

# Changes after the candidate. The report reviews/wN/AUDIT.md may change in its
# text only: the Rocq names of its marked tables, which the stage scenario checks,
# stay those of the candidate.
audit=$ea/reviews/w$n/AUDIT.md
audit_names() {
  git show "$1:$audit" | awk '
    /^<!-- rocq-names: [a-z]+ -->$/ { region = 1; next }
    /^<!-- \/rocq-names -->$/ { region = 0; next }
    region { line = $0
      while (match(line, /`[^`]*`/)) {
        s = substr(line, RSTART + 1, RLENGTH - 2); line = substr(line, RSTART + RLENGTH)
        if (s ~ /^[A-Z][A-Za-z0-9]*\./) print s } }' | sort -u
}
after=$(git diff --name-only --no-renames "$cand" "$head")
while read -r path; do
  [ -n "$path" ] || continue
  case "$path" in
    "$status"|"$rdir/"*|docs/architecture-v0.2/DECISION.md|ROADMAP.md) ;;
    "$audit")
      if git cat-file -e "$cand:$audit" && git cat-file -e "$head:$audit" &&
         [ "$(audit_names "$cand")" = "$(audit_names "$head")" ]; then ok "$audit: text changed, names of the tables as at the candidate"
      else bad "$audit: names of the tables changed after the candidate"; fi ;;
    *) bad "changed after the candidate: $path" ;;
  esac
done <<<"$after"
echo "INFO  changed after the candidate: $(grep -c . <<<"$after" || true) files"

if [ $fail = 0 ]; then
  echo "PACKAGE OK: W$n, $tag at $cand (proofs not checked)"
else
  echo "PACKAGE FAIL: W$n"
  exit 1
fi
