#!/usr/bin/env bash
# Package check of stage N before the owner's acceptance (AGENTS.md, stage cycle, step 4).
# Checks the package only, not the proofs:
#   - the latest e0a-wN-candidate* tag: same commit on origin, named in WN_STATUS.md, ancestor of head;
#   - the CI run of that tag passed on that commit;
#   - FINDINGS*.md of the stage were committed once and never edited;
#   - frozen A1 files and every .v of the accepted tags in the history of head are unchanged at the
#     candidate and at head; the accepted tags of a branch that is not merged are only named;
#   - since the stage base only new stage files, _CoqProject (prefix kept), WN_STATUS.md and,
#     in the acceptance commit, DECISION.md and ROADMAP.md changed; for a stage about the code of the
#     core also its directory of refinement/ and the shared files that the owner's decisions and
#     the task name (table below);
#   - after the candidate only WN_STATUS.md, reviews/wN-review/, DECISION.md and ROADMAP.md changed,
#     and the text of reviews/wN/AUDIT.md with the same Rocq names in its tables.
# Usage: tools/check-package.sh N [head] [base]; the base of a stage about the code of the core is
# explicit, because its branch comes from p1:
#   tools/check-package.sh 12 HEAD "$(git merge-base HEAD origin/p1)"
#   tools/check-package.sh 14 HEAD 310430438d9a2b77caa78699cf774313d348f198   the last merge of p1
#   head — stage branch head (default HEAD); base — stage base (default: merge-base of head and origin/main).
set -euo pipefail
n=${1:?usage: check-package.sh N [head] [base]}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
cd "$root"
git fetch -q --tags origin
head=$(git rev-parse --verify "${2:-HEAD}^{commit}")
base=$(git rev-parse --verify "${3:-$(git merge-base "$head" origin/main)}^{commit}")
ea=verification/evidence-agent
status=$ea/rocq/W${n}_STATUS.md
rdir=$ea/reviews/w$n-review
fail=0 sec=0
ok() { echo "OK    $*"; }
bad() { echo "FAIL  $*"; fail=1; sec=1; }

# Candidate tag.
tag=$(git tag -l "e0a-w$n-candidate*" --sort=v:refname | tail -n 1)
if [ -z "$tag" ]; then echo "FAIL  no tag e0a-w$n-candidate*"; exit 1; fi
cand=$(git rev-parse "$tag^{commit}")
remote=$(git ls-remote origin "refs/tags/$tag" "refs/tags/$tag^{}" | awk 'END { print $1 }')
if [ "$remote" = "$cand" ]; then ok "$tag → $cand, same on origin"; else bad "$tag: local $cand, origin ${remote:-none}"; fi
if git merge-base --is-ancestor "$cand" "$head"; then ok "candidate is an ancestor of head ${head:0:7}"; else bad "candidate is not an ancestor of head ${head:0:7}"; fi
if git merge-base --is-ancestor "$base" "$cand"; then ok "candidate builds on base ${base:0:7}"; else bad "base ${base:0:7} is not an ancestor of the candidate"; fi
summary=$(git show "$head:$status" 2>/dev/null || true)
if [[ $summary == *"$cand"* ]]; then ok "$status names the candidate"; else bad "$status does not name $cand"; fi

# CI of the tag.
ci=$(gh run list --workflow rocq.yml --limit 100 --json databaseId,headSha,headBranch,status,conclusion \
  --jq "[.[] | select(.headBranch == \"$tag\" and .headSha == \"$cand\")] | if length > 0 then .[0] | \"\(.databaseId) \(.status) \(.conclusion)\" else \"\" end")
case "$ci" in
  *" completed success") ok "CI run ${ci%% *} of $tag: success" ;;
  "") bad "no CI run of $tag on $cand" ;;
  *) bad "CI run of $tag: $ci" ;;
esac

# Reviews.
for f in FINDINGS-definitions.md FINDINGS.md; do
  p=$rdir/$f
  if ! git cat-file -e "$head:$p" 2>/dev/null; then
    if [ "$f" = FINDINGS.md ]; then bad "$p is missing"; else echo "INFO  no $f"; fi
    continue
  fi
  count=$(git rev-list --count "$head" -- "$p")
  if [ "$count" = 1 ]; then ok "$f committed once ($(git log -1 --format=%h "$head" -- "$p")), not edited since"
  else bad "$f changed after it was recorded ($count commits)"; fi
  text=$(git show "$head:$p")
  verdict=$(grep -m 1 -E 'Вердикт|Verdict' <<<"$text" || true)
  echo "      ${verdict:0:160}"
done

# Frozen specification.
sec=0
for f in research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md research/evidence-agent/A1_SPECIFICATION.md; do
  want=$(git rev-parse "e0a-a1-r5-frozen:$f")
  for r in "$cand" "$head"; do
    [ "$(git rev-parse -q --verify "$r:$f" || true)" = "$want" ] || bad "$f differs from e0a-a1-r5-frozen at ${r:0:7}"
  done
done
[ $sec = 1 ] || ok "frozen A1-r4 and A1-r5 unchanged"

# Accepted sources.
declare -A at_cand at_head
while read -r _ _ blob path; do at_cand[$path]=$blob; done < <(git ls-tree -r "$cand" -- "$ea")
while read -r _ _ blob path; do at_head[$path]=$blob; done < <(git ls-tree -r "$head" -- "$ea")
checked=0 sec=0
for t in $(git tag -l 'e0a-w*-accepted' --sort=v:refname); do
  k=${t#e0a-w}; k=${k%-accepted}
  [ "$k" -lt "$n" ] || continue
  if ! git merge-base --is-ancestor "$t" "$head"; then echo "INFO  $t is not in the history of head, not compared"; continue; fi
  while read -r _ _ blob path; do
    checked=$((checked + 1))
    [ "${at_cand[$path]:-}" = "$blob" ] || bad "$path from $t differs at the candidate"
    [ "${at_head[$path]:-}" = "$blob" ] || bad "$path from $t differs at head"
  done < <(git ls-tree -r "$t" -- "$ea" | awk '$4 ~ /\.v$/')
done
[ "$checked" -gt 0 ] || bad "no accepted tag in the history of head"
[ $sec = 1 ] || ok "$checked .v of the accepted tags unchanged"

# Changes since the stage base.
sec=0
dir='' also=''
case $n in
  12)
    dir=$ea/refinement/
    # Rocq 9.3.1 (rocq.yml, README.md, build.sh, REVIEW_PROMPT.md), the licence of refinement/lib, UPSTREAM.md and its
    # link, this script.
    also=".github/workflows/rocq.yml LICENSE-DATA.md docs/README.md $ea/README.md $ea/UPSTREAM.md
      $ea/REVIEW_PROMPT.md $ea/tools/build.sh $ea/tools/check-package.sh" ;;
  14)
    dir=$ea/refinement/admitq/
    # The licence of refinement/admitq/lib, this script and where it is described; the status under
    # the number that the stage had before DECISION §70 changed it.
    also="LICENSE-DATA.md $ea/README.md $ea/STAGE_CYCLE.md $ea/tools/check-package.sh $ea/rocq/W13_STATUS.md" ;;
esac
while IFS=$'\t' read -r st path; do
  if [ -n "$dir" ] && [[ $path == "$dir"* || " ${also//$'\n'/ } " == *" $path "* ]]; then continue; fi
  case "$st:$path" in
    "A:$ea/rocq/"*|"A:$ea/reviews/w$n/"*|"A:$rdir/"*) ;;
    "M:$ea/rocq/_CoqProject"|"M:$status"|"M:docs/architecture-v0.2/DECISION.md"|"M:ROADMAP.md") ;;
    *) bad "unexpected change since base ${base:0:7}: $st $path" ;;
  esac
done < <(git diff --name-status --no-renames "$base" "$head")
b=$(git show "$base:$ea/rocq/_CoqProject"); h=$(git show "$head:$ea/rocq/_CoqProject")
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
after=$(git diff --name-only "$cand" "$head")
while read -r path; do
  [ -n "$path" ] || continue
  case "$path" in
    "$status"|"$rdir/"*|docs/architecture-v0.2/DECISION.md|ROADMAP.md) ;;
    "$audit")
      if [ "$(audit_names "$cand")" = "$(audit_names "$head")" ]; then ok "$audit: text changed, names of the tables as at the candidate"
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
