#!/usr/bin/env bash
# Print an index of theorem-like declarations in verification/evidence-agent/rocq as TSV:
# stage  file:line  kind  name  statement
# Stage is the first e0a-wN-accepted tag that contains the commit adding the file ("open" if none).
# Generated on demand and not committed, so it never goes stale.
# Usage: tools/lemma-index.sh | grep -i page
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
cd "$root"
src=verification/evidence-agent/rocq
mapfile -t tags < <(git tag --merged HEAD -l 'e0a-w*-accepted')

stage_of() {
  local added t first=
  added=$(git log --diff-filter=A --format=%H -- "$1" | tail -n 1)
  [ -n "$added" ] || { echo open; return; }
  for t in "${tags[@]}"; do
    if git merge-base --is-ancestor "$added" "$t" &&
       { [[ -z $first ]] || git merge-base --is-ancestor "$t" "$first"; }; then
      first=$t
    fi
  done
  first=${first:-open}
  first=${first#e0a-}
  echo "${first%-accepted}"
}

printf 'stage\tlocation\tkind\tname\tstatement\n'
for f in "$src"/*.v; do
  stage=$(stage_of "$f")
  awk -v stage="$stage" -v file="${f##*/}" '
    function flush() {
      gsub(/[[:space:]]+/, " ", stmt)
      if (length(stmt) > 300) stmt = substr(stmt, 1, 297) "..."
      printf "%s\t%s:%d\t%s\t%s\t%s\n", stage, file, line, kind, name, stmt
      inside = 0
    }
    !inside && match($0, /^[[:space:]]*(Theorem|Lemma|Corollary|Proposition|Fact|Remark)[[:space:]]+[A-Za-z0-9_'\''.]+/) {
      split(substr($0, RSTART, RLENGTH), parts, /[[:space:]]+/)
      kind = (parts[1] == "" ? parts[2] : parts[1]); name = (parts[1] == "" ? parts[3] : parts[2])
      line = NR; stmt = substr($0, RSTART + RLENGTH); inside = 1
      if (stmt ~ /\.[[:space:]]*$/) flush()
      next
    }
    inside { stmt = stmt " " $0; if ($0 ~ /\.[[:space:]]*$/) flush() }
  ' "$f"
done
