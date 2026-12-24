#!/usr/bin/env bash
# Print the part of a file worth reading instead of the whole file.
#   tools/outline.sh FILE.v...                 definitions and statements, proof bodies omitted
#   tools/outline.sh FILE.md                   headings with line numbers and section sizes
#   tools/outline.sh FILE.md HEADING...        the named sections with their subsections
# HEADING is the exact heading text without the leading #.
set -euo pipefail
[ $# -ge 1 ] || { sed -n '2,6s/^# \{0,1\}//p' "$0" >&2; exit 2; }

if [[ $1 == *.v ]]; then
  for f in "$@"; do
    [ $# -eq 1 ] || printf '(* ===== %s ===== *)\n' "${f##*/}"
    awk '
      !skip && /^[[:space:]]*Proof([[:space:].]|$)/ { skip = 1 }
      !skip { print }
      skip && /(Qed|Defined|Admitted|Abort)\.[[:space:]]*$/ { skip = 0 }
    ' "$f"
  done
  exit
fi

file=$1; shift
if [ $# -eq 0 ]; then
  awk '
    /^```/ { code = !code }
    !code && /^#+ / { if (head != "") print size "\t" head; head = NR "\t" $0; size = 0 }
    { size += length($0) + 1 }
    END { if (head != "") print size "\t" head }
  ' "$file"
  exit
fi
for title in "$@"; do
  TITLE=$title awk '
    /^```/ { code = !code }
    !code && /^#+ / {
      level = index($0, " ") - 1
      if (on && level <= depth) on = 0
      if (!on && substr($0, level + 2) == ENVIRON["TITLE"]) { on = 1; depth = level; found = 1 }
    }
    on { print }
    END { if (!found) { print "no section: " ENVIRON["TITLE"] > "/dev/stderr"; exit 1 } }
  ' "$file"
done
