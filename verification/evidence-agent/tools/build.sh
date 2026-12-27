#!/usr/bin/env bash
# Incremental local build of verification/evidence-agent/rocq.
# Build products live outside the repository; only changed modules and their dependents are recompiled.
# Usage: tools/build.sh [make targets...]     e.g. tools/build.sh PageRefl.vo
# Not a substitute for a stage reproduce.sh: no source guard, audits or mutants.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
src=$root/verification/evidence-agent/rocq
required=9.3.1   # README.md, "Окружение"
cache=${IDRIS_ROCQ_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-rocq}/$(printf '%s' "$root" | sha1sum | cut -c1-12)-$required

command -v rocq >/dev/null || eval "$(opam env)"
version=$(rocq c --print-version | cut -d' ' -f1)
if [ "$version" != "$required" ]; then
  echo "Rocq $required required, found $version (check the active opam switch)" >&2
  exit 1
fi

mkdir -p "$cache"
for f in "$src"/*.v "$src"/_CoqProject; do
  cmp -s "$f" "$cache/${f##*/}" || cp "$f" "$cache/"
done
for f in "$cache"/*.v; do
  [ -e "$src/${f##*/}" ] || rm -f "$f" "${f%.v}".vo* "${f%.v}".glob "${f%.v}".aux
done

cd "$cache"
rocq makefile -f _CoqProject -o Makefile.rocq >/dev/null
make -f Makefile.rocq -j"$(nproc)" "$@"
echo "Build OK in $cache"
