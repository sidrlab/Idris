#!/usr/bin/env bash
# Local incremental build of W12: the modules of W0-W8 that the goals use, lib/, gen/,
# proofs/, vectors/ and the differential cases of the slice, tests/model/admit_q.v. Products
# live outside the repository. Then the vectors of the library: Rocq computes
# vectors/vectors.txt, Rust recomputes every line.
# Usage: refinement/build.sh
# Not a substitute for reviews/w12/reproduce.sh: no audit and no mutants.
set -euo pipefail
shopt -s nullglob
export LC_ALL=C
accepted=34f4b7dce0afd70b010084e6d8554bf779b226ad # W0-W8, the source W of CORE_PLAN
slice=ae5e72f8fbaacdf70aab7b5b1c667277d629ccdb # as in regenerate.sh
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
model=verification/evidence-agent/rocq
required=9.3.1 # rocq/W12_STATUS.md, "Инструменты и сборка"
cache=${IDRIS_ROCQ_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-rocq}/refinement-$(printf '%s' "$root" | sha1sum | cut -c1-12)-$required

command -v rocq >/dev/null || eval "$(opam env)"
version=$(rocq c --print-version | cut -d' ' -f1)
[ "$version" = "$required" ] || { echo "Rocq $required required, found $version" >&2; exit 1; }
# Later stages may add modules to the model. Fails also when the commit is absent, as in a shallow clone.
git -C "$root" diff --quiet --diff-filter=a "$accepted" -- "$model/*.v" ||
  { echo "the sources of W0-W8 differ from $accepted or it is absent" >&2; exit 1; }

# put FROM TO: copy only a changed file, so that make rebuilds only what depends on it.
put() { cmp -s "$1" "$2" || cp "$1" "$2"; }
mkdir -p "$cache"/{model,lib,gen,proofs,vectors,cases}
for d in lib gen proofs vectors; do
  for f in "$here/$d"/*.v; do put "$f" "$cache/$d/${f##*/}"; done
  for f in "$cache/$d"/*.v; do
    [ -e "$here/$d/${f##*/}" ] || rm -f "$f" "${f%.v}".{vo,vos,vok,glob} "$cache/$d/.${f##*/}.aux"
  done
done
for f in "$root/$model"/*.v; do put "$f" "$cache/model/${f##*/}"; done
git -C "$root" show "$slice:crates/evidence-core/tests/model/admit_q.v" >"$cache/cases/new"
put "$cache/cases/new" "$cache/cases/admit_q.v"

cd "$cache"
paths=(-Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R cases IdrisRefinement
  -R proofs IdrisRefinement)
# The templates of the external files are axioms by design; they are never compiled.
mapfile -t own < <(ls lib/*.v gen/*.v proofs/*.v | grep -v _Template)
# Of the model only what the own files need.
need=$(rocq dep "${paths[@]}" -sort "${own[@]}" | tr ' ' '\n' | grep .)
{
  printf -- '%s\n' "-Q model Idris" "-R lib IdrisRefinement" "-R gen IdrisRefinement" \
    "-R cases IdrisRefinement" "-R proofs IdrisRefinement"
  echo "$need"
} >_CoqProject.new
put _CoqProject.new _CoqProject
rocq makefile -f _CoqProject -o Makefile.rocq >makefile.log 2>&1 || { cat makefile.log >&2; exit 1; }
make -f Makefile.rocq -j"$(nproc)" >build.log 2>&1 || { grep -n -A12 'Error' build.log >&2 || cat build.log >&2; exit 1; }
echo "Build OK in $cache"

# The printed string, without the frame that Rocq puts around it.
rocq c -q "${paths[@]}" vectors/Vectors.v >vectors/out
sed -e '1s/^ *= "//' -e '/^" *$/,$d' vectors/out >vectors/vectors.txt
diff "$here/vectors/vectors.txt" vectors/vectors.txt ||
  { echo "vectors/vectors.txt is not what Rocq computes, see $cache/vectors/vectors.txt" >&2; exit 1; }
(cd "$root" && rustc --edition=2024 -o "$cache/vectors/vectors" "$here/vectors/vectors.rs")
vectors/vectors <vectors/vectors.txt >vectors/rust.txt
diff vectors/vectors.txt vectors/rust.txt || { echo "Rust and the library differ" >&2; exit 1; }
echo "Vectors OK: $(wc -l <vectors/vectors.txt) lines, $(cd "$root" && rustc -V)"
