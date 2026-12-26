#!/usr/bin/env bash
# Local incremental build of W13: the modules of W0-W8 that the goals use, the proofs of W12
# from ../proofs on the library and the translation of this directory, then proofs/. Products
# live outside the repository.
# Usage: refinement/admitq/build.sh
# Not a substitute for reviews/w13/reproduce.sh: no audit and no mutants. That gen/ is the
# translation of the slice is checked by translate.sh.
set -euo pipefail
shopt -s nullglob
export LC_ALL=C
accepted=34f4b7dce0afd70b010084e6d8554bf779b226ad # W0-W8, as in ../build.sh
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
base=verification/evidence-agent
required=9.3.1
cache=${IDRIS_ROCQ_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-rocq}/admitq-$(printf '%s' "$root" | sha1sum | cut -c1-12)-$required

command -v rocq >/dev/null || eval "$(opam env)"
version=$(rocq c --print-version | cut -d' ' -f1)
[ "$version" = "$required" ] || { echo "Rocq $required required, found $version" >&2; exit 1; }
# Both fail also when the commit is absent, as in a shallow clone.
git -C "$root" diff --quiet "$accepted" -- "$base/rocq/*.v" ||
  { echo "the sources of W0-W8 differ from $accepted or it is absent" >&2; exit 1; }
git -C "$root" diff --quiet e0a-w12-accepted -- "$base/refinement/proofs" "$base/refinement/lib" ||
  { echo "proofs/ or lib/ of W12 differ from e0a-w12-accepted or it is absent" >&2; exit 1; }
# The library of W12 only grew: diff finds nothing to delete.
for f in "$here"/../lib/*.v; do
  ! diff "$f" "$here/lib/${f##*/}" | grep '^<' >&2 || { echo "lib/${f##*/} lost lines of W12" >&2; exit 1; }
done

# put FROM TO: copy only a changed file, so that make rebuilds only what depends on it.
put() { cmp -s "$1" "$2" || cp "$1" "$2"; }
mkdir -p "$cache"/{model,lib,gen,w12,proofs}
# The examples and the audit of W12 are about its own translation and its set of cases.
w12=(Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs Values)
for m in "${w12[@]}"; do put "$here/../proofs/$m.v" "$cache/w12/$m.v"; done
for d in lib gen proofs; do
  for f in "$here/$d"/*.v; do put "$f" "$cache/$d/${f##*/}"; done
  for f in "$cache/$d"/*.v; do
    [ -e "$here/$d/${f##*/}" ] || rm -f "$f" "${f%.v}".{vo,vos,vok,glob} "$cache/$d/.${f##*/}.aux"
  done
done
for f in "$root/$base/rocq"/*.v; do put "$f" "$cache/model/${f##*/}"; done

cd "$cache"
paths=(-Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R w12 IdrisRefinement
  -R proofs IdrisRefinement)
# The templates of the external files are axioms by design; they are never compiled.
mapfile -t own < <(ls lib/*.v gen/*.v w12/*.v proofs/*.v | grep -v _Template)
# Of the model only what the own files need.
need=$(rocq dep "${paths[@]}" -sort "${own[@]}" | tr ' ' '\n' | grep .)
{
  printf -- '%s %s %s\n' "${paths[@]}"
  echo "$need"
} >_CoqProject.new
put _CoqProject.new _CoqProject
rocq makefile -f _CoqProject -o Makefile.rocq >makefile.log 2>&1 || { cat makefile.log >&2; exit 1; }
make -f Makefile.rocq -j"$(nproc)" >build.log 2>&1 || { grep -n -A12 'Error' build.log >&2 || cat build.log >&2; exit 1; }
echo "Build OK in $cache"
