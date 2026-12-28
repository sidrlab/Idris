#!/usr/bin/env bash
# Local incremental build of W15: the modules of W0-W8 that the goals use, the proofs of W12 and
# of W14 from ../proofs and ../admitq/proofs on the library and the translation of this
# directory, then proofs/ with the examples of the slice, tests/model/*.v. Products live outside
# the repository. Then the vectors: those of W12 and W14 give the same on this library, Rocq
# computes vectors/vectors.txt, Rust recomputes every line.
# Usage: refinement/gatea/build.sh
# Not a substitute for reviews/w15/reproduce.sh: no audit and no mutants. That gen/ is the
# translation of the slice is checked by regenerate.sh.
set -euo pipefail
shopt -s nullglob
export LC_ALL=C
accepted=34f4b7dce0afd70b010084e6d8554bf779b226ad # W0-W8, as in ../build.sh
slice=4c6f22fe73045df8210a9206c663e2e4e851d9f8 # as in regenerate.sh
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
base=verification/evidence-agent
required=9.3.1
cache=${IDRIS_ROCQ_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-rocq}/gatea-$(printf '%s' "$root" | sha1sum | cut -c1-12)-$required

command -v rocq >/dev/null || eval "$(opam env)"
version=$(rocq c --print-version | cut -d' ' -f1)
[ "$version" = "$required" ] || { echo "Rocq $required required, found $version" >&2; exit 1; }
# Later stages may add modules to the model. All fail also when the commit is absent, as in a shallow clone.
git -C "$root" diff --quiet --diff-filter=a "$accepted" -- "$base/rocq/*.v" ||
  { echo "the sources of W0-W8 differ from $accepted or it is absent" >&2; exit 1; }
git -C "$root" diff --quiet e0a-w12-accepted -- "$base"/refinement/{proofs,lib,vectors} ||
  { echo "proofs/, lib/ or vectors/ of W12 differ from e0a-w12-accepted or it is absent" >&2; exit 1; }
git -C "$root" diff --quiet e0a-w14-accepted -- "$base"/refinement/admitq/{proofs,lib,vectors} ||
  { echo "proofs/, lib/ or vectors/ of W14 differ from e0a-w14-accepted or it is absent" >&2; exit 1; }
# The library of W14 only grew: diff finds nothing to delete.
for f in "$here"/../admitq/lib/*.v; do
  lost=$(diff "$f" "$here/lib/${f##*/}" | grep '^<' || true)
  [ -z "$lost" ] || { echo "lib/${f##*/} lost lines of W14: $lost" >&2; exit 1; }
done

# put FROM TO: copy only a changed file, so that make rebuilds only what depends on it.
put() { cmp -s "$1" "$2" || cp "$1" "$2"; }
mkdir -p "$cache"/{model,lib,gen,cases,w12,w14,proofs,w12-vectors,w14-vectors,vectors}
# The examples and the audits of W12 and W14 are about their own translations and cases, except
# ExamplesAdmitQ: it builds the values of Rust that the examples of W15 use too.
w12=(Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs Values)
w14=(ReprAdmitQ GoalsAdmitQ Loops ReprAdmitQProofs PolicyProofs BoundaryProofs PageProofs AdmitQProofs
  ExamplesAdmitQ)
own=()
for m in "${w12[@]}"; do put "$here/../proofs/$m.v" "$cache/w12/$m.v"; own+=("w12/$m.v"); done
for m in "${w14[@]}"; do put "$here/../admitq/proofs/$m.v" "$cache/w14/$m.v"; own+=("w14/$m.v"); done
for d in lib gen proofs vectors; do
  for f in "$here/$d"/*.v; do
    n=$d/${f##*/}
    # The templates of the external files are axioms by design; they are never compiled.
    case $n in *_Template.v) continue ;; esac
    put "$f" "$cache/$n"
    [ "$d" = vectors ] || own+=("$n")
  done
  # A module that is gone from the sources would still be found by Require.
  for f in "$cache/$d"/*.v; do
    [ -e "$here/$d/${f##*/}" ] || { echo "stale module in the cache, remove it: $f" >&2; exit 1; }
  done
done
put "$here/../vectors/Vectors.v" "$cache/w12-vectors/Vectors.v"
put "$here/../admitq/vectors/VectorsAdmitQ.v" "$cache/w14-vectors/VectorsAdmitQ.v"
for f in "$root/$base/rocq"/*.v; do put "$f" "$cache/model/${f##*/}"; done
for m in admit_q admit_q_examples gate_a_examples; do
  git -C "$root" show "$slice:crates/evidence-core/tests/model/$m.v" >"$cache/cases/new"
  put "$cache/cases/new" "$cache/cases/$m.v"
done

cd "$cache"
paths=(-Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R cases Examples
  -R w12 IdrisRefinement -R w14 IdrisRefinement -R proofs IdrisRefinement)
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

# vectors SOURCE EXPECTED: the string that Rocq prints, without the frame around it.
vectors() {
  local out=${1%.v}.txt
  rocq c -q "${paths[@]}" -R w12-vectors IdrisRefinement "$1" >"$out.raw"
  sed -e '1s/^ *= "//' -e '/^" *$/,$d' "$out.raw" >"$out"
  diff "$2" "$out" || { echo "$2 is not what Rocq computes, see $cache/$out" >&2; exit 1; }
}
# The vectors of W14 and W15 use those of W12 and do not depend on one another.
vectors w12-vectors/Vectors.v "$here/../vectors/vectors.txt"
vectors w14-vectors/VectorsAdmitQ.v "$here/../admitq/vectors/vectors.txt" & w14_vectors=$!
vectors vectors/VectorsGateA.v "$here/vectors/vectors.txt" & own_vectors=$!
(cd "$root" && rustc --edition=2024 -o "$cache/vectors/vectors" "$here/vectors/vectors.rs")
vectors/vectors <"$here/vectors/vectors.txt" >vectors/rust.txt
diff "$here/vectors/vectors.txt" vectors/rust.txt || { echo "Rust and the library differ" >&2; exit 1; }
wait "$w14_vectors"
wait "$own_vectors"
echo "Vectors OK: those of W12 and W14 and $(wc -l <"$here/vectors/vectors.txt") lines, $(cd "$root" && rustc -V)"
