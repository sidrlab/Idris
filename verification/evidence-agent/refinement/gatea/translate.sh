#!/usr/bin/env bash
# Draft before the stage of the proof (STAGE_CYCLE, step 2): translate gate_a of the slice
# to Rocq, compare with gen/, compile it with lib/ and compute Run.v. No proofs.
# Usage: refinement/gatea/translate.sh [--write]   (--write stores the translation in gen/)
# Needs charon and aeneas of ../regenerate.sh in PATH, Rocq 9.3.1. lib/ extends ../admitq/lib of W14
# and is not checked against std line by line yet.
set -euo pipefail
export LC_ALL=C
slice=171d76ced609a30650569612ea1761339e12cdc5
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp"/{src,out,build}
git -C "$root" archive "$slice" | tar -x -C "$tmp/src"
includes=(--include=idris_core --include=core::bool::_ --include=core::option::_
  --include=core::convert::num::_ --include=core::num::error::_)
(cd "$tmp/src/crates/evidence-core" && CARGO_TARGET_DIR=$tmp/target timeout 600 charon cargo \
  --preset=aeneas --start-from=crate::gate::gate_a "${includes[@]}" \
  --dest-file "$tmp/idris_evidence_core.llbc" -- -p idris-evidence-core --locked --offline \
  --target x86_64-unknown-linux-gnu) >"$tmp/log" 2>&1 || { cat "$tmp/log" >&2; exit 1; }
timeout 600 aeneas -backend coq -split-files -loops-to-rec -use-fuel -no-progress-bar \
  -dest "$tmp/out" "$tmp/idris_evidence_core.llbc" >"$tmp/log" 2>&1 || { cat "$tmp/log" >&2; exit 1; }
! grep -i 'recursive\|could not translate' "$tmp/log" >&2 || exit 1
rm -f "$tmp/out/Primitives.v"
if [ "${1:-}" = --write ]; then rm -rf "$here/gen"; cp -r "$tmp/out" "$here/gen"; fi
diff -r "$tmp/out" "$here/gen" || { echo "gen/ differs from the translation" >&2; exit 1; }
echo "gen/ equals the translation of $slice"
cp "$here"/lib/*.v "$here"/Run.v "$tmp/out"/*_Types.v "$tmp/out"/*_Funs.v "$tmp/build"
cd "$tmp/build"
for f in Primitives IdrisEvidenceCore_{TypesExternal,Types,FunsExternal,Funs} Run; do
  timeout 300 rocq c -q -w -all -R . IdrisRefinement "$f.v" >"$tmp/log" 2>&1 || { cat "$tmp/log" >&2; exit 1; }
done
grep -qx 'Closed under the global context' "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
echo "Compiled with Rocq $(rocq c --print-version | cut -d' ' -f1), the examples of Run.v hold, no axioms"
