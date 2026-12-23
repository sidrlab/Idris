#!/usr/bin/env bash
# Instantiation check of ../CODEC.md: the tables on the accepted types, concrete
# checks of the format, gate_a with the codec, and the same bytes from an encoder
# driven by the tables of the document. Needs Rocq 9.3.1 and python3. Nothing is
# written to the repository. Usage: codec-review/reproduce.sh
# With an argument, as tools/reproduce-at.sh runs it, the accepted modules are built
# from scratch in the temporary directory; otherwise the cache of tools/build.sh is used.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/idris-codec.XXXXXX")
trap 'rm -rf "$work"' EXIT
[ $# -eq 0 ] || export IDRIS_ROCQ_CACHE=$work/accepted
built=$("$root/verification/evidence-agent/tools/build.sh" ByteRefl.vo NonVacuityA.vo ExamplesA.vo | tail -1)
base=${built#Build OK in }
mkdir "$work/check"
cp "$here"/*.v "$work/check/"
cd "$work/check"
if grep -nE '\b(Axiom|Parameter|Conjecture|Admitted|admit|Abort)\b' ./*.v; then
  echo "Unexpected assumption or unfinished proof" >&2; exit 1
fi
compile() { rocq compile -q -w -abstract-large-number -Q "$base" Idris -Q . Idris "$1.v" >"$1.out" 2>&1 || { cat "$1.out" >&2; return 1; }; }
compile CodecTables
compile CheckFormat & format=$!
compile CheckGate & gate=$!
wait "$format"; wait "$gate"
wanted=$(cat CheckFormat.v CheckGate.v | grep -c '^Print Assumptions ')
closed=$(cat CheckFormat.out CheckGate.out | grep -c '^Closed under the global context$')
[ "$wanted" = "$closed" ] || { echo "Closed $closed of $wanted" >&2; exit 1; }
echo "Rocq $(rocq c --print-version | cut -d' ' -f1): $closed/$wanted closed under the global context"
python3 -B -I "$here/check_tables.py" "$here/../CODEC.md" CheckFormat.out
changes=$(git -C "$root" status --porcelain -- "$here" "$here/../CODEC.md" "$root/verification/evidence-agent/rocq")
echo "PASS $(git -C "$root" rev-parse HEAD)${changes:+ with uncommitted changes}"
