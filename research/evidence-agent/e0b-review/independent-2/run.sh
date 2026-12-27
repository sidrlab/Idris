#!/usr/bin/env bash
# The checks of the second independent review of ../../E0B.md and ADR-0017 (step B.7), apart from the ones
# of ../reproduce.sh: a model of the rules written from the text, searches with it, the bytes, and one Rocq
# module over the definitions of E0b*.v. Needs Rocq 9.3.1 and python3. Nothing is written to the repository.
# Usage: run.sh            about three minutes, not more than three processes at a time
#        run.sh mutants    spoils copies of the E0b files, about fifteen minutes
# The results belong to the revision that holds this folder and the files under review unchanged:
#   verification/evidence-agent/tools/reproduce-at.sh REVISION research/evidence-agent/e0b-review/independent-2/run.sh
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
if [ "${1:-}" = mutants ]; then exec python3 -B "$here/mutants.py" "${@:2}"; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/idris-e0b-independent-2.XXXXXX")
trap 'rm -rf "$work"' EXIT
[ $# -eq 0 ] || export IDRIS_ROCQ_CACHE=$work/accepted     # as tools/reproduce-at.sh runs it
# The searches need no Rocq.
( cd "$work" && python3 -B "$here/replay.py" && python3 -B "$here/order.py" &&
  python3 -B "$here/search.py" 20000 1 text && python3 -B "$here/search.py" 20000 1 dates &&
  python3 -B "$here/devices.py" 30000 1 ) >"$work/model.out" 2>&1 & model=$!
built=$("$root/verification/evidence-agent/tools/build.sh" TheoremsW6.vo FirstFailure.vo TheoremsEncT.vo ExamplesA.vo NonVacuityA.vo 2>/dev/null | tail -1)
mkdir "$work/check"
cp "$here"/../*.v "$here"/*.v "$work/check/"
cd "$work/check"
if grep -nE '\b(Axiom|Parameter|Conjecture|Admitted|admit|Abort)\b' Histories.v; then exit 1; fi
python3 -B "$here/differ.py" gen 2500 1 Diff.v
cat >Makefile <<'MAKE'
flags := -Q $(base) Idris -Q . Idris
modules := $(wildcard *.v)
all: Histories.vo CheckBytes.vo Diff.vo
%.vo: %.v
	@rocq compile -q $(flags) $< >$*.out 2>&1 || { cat $*.out >&2; exit 1; }
deps: $(modules)
	@rocq dep $(flags) $(modules) >$@
include deps
MAKE
make -s -j2 base="${built#Build OK in }"
wanted=$(grep -c '^Print Assumptions ' Histories.v)
closed=$(grep -c '^Closed under the global context$' Histories.out)
[ "$wanted" = "$closed" ] || { echo "Closed $closed of $wanted" >&2; exit 1; }
echo "Rocq $(rocq c --print-version | cut -d' ' -f1): $closed/$wanted statements of the review closed under the global context"
python3 -B "$here/encoder.py" CheckBytes.out
python3 -B "$here/differ.py" cmp 2500 1 Diff.out
wait "$model" || { cat "$work/model.out" >&2; exit 1; }
cat "$work/model.out"
echo "PASS $(git -C "$root" rev-parse HEAD)"
