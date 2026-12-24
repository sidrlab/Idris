#!/usr/bin/env bash
# The checks of the independent review of ../../E0B.md and ADR-0017 (step B.6), apart from the ones of
# ../reproduce.sh: the reviewer's own model of the rules, their own encoder and seven Rocq modules over
# the definitions of E0b*.v. Needs Rocq 9.3.1 and python3. Nothing is written to the repository.
# Usage: run.sh            about five minutes on two cores
#        run.sh mutants    spoils copies of the E0b files, about twenty minutes
# The results belong to the revision that holds this folder and the files under review unchanged:
#   verification/evidence-agent/tools/reproduce-at.sh REVISION research/evidence-agent/e0b-review/independent/run.sh
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
if [ "${1:-}" = mutants ]; then exec python3 -B "$here/mutants.py" "${@:2}"; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/idris-e0b-independent.XXXXXX")
trap 'rm -rf "$work"' EXIT
[ $# -eq 0 ] || export IDRIS_ROCQ_CACHE=$work/accepted     # as tools/reproduce-at.sh runs it
built=$("$root/verification/evidence-agent/tools/build.sh" TheoremsW6.vo FirstFailure.vo TheoremsEncT.vo ExamplesA.vo NonVacuityA.vo 2>/dev/null | tail -1)
base=${built#Build OK in }
cp "$here"/../*.v "$here"/*.v "$work/"
cd "$work"
compile() { rocq compile -q -Q "$base" Idris -Q . Idris "$1.v" >"$1.out" 2>&1 || { cat "$1.out" >&2; return 1; }; }
for m in E0bReview E0bGate E0bCodec CheckAuthority CheckForce CheckStatus E0bReach CheckGate CheckChange \
         E0bTheorems CheckTheorems CheckCodec CheckReach CheckSignature CheckWitness CheckBytes; do compile "$m"; done
mine="LateAccept Language Revisions OpenByTrust Output Back Now"
wanted=0 closed=0
for m in $mine; do
  if grep -nE '\b(Axiom|Parameter|Conjecture|Admitted|admit|Abort)\b' "$m.v"; then exit 1; fi
  compile "$m"
  wanted=$((wanted + $(grep -c '^Print Assumptions ' "$m.v")))
  closed=$((closed + $(grep -c '^Closed under the global context$' "$m.out")))
done
[ "$wanted" = "$closed" ] || { echo "Closed $closed of $wanted" >&2; exit 1; }
echo "Rocq $(rocq c --print-version | cut -d' ' -f1): $closed/$wanted statements of the review closed under the global context"
python3 -B "$here/tables.py" | tail -1
python3 -B "$here/analysis_histories.py" "$here/../README.md"
python3 -B "$here/encoder.py" CheckBytes.out
for seed in 1 2; do
  python3 -B "$here/differ.py" gen 6000 "$seed" Diff.v
  compile Diff
  python3 -B "$here/differ.py" cmp 6000 "$seed" Diff.out
done
python3 -B "$here/histories.py" 20000 1
python3 -B "$here/histories.py" 20000 1 proposed
echo "PASS $(git -C "$root" rev-parse HEAD)"
