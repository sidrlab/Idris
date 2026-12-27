#!/usr/bin/env bash
# Independent W11 definitions review (CodecSpec.v, CODEC.md, A1-r5 §§2, 15).
# Run from any checkout that contains the candidate commit and this folder:
#   bash verification/evidence-agent/reviews/w11-review/reproduce-independent.sh
# Candidate sources are taken from the fixed SHA; only the review files come from
# this folder. Everything is built in a temporary directory.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
candidate=25a449952ffb4ca585c18e4ae46d73dabe0ab4a4
approved=b1a13920a987207a06ab7b0733921e023399f95e   # CODEC.md, DECISION §59
src=verification/evidence-agent/rocq
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
began=$(date +%s)
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.3.1
flags=(-q -w -abstract-large-number -Q . Idris)
echo "Candidate $candidate; Rocq $(rocq c --print-version)"

# 0. Sources: one new module; CODEC.md differs from the approved text by its
# introductory paragraph only; the frozen A1-r5 is unchanged.
test "$(git -C "$root" diff --name-only e0a-w13-accepted "$candidate" -- "$src" | grep '\.v$')" = "$src/CodecSpec.v"
test "$(git -C "$root" diff e0a-w13-accepted "$candidate" -- "$src/_CoqProject" | grep '^[-+][^-+]')" = '+CodecSpec.v'
codec=research/evidence-agent/CODEC.md
test "$(git -C "$root" diff --unified=0 "$approved" "$candidate" -- $codec | grep -c '^@@ -3 +3 @@')" = 1
test "$(git -C "$root" diff --unified=0 "$approved" "$candidate" -- $codec | grep -c '^@@')" = 1
a1=research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md
test "$(git -C "$root" rev-parse "e0a-a1-r5-frozen:$a1")" = "$(git -C "$root" rev-parse "$candidate:$a1")"
echo 'Sources: only CodecSpec.v is new; CODEC.md = approved text but line 3; A1-r5 = frozen'

# 1. CodecSpec compiles with its declarative closure alone.
git -C "$root" archive "$candidate" "$src" | tar -x -C "$work"
cd "$work/$src"
closure=$(rocq dep -sort -Q . Idris CodecSpec.v | tr ' ' '\n' | sed 's#^\./##' | grep '\.v$')
if grep -E '(Alg|Refl)\.v$|^GateA|^GateB' <<<"$closure"; then exit 1; fi
mkdir "$work/iso"
for m in $closure; do cp "$m" "$work/iso/"; done
(cd "$work/iso" && for m in $closure; do rocq compile "${flags[@]}" "$m"; done)
if grep -nE '(^|[^A-Za-z0-9_])(Axiom|Parameter|Admitted|admit|Conjecture|Hypothesis)([^A-Za-z0-9_]|$)' CodecSpec.v; then exit 1; fi
test "$(grep -cE '^(Definition|Fixpoint|Inductive|Record) ' CodecSpec.v)" = 113
echo "CodecSpec: compiles with $(wc -w <<<"$closure") modules, none *Alg, *Refl, GateA*, GateB*; 113 definitions"

# 2. Own readers and laws; the tables of the approved text for all values.
cp "$here/IndependentW11.v" "$work/iso/"
git -C "$root" show "$approved:$codec" > "$work/CODEC.md"
python3 -I "$here/tables_to_rocq.py" "$work/CODEC.md" "$work/iso" > "$work/iso/TablesW11.v"
cd "$work/iso"
for m in IndependentW11 TablesW11; do
  rocq compile "${flags[@]}" "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  test "$(grep -c '^Print Assumptions' "$m.v")" = "$(grep -c '^Closed under the global context$' "$m.log")"
  echo "$m: $(grep -c '^Closed' "$m.log") results closed; $(tail -n 1 "$m.v" | grep '^(\*' || true)"
done

# 3. ENC against gate_a.
cd "$work/$src"
rocq makefile -f _CoqProject -o Makefile.r > /dev/null 2>&1
make -f Makefile.r -j"$(nproc)" GateASound.vo CodecSpec.vo > make.log 2>&1 || { tail make.log; exit 1; }
cp "$here/IndependentW11.v" "$here/IndependentW11Enc.v" "$work/iso/TablesW11.v" .
for m in IndependentW11 TablesW11 IndependentW11Enc; do
  rocq compile "${flags[@]}" "$m.v" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
test "$(grep -c '^Closed under the global context$' IndependentW11Enc.log)" = 3
echo "IndependentW11Enc: 3 results closed"

# 4. Kernel recheck of the review modules with their closure.
rocq check -o -silent -Q . Idris Idris.CodecSpec Idris.IndependentW11 Idris.TablesW11 \
  Idris.IndependentW11Enc > check.log 2>&1 || { tail -n 40 check.log; exit 1; }
for item in 'Axioms' 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'; do
  grep -qxF -- "* $item: <none>" check.log
done
echo "rocq check -o: code 0, no axioms ($(( $(date +%s) - began )) s)"
echo "INDEPENDENT PASS $candidate"
