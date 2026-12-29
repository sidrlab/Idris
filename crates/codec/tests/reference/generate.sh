#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Recompute bytes.txt, the reference bytes of the scheme 1 (docs/specs/codec.md,
# "Проверки"), from two sources that do not depend on the crate and have to agree:
# the accepted model W11 on the values of values.v, and the encoder driven by the
# tables of CODEC.md on those of values.py. Both are taken from the commit MODEL.
# Needs Rocq 9.3.1 and python3; works in a temporary directory.
# Usage: generate.sh          rewrite bytes.txt
#        generate.sh --check  compare with it, exit code 1 on a difference
set -euo pipefail
MODEL=96e73178828b7748bac425b7e263e31d5d25f9e5 # tag e0a-w11-accepted
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

command -v rocq >/dev/null || eval "$(opam env)"
echo "model $MODEL, $(rocq --version | head -1)" >&2
research=research/evidence-agent
git -C "$root" archive "$MODEL" verification/evidence-agent/rocq \
  "$research/CODEC.md" "$research/codec-review/check_tables.py" | tar -x -C "$work"
cd "$work/verification/evidence-agent/rocq"
for f in $(rocq dep -Q . Idris -sort CodecTypesAlg.v NonVacuitySpec.v); do
  rocq c -q -Q . Idris "$f" >"$work/log" 2>&1 || { cat "$work/log" >&2; exit 1; }
done
cp "$here/values.v" "$work/"
# One string, a value per line: drop the quotes and the type Rocq prints.
rocq c -q -w -abstract-large-number -Q . Idris "$work/values.v" >"$work/out" 2>"$work/log" ||
  { cat "$work/log" >&2; exit 1; }
sed -e '1s/^ *= "//' -e '/^" *$/d' -e '/^ *: string$/d' "$work/out" >"$work/model.txt"
if grep -q refused "$work/model.txt"; then
  echo "the reader of the model refuses:" >&2
  grep refused "$work/model.txt" >&2
  exit 1
fi
python3 -I "$here/values.py" "$work/$research/CODEC.md" "$work/$research/codec-review/check_tables.py" \
  "$work/model.txt" >"$work/bytes.txt"

if [ "${1:-}" = --check ]; then
  diff "$here/bytes.txt" "$work/bytes.txt"
  echo "bytes.txt agrees" >&2
else
  cp "$work/bytes.txt" "$here/bytes.txt"
fi
