#!/usr/bin/env bash
# Checks of ../E0B.md: the definitions over the accepted types, the proofs of its properties,
# the cases and the histories of README.md. Needs Rocq 9.3.1 and python3. Nothing is written to
# the repository. Usage: e0b-review/reproduce.sh
# With an argument, as tools/reproduce-at.sh runs it, the accepted modules are built from scratch
# in the temporary directory; otherwise the cache of tools/build.sh is used.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/idris-e0b.XXXXXX")
trap 'rm -rf "$work"' EXIT
[ $# -eq 0 ] || export IDRIS_ROCQ_CACHE=$work/accepted
built=$("$root/verification/evidence-agent/tools/build.sh" AdmissibleA.vo ExamplesA.vo | tail -1)
base=${built#Build OK in }
mkdir "$work/check"
cp "$here"/*.v "$work/check/"
cd "$work/check"
if grep -nE '\b(Axiom|Parameter|Conjecture|Admitted|admit|Abort)\b' ./*.v; then
  echo "Unexpected assumption or unfinished proof" >&2; exit 1
fi
python3 -B -I "$here/check_rules.py" "$here/README.md" >rules.out 2>&1 & rules=$!
compile() { rocq compile -q -Q "$base" Idris -Q . Idris "$1.v" >"$1.out" 2>&1 || { cat "$1.out" >&2; return 1; }; }
compile E0bReview
compile CheckAuthority & authority=$!
compile CheckForce
wait "$authority"
compile CheckStatus
compile CheckCases
wanted=$(cat ./*.v | grep -c '^Print Assumptions ')
closed=$(cat ./*.out | grep -c '^Closed under the global context$')
[ "$wanted" = "$closed" ] || { echo "Closed $closed of $wanted" >&2; exit 1; }
echo "Rocq $(rocq c --print-version | cut -d' ' -f1): $closed/$wanted closed under the global context"
# The table of cases has four columns and lists the reports in force, the table of ticks has three
# and gives the status with the reports in V.
python3 -B -I - "$here/README.md" CheckCases.out <<'PY'
import re, sys
text, out = (open(name, encoding="utf-8").read() for name in sys.argv[1:])
numbers = lambda s: sorted(map(int, re.findall(r"\d+", s)))
rows = [[c.strip() for c in line.strip("| ").split("|")] for line in text.splitlines()
        if re.match(r"\|\s*\d+\s*\|", line)]
out = re.sub(r"\s", "", out)
names = {"unavailable": "review_unavailable", "negative": "review_negative",
         "unreviewed": "Unreviewed", "reviewed": "Reviewed"}
def status(cell):
    for part in cell.replace("`", "").split(";"):
        t, name, ids = re.fullmatch(r"\s*(\d+) — (\w+)((?: \d+,?)*)\s*", part).groups()
        yield int(t), name, numbers(ids)
tables = {
    "cases": ({int(r[0]): numbers(r[3]) for r in rows if len(r) == 4},
              {int(n): numbers(a + " " + b) for n, a, b in
               re.findall(r"\((\d+),\(\[([\d;]*)\],\[([\d;]*)\]\)\)", out)}),
    "ticks": ({int(r[0]): list(status(r[2])) for r in rows if len(r) == 3},
              {int(n): [(int(t), names[name], numbers(ids)) for t, name, ids in
                        re.findall(r"\((\d+),([a-z]+)((?:\[[\d;]*\])?)\)", row)] for n, row in
               re.findall(r"\((\d+),\[((?:\(\d+,[a-z]+(?:\[[\d;]*\])?\);?)+)\]\)", out)}),
}
failed = False
for name, (table, got) in tables.items():
    bad = [n for n in sorted(table.keys() | got.keys()) if table.get(n) != got.get(n)]
    print(f"{name}: {len(got)} computed, {len(table)} in the table, differ: {bad or 'none'}")
    failed |= bool(bad) or not got
sys.exit(failed)
PY
wait "$rules" || { cat rules.out >&2; exit 1; }
tail -1 rules.out
changes=$(git -C "$root" status --porcelain -- "$here" "$here/../E0B.md" "$root/verification/evidence-agent/rocq")
echo "PASS $(git -C "$root" rev-parse HEAD)${changes:+ with uncommitted changes}"
