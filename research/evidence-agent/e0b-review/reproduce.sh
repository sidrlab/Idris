#!/usr/bin/env bash
# Checks of ../E0B.md: the definitions over the accepted types, the proofs of its properties and
# theorems, the bytes of its tables, the cases and the histories of README.md. Needs Rocq 9.3.1 and
# python3. Nothing is written to the repository. Usage: e0b-review/reproduce.sh
# With an argument, as tools/reproduce-at.sh runs it, the accepted modules are built from scratch
# in the temporary directory; otherwise the cache of tools/build.sh is used.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/idris-e0b.XXXXXX")
trap 'rm -rf "$work"' EXIT
[ $# -eq 0 ] || export IDRIS_ROCQ_CACHE=$work/accepted
built=$("$root/verification/evidence-agent/tools/build.sh" TheoremsW6.vo FirstFailure.vo TheoremsEncT.vo ExamplesA.vo NonVacuityA.vo | tail -1)
base=${built#Build OK in }
mkdir "$work/check"
cp "$here"/*.v "$work/check/"
cd "$work/check"
if grep -nE '\b(Axiom|Parameter|Conjecture|Admitted|admit|Abort)\b' ./*.v; then
  echo "Unexpected assumption or unfinished proof" >&2; exit 1
fi
python3 -B -I "$here/check_rules.py" "$here/README.md" >rules.out 2>&1 & rules=$!
# Every module leaves its output in NAME.out, the order comes from the imports.
cat >Makefile <<'MAKE'
flags := -Q $(base) Idris -Q . Idris
modules := $(wildcard *.v)
all: $(modules:.v=.vo)
%.vo: %.v
	@rocq compile -q $(flags) $< >$*.out 2>&1 || { cat $*.out >&2; exit 1; }
deps: $(modules)
	@rocq dep $(flags) $(modules) >$@
include deps
MAKE
make -s -j"$(nproc)" base="$base"
wanted=$(cat ./*.v | grep -c '^Print Assumptions ')
closed=$(cat ./*.out | grep -c '^Closed under the global context$')
[ "$wanted" = "$closed" ] || { echo "Closed $closed of $wanted" >&2; exit 1; }
echo "Rocq $(rocq c --print-version | cut -d' ' -f1): $closed/$wanted closed under the global context"
# The statements that ../E0B.md names are those of the table of README.md, and the table lists exactly the
# names proved above.
python3 -B -I - "$here/README.md" "$here/../E0B.md" ./*.v <<'PY'
import re, sys
text, spec, *modules = (open(name, encoding="utf-8").read() for name in sys.argv[1:])
part = text.split("\n### Утверждения и имена в Rocq\n", 1)[1].split("\n#", 1)[0]
rows = [[c.strip() for c in line.strip("| ").split(" | ")] for line in part.splitlines() if line.startswith("| ")][1:]
stated = {n for n in re.findall(r"^(?:- )?\*\*([A-Z]\w*′?\w*)[,.]", spec, re.M) if not re.fullmatch(r"S\d+", n)}
stated |= set(re.findall(r"^(BIND|ENC_b) ", spec, re.M))
listed = [n for row in rows for n in re.findall(r"`([\w']+)`", row[1])]
proved = [n for m in modules for n in re.findall(r"^Print Assumptions ([\w']+)\.", m, re.M)]
# Rows that are not statements of the specification.
others = {"Наблюдения", "Таблицы кодирования", "КР-03", "Разрешимость S8"}
bad = {"without a row": stated - {row[0] for row in rows}, "not in E0B.md": {row[0] for row in rows} - stated - others,
       "not proved": set(listed) - set(proved),
       "not in the table": set(proved) - set(listed), "listed twice": {n for n in listed if listed.count(n) > 1}}
print(f"statements: {len(stated)} named in E0B.md, {len(listed)} names in the table, differ: "
      + ("; ".join(f"{k} {sorted(v)}" for k, v in bad.items() if v) or "none"))
sys.exit(any(bad.values()) or not stated)
PY
# The cases list the reports in force, the ticks give the status with the reports in V, the releases
# and the witness give the decision of gate_b with the reports in V and vu, the last two tables tell
# what S8 accepts and refuses.
python3 -B -I - "$here/README.md" CheckCases.out CheckWitness.out CheckRefusals.out <<'PY'
import re, sys
text, *out = (open(name, encoding="utf-8").read() for name in sys.argv[1:])
out, witness, refusals = (re.sub(r"\s", "", part) for part in out)
numbers = lambda s: sorted(map(int, re.findall(r"\d+", s)))
def rows(title):
    part = text.split(f"\n## {title}\n", 1)[1].split("\n## ", 1)[0]
    cells = [[c.strip() for c in line.strip("| ").split("|")] for line in part.splitlines()]
    return {int(c[0]): c[-1] for c in cells if c[0].isdigit()}
def decisions(cell):
    for part in cell.replace("`", "").split(";"):
        t, name, ids, end = re.fullmatch(r"\s*(\d+) — (\w+)((?: \d+,?)*)(?: до (\d+))?\s*", part).groups()
        yield int(t), name, numbers(ids), int(end or 0)
names = {"unavailable": "review_unavailable", "negative": "review_negative",
         "unreviewed": "Unreviewed", "reviewed": "Reviewed"}
TICK, RELEASE = r"\((\d+),([a-z]+)((?:\[[\d;]*\])?)\)", r'\((\d+),\("(\w+)"%string,\(\[([\d;]*)\],(\d+)\)\)\)'
def computed(item, read, out=out):
    plain = re.sub(r"(?<!\\)\((?!\?)", "(?:", item)
    return {int(n): [read(*x) for x in re.findall(item, row)]
            for n, row in re.findall(rf"\((\d+),\[((?:{plain};?)+)\]\)", out)}
release = lambda t, name, ids, end: (int(t), name, numbers(ids), int(end))
answers = [{int(n): word == "true" for n, word in re.findall(r"\((\d+),(true|false)\)", part)}
           for part in re.findall(r"=\[(\(1,(?:true|false)\)[^\]]*)\]", refusals)]
taken = lambda title: {n: {"принята": True, "отклонена": False}[c] for n, c in rows(title).items()}
tables = {
    "cases": ({n: numbers(c) for n, c in rows("Разбор случаев").items()},
              {int(n): numbers(a + " " + b) for n, a, b in
               re.findall(r"\((\d+),\(\[([\d;]*)\],\[([\d;]*)\]\)\)", out)}),
    "ticks": ({n: list(decisions(c)) for n, c in rows("Статус по тактам").items()},
              computed(TICK, lambda t, name, ids: (int(t), names[name], numbers(ids), 0))),
    "releases": ({n: list(decisions(c)) for n, c in rows("Выпуск по тактам").items()},
                 computed(RELEASE, release)),
    "witness": ({n: list(decisions(c)) for n, c in rows("Свидетель NV_b").items()},
                computed(RELEASE, release, witness)),
    "rows": (taken("Приём строки"), answers[0]),
    "revisions": (taken("Приём ревизии"), answers[1]),
}
failed = False
for name, (table, got) in tables.items():
    bad = [n for n in sorted(table.keys() | got.keys()) if table.get(n) != got.get(n)]
    print(f"{name}: {len(got)} computed, {len(table)} in the table, differ: {bad or 'none'}")
    failed |= bool(bad) or not got
sys.exit(failed)
PY
python3 -B -I "$here/check_bytes.py" "$here/../CODEC.md" "$here/../E0B.md" CheckBytes.out
wait "$rules" || { cat rules.out >&2; exit 1; }
tail -1 rules.out
changes=$(git -C "$root" status --porcelain -- "$here" "$here/../E0B.md" "$root/verification/evidence-agent/rocq")
echo "PASS $(git -C "$root" rev-parse HEAD)${changes:+ with uncommitted changes}"
