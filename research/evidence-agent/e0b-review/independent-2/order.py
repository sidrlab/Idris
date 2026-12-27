"""Every order of signing, dating and admission of up to three reports of one reviewer on one translation.

The reports are signed one after another. The tool dates them in this order, as S8 of E0B.md asks: a later
report has a later date, in the first pass also the same one. The issuer admits them at any moments and in
any order and refuses what Joins refuses. Then an editor withdraws every objection, so only the Accepts of
the reviewer count.
  left   an Accept in force was signed before an objection of its author that stands in the registry
  sure   the same, and the dates alone already tell the order: the Accept is dated earlier
  lost   the last signed report is an Accept, the issuer has admitted it, and it is not in force
  shut   the last signed report is an Accept and the issuer has refused it, though it has not expired
Usage: order.py
"""
import sys
from itertools import combinations, combinations_with_replacement, product

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import rules
from rules import *

D, LANG, DATES, MOMENTS = 1, 2, range(1, 6), range(1, 6)
seat = lambda who: Entry(who, 10 + who, 50, None, 0, 100, None)
P, EMPTY = Policy(1, (seat(1),)), Registry(1, (seat(5),), ())
end = lambda r: Row(9, Event(address(r), "W", 5, 15, 9, 0, True))


def run(orders):
    count = dict(histories=0, left=0, sure=0, lost=0, shut=0)
    first = {}
    for size in (1, 2, 3):
        for verdicts in product((ACC, REJ), repeat=size):
            for dates in orders(DATES, size):
                said = [Report(D, LANG, 1, 50, 11, v, i, 90, n, True) for n, (v, i) in enumerate(zip(verdicts, dates))]
                for moments in product(MOMENTS, repeat=size):
                    G = EMPTY
                    for w, n in sorted(zip(moments, range(size))):
                        if joins(P, G, Row(w, said[n])):
                            G = with_row(G, Row(w, said[n]))
                    present = {r.x.why: r.x for r in G.rows}
                    G = G._replace(rows=G.rows + tuple(end(x) for x in present.values() if negative(x)))
                    on = {x.why for x in valid(P, G, D, LANG, 10)}
                    count["histories"] += 1
                    objections_ = [n for n, x in present.items() if negative(x)]
                    bad = [(a, o) for a in on for o in objections_ if o > a]
                    history = " ".join(f"{v}(dated {i}, admitted {w})" for v, i, w in zip(verdicts, dates, moments))
                    if bad:
                        count["left"] += 1
                        first.setdefault("left", history)
                    if any(dates[a] < dates[o] for a, o in bad):
                        count["sure"] += 1
                    last = size - 1
                    if verdicts[last] == ACC and last in present and last not in on:
                        count["lost"] += 1
                        first.setdefault("lost", history)
                    if verdicts[last] == ACC and last not in present and dates[last] <= moments[last]:
                        count["shut"] += 1
                        first.setdefault("shut", history)
    return count, first


results = {}
for name, orders in (("later or the same", combinations_with_replacement), ("later", combinations)):
    for rules.OVERRIDES in ("text", "dates"):
        results[name, rules.OVERRIDES], first = run(orders)
        print(f"dates {name}, rule '{rules.OVERRIDES}':", ", ".join(f"{k} {n}" for k, n in results[name, rules.OVERRIDES].items()))
        for kind, history in first.items() if rules.OVERRIDES == "text" and orders is combinations else ():
            print(f"  {kind}: {history}")
ok = all(results[k, "text"]["left"] and not results[k, "dates"]["left"] for k in ("later or the same", "later"))
ok &= all(results["later", "text"][k] == results["later", "dates"][k] for k in ("lost", "shut"))
print("PASS, min keeps Accepts that their authors have left and saves no other Accept when the dates grow" if ok else "UNEXPECTED")
sys.exit(not ok)
