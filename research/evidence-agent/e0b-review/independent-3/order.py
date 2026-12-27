"""Every order of signing, dating and admission of up to three reports of one reviewer on one translation,
as in ../independent-2/order.py, with the new rules. Each report goes by one of two entries: any language by
the protocol 50, or the protocol 51, another key and only another language, which the report then names.

The dates grow strictly in the order of signing, as S8 asks. The issuer admits the reports at any moments and
refuses what Joins refuses. Then an editor withdraws every negative report, so only the Accepts of the
reviewer count.
  left       an Accept in force was signed before a negative report of its author that stands in the registry
  misplaced  LAST fails: an Accept in force is not dated later than such a report
  shut       the last signed report is an Accept in the right language, its date has come, the moment is later
             than that of every negative report, and the issuer has refused it
Usage: order.py
"""
import sys
from itertools import combinations, product

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from rules import *

D, LANG, OTHER = 1, 2, 3
P = Policy(1, (Entry(1, 11, 50, None, 0, 100, None), Entry(1, 21, 51, (OTHER,), 0, 100, None)))
EMPTY = Registry(1, (Entry(5, 15, 50, None, 0, 100, None), Entry(5, 15, 51, None, 0, 100, None)), ())
count = dict(histories=0, left=0, misplaced=0, shut=0)
for size in (1, 2, 3):
    for verdicts, own in product(product((ACC, REJ), repeat=size), product((True, False), repeat=size)):
        for dates in combinations(range(1, 6), size):
            said = [Report(D, LANG if o else OTHER, 1, 50 if o else 51, 11 if o else 21, v, i, 90, n)
                    for n, (v, o, i) in enumerate(zip(verdicts, own, dates))]
            for moments in product(range(1, 6), repeat=size):
                G = EMPTY
                for w, n in sorted(zip(moments, range(size))):
                    if joins(P, G, Row(w, said[n])):
                        G = with_row(G, Row(w, said[n]))
                inside = {r.x.why: r for r in G.rows}
                against = [n for n, r in inside.items() if negative(r.x)]
                G = G._replace(rows=G.rows + tuple(Row(9, Event(address(inside[n].x), "W", 5, 15, 9, 0)) for n in against))
                on = [x.why for x in valid(P, G, D, LANG, 10)]
                count["histories"] += 1
                count["left"] += any(o > a for a in on for o in against)
                count["misplaced"] += any(dates[o] >= dates[a] for a in on for o in against)
                last = size - 1
                count["shut"] += (verdicts[last] == ACC and own[last] and last not in inside and dates[last] <= moments[last]
                                  and all(inside[n].w < moments[last] for n in against))
print(", ".join(f"{k} {v}" for k, v in count.items()))
ok = not (count["left"] or count["misplaced"] or count["shut"])
print("PASS, no Accept that its author has left, no lawful last Accept is refused" if ok else "UNEXPECTED")
sys.exit(not ok)
