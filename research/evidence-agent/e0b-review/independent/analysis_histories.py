"""The 21 histories of e0b-review/README.md, third column, played through S7 and S8 of model.py."""
import re, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from model import *

A, B, C, E, F = 1, 2, 3, 5, 6
NAME = {1: "A", 2: "B", 3: "C"}
def play(steps, t):
    """Each step at its own moment. Refused rows change nothing."""
    P = Policy(1, tuple(Entry(w, 10 + w, 1, ANY, 0, 1000, None) for w in (A, B, C)))
    G = Registry(1, tuple(Entry(w, 10 + w, 1, ANY, 0, 1000, None) for w in (E, F)), ())
    for w, what, *args in steps:
        if what in ("ended", "revoked"):
            ch = {"until": w} if what == "ended" else {"revoked": w}
            up = lambda L: tuple(e._replace(**ch) if e.who == args[0] else e for e in L)
            P2, G2 = Policy(P.pid + 1, up(P.auth)), Registry(G.ppid + 1, up(G.editors), G.rows)
            assert s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors)
            P, G = P2, G2
            continue
        if what == "report":
            who, i, verdict, iss, exp = args
            x = Report(i, 1, who, 1, 10 + who, verdict, iss, exp, True)
        else:
            who, target, act = args
            x = Event(target, act, who, 10 + who, True, 0)
        if joins(P, G, Row(w, x)):
            G = G._replace(rows=G.rows + (Row(w, x),))
    s = status(P, G, 1, 1, t)
    if s[0] == "Withheld":
        return s[1]
    who = {r.x.repid: r.x for r in G.rows if isinstance(r.x, Report)}
    return " ".join([s[0]] + [NAME[who[i].who] + ("2" if i == 32 else "") for _, i in s[1]])

rejA = (2, "report", A, 11, REJ, 1, 40)
accB = (3, "report", B, 21, ACC, 1, 40)
both = [rejA, accB]
taken = both + [(5, "event", E, 11, "W")]
swap = [rejA, (4, "report", C, 31, ACC, 4, 40), (5, "event", E, 11, ("S", 31))]
H = [
    (both, 10), (both + [(6, "ended", A)], 10), (both + [(6, "revoked", A)], 10), (taken, 10),
    (taken + [(12, "revoked", E)], 13), (taken + [(12, "revoked", E), (14, "event", F, 11, "W")], 15),
    (taken + [(12, "revoked", A)], 13), (swap, 10), (swap + [(12, "revoked", C)], 13),
    (swap + [(12, "event", C, 31, "W")], 13), (swap, 40),
    (both + [(5, "event", E, 11, "W"), (5, "report", C, 33, REJ, 4, 40), (5, "event", F, 11, ("S", 33))], 10),
    (both + [(5, "report", C, 33, REJ, 4, 40), (5, "event", F, 11, ("S", 33)), (5, "event", E, 11, "W")], 10),
    ([accB, (6, "revoked", B)], 10), ([accB, (5, "event", E, 21, "W"), (12, "revoked", E)], 13),
    ([(6, "ended", B), (8, "report", B, 22, ACC, 3, 40)], 10), ([accB, (20, "report", A, 12, REJ, 21, 40)], 20),
    ([rejA, (4, "report", C, 33, REJ, 4, 40), (5, "event", E, 11, ("S", 33)), (6, "event", F, 33, "W")], 10),
    ([(2, "report", A, 13, ACC, 1, 40), (4, "report", A, 14, REJ, 1, 40), (5, "event", E, 14, "W")], 10),
    ([(2, "report", A, 14, REJ, 1, 40), (5, "report", A, 13, ACC, 1, 40), (5, "event", A, 14, ("S", 13))], 10),
    (swap + [(30, "report", C, 32, ACC, 30, 60)], 40),
]
rows = [[c.strip().replace("`", "") for c in l.strip().strip("|").split("|")] for l in open(sys.argv[1], encoding="utf-8") if re.match(r"\|\s*\d+\s*\|", l)]
want = {int(r[0]): r[4] for r in rows if len(r) == 5}
bad = 0
for n, (steps, t) in enumerate(H, 1):
    got = play(steps, t)
    ok = got == want[n]
    bad += not ok
    if not ok:
        print("DIFF", n, got, "table:", want[n])
print(f"histories of README.md: {len(H)} played, differ: {bad or 'none'}")
sys.exit(bool(bad))
