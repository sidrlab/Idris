"""Every row of the tables of E0B.md against its formulas in model.py, moments at the border and on both
sides of it. The expected values are typed here from the tables; `cell` compares and prints a row."""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from model import *

D, L1, L2, INF = 1, 1, 2, 10 ** 6
bad = total = 0


def cell(name, got, want):
    global bad, total
    total += 1
    bad += got != want
    print(("ok  " if got == want else "DIFF"), name, "" if got == want else f"got {got}, the table says {want}")


ent = lambda who, key=None, proto=1, tl=ANY, frm=0, until=INF, revoked=None: Entry(who, key or who, proto, tl, frm, until, revoked)
rep = lambda i, who, v, key=None, proto=1, claim=D, iss=0, exp=INF, sig=True: Report(i, claim, who, proto, key or who, v, iss, exp, sig)
ev = lambda target, who, act="W", key=None, sig=True: Event(target, act, who, key or who, sig, 0)
A, B, C, E, F = 1, 2, 3, 5, 6
auth0, eds0 = (ent(A), ent(B), ent(C)), (ent(E), ent(F))


def reg(rows, auth=auth0, eds=eds0):
    return Policy(1, tuple(auth)), Registry(1, tuple(eds), tuple(Row(w, x) for w, x in rows))


def on(P, G, i):
    """Is the report i in force: an Accept by AccOn, an objection by NegOn."""
    return i in {r.repid for r in acc_on(P, G, D, L1) | neg_on(P, G, D, L1)}


# ---------- The table of the events ----------
acc, obj = (1, rep(10, B, ACC)), (1, rep(11, A, REJ))
good = (1, rep(12, C, ACC))
for who in ("editor", "author"):
    by = lambda owner: E if who == "editor" else owner
    cell(f"Withdraw, Accept, {who}", on(*reg([acc, (2, ev(10, by(B)))]), 10), False)
    cell(f"Withdraw, objection, {who}", on(*reg([obj, (2, ev(11, by(A)))]), 11), False)
    cell(f"Supersede to an Accept, Accept, {who}", on(*reg([acc, good, (2, ev(10, by(B), ("S", 12)))]), 10), False)
    cell(f"Supersede to an Accept, objection, {who}", on(*reg([obj, good, (2, ev(11, by(A), ("S", 12)))]), 11), False)
    cell(f"the same when that Accept is withdrawn, {who}",
         on(*reg([obj, good, (2, ev(11, by(A), ("S", 12))), (3, ev(12, F))]), 11), True)
    others = {"an objection": (1, rep(12, C, REJ)), "another translation": (1, rep(12, C, ACC, claim=2)),
              "an unsigned Accept": (1, rep(12, C, ACC, sig=False)), "nothing": None}
    for name, other in others.items():
        rows = [x for x in (acc, obj, other) if x]
        cell(f"Supersede to {name}, Accept, {who}", on(*reg(rows + [(2, ev(10, by(B), ("S", 12)))]), 10), False)
        cell(f"Supersede to {name}, objection, {who}", on(*reg(rows + [(2, ev(11, by(A), ("S", 12)))]), 11), True)

# ---------- The table of the entries: an opening row, a closing row ----------
states = {
    "one entry": ([ent(9)], True, True),
    "ended after the row": ([ent(9, until=6)], True, True),
    "a new key, the old entry ended": ([ent(9, until=6), ent(9, key=19, frm=6)], True, True),
    "the key revoked in this entry": ([ent(9, revoked=3)], False, True),
    "the key revoked, the moment is later": ([ent(9, revoked=99)], False, True),
    "the key revoked in an entry of another protocol": ([ent(9), ent(9, proto=2, revoked=3)], False, True),
    "two entries with the triple": ([ent(9), ent(9, until=60)], False, True),
    "w before the window": ([ent(9, frm=6)], False, True),
    "w at from": ([ent(9, frm=5)], True, True),
    "w at until": ([ent(9, until=5)], False, True),
    "w before until": ([ent(9, until=6)], True, True),
    "another language": ([ent(9, tl=(L2,))], False, False),
    "no entry": ([], False, False),
}
def rows4(sig):
    """The four kinds of rows signed by the person 9 at the moment 5."""
    return {"Accept": lambda own, eds: 20 in {r.repid for r in acc_on(*reg([(5, rep(20, 9, ACC, sig=sig))], own, eds), D, L1)},
            "event on an objection": lambda own, eds: not neg_on(*reg([(1, rep(21, A, REJ)), (5, ev(21, 9, sig=sig))], (ent(A),), eds), D, L1),
            "objection": lambda own, eds: bool(neg_on(*reg([(5, rep(22, 9, CON, sig=sig))], own, eds), D, L1)),
            "event on an Accept": lambda own, eds: not acc_on(*reg([(1, rep(23, A, ACC)), (5, ev(23, 9, sig=sig))], (ent(A),), eds), D, L1)}
for name, (entries, opens, closes) in states.items():
    for kind, act in rows4(True).items():
        lists = (entries, ()) if kind in ("Accept", "objection") else ((), entries)
        cell(f"{name}: {kind}", act(*lists), opens if kind in ("Accept", "event on an objection") else closes)
for kind, act in rows4(False).items():
    lists = ([ent(9)], ()) if kind in ("Accept", "objection") else ((), [ent(9)])
    cell(f"a wrong signature: {kind}", act(*lists), False)
cell("the key revoked in the other list: Accept", on(*reg([(5, rep(20, B, ACC))], auth0, [ent(E), ent(7, key=B, revoked=0)]), 20), False)
cell("the key revoked in the other list: event on an objection",
     on(*reg([obj, (5, ev(11, E))], auth0 + (ent(8, key=E, revoked=0),)), 11), True)

# ---------- The borders of time ----------
P, G = reg([(5, rep(20, B, ACC, exp=10))])
cell("t at exp - 1, exp, exp + 1", [status(P, G, D, L1, t)[0] for t in (9, 10, 11)], ["Reviewed", "Unreviewed", "Unreviewed"])
P, G = reg([(5, rep(20, B, ACC, exp=10)), (5, rep(21, C, ACC, exp=12))])
cell("the last Accept takes Reviewed away", [status(P, G, D, L1, t)[1] for t in (9, 10, 11, 12)],
     [((1, 20), (1, 21)), ((1, 21),), ((1, 21),), ()])
for kind in ("Accept", "event"):
    out = []
    for w in (4, 5, 6, 7, 8, 9):
        row = [(w, rep(20, 9, ACC))] if kind == "Accept" else [(1, rep(21, A, REJ)), (w, ev(21, 9))]
        P, G = reg(row, (ent(A), ent(9, frm=5, until=8)), (ent(9, frm=5, until=8),))
        out.append(bool(acc_on(P, G, D, L1)) if kind == "Accept" else not neg_on(P, G, D, L1))
    cell(f"w of an opening {kind} around [5, 8)", out, [False, True, True, True, False, False])
cell("w of the objection before, at, after the w of the Accept",
     [on(*reg([(5, rep(20, A, ACC)), (w, rep(21, A, REJ))]), 20) for w in (4, 5, 6)], [True, False, False])
P, G = reg([(5, rep(20, A, REJ, exp=10))])
cell("an objection after its own exp", [status(P, G, D, L1, t) for t in (9, 10, 11)], [NEG] * 3)
P, G = reg([(50, rep(20, B, ACC, iss=40))])
cell("iss and w later than t", status(P, G, D, L1, 1)[0], "Reviewed")

# ---------- Other statements ----------
cell("an empty registry", status(*reg([]), D, L1, 1)[0], "Unreviewed")
cell("no registry", status(reg([])[0], None, D, L1, 1), UNAV)
cell("a registry of another policy", status(Policy(2, auth0), reg([])[1], D, L1, 1), UNAV)
cell("an objection against three Accepts", status(*reg([obj, acc, good, (1, rep(14, B, ACC, exp=9))]), D, L1, 1), NEG)
cell("an expired Accept still answers", status(*reg([obj, (1, rep(12, C, ACC, exp=10)), (2, ev(11, E, ("S", 12)))]), D, L1, 10)[0], "Unreviewed")
print(f"tables of E0B.md: {total} checks, differ: {bad or 'none'}")
sys.exit(bool(bad))
