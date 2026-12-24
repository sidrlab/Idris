"""The histories of the first two reviews and of this one on the rules of a4508c8.

Reviewers 1, 2, editors 5, 6. The key of a person is 10 + their number, d = 1, the translation is into
the language 2. submit() is the issuer: it refuses a row for the first condition of Joins that fails and
holds an event on a report that has not come, as S8 asks.
Usage: replay.py
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from rules import *

D, LANG, OTHER, FAR = 1, 2, 3, 10 ** 6
seat = lambda who, pr=50, tl=None, frm=0, until=FAR, revoked=None, key=None: Entry(who, key or 10 + who, pr, tl, frm, until, revoked)
rep = lambda who, verdict, iss, exp=90, tlang=LANG, pr=50, why=0, key=None: Report(D, tlang, who, pr, key or 10 + who, verdict, iss, exp, why)
event = lambda who, target, act="W", iss=0, key=None: Event(address(target), act if act == "W" else ("S", address(act)), who, key or 10 + who, iss, 0)


def submit(P, G, *rows):
    said, waiting, rows = [], [], list(rows)
    while rows:
        row = rows.pop(0)
        why = why_refused(P, G, row)
        said.append("waits" if why == "unknown target" else why or "accepted")
        if why is None:
            G = with_row(G, row)
            if is_report(row.x):
                rows[:0] = [Row(row.w, e.x) for e in waiting if e.x.target == address(row.x)]
        elif why == "unknown target":
            waiting.append(row)
    return G, said


def show(P, G, t, d=D, lang=LANG):
    name, V = status(P, G, d, lang, t)
    return name + ("" if not V else " by " + ", ".join(sorted(f"{x.who} dated {x.iss}" for x in V)))


failed = []
def expect(title, got, want):
    ok = got == want
    print(("ok   " if ok else "DIFF "), title, "->", got if ok else f"{got}, expected {want}")
    if not ok:
        failed.append(title)


P, G0 = Policy(1, (seat(1), seat(2))), Registry(1, (seat(5),), ())
empty = lambda *editors: Registry(1, editors, ())

# ---------- S-01 and S-14 ----------
r, a = rep(1, REJ, 6), rep(1, ACC, 5)
G, said = submit(P, G0, Row(7, r), Row(8, a), Row(9, event(5, r)))
expect("S-01 the late Accept", (said, show(P, G, 10)), (["accepted", "disowned", "accepted"], "Unreviewed"))
G, said = submit(P, G0, Row(3, a), Row(4, r), Row(7, a), Row(8, event(5, r)))
expect("S-14 the clock of the author is ahead", (said, show(P, G, 9)), (["dates", "accepted", "disowned", "accepted"], "Unreviewed"))
forced = G0._replace(rows=(Row(4, r), Row(7, a), Row(8, event(1, r))))
expect("S-14 the gate does not count it in a registry that has it", (fits(9, P, forced), show(P, forced, 9)), (True, "Unreviewed"))
G, said = submit(P, G0, Row(4, r), Row(7, event(5, r)), Row(7, rep(1, ACC, 7)))
expect("S-14 a new Accept with a later date", (said, show(P, G, 9)), (["accepted"] * 3, "Reviewed by 1 dated 7"))
future = rep(1, REJ, 60)
G, said = submit(P, G0, Row(5, future), Row(6, event(5, future)), Row(6, rep(1, ACC, 6)), Row(7, rep(2, ACC, 7)))
expect("risk 7: an objection from the future, then another reviewer", (said, show(P, G, 9)), (["accepted", "accepted", "disowned", "accepted"], "Reviewed by 2 dated 7"))

# ---------- S-15 ----------
b, o = rep(2, ACC, 2), rep(1, REJ, 4)
P1, P2 = Policy(1, (seat(2),)), Policy(2, (seat(2), seat(1, frm=3)))
G1, _ = submit(P1, G0, Row(2, b))
G2, _ = submit(P2, G1._replace(ppid=2), Row(4, o))
P3, G3 = Policy(3, (seat(2),)), G2._replace(ppid=3)
expect("S-15 the revision without the entry", (continues(P1, G1, P3, G3), fits(9, P3, G3), fits(9, P2, G2)), (True, False, True))
short = rep(2, ACC, 2, exp=6)
G, _ = submit(P, G0, Row(2, short), Row(4, o))
expect("S-15 a replacement by an Accept that is over", fits(9, P, with_row(G, Row(7, event(5, o, short)))), False)
early = Policy(1, (seat(1), seat(2, frm=5)))
expect("S-15 a row before the entry of its author may only close",
       (fits(9, early, G0._replace(rows=(Row(2, b),))), show(early, G0._replace(rows=(Row(2, b),)), 9)), (True, "Unreviewed"))

# ---------- S-16 ----------
G, said = submit(P, G0, Row(4, event(1, a, iss=6)), Row(6, a))
expect("S-16 a withdrawal before the Accept waits", (said, show(P, G, 9)), (["waits", "accepted", "accepted"], "Unreviewed"))
ended = Policy(1, (seat(1, until=8), seat(2)))
G, said = submit(ended, G0, Row(6, a), Row(8, event(1, a, iss=8)), Row(8, rep(1, REJ, 9)))
expect("risk 8: the author whose authority is over", (said, show(ended, G, 9)), (["accepted", "authority", "authority"], "Reviewed by 1 dated 5"))
a2 = rep(1, ACC, 7)
G, said = submit(P, G0, Row(6, a), Row(7, event(1, a, a2)), Row(8, a2))
expect("S-16 a replacement of an own Accept by a report that has not come", (said, show(P, G, 9)),
       (["accepted", "new report", "accepted"], "Reviewed by 1 dated 5, 1 dated 7"))

# ---------- S-18 ----------
two = Policy(1, (seat(1), seat(1, 51, (OTHER,), key=21)))
G, said = submit(two, G0, Row(2, rep(1, ACC, 2)), Row(3, rep(1, REJ, 3, tlang=OTHER, pr=51, key=21)))
expect("S-18 an own objection by another protocol, language and key", (said, show(two, G, 4)), (["accepted"] * 2, "Unreviewed"))
expect("S-18 the next Accept needs a later date", (why_refused(two, G, Row(5, rep(1, ACC, 3))), why_refused(two, G, Row(5, rep(1, ACC, 4)))), ("disowned", None))
# Authentic does not make an objection: the report of 1 by the protocol 51 holds nobody else's Accept.
G, said = submit(Policy(1, two.auth + (seat(2),)), G0, Row(2, rep(2, ACC, 2)), Row(3, rep(1, REJ, 3, tlang=OTHER, pr=51, key=21)))
expect("S-18 it does not touch the Accept of another person", show(Policy(1, two.auth + (seat(2),)), G, 4), "Reviewed by 2 dated 2")
# Nobody can sign it for the author: another key, no signature, an editor's key.
for name, x in (("another key", rep(1, REJ, 3, key=12)), ("no signature", rep(1, REJ, 3)._replace(sig=False)), ("the key of an editor", rep(1, REJ, 3, key=15))):
    G = G0._replace(rows=(Row(2, rep(1, ACC, 2)), Row(3, x)))
    expect(f"Authentic: {name}", show(P, G, 4), "Reviewed by 1 dated 2")

# ---------- S-21: a lost entry that the device does not notice, though a row stands on it ----------
# The person 1 is a reviewer until 5 and an editor with the same key. At 7 only the entry of the editor lets
# them withdraw their own Reject. Without it their name is still known as that of the reviewer.
P, G0 = Policy(1, (seat(1, until=5),)), empty(seat(1))
G, said = submit(P, G0, Row(3, rep(1, REJ, 3)), Row(7, event(1, rep(1, REJ, 3))))
lost = G._replace(editors=())
expect("S-21 the entry of the editor is lost", (said, show(P, G, 9), fits(9, P, lost), show(P, lost, 9)),
       (["accepted"] * 2, "Unreviewed", True, "review_negative"))
# ---------- S-22: question 6, the author whose authority is over withdraws their own Reject ----------
G = empty()._replace(rows=(Row(3, rep(1, REJ, 3)), Row(7, event(1, rep(1, REJ, 3)))))
expect("S-22 the event is known and answers nothing", (known_e(P, G, G.rows[1].x, G.rows[0].x, LANG), fits(9, P, G), show(P, G, 9)),
       (True, True, "review_negative"))

print("FAIL" if failed else "PASS")
sys.exit(bool(failed))
