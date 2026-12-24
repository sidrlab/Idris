"""The counterexamples of the first review (S-01 to S-04) on the new rules and the histories of this review
(S-14 to S-19, the numbers are those of its findings).

Reviewers 1, 2, editors 5, 6. The key of a person is 10 + their number, d = 1, the translation is into
the language 2. submit() is the issuer: it refuses a row for the first condition of Joins that fails.
Usage: replay.py
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import rules
from rules import *

D, LANG, OTHER, FAR = 1, 2, 3, 10 ** 6
seat = lambda who, pr=50, tl=None, frm=0, until=FAR, revoked=None: Entry(who, 10 + who, pr, tl, frm, until, revoked)
rep = lambda who, verdict, iss, exp=90, tlang=LANG, pr=50, why=0: Report(D, tlang, who, pr, 10 + who, verdict, iss, exp, why, True)
event = lambda who, target, act="W", iss=0: Event(address(target), act if act == "W" else ("S", address(act)), who, 10 + who, iss, 0, True)


def submit(P, G, *rows):
    """The registry after the submissions and the answers of the issuer."""
    said = []
    for row in rows:
        why = why_refused(P, G, row)
        said.append(why or "accepted")
        G = G if why else with_row(G, row)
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

# ---------- S-01 ----------
r, a = rep(1, REJ, 6), rep(1, ACC, 5)
G, said = submit(P, G0, Row(7, r), Row(8, a), Row(9, event(5, r)))
expect("S-01 the late Accept is refused", (said, show(P, G, 10)), (["accepted", "own objection", "accepted"], "Unreviewed"))
forced = G0._replace(rows=(Row(7, r), Row(8, a), Row(9, event(5, r))))
expect("S-01 the gate does not count it either", show(P, forced, 10), "Unreviewed")
expect("S-01 the author withdraws the objection himself", show(P, forced._replace(rows=forced.rows[:2] + (Row(9, event(1, r)),)), 10), "Unreviewed")
# ---------- S-02: the objections of HELD are Objection, another translation and another language do not count ----------
two = Policy(1, (seat(1), seat(1, 51, (OTHER,))))
other = rep(1, REJ, 3)._replace(claim=9)
G, said = submit(two, G0, Row(2, rep(1, ACC, 2)), Row(3, other))
expect("S-02 a Reject of another translation", (said, show(two, G, 4)), (["accepted"] * 2, "Reviewed by 1 dated 2"))
# ---------- S-03 ----------
narrow = Policy(1, (seat(1, 50, (OTHER,)), seat(2)))
G, said = submit(narrow, G0, Row(2, rep(2, ACC, 2)), Row(3, rep(1, REJ, 3)))
expect("S-03 an objection outside the language is refused at once", said, ["accepted", "authority"])
G, said = submit(two, G0, Row(2, rep(1, ACC, 2)), Row(3, rep(1, REJ, 3, pr=51)))
expect("S-03 the same by another protocol", said, ["accepted", "authority"])
G, said = submit(P, empty(seat(5, 50, (OTHER,))), Row(2, rep(2, ACC, 2)), Row(3, event(5, rep(2, ACC, 2))))
expect("S-03 an editor of another language", said, ["accepted", "authority"])
# ---------- S-04 ----------
G, _ = submit(P, G0, Row(2, rep(1, ACC, 2)), Row(3, r._replace(iss=3)))
again = with_row(G, Row(5, rep(1, ACC, 2)))
expect("S-04 the same body twice", (why_refused(P, G, Row(5, rep(1, ACC, 2))), fits(9, P, again), fits(9, P, G)), ("same body", False, True))
expect("S-04 a row from the future", fits(9, P, with_row(G, Row(10, rep(2, ACC, 5)))), False)
# The body is needed also without the lesser date: an old Reject admitted again would end a newer Accept.
old, new = rep(1, REJ, 3), rep(1, ACC, 5)
G, _ = submit(P, G0, Row(3, old), Row(4, event(5, old)), Row(5, new))
expect("S-04 an old Reject admitted again", (show(P, G, 9), show(P, with_row(G, Row(7, old)), 9), why_refused(P, G, Row(7, old))),
       ("Reviewed by 1 dated 5", "Unreviewed", "same body"))

# ---------- S-14: the clock of the author is ahead, both dates are in the order of signing ----------
# At 3 the reviewer 1 signs an Accept, the tool dates it 5. At 4 they sign a Reject, dated 6. The Accept
# is refused at 3 because of its date and comes again at 7.
r = rep(1, REJ, 6)
story = (Row(3, a), Row(4, r), Row(7, a), Row(8, event(5, r)))
G, said = submit(P, G0, *story)
expect("S-14 the answers of the issuer", said, ["date after the admission", "accepted", "accepted", "accepted"])
expect("S-14 before the withdrawal", show(P, submit(P, G0, *story[:3])[0], 9), "review_negative")
expect("S-14 the Accept that its author has left opens the translation", show(P, G, 9), "Reviewed by 1 dated 5")
expect("S-14 a device takes the revision", fits(9, P, G), True)
rules.OVERRIDES = "dates"
G, said = submit(P, G0, *story)
expect("S-14 without min the Accept is refused", (said[2], show(P, G, 9)), ("own objection", "Unreviewed"))
expect("S-14 without min the gate does not count it", show(P, G0._replace(rows=story[1:]), 9), "Unreviewed")
rules.OVERRIDES = "text"

# The issuer's clock is behind by 2, that of the author is exact: the same moments, nothing is refused at first.
G, said = submit(P, G0, Row(4, r), Row(6, a), Row(7, event(1, r)))
expect("S-14 the clock of the issuer is behind, the author withdraws the Reject himself",
       (said, show(P, G, 9)), (["accepted"] * 3, "Reviewed by 1 dated 5"))

# ---------- S-15: the revision has lost the entry of the reviewer 1 ----------
b, o = rep(2, ACC, 2), rep(1, REJ, 4)
P1, P2 = Policy(1, (seat(2),)), Policy(2, (seat(2), seat(1, frm=3)))
G1, _ = submit(P1, G0, Row(2, b))
G2, said = submit(P2, G1._replace(ppid=2), Row(4, o))
P3, G3 = Policy(3, (seat(2),)), G2._replace(ppid=3)
expect("S-15 the true state", (said, s7(G1.rows, P1.auth, P2.auth), show(P2, G2, 9)), (["accepted"], True, "review_negative"))
expect("S-15 a device with the first pair takes the revision without the entry",
       (fits(9, P3, G3), continues(P1, G1, P3, G3), show(P3, G3, 9)), (True, True, "Reviewed by 2 dated 2"))
expect("S-15 a device with the second pair does not", continues(P2, G2, P3, G3), False)

# A replacement by an Accept that is over: only the issuer looks at it, not the device and not the gate.
short = rep(2, ACC, 2, exp=6)
G, said = submit(P, G0, Row(2, short), Row(4, o), Row(7, event(5, o, short)))
expect("S-15 the issuer refuses it", (said[-1], show(P, G, 9)), ("expired", "review_negative"))
wrong = with_row(G, Row(7, event(5, o, short)))
expect("S-15 a wrong revision with it is taken and the objection is gone", (fits(9, P, wrong), continues(P, G, P, wrong), show(P, wrong, 9)), (True, True, "Unreviewed"))

# ---------- S-16: what the author has signed against his own Accept is refused ----------
G, said = submit(P, G0, Row(4, event(1, a, iss=6)), Row(6, a))
expect("S-16 a withdrawal that comes before the Accept is lost", (said, show(P, G, 9)), (["unknown target", "accepted"], "Reviewed by 1 dated 5"))
ended = Policy(1, (seat(1, until=8), seat(2)))
G, said = submit(ended, G0, Row(6, a), Row(8, event(1, a, iss=8)), Row(8, rep(1, REJ, 9)))
expect("S-16 the author whose authority is over", (said, show(ended, G, 9)), (["accepted", "authority", "authority"], "Reviewed by 1 dated 5"))

# ---------- S-17: the revision on the device ----------
G, _ = submit(P1, G0, Row(2, b))
later = with_row(G, Row(3, event(5, b)))
expect("S-17 a new registry to the old policy passes Fits and Continues after another policy has come",
       (fits(9, P1, later), continues(P1, G, P1, later)), (True, True))
G, _ = submit(P, G0, Row(12, rep(2, ACC, 2)))
expect("S-17 true time 10, the issuer is ahead by 2 and the device behind by 2, the allowed error is 2; one tick, two ticks later",
       (fits(8 + 2, P, G), fits(9 + 2, P, G), fits(10 + 2, P, G)), (False, False, True))

# ---------- S-18: an objection that names a wrong language ----------
wrong = rep(1, REJ, 2, tlang=OTHER)
G, said = submit(P, empty(seat(5, 50, (LANG,)), seat(6, 50, (OTHER,))), Row(2, wrong), Row(3, event(5, wrong)), Row(4, event(6, wrong)))
expect("S-18 only the editor of the wrong language is let in, and nothing changes",
       (said, show(P, G, 9)), (["accepted", "authority", "accepted"], "review_negative"))
G, said = submit(two, G0, Row(2, rep(1, ACC, 2)), Row(3, rep(1, REJ, 3, tlang=OTHER, pr=51)))
expect("S-18 the gate passes over the author's own objection", (said, show(two, G, 9)), (["accepted"] * 2, "Reviewed by 1 dated 2"))

# ---------- S-19: a replacement by an Accept that is no longer in force ----------
G, said = submit(P, G0, Row(2, b), Row(3, event(2, b)), Row(4, o), Row(5, event(5, o, b)))
expect("S-19 it is accepted and answers nothing", (said[-1], show(P, G, 9)), ("accepted", "review_negative"))

print("FAIL" if failed else "PASS")
sys.exit(bool(failed))
