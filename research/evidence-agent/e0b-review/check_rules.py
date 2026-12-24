#!/usr/bin/env python3
"""Three rule sets for the review status of one translation on the same histories.

s14  A1-r5 §§14.2, 14.4, the formula of r3
pr5  O3_E0B_SPECIFICATION.md of pull request 5 at 7ea2eba, §§2-5
adr  the rules of docs/adr/0017-review-registry.md

One protocol and one language, every signature is valid, v0 = 100. s14 and pr5 are first compared
with the examples published for them, then the histories with the table of README.md. The
properties of adr are checked on every registry of up to four rows from the pool below. This is a
bounded check of an abstraction, not a proof.
Usage: python3 -I check_rules.py README.md
"""
import os
import re
import sys
from collections import namedtuple
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache, partial
from itertools import chain, combinations, islice, product

Auth = namedtuple("Auth", "who key frm until revoked")
Report = namedtuple("Report", "id cc who key verdict iss exp")
Event = namedtuple("Event", "act target new who key")
V0, CC, NEG = 100, "cc", ("Reject", "Contested")
is_report = lambda x: isinstance(x, Report)
withheld = lambda why: ("Withheld", why, None)


@lru_cache(None)
def table(entries):
    found = {}
    for a in entries:
        found.setdefault((a.who, a.key), []).append(a)
    return found


@lru_cache(None)
def revoked(auth, edit):
    return {a.key for a in auth + edit if a.revoked is not None}


def entry(entries, x):
    return table(entries).get((x.who, x.key), ())


def allowed(accepts, limits):
    ids = tuple(sorted({r.id for r in accepts}))
    return ("Reviewed" if ids else "Unreviewed", ids, min([V0] + limits))


# ---------- A1-r5 §14 ----------
def s14(auth, reports, t):
    """Authority at the date claimed by the signer; a revocation drops every report."""
    def ok(r):
        a = entry(auth, r)
        return len(a) == 1 and a[0].frm <= r.iss < a[0].until and (a[0].revoked is None or t < a[0].revoked)
    rs = [r for r in reports if r.cc == CC]
    if any(r.verdict in NEG and ok(r) and r.iss <= t for r in rs):
        return withheld("review_negative")
    if any(r.verdict in NEG and len(entry(auth, r)) > 1 and r.iss <= t for r in rs):
        return withheld("review_ambiguous_authority")
    acc = [r for r in rs if r.verdict == "Accept" and ok(r) and r.iss <= t < r.exp]
    return allowed(acc, [r.iss for r in rs if r.iss > t] + [r.exp for r in acc] +
                   [a.revoked for r in acc for a in entry(auth, r) if a.revoked])


# ---------- Pull request 5 ----------
class Pr5:
    """Chains with an expected head, known compromised keys, Repair."""
    def __init__(self, auth, edit):
        self.auth, self.edit, self.lost, self.chains, self.used = auth, edit, [], [], set()

    def grant(self, entries, x, w):
        a = entry(entries, x)
        return len(a) == 1 and a[0].frm <= w < a[0].until and all(x.key != k for _, k in self.lost)

    @staticmethod
    def risk(path, lost):
        cut = max((i for i, n in enumerate(path) if n["repair"] is not None), default=0)
        keys = lambda part: set().union(*(n["keys"] for n in part)) & lost
        return bool(keys(path[:cut]) - (path[cut]["repair"] or set()) or keys(path[cut:]))

    def register(self, w, r):
        if r.id not in self.used and self.grant(self.auth, r, w) and r.iss <= w and r.iss < r.exp \
                and (r.verdict in NEG or w < r.exp):
            self.used.add(r.id)
            self.chains.append([dict(w=w, keys={r.key}, report=r, live=True, repair=None)])

    def correct(self, w, e, new, seen):
        lost = {k for _, k in self.lost}
        for path in self.chains:
            end = path[-1]
            if end["report"].id != e.target or end["w"] > seen:
                continue
            risk = self.risk(path, lost)
            own = e.who == end["report"].who and self.grant(self.auth, e, w)
            if not (risk or end["live"]) or not (self.grant(self.edit, e, w) or own and not risk):
                return
            node = dict(w=w, keys={e.key}, report=end["report"], live=False,
                        repair=set().union(*(n["keys"] for n in path)) & lost if risk else None)
            if e.act == "supersede":
                if new is None or new.id in self.used or new.cc != end["report"].cc or \
                        not self.grant(self.auth, new, w) or not new.iss <= w < new.exp:
                    return
                self.used.add(new.id)
                node.update(keys={e.key, new.key}, report=new, live=True)
            path.append(node)
            return

    def status(self, t):
        lost = {k for w, k in self.lost if w <= t}
        paths = [p for p in ([n for n in c if n["w"] <= t] for c in self.chains) if p and p[0]["report"].cc == CC]
        if any(self.risk(p, lost) for p in paths):
            return withheld("review_key_uncertain")
        live = [p[-1]["report"] for p in paths if p[-1]["live"]]
        if any(r.verdict in NEG for r in live):
            return withheld("review_negative")
        nodes = [n for c in self.chains for n in c]
        bounds = [n["w"] for n in nodes] + [n["report"].exp for n in nodes if n["report"].verdict == "Accept"] + \
                 [w for w, k in self.lost if any(k in n["keys"] for n in nodes)]
        return allowed([r for r in live if r.iss <= t < r.exp], [b for b in bounds if b > t])


# ---------- ADR-0017 ----------
# A registry is a list of (w, Report | Event). bug names the one condition changed in a mutant.
def standing(auth, edit, entries, x, w):
    return bool(entry(entries, x))


def trusts(auth, edit, entries, x, w, late=0):
    a = entry(entries, x)
    return len(a) == 1 and a[0].frm <= w < a[0].until + late and x.key not in revoked(auth, edit)


def overrides(wn, n, w, r, bug=None):
    """By the negative report n admitted at wn the author of the Accept r admitted at w has left it."""
    moment = w < wn if bug == "an objection of the same moment does not count" else w <= wn
    date = r.iss <= (min(n.iss, wn) if bug == "the lesser of the date and the moment counts" else n.iss)
    return n.who == r.who and n.cc == r.cc and n.verdict in NEG and (
        moment and bug != "only the dates count" or date and bug != "only the moments of admission count")


def signed(check, auth, edit, e, w, r):
    """The author by the entry of a reviewer, anyone else by the list of editors."""
    return e.who == r.who and check(auth, edit, auth, e, w) or check(auth, edit, edit, e, w)


def force(auth, edit, rows, bug=None):
    """The reports in force, whatever the term of an Accept."""
    reports = [(w, x) for w, x in rows if type(x) is Report]
    acts = [(w, x) for w, x in rows if type(x) is Event]
    known = (lambda *_: True) if bug == "an unknown author objects" else standing
    trusted = trusts if bug != "the end of an authority is inclusive" else partial(trusts, late=1)

    def events(r, check):
        """The events that name r, signed by its author or by an editor."""
        return [e for w, e in acts if (
            e.target == r.id or bug == "event hits the author" and any(
                n.id == e.target and n.who == r.who for _, n in reports)
        ) and (signed(check, auth, edit, e, w, r) or bug == "any signer")]

    def left(r, w):
        """The author of the Accept admitted at w objects to the same text and does not accept later."""
        return bug != "an Accept outlives the objection of its author" and any(
            overrides(wn, n, w, r, bug) and standing(auth, edit, auth, n, wn) for wn, n in reports)

    def replaces(n, w, r):
        return (n.cc == r.cc or bug == "replacement on another text") and \
            (n.verdict == "Accept" or bug == "a Reject replaces a Reject") and \
            (trusted(auth, edit, auth, n, w) or bug == "replacement needs no trust") and \
            (not events(n, standing) and not left(n, w) or bug == "replacement outlives its Accept"
             or n.verdict in NEG)

    def holds(r, w):
        if r.verdict == "Accept":
            return trusted(auth, edit, auth, r, w) and not left(r, w) and not events(
                r, trusted if bug == "removal of an Accept needs trust" else standing)
        return (trusted if bug == "Reject needs trust" else known)(auth, edit, auth, r, w) and not any(
            e.act == "withdraw" or any(n.id == e.new and replaces(n, wn, r) for wn, n in reports)
            for e in events(r, standing if bug == "removal of a Reject needs no trust" else trusted))

    return {r for w, r in reports if holds(r, w)}


def verdict(live, t):
    """The status at t from the reports in force."""
    live = [r for r in live if r.cc == CC]
    if any(r.verdict in NEG for r in live):
        return withheld("review_negative")
    accepts = [r for r in live if t < r.exp]
    return allowed(accepts, [r.exp for r in accepts])


def adr(auth, edit, rows, t, bug=None):
    return verdict(force(auth, edit, rows, bug), t)


# ---------- Histories ----------
person = lambda who, until=V0: Auth(who, who.lower(), 0, until, None)
reviewers, editors = tuple(map(person, "ABC")), tuple(map(person, "EF"))
report = lambda who, verdict, iss=1, exp=40, cc=CC, name=None: Report(name or who, cc, who, who.lower(), verdict, iss, exp)
withdraw = lambda who, target: Event("withdraw", target, None, who, who.lower())
supersede = lambda who, target, new: Event("supersede", target, new, who, who.lower())


def play(steps, t):
    """Steps in the order of admission: (w, report), (w, event[, new report[, seen]]) or
    (w, 'ended' | 'revoked', who). Each rule set admits by its own rules."""
    auth, edit, old, rows, journal = reviewers, editors, [], [], Pr5(reviewers, editors)
    for w, x, *more in steps:
        if isinstance(x, str):
            change = {"until": w} if x == "ended" else {"revoked": w}
            auth, edit = (tuple(a._replace(**change) if a.who == more[0] else a for a in l) for l in (auth, edit))
            if x == "ended":
                journal.auth, journal.edit = auth, edit
            else:
                journal.lost += [(w, a.key) for a in auth + edit if a.who == more[0]]
            continue
        new = x if is_report(x) else (more + [None])[0]
        may = lambda entries, y: trusts(auth, edit, entries, y, w)
        if is_report(x):
            journal.register(w, x)
        else:
            journal.correct(w, x, new, more[1] if len(more) > 1 else w)
        if new:
            old += [new] if entry(auth, new) else []              # S8 of A1-r5
            rows += [(w, new)] if may(auth, new) and (new.verdict in NEG or new.iss <= w < new.exp and not any(
                overrides(wn, n, w, new) for wn, n in rows if is_report(n))) else []
        if not is_report(x) and any(is_report(r) and r.id == x.target and
                                    (r.who == x.who and may(auth, x) or may(edit, x)) for _, r in rows):
            rows.append((w, x))
    return s14(auth, old, t), journal.status(t), adr(auth, edit, rows, t)


rejA, accB, accC, rejC = report("A", "Reject"), report("B", "Accept"), report("C", "Accept", 4), report("C", "Reject", 4)
both = [(2, rejA), (3, accB)]
taken = both + [(5, withdraw("E", "A"))]
swapped = [(2, rejA), (5, supersede("E", "A", "C"), accC)]
first, second = (5, withdraw("E", "A"), None, 4), (5, supersede("F", "A", "C"), rejC, 4)
accA, own, again = report("A", "Accept"), report("A", "Reject", 4, name="A-"), report("A", "Accept", 5)
HISTORIES = [
    (both, 10),
    (both + [(6, "ended", "A")], 10),
    (both + [(6, "revoked", "A")], 10),
    (taken, 10),
    (taken + [(12, "revoked", "E")], 13),
    (taken + [(12, "revoked", "E"), (14, withdraw("F", "A"))], 15),
    (taken + [(12, "revoked", "A")], 13),
    (swapped, 10),
    (swapped + [(12, "revoked", "C")], 13),
    (swapped + [(12, withdraw("C", "C"))], 13),
    (swapped, 40),
    (both + [first, second], 10),
    (both + [second, first], 10),
    ([(3, accB), (6, "revoked", "B")], 10),
    ([(3, accB), (5, withdraw("E", "B")), (12, "revoked", "E")], 13),
    ([(6, "ended", "B"), (8, report("B", "Accept", 3))], 10),
    ([(3, accB), (20, report("A", "Reject", 21))], 20),
    ([(2, rejA), (4, rejC), (5, supersede("E", "A", "C")), (6, withdraw("F", "C"))], 10),
    ([(2, accA), (4, own), (5, withdraw("E", "A-"))], 10),
    ([(4, own), (5, supersede("A", "A-", "A"), again)], 10),
    (swapped + [(30, report("C", "Accept", 30, 60, name="C2"))], 40),
    ([(7, own._replace(iss=6)), (8, again), (9, withdraw("E", "A-"))], 10),
    ([(4, own._replace(iss=6)), (7, again), (8, withdraw("E", "A-"))], 10),
]


def shown(status):
    kind, what, _ = status
    return what if kind == "Withheld" else " ".join((kind,) + what)


def published():
    """The examples given for s14 (A1_ANALYSIS §7) and for pr5 (§7 of its specification)."""
    A, B = person("A"), person("B")
    rej, acc = rejA._replace(exp=V0), accB._replace(exp=V0)
    assert s14((A, B), [acc], 10) == ("Reviewed", ("B",), 100)                                       # R-01
    assert s14((A, B), [accB], 40)[0] == "Unreviewed" == s14((B,), [rej], 10)[0]                     # R-06, R-15
    assert s14((A, B), [rejA], 90) == withheld("review_negative") == s14((A, B), [rej, acc], 10)     # R-08, R-09
    assert s14((A, A._replace(until=9)), [rej], 10) == withheld("review_ambiguous_authority")        # R-14
    late = [acc, rej._replace(iss=50)]
    assert s14((A, B), late, 10)[2] == 50 and s14((A, B), late, 60)[1] == "review_negative"          # R-16
    assert s14((A._replace(revoked=9), B), [rej, acc], 10)[0] == "Reviewed"                          # R-27
    assert s14((A, B), [acc, rej._replace(iss=21)], 20)[2] == 21                                     # R-28
    pr5 = lambda steps, t: shown(play(steps, t)[1])
    ok, other = report("B", "Accept", 7, 30), report("C", "Reject")
    assert pr5([], 5) == "Unreviewed" == pr5([(7, ok)], 30) and play([(7, ok)], 7)[1] == ("Reviewed", ("B",), 30)
    assert pr5(both + [(6, "ended", "A")], 10) == "review_negative" and pr5(taken, 10) == "Reviewed B"
    assert pr5([(2, rejA), (3, withdraw("E", "A"))], 10) == "Unreviewed"
    assert pr5([(2, rejA), (3, other), (5, supersede("E", "A", "B"), accB)], 10) == "review_negative"
    assert pr5([(2, rejA), (5, supersede("E", "A", "B"), accB._replace(cc="cx"))], 10) == "review_negative"
    assert pr5(taken + [(12, "revoked", "E")], 12) == "review_key_uncertain"
    repaired = taken + [(12, "revoked", "E"), (14, withdraw("F", "A"))]
    assert pr5(repaired, 15) == "Reviewed B" and pr5(repaired + [(16, "revoked", "A")], 17) == "review_key_uncertain"


# ---------- Properties of adr on small registries ----------
# X is unknown. C accepts, accepts as C4, objects as C2 and accepts as C3; the clock of C is ahead, so C2 is
# admitted before its date and before C4. The clock of B goes back: B objects as B2 after the Accept, dates
# it earlier, and the issuer admits both at one moment.
POOL = [(2, x) for x in (rejA, accB, accC._replace(iss=1, exp=30), report("X", "Reject"), report("B", "Reject", 0, name="B2"),
                         report("A", "Reject", cc="cx", name="Ax"), report("B", "Accept", cc="cx", name="Bx"))]
POOL += [(3, report("C", "Reject", 5, name="C2")), (4, report("C", "Accept", name="C4")._replace(iss=4)),
         (6, report("C", "Accept", 6, name="C3"))]
SIGNED = {name: n for names in (("C", "C4", "C2", "C3"), ("B", "B2")) for n, name in enumerate(names)}
POOL += [(5, x) for x in (withdraw("A", "A"), withdraw("E", "A"), withdraw("B", "A"), withdraw("E", "B"),
                          withdraw("C", "C"), withdraw("F", "C2"), withdraw("E", "B2"), withdraw("E", "Ax"),
                          supersede("E", "A", "C"), supersede("F", "A", "C2"), supersede("F", "C2", "A"),
                          supersede("E", "A", "A"), supersede("E", "A", "Bx"), supersede("F", "C", "A"))]
CHANGES = {"ended": lambda a: (a._replace(until=50),), "revoked": lambda a: (a._replace(revoked=9),),
           "doubled": lambda a: (a, a._replace(until=60))}
PROPERTIES = ("authority", "revocation", "window", "ground", "author", "address", "order", "signer", "text",
              "recovery", "term")
MUTANTS = {"Reject needs trust": "authority", "removal of an Accept needs trust": "authority",
           "removal of a Reject needs no trust": "revocation", "replacement needs no trust": "revocation",
           "a Reject replaces a Reject": "ground", "replacement outlives its Accept": "ground",
           "an Accept outlives the objection of its author": "author",
           "an objection of the same moment does not count": "author",
           "only the moments of admission count": "author", "only the dates count": "author",
           "the lesser of the date and the moment counts": "author",
           "the end of an authority is inclusive": "window", "an unknown author objects": "signer",
           "event hits the author": "address", "any signer": "signer", "replacement on another text": "text"}


def turned(entries, who, change):
    return tuple(b for a in entries for b in (CHANGES[change](a) if a.who == who else (a,)))


def regretted(rows, w, x):
    """The author of the report x admitted at w objects to the text and x is not both admitted and dated
    after that."""
    return any(is_report(n) and (n.who, n.cc) == (x.who, x.cc) and n.verdict in NEG and not (
        wn < w and n.iss < x.iss) for wn, n in rows)


def answered(auth, edit, rows):
    """The objections on CC with a trusted withdrawal or with a trusted replacement by an Accept
    that its author has not left and that no event of the author or of an editor names.
    Written apart from force."""
    reports = {x.id: (w, x) for w, x in rows if is_report(x) and x.cc == CC}
    events = [(w, e) for w, e in rows if not is_report(e) and e.target in reports]
    lost = {e.target for w, e in events if signed(standing, auth, edit, e, w, reports[e.target][1])}
    good = {i for i, (w, x) in reports.items()
            if x.verdict == "Accept" and trusts(auth, edit, auth, x, w) and not regretted(rows, w, x)} - lost
    return {e.target for w, e in events if (e.act == "withdraw" or e.new in good)
            and signed(trusts, auth, edit, e, w, reports[e.target][1])}


def violations(bug, count, part=0, parts=1):
    """Names of the properties that fail, case by case, on one part of the registries."""
    status = lambda auth, edit, rows, t=10: adr(auth, edit, rows, t, bug)
    registries = chain.from_iterable(combinations(POOL, size) for size in range(5))
    for rows in islice(registries, part, None, parts):
        signers = sorted({x.who for _, x in rows})
        negative = {x.id for _, x in rows if is_report(x) and x.verdict in NEG}
        authors = {x.id: x.who for _, x in rows if is_report(x)}
        for lost in product((False, True), repeat=len(signers)):
            auth, edit = reviewers, editors
            for who in (who for who, gone in zip(signers, lost) if gone):
                auth, edit = turned(auth, who, "revoked"), turned(edit, who, "revoked")
            live = force(auth, edit, rows, bug)
            now = verdict(live, 10)
            for who, change in product(signers, CHANGES):
                # The end of an authority changes nothing. A revocation or a second entry
                # never opens a withheld translation and adds no Accept.
                count["authority"] += 1
                after = status(turned(auth, who, change), turned(edit, who, change), rows)
                if change == "ended" and after != now or not (
                        after[0] == "Withheld" or now[0] != "Withheld" and set(after[1]) <= set(now[1])):
                    yield "authority"
                # A revocation equals the registry without the opening rows of the key.
                if change == "revoked":
                    count["revocation"] += 1
                    opening = lambda x: x.who == who and (
                        x.verdict == "Accept" if is_report(x) else x.target in negative)
                    if after != status(auth, edit, [r for r in rows if not opening(r[1])]):
                        yield "revocation"
                # An authority that ends at 5 equals the registry without the opening rows of its owner from 5 on.
                if change == "ended" and not any(lost):
                    count["window"] += 1
                    late = lambda w, x: w >= 5 and x.who == who and (
                        x.verdict == "Accept" if is_report(x) else x.target in negative)
                    cut = [tuple(a._replace(until=5) if a.who == who else a for a in l) for l in (auth, edit)]
                    if status(*cut, rows) != status(auth, edit, [r for r in rows if not late(*r)]):
                        yield "window"
            # A translation is allowed only if every objection of a known author to it is answered.
            count["ground"] += 1
            if now[0] != "Withheld" and {x.id for _, x in rows if is_report(x) and x.cc == CC and x.verdict in NEG
                                         and x.who in "ABC"} - answered(auth, edit, rows):
                yield "ground"
            # No Accept stands behind the status that its author has signed before an objection, whatever the
            # order of admission. Only the order of signing is asked, not the rule.
            count["author"] += 1
            if now[0] == "Reviewed" and any(
                    is_report(n) and n.cc == CC and n.verdict in NEG and n.who == authors[i] and SIGNED[n.id] > SIGNED[i]
                    for i in now[1] for _, n in rows):
                yield "author"
            # A row changes the force of the report it names, an objection also that of the Accepts
            # of its author, and both that of the objections these reports replace.
            for w, x in POOL if len(rows) < 4 else ():
                if (w, x) not in rows:
                    count["address"] += 1
                    changed = {r.id for r in live ^ force(auth, edit, rows + ((w, x),), bug)}
                    if changed:
                        moved = {x.id if is_report(x) else x.target}
                        if is_report(x) and x.verdict in NEG:
                            moved |= {r.id for _, r in rows if is_report(r) and (r.who, r.cc, r.verdict) == (x.who, x.cc, "Accept")}
                        moved |= {e.target for _, e in rows if not is_report(e) and e.new in moved}
                        if changed - moved:
                            yield "address"
            # The order of the rows does not matter, nor does a repeated row.
            count["order"] += 1
            events = tuple(r for r in rows if not is_report(r[1]))
            other = events + tuple(r for r in rows if is_report(r[1]))
            if any(live != force(auth, edit, r, bug) for r in (rows[::-1], other, rows + rows)):
                yield "order"
            # A report of an unknown author and an event of anyone but the author and the editors have no force.
            count["signer"] += 1
            fair = lambda x: x.who in "ABC" if is_report(x) else x.who in (authors.get(x.target), "E", "F")
            if live != force(auth, edit, [r for r in rows if fair(r[1])], bug):
                yield "signer"
            # The reports on another text change nothing.
            count["text"] += 1
            if now != status(auth, edit, [r for r in rows if not is_report(r[1]) or r[1].cc == CC]):
                yield "text"
            # A new editor who withdraws every objection and a new reviewer open the translation again, and
            # nobody's earlier objection is in the way of their own new Accept.
            count["recovery"] += 1
            back = tuple((20, withdraw("G", x.id)) for _, x in rows if is_report(x) and x.cc == CC and x.verdict in NEG)
            fresh = tuple(Auth(who, "new " + who, 20, V0, None) for who in "ABCD")
            back = rows + back + tuple((20, Report("new " + a.who, CC, a.who, a.key, "Accept", 20, 40)) for a in fresh)
            if status(auth + fresh, edit + (person("G"),), back)[1][-4:] != tuple(sorted("new " + a.who for a in fresh)):
                yield "recovery"
            # The status and the term are constant up to the term.
            for t in (0, 10, 30, 40):
                count["term"] += 1
                s = verdict(live, t)
                if s[2] and any(verdict(live, u) != s for u in (s[2] - 1, (t + s[2]) // 2)):
                    yield "term"


def part_of(args):
    count = dict.fromkeys(PROPERTIES, 0)
    return sorted(set(violations(None, count, *args))), count


def is_caught(bug):
    return MUTANTS[bug] in violations(bug, dict.fromkeys(PROPERTIES, 0))


def main():
    published()
    rows = [[c.strip().replace("`", "") for c in line.strip().strip("|").split("|")]
             for line in open(sys.argv[1], encoding="utf-8") if re.match(r"\|\s*\d+\s*\|", line)]
    rows = [r for r in rows if len(r) == 5]                       # the table of histories
    bad = len(rows) != len(HISTORIES)
    for n, (steps, t) in enumerate(HISTORIES, 1):
        got = play(steps, t)
        same = [r[2:5] for r in rows if r[0] == str(n)] == [[shown(s) for s in got]]
        bad += not same
        print(f"{'ok  ' if same else 'DIFF'} {n:2} t={t:2} ", " | ".join(
            f"{shown(s)}{'' if s[2] is None else f' < {s[2]}'}" for s in got))
    bad += adr(reviewers, editors, (), 10) != ("Unreviewed", (), V0)
    workers, parts = min(8, os.cpu_count() or 1), 16
    with ProcessPoolExecutor(workers) as pool:
        mutants = pool.map(is_caught, MUTANTS)
        results = list(pool.map(part_of, [(i, parts) for i in range(parts)]))
    failed = sorted({name for names, _ in results for name in names})
    count = {name: sum(c[name] for _, c in results) for name in PROPERTIES}
    print("adr:", ", ".join(f"{name} {n}" for name, n in count.items()), "| failed:", failed or "none")
    bad += len(failed)
    for (bug, name), caught in zip(MUTANTS.items(), mutants):
        print(f"mutant '{bug}': {name} {'fails as expected' if caught else 'is NOT violated'}")
        bad += not caught
    print("FAIL" if bad else f"PASS: {len(HISTORIES)} histories, {sum(count.values())} cases, {len(MUTANTS)} mutants")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
