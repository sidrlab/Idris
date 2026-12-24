"""Histories that an issuer publishes by S7 and S8 and the decisions of the gate on them.

Two languages, two protocols, three reviewers, two editors, next keys, revoked keys, ended authority,
submissions that arrive later than they are dated. The oracles read the accepted rows and not the
predicates of the gate. Findings with the rules of E0B.md:
  date      an Accept in V though its author has objected to the same translation, dated the objection
            not earlier, and the issuer has admitted it before the Accept
  regret    the same by the moment of admission; possible only when the entry does not cover the language
  objection an accepted objection that nobody has answered does not withhold the translation: language
  closing   an accepted event names an Accept in V: language
Must never happen:
  raise     the decision rises without a new trusted Accept or a new trusted answer
  time      time raises the decision
  back      a new editor and a new reviewer cannot bring Reviewed back
  device    a device refuses a later pair or takes the way back
Usage: histories.py N SEED [proposed]
"""
import random
import sys
import zlib
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import model
from model import *

D, LANG, OTHER, FAR = 1, 1, 2, 10 ** 6
address = lambda c: zlib.crc32(repr(c).encode())


def step(rng, P, G, now, pid):
    """One step of the issuer: a submitted row or a change of the lists. None if S8 or S7 refuses it."""
    kind = rng.random()
    if kind < .72:
        reports = [r.x for r in G.rows if isinstance(r.x, Report)]
        if not reports or rng.random() < .5:
            e, verdict = rng.choice(P.auth), rng.choice([ACC, ACC, ACC, REJ, CON])
            x = Report(0, D if rng.random() < .85 else OTHER, e.who, e.proto, e.key, verdict,
                       rng.randint(max(0, now - 3), now), now + rng.choice([1, 3, 9, 40]), True)
            x = x._replace(repid=address(core(x)))
        else:
            target = rng.choice(reports)
            e = rng.choice([a for a in P.auth if a.who == target.who and a.proto == target.proto] * 2 +
                           list(G.editors) * 2 + list(P.auth))
            x = Event(target.repid, "W" if rng.random() < .5 else ("S", rng.choice(reports).repid), e.who, e.key, True,
                      rng.randint(0, 3))
        row = Row(now, x)
        return (P, G._replace(rows=G.rows + (row,)), row) if joins(P, G, row, address) else None
    lists = [list(P.auth), list(G.editors)]
    L = lists[rng.random() < .4]
    i = rng.randrange(len(L))
    if kind < .82:
        L[i] = L[i]._replace(revoked=rng.choice([0, now, now + 50])) if L[i].revoked is None else L[i]
    elif kind < .9:
        L[i] = L[i]._replace(until=min(L[i].until, now + 1))
    else:
        L.append(Entry(L[i].who, 100 + pid, rng.choice([L[i].proto, 1, 2]), rng.choice([ANY, (LANG,), (OTHER,)]), now + 1, FAR, None))
    P2, G2 = Policy(pid, tuple(lists[0])), G._replace(ppid=pid, editors=tuple(lists[1]))
    return (P2, G2, None) if s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors) else None


def start(rng):
    tl = lambda: rng.choice([ANY, ANY, ANY, (LANG,), (OTHER,)])
    auth = [Entry(w, 10 + w, 1, tl(), 0, FAR, None) for w in (1, 2, 3)]
    if rng.random() < .5:
        auth.append(Entry(1, 21, 2, tl(), 0, FAR, None))
    if rng.random() < .15:
        auth.append(rng.choice(auth)._replace(until=10 ** 5, tl=tl()))           # two entries with one triple
    editors = [Entry(w, 10 + w, rng.choice([1, 1, 2]), tl(), 0, FAR, None) for w in (5, 6)]
    if rng.random() < .3:
        editors.append(Entry(2, 12, 1, tl(), 0, FAR, None))                       # a reviewer and an editor
    return Policy(1, tuple(auth)), Registry(1, tuple(editors), ())


def trusted_opening(P, G, row):
    w, x = row
    on = acc_on(P, G, D, LANG)
    if isinstance(x, Report):
        return x in on
    return any(rp.repid == x.target and trust_e(P, G, w, x, rp, LANG) and (x.act == "W" or any(a.repid == x.act[1] for a in on))
               for _, rp in objections(P, G, D, LANG))


def back(P, G, now, pid):
    """Reviewed again: a new editor withdraws every objection, a new reviewer accepts."""
    w = now + 2
    P2 = Policy(pid, P.auth + (Entry(9, 999, 1, ANY, w, FAR, None),))
    G2 = Registry(pid, G.editors + tuple(Entry(8, 998, pr, ANY, w, FAR, None) for pr in (1, 2)), G.rows)
    a = Report(0, D, 9, 1, 999, ACC, w, w + 5, True)
    new = [Row(w, Event(i, "W", 8, 998, True, 7)) for i in sorted({rp.repid for _, rp in objections(P2, G2, D, LANG)})]
    if not (s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors)):
        return False
    for row in new + [Row(w, a._replace(repid=address(core(a))))]:
        if not joins(P2, G2, row, address):
            return False
        G2 = G2._replace(rows=G2.rows + (row,))
    return status(P2, G2, D, LANG, w)[0] == "Reviewed"


def main():
    n, seed = int(sys.argv[1]), int(sys.argv[2])
    model.PROPOSED = sys.argv[3:] == ["proposed"]
    rng, seen, found, first = random.Random(seed), Counter(), Counter(), {}

    def note(name, P, G):
        found[name] += 1
        if name not in first or len(G.rows) + len(P.auth) + len(G.editors) < first[name][0]:
            first[name] = len(G.rows) + len(P.auth) + len(G.editors), P, G
    for _ in range(n):
        P, G = start(rng)
        now, pid, pairs = 1, 1, [(P, G)]
        for _ in range(rng.randint(3, 14)):
            now, pid = now + rng.choice([0, 1, 1, 2]), pid + 1
            got = step(rng, P, G, now, pid)
            if got is None:
                seen["refused"] += 1
                continue
            P2, G2, row = got
            s, s2, later = status(P, G, D, LANG, now), status(P2, G2, D, LANG, now), status(P2, G2, D, LANG, now + 1)
            seen["accepted"] += 1
            seen[s2[1] if s2[0] == "Withheld" else s2[0]] += 1
            if not below(s2, s) and not (row and trusted_opening(P2, G2, row)):
                note("raise", P2, G2)
            if not below(later, s2):
                note("time", P2, G2)
            P, G = P2, G2
            V = {i for _, i in s2[1]} if s2[0] == "Reviewed" else set()
            reports = {r.x.repid: r for r in G.rows if isinstance(r.x, Report)}
            named = {r.x.target for r in G.rows if isinstance(r.x, Event)}
            for i in V & named:
                note("closing: " + ("language" if not any(known_e(P, G, r.x, reports[i].x, LANG) for r in G.rows
                     if isinstance(r.x, Event) and r.x.target == i) else "?"), P, G)
            for w, x in reports.values():
                if x.claim != D or x.verdict == ACC:
                    continue
                why = "language" if not known_r(P, x, LANG) else "?"
                if s2[0] != "Withheld" and x.repid not in named:
                    note("objection: " + why, P, G)
                for a in (reports[i] for i in V if reports[i].x.who == x.who):
                    if a.w <= w:
                        note("regret: " + why, P, G)
                    elif why == "?" and a.x.iss <= min(x.iss, w):
                        note("date", P, G)
            pairs.append((P, G))
        if not back(P, G, now, pid + 1):
            note("back", P, G)
        if len(pairs) > 1:
            i, j = sorted(rng.sample(range(len(pairs)), 2))
            seen["devices"] += 1
            (P1, G1), (P3, G3) = pairs[i], pairs[j]
            if not receives(pairs[i], P3, G3, address) or not receives(None, P3, G3, address) or \
                    receives(pairs[j], P1, G1, address) and (P1.auth, G1[1:]) != (P3.auth, G3[1:]):
                note("device", P3, G3)
    print(f"histories: {n} with the {'proposed' if model.PROPOSED else 'written'} rule, steps:", dict(sorted(seen.items())))
    print("found:", dict(sorted(found.items())) or "nothing")
    for name, (_, P, G) in sorted(first.items()):
        if name in ("date", "regret: language") or name in sys.argv[3:]:
            print(f"  the shortest history of '{name}':")
            for e in P.auth + G.editors:
                print("    entry ", *(f"{k}={v}" for k, v in e._asdict().items()))
            for r in G.rows:
                print(f"    row    w={r.w}", *(f"{k}={v}" for k, v in r.x._asdict().items()))
    known = {"objection: language", "closing: language"} | (set() if model.PROPOSED else {"date", "regret: language"})
    print("histories:", "PASS, only the findings of the review" if set(found) == known else f"UNEXPECTED {set(found) ^ known}")
    return set(found) != known


if __name__ == "__main__":
    sys.exit(main())
