"""Random histories with the true time, the clocks of the authors and of the issuer, delays and repeats.
This is ../independent-2/search.py with the new rules and with the events that the issuer holds.

Every statement is signed at a true tick. The tool dates it by the clock of its author, but always later than
the previous statement of the same author, as E0B.md asks in S8. It reaches the issuer later. The issuer has
a clock of its own and refuses what Joins refuses. An event on a report that has not come yet waits for it
and is checked right after its admission. Anybody may submit any signed statement again at any time. The
lists change by S7. After every step the gate decides on one translation. The oracles look at what people
have signed, not at the formulas:
  left       an Accept in V, though its author signed a negative report on the same translation after it and
             the report stands in the registry, whatever protocol or language it names
  refused    an Accept in V, though its author signed after it an objection or an event against it, which the
             issuer has refused: for the authority, or because the report that replaces it has not come
  unanswered an objection with the right language, no trusted event on it, and the translation is shown
  held       withheld, though every accepted objection has an accepted withdrawal by a key that is not
             revoked, "held: language" when an objection names a wrong language
  raise      the decision rises without a new row for which Opens holds
  device     a device refuses a later pair, or takes the way back
  last       an Accept in force is not dated later than a negative report of its author, against LAST
Usage: search.py N SEED [show]
"""
import random
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from rules import *

D, LANG, OTHER, FAR = 1, 2, 3, 10 ** 6


def world(rng):
    tl = lambda: rng.choice([None, None, (LANG,), (LANG, OTHER), (OTHER,)])
    auth = [Entry(w, 10 * w, 50, tl(), 0, FAR, None) for w in (1, 2, 3)]
    if rng.random() < .5:
        auth.append(Entry(1, 10, 51, tl(), 0, FAR, None))
    editors = [Entry(w, 10 * w, pr, tl(), 0, FAR, None) for w in (5, 6) for pr in (50, 51)]
    if rng.random() < .3:
        editors.append(Entry(2, 20, 50, None, 0, FAR, None))                  # a reviewer who is an editor too
    return Policy(1, tuple(auth)), Registry(1, tuple(editors), ())


def change(rng, P, G, now, pid):
    """A change of one list by S7: a revocation, an end, a new key."""
    lists = [list(P.auth), list(G.editors)]
    L = lists[rng.random() < .4]
    i, kind = rng.randrange(len(L)), rng.random()
    if kind < .35 and L[i].revoked is None:
        L[i] = L[i]._replace(revoked=rng.choice([0, now, now + 50]))
    elif kind < .6:
        L[i] = L[i]._replace(until=min(L[i].until, now + 1))
    else:
        L.append(L[i]._replace(key=1000 + pid, frm=now + 1, until=FAR, revoked=None))
    P2, G2 = Policy(pid, tuple(lists[0])), G._replace(ppid=pid, editors=tuple(lists[1]))
    good = s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors) and owned(P2, G2)
    return (P2, G2) if good else (P, G)


def sign(rng, P, G, tick, clock, last, reports, n):
    own = not reports or rng.random() < .6
    target = None if own else rng.choice(reports)
    e = rng.choice(P.auth if own else [a for a in P.auth if a.who == target.who] * 2 + list(G.editors) * 2 + list(P.auth))
    iss = last[e.who] = max(last[e.who] + 1, tick + clock[e.who])
    if own:
        return Report(D if rng.random() < .93 else 9, LANG if rng.random() < .93 else OTHER, e.who, e.proto, e.key,
                      rng.choice([ACC, ACC, REJ, CON]), iss, iss + rng.choice([4, 30, 30]), n)
    return Event(address(target), "W" if rng.random() < .6 else ("S", address(rng.choice(reports))), e.who, e.key, iss, n)


def history(rng, note, seen):
    P, G = world(rng)
    clock, issuer = {w: rng.choice([0, 0, 0, 1, 2, -1]) for w in (1, 2, 3, 5, 6)}, rng.choice([0, 0, -1, 1])
    last, signed, queue, pairs, refused, waiting = Counter(), {}, [], [(P, G)], {}, []
    for tick in range(5, 5 + rng.randint(4, 16)):
        now = tick + issuer
        for _ in range(rng.choice([0, 1, 1, 2])):
            x = sign(rng, P, G, tick, clock, last, [y for y in signed if is_report(y)], len(signed) + 1)
            signed[x] = len(signed) + 1
            queue.append((tick + rng.choice([0, 0, 1, 3, 6]), x))
        if signed and rng.random() < .3:
            queue.append((tick, rng.choice(list(signed))))                     # somebody submits it again
        P0, G0 = pairs[-1]
        if rng.random() < .15:
            P, G = change(rng, P, G, now, len(pairs) + 1)
        rng.shuffle(queue)
        due = [x for when, x in queue if when <= tick]
        while due:
            x = due.pop(0)
            row = Row(max([now] + [y.w for y in G.rows[-1:]]), x)
            why = why_refused(P, G, row)
            seen[why or "accepted"] += 1
            if why is None:
                G = with_row(G, row)
                if is_report(x):                                              # the events that waited for it
                    due[:0] = [e for e in waiting if e.target == address(x)]
                    waiting = [e for e in waiting if e.target != address(x)]
            elif why == "unknown target":
                waiting.append(x)
            elif x not in {y.x for y in G.rows}:
                refused[x] = why
        queue = [q for q in queue if q[0] > tick]
        if (P, G) != (P0, G0):
            pairs.append((P, G))
        # ---------- The gate and the oracles ----------
        s0, s = status(P0, G0, D, LANG, now), status(P, G, D, LANG, now)
        seen[s[0]] += 1
        inside = {r.x for r in G.rows}
        events = [r.x for r in G.rows if type(r.x) is Event and not rev_k(P, G, r.x.key)]
        against = [x for x in inside if negative(x) and x.claim == D]
        if not below(s, s0) and not any(opens(P, G, r, D, LANG) for r in G.rows[len(G0.rows):]):
            note("raise", P, G, signed)
        for a in s[1] or ():
            for x in signed:
                if x.who == a.who and signed[x] > signed[a]:
                    if x in against:
                        note("left", P, G, signed)
                    elif x in refused and x not in inside and (negative(x) and x.claim == D or not is_report(x) and x.target == address(a)):
                        note("refused: " + refused[x], P, G, signed)
        for a in acc_on(P, G, D, LANG):
            if any(o.who == a.who and o.iss >= a.iss for o in against):
                note("last", P, G, signed)
        if s[1] is not None and any(o.tlang == LANG and all(e.target != address(o) for e in events) for o in against):
            note("unanswered", P, G, signed)
        if s[0] == "review_negative" and all(any(e.target == address(o) and e.act == "W" for e in events) for o in against):
            note("held" + ("" if all(o.tlang == LANG for o in against) else ": language"), P, G, signed)
    # ---------- Devices ----------
    if len(pairs) > 1:
        i, j = sorted(rng.sample(range(len(pairs)), 2))
        (P1, G1), (P2, G2) = pairs[i], pairs[j]
        latest = max([0] + [r.w for r in G2.rows])
        seen["devices"] += 1
        if not (continues(P1, G1, P2, G2) and fits(latest, P2, G2)) or continues(P2, G2, P1, G1) and \
                (P1.auth, G1.editors, G1.rows) != (P2.auth, G2.editors, G2.rows):
            note("device", P2, G2, signed)


def main():
    n, seed = int(sys.argv[1]), int(sys.argv[2])
    rng, found, first, seen = random.Random(seed), Counter(), {}, Counter()

    def note(name, P, G, signed):
        found[name] += 1
        size = len(G.rows) + len(P.auth) + len(G.editors)
        if name not in first or size < first[name][0]:
            first[name] = size, P, G, dict(signed)
    for _ in range(n):
        history(rng, note, seen)
    print(f"{n} histories:", ", ".join(f"{k} {v}" for k, v in sorted(seen.items())))
    print("  found:", ", ".join(f"{k} {v}" for k, v in sorted(found.items())) or "nothing")
    for name, (_, P, G, signed) in sorted(first.items()) if "show" in sys.argv else ():
        print(f"  the shortest '{name}':")
        for e in P.auth + G.editors:
            print("    entry", *(f"{k}={v}" for k, v in e._asdict().items()))
        for x, k in signed.items():
            w = [r.w for r in G.rows if r.x == x]
            x = x if is_report(x) else x._replace(target=f"report-{x.target.why}", act=x.act if x.act == "W" else f"S-{x.act[1].why}")
            print(f"    signed {k}, {f'admitted {w[0]}' if w else 'not admitted'}:", *(f"{a}={b}" for a, b in x._asdict().items()))
    known, names = {"held: language", "refused"}, {k.split(":")[0] if k.startswith("refused") else k for k in found}
    ok = names == known
    print("  PASS, only what E0B.md and ADR-0017 name" if ok else f"  UNEXPECTED {sorted(names ^ known)}")
    return not ok


if __name__ == "__main__":
    sys.exit(main())
