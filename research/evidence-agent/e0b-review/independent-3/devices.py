"""Revisions with one mistake of the issuer and the devices that are offered them, for the new Fits.

As in ../independent-2/devices.py: the issuer's own history follows S7 and S8, one released revision differs
from the true state in one place, every report names the right language. A device has taken an earlier lawful
revision, or none. Here every lawful pair of the history must pass Fits, and of the wrong ones that the device
takes only those of the remaining risk 3 of ADR-0017 may open the translation: a lost row or a lost
revocation that the device has not seen.
Usage: devices.py N SEED
"""
import random
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from rules import *
from search import D, LANG, change, world


def lawful(rng):
    P, G = world(rng)
    pairs = [(P, G)]
    for n in range(rng.randint(4, 16)):
        now = 5 + n
        if rng.random() < .3:
            P, G = change(rng, P, G, now, len(pairs) + 1)
        else:
            reports = [r.x for r in G.rows if is_report(r.x)]
            if not reports or rng.random() < .6:
                e = rng.choice(P.auth)
                x = Report(D, LANG, e.who, e.proto, e.key, rng.choice([ACC, ACC, REJ]), now, now + rng.choice([3, 40]), n)
            else:
                t = rng.choice(reports)
                e = rng.choice([a for a in P.auth if a.who == t.who] + list(G.editors) * 2)
                x = Event(address(t), "W" if rng.random() < .6 else ("S", address(rng.choice(reports))), e.who, e.key, now, n)
            if not joins(P, G, Row(now, x)):
                continue
            G = with_row(G, Row(now, x))
        if (P, G) != pairs[-1]:
            pairs.append((P, G))
    return pairs


def mistake(rng, P, G):
    lists = [list(P.auth), list(G.editors)]
    L, rows, kind = lists[rng.random() < .4], list(G.rows), rng.choice(
        ["entry lost", "row lost", "language narrower", "end earlier", "revocation lost", "start earlier", "expired replacement"])
    i = rng.randrange(len(L))
    if kind == "entry lost":
        kind = "revocation lost" if L[i].revoked is not None else kind        # with the entry goes its revocation
        del L[i]
    elif kind == "row lost" and rows:
        del rows[rng.randrange(len(rows))]
    elif kind == "language narrower":
        L[i] = L[i]._replace(tl=(3,))
    elif kind == "end earlier":
        L[i] = L[i]._replace(until=rng.randint(5, 12))
    elif kind == "revocation lost":
        L[i] = L[i]._replace(revoked=None)
    elif kind == "start earlier":
        L[i] = L[i]._replace(frm=0)
    elif kind == "expired replacement":                                       # an event that Joins refuses
        bad = [r.x for r in rows if negative(r.x)]
        over = [r.x for r in rows if is_report(r.x) and r.x.verdict == ACC and r.x.exp <= rows[-1].w]
        e = rng.choice(G.editors)
        if bad and over:
            rows.append(Row(rows[-1].w, Event(address(rng.choice(bad)), ("S", address(rng.choice(over))), e.who, e.key, 0, 99)))
    return kind, P._replace(auth=tuple(lists[0])), G._replace(editors=tuple(lists[1]), rows=tuple(rows))


def main():
    n, rng, seen, opened = int(sys.argv[1]), random.Random(int(sys.argv[2])), Counter(), Counter()
    for _ in range(n):
        pairs = lawful(rng)
        for P, G in pairs:
            seen["lawful pairs"] += 1
            seen["lawful pairs refused"] += not fits(G.rows[-1].w if G.rows else 0, P, G)
        P, G = pairs[-1]
        kind, P2, G2 = mistake(rng, P, G)
        if (P2, G2) == (P, G):
            continue
        now = G.rows[-1].w if G.rows else 5
        device = rng.choice([None] + pairs[:-1]) if len(pairs) > 1 else None
        seen["wrong revisions"] += 1
        if fits(now, P2, G2) and (device is None or continues(*device, P2, G2)):
            seen["taken"] += 1
            if not below(status(P2, G2, D, LANG, now), status(P, G, D, LANG, now)):
                opened[kind] += 1
    print(", ".join(f"{k} {seen[k]}" for k in ("lawful pairs", "lawful pairs refused", "wrong revisions", "taken")))
    print("opened by the mistake:", ", ".join(f"{k} {v}" for k, v in sorted(opened.items())))
    ok = not seen["lawful pairs refused"] and set(opened) == {"row lost", "revocation lost"}
    print("PASS, no lawful pair is refused, only a lost row or a lost revocation opens" if ok else "UNEXPECTED")
    return not ok


if __name__ == "__main__":
    sys.exit(main())
