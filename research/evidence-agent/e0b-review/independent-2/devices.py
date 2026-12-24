"""Revisions with one mistake of the issuer and the devices that are offered them.

The issuer's own history follows S7 and S8. One released revision differs from the true state in one place:
an entry or a row is lost, an entry is changed, a revocation is forgotten. A device has taken an earlier
lawful revision, or none (a new installation). It takes the wrong one if Fits and Continues of E0B.md hold.
  opens   the device takes it and its decision is above the decision for the true state
  caught  of these, the revision has a row whose author is unknown for the language of its report, or an
          event on a report that is not there. By ACT no lawful pair has such a row, so a device may refuse it.
Usage: devices.py N SEED
"""
import random
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import search
from rules import *
from search import D, LANG, change, world


def rows_act(P, G):
    """The first half of ACT: every author is known for the language that the report names."""
    reports = {address(r.x): r.x for r in G.rows if is_report(r.x)}
    return all(known_r(P, r.x, r.x.tlang) if is_report(r.x) else r.x.target in reports and
               known_e(P, G, r.x, reports[r.x.target], reports[r.x.target].tlang) for r in G.rows)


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
                x = Report(D, LANG, e.who, e.proto, e.key, rng.choice([ACC, ACC, REJ]), now, now + 40, n)
            else:
                t = rng.choice(reports)
                e = rng.choice([a for a in P.auth if a.who == t.who] + list(G.editors) * 2)
                x = Event(address(t), "W" if rng.random() < .7 else ("S", address(rng.choice(reports))), e.who, e.key, now, n)
            if not joins(P, G, Row(now, x)):
                continue
            G = with_row(G, Row(now, x))
        if (P, G) != pairs[-1]:
            pairs.append((P, G))
    return pairs


def mistake(rng, P, G):
    lists = [list(P.auth), list(G.editors)]
    which = rng.random() < .4
    L, rows, kind = lists[which], list(G.rows), rng.choice(["entry lost", "row lost", "language narrower", "end earlier", "revocation forgotten", "start earlier"])
    i = rng.randrange(len(L))
    if kind == "entry lost":
        del L[i]
    elif kind == "row lost":
        if not rows:
            return kind, P, G
        del rows[rng.randrange(len(rows))]
    elif kind == "language narrower":
        L[i] = L[i]._replace(tl=(3,))
    elif kind == "end earlier":
        L[i] = L[i]._replace(until=rng.randint(5, 12))
    elif kind == "revocation forgotten":
        L[i] = L[i]._replace(revoked=None)
    else:
        L[i] = L[i]._replace(frm=0)
    return kind, P._replace(auth=tuple(lists[0])), G._replace(editors=tuple(lists[1]), rows=tuple(rows))


def main():
    n, rng, seen = int(sys.argv[1]), random.Random(int(sys.argv[2])), Counter()
    for _ in range(n):
        pairs = lawful(rng)
        assert all(rows_act(P, G) for P, G in pairs), "ACT"
        P, G = pairs[-1]
        kind, P2, G2 = mistake(rng, P, G)
        if (P2, G2) == (P, G):
            continue
        now = G.rows[-1].w if G.rows else 5
        worse = not below(status(P2, G2, D, LANG, now), status(P, G, D, LANG, now))
        device = rng.choice([None] + pairs[:-1]) if len(pairs) > 1 else None
        old = "new installation" if device is None else "device behind"
        seen[old, "offered"] += 1
        if fits(now, P2, G2) and (device is None or continues(*device, P2, G2)):
            seen[old, "takes it"] += 1
            if worse:
                seen[old, "opens"] += 1
                seen["opens: " + kind] += 1
                seen[old, "caught"] += not rows_act(P2, G2)
                seen["caught: " + kind] += not rows_act(P2, G2)
    for old in ("new installation", "device behind"):
        print(f"{old}:", ", ".join(f"{k} {seen[old, k]}" for k in ("offered", "takes it", "opens", "caught")))
    kinds = sorted(k[7:] for k in seen if isinstance(k, str) and k.startswith("opens"))
    print("opened by the mistake:", ", ".join(f"{k} {seen['opens: ' + k]} (caught {seen['caught: ' + k]})" for k in kinds))
    ok = seen["device behind", "opens"] and seen["opens: entry lost"] == seen["caught: entry lost"]
    print("PASS, a lost entry opens translations on devices that are behind, ACT would have shown it" if ok else "UNEXPECTED")
    return not ok


if __name__ == "__main__":
    sys.exit(main())
