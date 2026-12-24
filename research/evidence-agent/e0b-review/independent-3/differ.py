"""Random registries, rows and pairs: the model of rules.py against the computation of the Rocq files. This
is ../independent-2/differ.py with the new rules and with reviewers who reject their own Accept by another
protocol, language or key, which is what Authentic is for.

differ.py gen N SEED OUT.v   writes N cases of each kind for Rocq
differ.py cmp N SEED OUT     compares the output of rocq compile OUT.v with the model
Kinds: the decision (st_b, end_b) on arbitrary registries; joinsb; fitsb; continuesb, the last three on
histories by S7 and S8 with one random damage. The digest is that of the witness of NV_sat_b: the sum of
the bytes of the object modulo 256, computed here from the table of E0B.md.
"""
import random
import re
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import rules
from rules import *

LABEL = b"idris:e0b:report"
u64 = lambda v: v.to_bytes(8, "big")


def digest(c):
    """digest(idris:e0b:report, core) with one byte for a digest."""
    body = bytes([c.claim]) + u64(c.tlang) + u64(c.who) + bytes([c.proto, c.key, [ACC, REJ, CON].index(c.verdict)])
    body += u64(c.iss) + u64(c.exp) + bytes([c.why])
    return sum(u64(len(LABEL)) + LABEL + u64(1) + body) % 256


rules.digest = digest
tl = lambda rng: rng.choice([None, None, None, (2,), (2, 3), (3,), ()])


def entry(rng):
    who = rng.randint(1, 3)
    return Entry(who, rng.choice([who, who, who + 3]), rng.choice([50, 50, 50, 51]), tl(rng), rng.choice([0] * 6 + [1, 3]),
                 rng.choice([2, 4] + [9] * 8), rng.choice([None] * 14 + [0, 7]))


def report(rng, e, w):
    return Report(rng.choice([1, 1, 1, 1, 7]), rng.choice([2] * 9 + [3]), e.who, e.proto, e.key, rng.choice([ACC] * 3 + [REJ] * 2),
                  max(0, w + rng.choice([0, 0, 0, -1, -2, 1, 2])), rng.choice([0, 3, 5, 7, 9, 9, 9]), rng.randint(0, 2),
                  rng.random() < .96, None if rng.random() < .97 else rng.randint(0, 255))


def event(rng, e, reports):
    t = address(rng.choice(reports)) if rng.random() < .96 else 8
    new = address(rng.choice(reports)) if rng.random() < .95 else 9
    return Event(t, "W" if rng.random() < .5 else ("S", new), e.who, e.key, rng.randint(0, 6), rng.randint(0, 2), rng.random() < .96)


def arbitrary(rng):
    """No S7 and no S8: two entries with one triple, unknown targets, rows out of order all occur."""
    auth, editors = [entry(rng) for _ in range(rng.randint(1, 4))], [entry(rng) for _ in range(rng.randint(0, 3))]
    if rng.random() < .15:
        auth.append(rng.choice(auth)._replace(until=rng.choice([3, 9])))
    rows, reports = [], []
    if rng.random() < .3:                                                    # the same person by another entry
        mine = Entry(1, 1, 50, None, 0, 9, None)
        other_ = Entry(1, rng.choice([1, 4]), rng.choice([50, 51]), rng.choice([(3,), ()]), 0, 9, rng.choice([None, None, 0]))
        auth += [mine, other_]
        w, i = rng.randint(1, 4), rng.randint(1, 4)
        for e, v in ((mine, ACC), (other_, REJ)):
            x = Report(1, rng.choice([2, 2, 3]), 1, e.proto, e.key, v, max(0, i + rng.choice([-1, 0, 0, 1])), 9, 0, rng.random() < .95)
            reports.append(x)
            rows.append(Row(max(0, w + rng.choice([-1, 0, 0, 1])), x))
    for _ in range(rng.randint(0 if rows else 1, 7 - len(rows))):
        w = rng.randint(0, 5)
        if not reports or rng.random() < .55:
            x = report(rng, rng.choice(auth) if rng.random() < .94 else entry(rng), w)
            reports.append(x)
        else:
            t = rng.choice(reports)
            pool = editors if rng.random() < .7 else [a for a in auth if a.who == t.who]
            x = event(rng, rng.choice(pool) if pool else entry(rng), reports)
        rows.append(Row(w, x))
    return Policy(1, tuple(auth)), Registry(rng.choice([1] * 19 + [2]), tuple(editors), tuple(rows))


def lawful(rng):
    """The pairs of one history by S7 and S8."""
    fresh = lambda e: e._replace(until=9 if e.until < 9 else e.until, revoked=None, frm=0)
    auth, editors = [], []
    for L, n in ((auth, 3), (editors, 2)):
        for _ in range(n):
            e = fresh(entry(rng))
            if not grant(L, e.who, e.proto, e.key) and owned(Policy(1, tuple(auth + [e])), Registry(1, tuple(editors), ())):
                L.append(e)
    P, G, w, pairs = Policy(1, tuple(auth)), Registry(1, tuple(editors), ()), 0, []
    pairs.append((P, G))
    for _ in range(rng.randint(2, 10)):
        w += rng.choice([0, 0, 1])
        if rng.random() < .75:
            reports = [r.x for r in G.rows if is_report(r.x)]
            x = report(rng, rng.choice(auth), w) if not reports or rng.random() < .6 else event(rng, rng.choice(auth + editors * 3), reports)
            if not joins(P, G, Row(w, x)):
                continue
            G = with_row(G, Row(w, x))
        else:
            P, G = damage_lists(rng, P, G, w, len(pairs) + 1)
            if not (s7(pairs[-1][1].rows, pairs[-1][0].auth, P.auth) and s7(pairs[-1][1].rows, pairs[-1][1].editors, G.editors) and owned(P, G)):
                P, G = pairs[-1]
                continue
        pairs.append((P, G))
    return pairs


def damage_lists(rng, P, G, w, pid):
    lists = [list(P.auth), list(G.editors)]
    L = lists[rng.random() < .4] or lists[0]
    i, kind = rng.randrange(len(L)), rng.randrange(8)
    if kind == 0:
        L[i] = L[i]._replace(revoked=rng.choice([0, w, 50, None]))
    elif kind == 1:
        L[i] = L[i]._replace(until=max(0, L[i].until + rng.choice([-9, -5, -4, -3, -2, -1, 1])))
    elif kind == 2:
        L.append(L[i]._replace(key=40 + pid, frm=w + rng.choice([0, 1]), until=9, revoked=None))
    elif kind == 3:
        L.append(L[i]._replace(frm=w + 1))
    elif kind == 4:
        L[i] = L[i]._replace(tl=tl(rng))
    elif kind == 5:
        del L[i]
    elif kind == 6:
        L.append(L[i]._replace(who=L[i].who % 3 + 1, proto=52, frm=w + 1))
    else:
        L[i] = L[i]._replace(**rng.choice([dict(frm=L[i].frm + 1), dict(proto=51), dict(who=L[i].who + 1)]))
    return Policy(pid, tuple(lists[0])), G._replace(ppid=pid, editors=tuple(lists[1]))


def damage_rows(rng, G):
    rows = list(G.rows)
    if not rows:
        return G
    i, kind = rng.randrange(len(rows)), rng.randrange(6)
    x = rows[i].x
    if kind == 0:
        del rows[i]
    elif kind == 1:
        rows.append(rows[i]._replace(w=rows[-1].w))
    elif kind == 2:
        rows[i] = rows[i]._replace(w=max(0, rows[i].w + rng.choice([-2, -1, 1, 2])))
    elif kind == 3:
        rows[i] = rows[i]._replace(x=x._replace(sig=False))
    elif kind == 4 and is_report(x):
        rows[i] = rows[i]._replace(x=x._replace(repid=rng.randint(0, 255)))
    else:
        rows[i] = rows[i]._replace(x=x._replace(why=x.why + 1))
    return G._replace(rows=tuple(rows))


def cases(n, seed):
    rng = random.Random(seed)
    status_ = []
    for _ in range(n):
        P, G = arbitrary(rng)
        status_.append((P, None if rng.random() < .02 else G, 1, rng.choice([2, 2, 2, 3]), rng.randint(0, 9), rng.randint(1, 12)))
    join, fit, cont = [], [], []
    for _ in range(n):
        pairs = lawful(rng)
        P, G = rng.choice(pairs)
        w = (G.rows[-1].w if G.rows else 0) + rng.choice([0, 0, 1, 1, 2, -1])
        reports = [r.x for r in G.rows if is_report(r.x)]
        if G.rows and rng.random() < .06:
            x = rng.choice(G.rows).x
        elif not reports or rng.random() < .5:
            x = report(rng, rng.choice(P.auth), max(w, 0))
        else:
            x = event(rng, rng.choice(P.auth + G.editors * 3), reports)
        join.append((P, G, Row(max(w, 0), x)))
        i, j = sorted((rng.randrange(len(pairs)), rng.randrange(len(pairs))))
        (P1, G1), (P2, G2) = pairs[i], pairs[j]
        if rng.random() < .45:
            G2 = damage_rows(rng, G2)
        if rng.random() < .45:
            P2, G2 = damage_lists(rng, P2, G2, G2.rows[-1].w if G2.rows else 0, P2.pid + 1)
        if rng.random() < .05:
            G2 = G2._replace(ppid=77)
        fit.append((max(0, max([0] + [r.w for r in G2.rows]) + rng.choice([0, 0, 0, -1, 1])), P2, G2))
        cont.append((P1, G1, P2, G2) if rng.random() < .85 else (P2, G2, P1, G1))
    return status_, join, fit, cont


# ---------- Rocq ----------
opt = lambda x: "None" if x is None else f"(Some {x})"
seq = lambda items: "[" + "; ".join(items) + "]"
boolean = lambda b: "true" if b else "false"
def v_entry(a):
    pat = "Any" if a.tl is None else "(OneOf " + seq(f"mkId {x}" for x in a.tl) + ")"
    return f"ae {a.who} {a.key} {a.proto} {pat} {a.frm} {a.until} {opt(a.revoked)}"
def v_row(r):
    x = r.x
    if is_report(x):
        return f"(rr {r.w} {address(x)} {x.claim} {x.tlang} {x.who} {x.proto} {x.key} {x.verdict} {x.iss} {x.exp} {x.why} {boolean(x.sig)})"
    act = "Withdraw" if x.act == "W" else f"(Supersede (mkId {x.act[1]}))"
    return f"(re {r.w} {x.target} {act} {x.who} {x.key} {x.iss} {x.why} {boolean(x.sig)})"
v_pol = lambda P: f"(po {P.pid} {seq(map(v_entry, P.auth))})"
v_reg = lambda G: f"(mkRegistry (mkId {G.ppid}) {seq(map(v_entry, G.editors))} {seq(map(v_row, G.rows))})"

HEAD = """(* Generated by differ.py. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg W2Types CodecSpec NonVacuityA E0bReview E0bGate E0bCodec
  CheckForce CheckStatus CheckGate CheckWitness CheckRefusals.
Import ListNotations.
Definition ae who k pr tl f u r := mkAuthEntry (mkId who) (mkId k) (mkId pr) tl f u r.
Definition sg (b : bool) : Bytes := if b then [byte 1] else [].
Definition rr w id cl lg who pr k v i x y s := RowR w (mkReport (mkId id)
  (mkReportCore (mkId cl) (mkId lg) (mkId who) (mkId pr) (mkId k) v i x (mkId y)) (sg s)).
Definition re w tg a who k i y s := RowE w (mkEvent (mkEventCore (mkId tg) a (mkId who) (mkId k) i (mkId y)) (sg s)).
Definition pr1 : ReviewParams := mkReviewParams (fun cc => mkId (cc_aoff cc))
  (fun _ _ s => match s with [x] => byte_nat x =? 1 | _ => false end).
Definition po pid auth := mkPolicy (mkId pid) 0 9 [] [] [] [] [] auth.
Definition run pi rv d lang t cap : list nat :=
  let cc := mkCC (mkId 1) d 1 [1] (mkId lang) [] (mkId 1) (mkId 1) None in
  match st_b pr1 pi rv cc t with
  | Withheld review_unavailable => [0] | Withheld review_negative => [1]
  | Admitted_as Unreviewed_b => [2; end_b pr1 pi rv cc t cap]
  | Admitted_as (Reviewed V) => 3 :: end_b pr1 pi rv cc t cap ::
      flat_map (fun x => [id_nat (fst x); id_nat (snd x)]) V end.
Definition yn (b : bool) : list nat := if b then [1] else [0].
Definition jo pi g x := yn (joinsb scheme0 sum_hash 1 pr1 pi g x).
Definition fi now pi g := yn (fitsb scheme0 sum_hash 1 pr1 now pi g).
Definition co pi g pi' g' := yn (continuesb pi g pi' g').
"""


def expected(c):
    P, Rv, d, lang, t, cap = c
    name, V = status(P, Rv, d, lang, t)
    if V is None:
        return [["review_unavailable", "review_negative"].index(name)]
    vu = min([cap] + list(ends(P, Rv, d, lang, t)))
    return [2, vu] if not V else [3, vu] + [n for pair in sorted({(rp.proto, address(rp)) for rp in V}) for n in pair]


def main():
    mode, n, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    st, join, fit, cont = cases(n, seed)
    want = [expected(c) for c in st] + [[int(joins(*c))] for c in join] + [[int(fits(*c))] for c in fit] + [[int(continues(*c))] for c in cont]
    if mode == "gen":
        text = [f"run {v_pol(P)} {'None' if G is None else '(Some ' + v_reg(G) + ')'} {d} {lang} {t} {cap}" for P, G, d, lang, t, cap in st]
        text += [f"jo {v_pol(P)} {v_reg(G)} {v_row(r)}" for P, G, r in join]
        text += [f"fi {now} {v_pol(P)} {v_reg(G)}" for now, P, G in fit]
        text += [f"co {v_pol(P)} {v_reg(G)} {v_pol(P2)} {v_reg(G2)}" for P, G, P2, G2 in cont]
        with open(out, "w") as f:
            f.write(HEAD)
            for i in range(0, len(text), 100):
                f.write("Eval vm_compute in " + seq("\n  " + one for one in text[i:i + 100]) + ".\n")
        kinds = Counter(("unavailable", "negative", "Unreviewed", "Reviewed")[w[0]] for w in want[:n])
        yes = [sum(w[0] for w in want[k * n:(k + 1) * n]) for k in (1, 2, 3)]
        print(f"{n} cases of each kind: decisions {dict(kinds)}; rows taken {yes[0]}, pairs that fit {yes[1]}, that continue {yes[2]}")
        return 0
    got = []
    for block in re.findall(r"=\s*(\[.*?\])\s*:\s*list \(list nat\)", open(out).read(), re.S):
        got += [list(map(int, re.findall(r"\d+", one))) for one in re.findall(r"\[([^\[\]]*)\]", block)]
    bad = [i for i, (a, b) in enumerate(zip(got, want)) if a != b]
    print(f"differential: {len(got)} of {4 * n} cases computed by Rocq, differ: {len(bad)}")
    for i in bad[:5]:
        print(("decision", "joins", "fits", "continues")[i // n], (st + join + fit + cont)[i], "model", want[i], "rocq", got[i])
    return bool(bad) or len(got) != 4 * n


sys.exit(main())
