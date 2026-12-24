"""The rules of E0B.md, written from its text only.

Values are plain tuples. Nothing here is taken from check_rules.py or from the Rocq files.
"""
from collections import namedtuple

ANY = None
Entry = namedtuple("Entry", "who key proto tl frm until revoked")          # AuthEntry
Report = namedtuple("Report", "repid claim who proto key verdict iss exp sig")   # sig: does sig_ok hold
Event = namedtuple("Event", "target act who key sig tag")                  # act: "W" or ("S", new)
Row = namedtuple("Row", "w x")
Policy = namedtuple("Policy", "pid auth")
Registry = namedtuple("Registry", "ppid editors rows")

ACC, REJ, CON = "Accept", "Reject", "Contested"


def covers(tl, lang):
    return tl is ANY or lang in tl


def grant(L, who, pr, k):
    return [e for e in L if e.who == who and e.proto == pr and e.key == k]


def known(L, who, pr, k, lang):
    return any(covers(e.tl, lang) for e in grant(L, who, pr, k))


def rev_k(P, G, k):
    return any(e.key == k and e.revoked is not None for e in P.auth + G.editors)


def trusted(P, G, L, who, pr, k, lang, w):
    g = grant(L, who, pr, k)
    return (len(g) == 1 and covers(g[0].tl, lang) and g[0].frm <= w < g[0].until
            and not rev_k(P, G, k))


def authorized(P, G, L, who, pr, k, w):
    """Trusted without the condition on the language, as S8 asks of the issuer."""
    g = grant(L, who, pr, k)
    return len(g) == 1 and g[0].frm <= w < g[0].until and not rev_k(P, G, k)


def known_r(P, rp, lang):
    return rp.sig and known(P.auth, rp.who, rp.proto, rp.key, lang)


def trust_r(P, G, w, rp, lang):
    return rp.sig and trusted(P, G, P.auth, rp.who, rp.proto, rp.key, lang, w)


def right(P, G, ev, rp):
    """The lists by which the author of ev may act on rp."""
    lists = []
    if ev.who == rp.who:
        lists.append(P.auth)
    lists.append(G.editors)
    return lists


def known_e(P, G, ev, rp, lang):
    return ev.sig and any(known(L, ev.who, rp.proto, ev.key, lang) for L in right(P, G, ev, rp))


def trust_e(P, G, w, ev, rp, lang):
    return ev.sig and any(trusted(P, G, L, ev.who, rp.proto, ev.key, lang, w) for L in right(P, G, ev, rp))


def listed(G, d):
    return [(r.w, r.x) for r in G.rows if isinstance(r.x, Report) and r.x.claim == d]


def events(G):
    return [(r.w, r.x) for r in G.rows if isinstance(r.x, Event)]


def objections(P, G, d, lang):
    return [(w, rp) for w, rp in listed(G, d) if rp.verdict != ACC and known_r(P, rp, lang)]


# The condition that the review proposes for AccOn instead of the one of E0B.md: the author ends the
# Accept also by an objection that they dated not earlier, whatever language the entry covers.
PROPOSED = False


def ends_own(P, w, rp, w2, o, lang):
    """The report o admitted at w2 ends the Accept rp of the same author admitted at w."""
    if o.who != rp.who or o.verdict == ACC:
        return False
    if PROPOSED:
        return o.sig and bool(grant(P.auth, o.who, o.proto, o.key)) and (w <= w2 or rp.iss <= min(o.iss, w2))
    return known_r(P, o, lang) and w <= w2


def acc_on(P, G, d, lang):
    """The set of the Accepts in force."""
    out = set()
    for w, rp in listed(G, d):
        if rp.verdict != ACC or not trust_r(P, G, w, rp, lang):
            continue
        if any(ev.target == rp.repid and known_e(P, G, ev, rp, lang) for _, ev in events(G)):
            continue
        if any(ends_own(P, w, rp, w2, o, lang) for w2, o in listed(G, d)):
            continue
        out.add(rp)
    return out


def answered(P, G, d, lang, rp, on=None):
    on = acc_on(P, G, d, lang) if on is None else on
    for w, ev in events(G):
        if ev.target != rp.repid or not trust_e(P, G, w, ev, rp, lang):
            continue
        if ev.act == "W" or any(a.repid == ev.act[1] for a in on):
            return True
    return False


def neg_on(P, G, d, lang):
    on = acc_on(P, G, d, lang)
    return {rp for _, rp in objections(P, G, d, lang) if not answered(P, G, d, lang, rp, on)}


UNAV, NEG = ("Withheld", "review_unavailable"), ("Withheld", "review_negative")


def branches(P, Rv, d, lang, t):
    """Every s for which Status(s) holds, each condition evaluated on its own."""
    has = Rv is not None and Rv.ppid == P.pid
    out = []
    if not has:
        out.append(UNAV)
    if has and neg_on(P, Rv, d, lang):
        out.append(NEG)
    valid = {rp for rp in acc_on(P, Rv, d, lang) if t < rp.exp} if has else set()
    V = tuple(sorted({(rp.proto, rp.repid) for rp in valid}))
    if has and not neg_on(P, Rv, d, lang) and V:
        out.append(("Reviewed", V))
    if has and not neg_on(P, Rv, d, lang) and not valid:
        out.append(("Unreviewed", ()))
    return out


def status(P, Rv, d, lang, t):
    s = branches(P, Rv, d, lang, t)
    assert len(s) == 1, (P, Rv, d, lang, t, s)
    return s[0]


def ends(P, Rv, d, lang, t):
    if Rv is None or Rv.ppid != P.pid:
        return []
    return sorted({rp.exp for rp in acc_on(P, Rv, d, lang) if t < rp.exp})


def decision(P, Rv, d, lang, t, vu):
    """dec_b on a translation with the end vu."""
    s = status(P, Rv, d, lang, t)
    return s if s[0] == "Withheld" else (s, min([vu] + ends(P, Rv, d, lang, t)))


def below(s2, s1):
    """FALL: s2 is not above s1."""
    if s2[0] == "Withheld":
        return True
    if s1[0] == "Withheld":
        return False
    if s2[0] == "Unreviewed":
        return True
    return s1[0] == "Reviewed" and set(s2[1]) <= set(s1[1])


# ---------- S7 ----------
def after(rows, b):
    return all(r.w < b for r in rows)


def s7(rows, L, L2):
    if len(L2) < len(L):
        return False
    head, tail = L2[:len(L)], L2[len(L):]
    for a, b in zip(L, head):
        if (a.who, a.key, a.proto, a.tl, a.frm) != (b.who, b.key, b.proto, b.tl, b.frm):
            return False
        if not (b.until == a.until or (b.until < a.until and after(rows, b.until))):
            return False
        if not (b.revoked == a.revoked or a.revoked is None):
            return False
    if any(not after(rows, e.frm) or grant(head, e.who, e.proto, e.key) for e in tail):
        return False
    triples = [(e.who, e.proto, e.key) for e in tail]
    return len(set(triples)) == len(triples)


# ---------- S8 ----------
def core(x):
    """The signed body. repid and sig are outside of it."""
    return x._replace(repid=0, sig=True) if isinstance(x, Report) else x._replace(sig=True)


def joins(P, G, row, address=None):
    """S8, the issuer: may the row join the registry. address: core -> repid."""
    w, x = row
    if any(r.w > w for r in G.rows) or not x.sig:
        return False
    if any(type(r.x) is type(x) and core(r.x) == core(x) for r in G.rows):
        return False
    if isinstance(x, Report):
        if address and x.repid != address(core(x)):
            return False
        if not authorized(P, G, P.auth, x.who, x.proto, x.key, w):
            return False
        return x.verdict != ACC or x.iss <= w < x.exp
    named = [r.x for r in G.rows if isinstance(r.x, Report) and r.x.repid == x.target]
    for rp in named:
        if not any(authorized(P, G, L, x.who, rp.proto, x.key, w) for L in right(P, G, x, rp)):
            continue
        if x.act == "W":
            return True
        new = x.act[1]
        if new != x.target and any(isinstance(r.x, Report) and r.x.repid == new and r.x.claim == rp.claim
                                   and (r.x.verdict != ACC or w < r.x.exp) for r in G.rows):
            return True
    return False


def receives(prev, P2, G2, address=None):
    """S8, the device: does it take (P2, G2) after the pair prev (None at a new installation)."""
    if G2.ppid != P2.pid or any(not r.x.sig for r in G2.rows):
        return False
    if address and any(isinstance(r.x, Report) and r.x.repid != address(core(r.x)) for r in G2.rows):
        return False
    if prev is None:
        return True
    P, G = prev
    return (G2.rows[:len(G.rows)] == G.rows and s7(G.rows, P.auth, P2.auth)
            and s7(G.rows, G.editors, G2.editors))
