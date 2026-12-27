"""The rules of E0B.md at cf401a7, written from its text for the second review (step B.7).

Values are named tuples. By default the hash is ideal: the digest of a core is the core itself. A report
with repid None has the right address. Nothing is taken from the scripts of the author. OVERRIDES selects
the rule for two reports of one author: "text" is the formula of E0B.md, "dates" the same without min.
"""
from collections import namedtuple

Entry = namedtuple("Entry", "who key proto tl frm until revoked")            # AuthEntry, tl None is Any
Report = namedtuple("Report", "claim tlang who proto key verdict iss exp why sig repid", defaults=(True, None))
Event = namedtuple("Event", "target act who key iss why sig", defaults=(True,))   # act: "W" or ("S", new)
Row = namedtuple("Row", "w x")
Policy = namedtuple("Policy", "pid auth")
Registry = namedtuple("Registry", "ppid editors rows")
ACC, REJ, CON = "Accept", "Reject", "Contested"
OVERRIDES = "text"

is_report = lambda x: type(x) is Report
core = lambda x: x._replace(sig=True, repid=None) if is_report(x) else x._replace(sig=True)   # the body
digest = lambda c: c
address = lambda rp: digest(core(rp)) if rp.repid is None else rp.repid
addressed = lambda rp: rp.repid is None or rp.repid == digest(core(rp))
negative = lambda x: is_report(x) and x.verdict != ACC


# ---------- Полномочия ----------
def covers(tl, lang):
    return tl is None or lang in tl


def grant(L, who, pr, k):
    return [a for a in L if (a.who, a.proto, a.key) == (who, pr, k)]


def known(L, who, pr, k, lang):
    return any(covers(a.tl, lang) for a in grant(L, who, pr, k))


def rev_k(P, G, k):
    return any(a.key == k and a.revoked is not None for a in P.auth + G.editors)


def trusted(P, G, L, who, pr, k, lang, w):
    g = grant(L, who, pr, k)
    return len(g) == 1 and covers(g[0].tl, lang) and g[0].frm <= w < g[0].until and not rev_k(P, G, k)


def known_r(P, rp, lang):
    return rp.sig and known(P.auth, rp.who, rp.proto, rp.key, lang)


def trust_r(P, G, w, rp, lang):
    return rp.sig and trusted(P, G, P.auth, rp.who, rp.proto, rp.key, lang, w)


def right(P, G, e, rp):
    return ([P.auth] if e.who == rp.who else []) + [G.editors]


def known_e(P, G, e, rp, lang):
    return e.sig and any(known(L, e.who, rp.proto, e.key, lang) for L in right(P, G, e, rp))


def trust_e(P, G, w, e, rp, lang):
    return e.sig and any(trusted(P, G, L, e.who, rp.proto, e.key, lang, w) for L in right(P, G, e, rp))


# ---------- Сила отчёта ----------
def overrides(w2, o, w, rp):
    said = min(o.iss, w2) if OVERRIDES == "text" else o.iss
    return o.who == rp.who and (w <= w2 or rp.iss <= said)


def listed(G, d):
    return [(r.w, r.x) for r in G.rows if is_report(r.x) and r.x.claim == d]


def named(G, rp):
    return [(r.w, r.x) for r in G.rows if type(r.x) is Event and r.x.target == address(rp)]


def objections(P, G, d, lang):
    return [(w, rp) for w, rp in listed(G, d) if negative(rp) and known_r(P, rp, lang)]


def acc_on(P, G, d, lang):
    against = objections(P, G, d, lang)
    return {rp for w, rp in listed(G, d) if rp.verdict == ACC and rp.tlang == lang and trust_r(P, G, w, rp, lang)
            and not any(known_e(P, G, e, rp, lang) for _, e in named(G, rp))
            and not any(overrides(w2, o, w, rp) for w2, o in against)}


def answered(P, G, rp, lang, on):
    addresses = {address(a) for a in on}
    return any(trust_e(P, G, w, e, rp, lang) and (e.act == "W" or e.act[1] in addresses) for w, e in named(G, rp))


def neg_on(P, G, d, lang):
    on = acc_on(P, G, d, lang)
    return {rp for _, rp in objections(P, G, d, lang) if not answered(P, G, rp, lang, on)}


# ---------- Статус ----------
def valid(P, G, d, lang, t):
    return {rp for rp in acc_on(P, G, d, lang) if t < rp.exp}


def branches(P, Rv, d, lang, t):
    """Every s with Status(s), each condition evaluated on its own. V is the set of the Accepts."""
    has = Rv is not None and Rv.ppid == P.pid
    neg = has and bool(neg_on(P, Rv, d, lang))
    V = frozenset(valid(P, Rv, d, lang, t)) if has else frozenset()
    return [s for s, holds in ((("review_unavailable", None), not has), (("review_negative", None), neg),
                               (("Reviewed", V), has and not neg and V), (("Unreviewed", frozenset()), has and not neg and not V)) if holds]


def status(P, Rv, d, lang, t):
    (s,) = branches(P, Rv, d, lang, t)                                       # ONE
    return s


def ends(P, Rv, d, lang, t):
    return {rp.exp for rp in valid(P, Rv, d, lang, t)} if Rv is not None and Rv.ppid == P.pid else set()


def below(s2, s):
    """FALL: s2 is not above s."""
    return s2[1] is None or s[1] is not None and (s2[0] == "Unreviewed" or s[0] == "Reviewed" and s2[1] <= s[1])


def opens(P, G, row, d, lang):
    w, x = row
    if is_report(x):
        return x.claim == d and x.verdict == ACC and x.tlang == lang and trust_r(P, G, w, x, lang)
    return any(x.target == address(rp) and trust_e(P, G, w, x, rp, lang) for _, rp in objections(P, G, d, lang))


# ---------- S7 ----------
def after(rows, b):
    return all(r.w < b for r in rows)


def s7(rows, L, L2):
    head, tail = L2[:len(L)], L2[len(L):]
    return (len(head) == len(L) and all(
        (b.who, b.key, b.proto, b.tl, b.frm) == (a.who, a.key, a.proto, a.tl, a.frm)
        and (b.until == a.until or b.until < a.until and after(rows, b.until))
        and (b.revoked == a.revoked or a.revoked is None) for a, b in zip(L, head))
        and all(after(rows, e.frm) and not grant(head, e.who, e.proto, e.key) for e in tail)
        and len({(e.who, e.proto, e.key) for e in tail}) == len(tail))


def owned(P, G):
    owner = {}
    return all(owner.setdefault(a.key, a.who) == a.who for a in P.auth + G.editors)


# ---------- S8, издатель ----------
def follows(y, x):
    return y.w <= x.w and not (type(y.x) is type(x.x) and core(y.x) == core(x.x))


def why_refused(P, G, row):
    """The first condition of Joins that fails, None if the row joins."""
    w, x = row
    if any(y.w > w for y in G.rows):
        return "moment"
    if not all(follows(y, row) for y in G.rows):
        return "same body"
    if is_report(x):
        if not addressed(x):
            return "address"
        if not trust_r(P, G, w, x, x.tlang):
            return "authority"
        if x.verdict != ACC:
            return None
        if not x.iss <= w:
            return "date after the admission"
        if not w < x.exp:
            return "expired"
        if any(negative(y.x) and y.x.claim == x.claim and overrides(y.w, y.x, w, x) for y in G.rows):
            return "own objection"
        return None
    targets = [y.x for y in G.rows if is_report(y.x) and address(y.x) == x.target]
    if not targets:
        return "unknown target"
    targets = [rp for rp in targets if trust_e(P, G, w, x, rp, rp.tlang)]
    if not targets:
        return "authority"
    if x.act == "W":
        return None
    new = [(rp, y.x) for rp in targets for y in G.rows if is_report(y.x) and address(y.x) == x.act[1] and y.x.claim == rp.claim]
    if x.act[1] == x.target or not new:
        return "new report"
    return None if any(rp1.verdict != ACC or w < rp1.exp for _, rp1 in new) else "expired"


def joins(P, G, row):
    return why_refused(P, G, row) is None


def with_row(G, row):
    return G._replace(rows=G.rows + (row,))


# ---------- S8, устройство ----------
def fits(now, P, G):
    return (G.ppid == P.pid and owned(P, G) and all(r.w <= now and r.x.sig and (not is_report(r.x) or addressed(r.x)) for r in G.rows)
            and all(follows(y, x) for j, x in enumerate(G.rows) for y in G.rows[:j]))


def continues(P, G, P2, G2):
    return G2.rows[:len(G.rows)] == G.rows and s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors)
