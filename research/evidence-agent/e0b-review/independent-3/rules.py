"""The rules of E0B.md at a4508c8, written from its text for the third review (step B.7).

The authority, the status, S7 and the events are those of ../independent-2/rules.py. New here: Authentic,
Disowned, AccOn, Formed, Refers, Joins, RowOk and Fits. By default the hash is ideal: the digest of a core is
the core itself. A report with repid None has the right address. Nothing is taken from the scripts of the
author.
"""
from collections import namedtuple

Entry = namedtuple("Entry", "who key proto tl frm until revoked")            # AuthEntry, tl None is Any
Report = namedtuple("Report", "claim tlang who proto key verdict iss exp why sig repid", defaults=(True, None))
Event = namedtuple("Event", "target act who key iss why sig", defaults=(True,))   # act: "W" or ("S", new)
Row = namedtuple("Row", "w x")
Policy = namedtuple("Policy", "pid auth")
Registry = namedtuple("Registry", "ppid editors rows")
ACC, REJ, CON = "Accept", "Reject", "Contested"

is_report = lambda x: type(x) is Report
core = lambda x: x._replace(sig=True, repid=None) if is_report(x) else x._replace(sig=True)   # the body
digest = lambda c: c
address = lambda rp: digest(core(rp)) if rp.repid is None else rp.repid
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


def authentic(P, rp):
    return rp.sig and any((a.who, a.key) == (rp.who, rp.key) for a in P.auth)


def right(P, G, e, rp):
    return ([P.auth] if e.who == rp.who else []) + [G.editors]


def known_e(P, G, e, rp, lang):
    return e.sig and any(known(L, e.who, rp.proto, e.key, lang) for L in right(P, G, e, rp))


def trust_e(P, G, w, e, rp, lang):
    return e.sig and any(trusted(P, G, L, e.who, rp.proto, e.key, lang, w) for L in right(P, G, e, rp))


# ---------- Сила отчёта ----------
def disowned(P, G, w, rp):
    return any(negative(y.x) and (y.x.claim, y.x.who) == (rp.claim, rp.who) and authentic(P, y.x)
               and (w <= y.w or rp.iss <= y.x.iss) for y in G.rows)


def listed(G, d):
    return [(r.w, r.x) for r in G.rows if is_report(r.x) and r.x.claim == d]


def named(G, rp):
    return [(r.w, r.x) for r in G.rows if type(r.x) is Event and r.x.target == address(rp)]


def objections(P, G, d, lang):
    return [(w, rp) for w, rp in listed(G, d) if negative(rp) and known_r(P, rp, lang)]


def acc_on(P, G, d, lang):
    return {rp for w, rp in listed(G, d) if rp.verdict == ACC and rp.tlang == lang and trust_r(P, G, w, rp, lang)
            and not any(known_e(P, G, e, rp, lang) for _, e in named(G, rp)) and not disowned(P, G, w, rp)}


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


def formed(w, rp):
    return (rp.repid is None or rp.repid == digest(core(rp))) and (rp.verdict != ACC or rp.iss <= w < rp.exp)


def refers(G, w, e):
    """The reports rp with Refers(w, e, rp)."""
    reports = [y.x for y in G.rows if is_report(y.x)]
    return [rp for rp in reports if address(rp) == e.target and (e.act == "W" or e.act[1] != e.target and any(
        address(q) == e.act[1] and q.claim == rp.claim and (q.verdict != ACC or w < q.exp) for q in reports))]


def why_refused(P, G, row):
    """The first condition of Joins that fails, None if the row joins."""
    w, x = row
    if not all(follows(y, row) for y in G.rows):
        return "moment or body"
    if is_report(x):
        if not formed(w, x):
            return "address" if x.repid is not None and x.repid != digest(core(x)) else "dates"
        if not trust_r(P, G, w, x, x.tlang):
            return "authority"
        return "disowned" if x.verdict == ACC and disowned(P, G, w, x) else None
    if not any(is_report(y.x) and address(y.x) == x.target for y in G.rows):
        return "unknown target"
    targets = refers(G, w, x)
    if not targets:
        return "new report"
    return None if any(trust_e(P, G, w, x, rp, rp.tlang) for rp in targets) else "authority"


def joins(P, G, row):
    return why_refused(P, G, row) is None


def with_row(G, row):
    return G._replace(rows=G.rows + (row,))


# ---------- S8, устройство ----------
def row_ok(P, G, row):
    w, x = row
    if is_report(x):
        return formed(w, x) and known_r(P, x, x.tlang)
    return any(known_e(P, G, x, rp, rp.tlang) for rp in refers(G, w, x))


def fits(now, P, G):
    return (G.ppid == P.pid and owned(P, G) and all(row_ok(P, G, r) and r.w <= now for r in G.rows)
            and all(follows(y, x) for j, x in enumerate(G.rows) for y in G.rows[:j]))


def continues(P, G, P2, G2):
    return G2.rows[:len(G.rows)] == G.rows and s7(G.rows, P.auth, P2.auth) and s7(G.rows, G.editors, G2.editors)
