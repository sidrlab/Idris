"""The bytes of the E0b types by the tables of CODEC.md and E0B.md, typed by hand, against the vectors that
CheckBytes.v prints. The encoder of the author is not used. This is ../independent/encoder.py of the first
review with the new row of ReportCore, where tlang stands after claim, and the values of the new vectors.
Usage: encoder.py OUTPUT_OF_CheckBytes"""
import re
import sys

ELL, N = 32, 1
u64 = lambda v: v.to_bytes(8, "big")
dig = lambda v: v.to_bytes(ELL, "big")
raw = lambda v: u64(len(v)) + bytes(v)
def text(v):
    b = "".join(map(chr, v)).encode("utf-8")
    return u64(len(b)) + b
lst = lambda f: lambda v: u64(len(v)) + b"".join(map(f, v))
opt = lambda f: lambda v: b"\0" if v is None else b"\1" + f(v)
con = lambda n, *parts: bytes([n]) + b"".join(parts)
obj = lambda label, body: raw(label.encode("ascii")) + u64(N) + body

seg = lambda s: u64(s[0]) + u64(s[1]) + text(s[2])
def cc(rev, aoff, length, src, tlang, segs, prov, mver, gl):
    return dig(rev) + u64(aoff) + u64(length) + text(src) + u64(tlang) + lst(seg)(segs) + u64(prov) + u64(mver) + opt(dig)(gl)
VERDICT = {"Accept": 0, "Reject": 1, "Contested": 2}
def report_core(claim, tlang, reviewer, proto, key, verdict, iss, exp, why):
    return dig(claim) + u64(tlang) + u64(reviewer) + dig(proto) + dig(key) + con(VERDICT[verdict]) + u64(iss) + u64(exp) + dig(why)
report = lambda repid, core, sig: dig(repid) + report_core(*core) + raw(sig)
action = lambda new: con(0) if new is None else con(1, dig(new))
event_core = lambda target, new, actor, key, iss, why: dig(target) + action(new) + u64(actor) + dig(key) + u64(iss) + dig(why)
event = lambda core, sig: event_core(*core) + raw(sig)
pat = lambda f: lambda v: con(0) if v is None else con(1, lst(f)(v))
auth = lambda reviewer, key, proto, tl, frm, until, revoked: (u64(reviewer) + dig(key) + dig(proto) + pat(u64)(tl) + u64(frm)
                                                              + u64(until) + opt(u64)(revoked))
row = lambda kind, w, x: con({"R": 0, "E": 1}[kind], u64(w), report(*x) if kind == "R" else event(*x))
registry = lambda ppid, editors, rows: dig(ppid) + lst(lambda e: auth(*e))(editors) + lst(lambda r: row(*r))(rows)
def tst(v):
    if v is None:
        return con(0)
    assert v == sorted(set(v)), "V is a set in the order of the pairs"
    enc = [dig(a) + dig(b) for a, b in v]
    assert enc == sorted(enc), "C5: the order of the pairs is the order of the bytes"
    return con(1, u64(len(v)) + b"".join(enc))
def trans(pid, qref, rev, aoff, length, tlang, segs, st, rid, prov, mver, gl, vu):
    return (u64(pid) + u64(qref) + dig(rev) + u64(aoff) + u64(length) + u64(tlang) + lst(seg)(segs) + tst(st) + dig(rid)
            + u64(prov) + u64(mver) + opt(dig)(gl) + u64(vu))
def quote(pid, txt, ev, off, length, rev, ob, orig, aoff, kid, ppid, vu):         # page = NoClaim
    return (u64(pid) + text(txt) + dig(ev) + u64(off) + u64(length) + dig(rev) + dig(ob) + dig(orig) + u64(aoff) + dig(kid)
            + dig(ppid) + con(0) + u64(vu))
KQ, KT = con(0), lambda q: con(1, u64(q))
item = lambda pid, kind, d: u64(pid) + kind + d

S = (1, 2, [3, 1088])
CORE = lambda v: (1, 2, 3, 4, 5, v, 6, 7, 8)
REP = lambda v: (9, CORE(v), [10, 200])
BY = lambda new: (1, new, 2, 3, 4, 5)
REG = registry(1, [(1, 2, 3, [4], 5, 6, 7)], [("R", 2, REP("Accept")), ("R", 3, REP("Reject")), ("R", 4, REP("Contested")),
                                              ("E", 5, (BY(None), [6])), ("E", 6, (BY(7), [6]))])
T = lambda st: trans(1, 2, 3, 4, 5, 6, [S], st, 7, 8, 9, 10, 11)
V = [(1, 300), (2, 5), (2, 6)]
header = u64(1) + dig(2) + dig(3) + (u64(1) + u64(2) + u64(3) + u64(4) + b"\0") + u64(4)
items = [item(1, KQ, con(0, quote(1, [2, 1576], 4, 5, 6, 7, 8, 9, 10, 11, 12, 18))), item(2, KT(1), con(1, T(None))),
         item(3, KT(1), con(1, T(V)))] + [item(4, KT(1), con(2, con(n))) for n in range(28)]
mine = {
    "claim-t": obj("idris:e0b:claim-t", cc(1, 2, 3, [4, 1576], 5, [S], 6, 7, 8)),
    "report": obj("idris:e0b:report", report_core(*CORE("Reject"))),
    "review-event": obj("idris:e0b:review-event", event_core(*BY(7))),
    "review-note": obj("idris:e0b:review-note", text([1, 1576])),
    "review-key": obj("idris:e0b:review-key", raw([1, 200])),
    "review-registry": obj("idris:e0b:review-registry", REG),
    "input-Rv of E0a": obj("idris:e0:input-Rv", u64(N) + b"\0"),
    "input-Rv without a registry": obj("idris:e0:input-Rv", u64(N) + b"\1\0"),
    "input-Rv": obj("idris:e0:input-Rv", u64(N) + b"\1\1" + REG),
    "translation": obj("idris:e0:translation", T(V)),
    "unit": obj("idris:e0:unit", con(0, header, lst(lambda x: x)(items))),
    "refused unit": obj("idris:e0:unit", con(1, con(0))),
    "sig": raw([1, 2]) + raw([3]),
}
out = open(sys.argv[1]).read()
theirs = {name: bytes(map(int, re.findall(r"\d+", body)))
          for name, body in re.findall(r'\("([^"]+)"(?:%string)?,\s*\[([\d;\s]*)\]\)', out)}
bad = [k for k in mine.keys() | theirs.keys() if mine.get(k) != theirs.get(k)]
print(f"bytes: {len(theirs)} vectors of Rocq, {sum(map(len, theirs.values()))} bytes, differ: {bad or 'none'}")
sys.exit(bool(bad) or not theirs)
