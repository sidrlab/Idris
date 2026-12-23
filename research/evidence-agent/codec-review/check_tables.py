#!/usr/bin/env python3
"""Compare CODEC.md with CheckFormat.v byte by byte.

The encoder is driven by the tables of CODEC.md: field order, kinds, constructor
numbers and labels are read from the document. Written here and not compared with
the document: the kinds of the table "Байты и область Enc", UTF-8, the frame of a
skeleton item with its tags, obj. The set fields and the listing of sk1 are compared.
Usage: check_tables.py CODEC.md OUTPUT_OF_CheckFormat
"""
import hashlib, re, sys

L, N = 32, 1
doc = open(sys.argv[1], encoding="utf-8").read()
rocq = open(sys.argv[2], encoding="utf-8").read()

def rows(title):
    part = doc.split(title, 1)[1]
    part = re.split(r"\n#{2,3} ", part, maxsplit=1)[0]
    return [[c.strip() for c in l.strip().strip("|").split("|")]
            for l in part.splitlines() if l.startswith("|") and not l.startswith("|---")]

def split_top(s, sep=","):
    out, depth, cur = [], 0, ""
    for ch in s:
        depth += (ch == "(") - (ch == ")")
        if ch == sep and depth == 0:
            out.append(cur.strip()); cur = ""
        else:
            cur += ch
    return out + ([cur.strip()] if cur.strip() else [])

RECORDS = {r[0].strip("`"): [tuple(x.strip() for x in f.split(":", 1)) for f in split_top(r[2].strip("`"))]
           for r in rows("## Реестр типов")[1:]}
SUMS = {}
for r in rows("### Номера конструкторов")[1:]:
    name, cons = r[0].strip("`").split(" ")[0], {}
    for c in split_top(r[1].strip("`")):
        num, rest = c.split(" ", 1)
        m = re.match(r"(\w+)(?:\((.*)\))?$", rest)
        args = [a.split(":", 1)[-1].strip() for a in split_top(m.group(2) or "")]
        assert int(num) == len(cons), (name, c)
        cons[m.group(1)] = (int(num), args)
    SUMS[name] = cons
LABELS = {r[0].strip("`"): r[1].strip("`") for r in rows("## Метки и адреса")
          if r[0].startswith("`idris:e0:") and "∖" in r[1] or r[1].startswith("`")}

be = lambda k, x: x.to_bytes(k, "big")
def enc(t, v):
    t = t.strip()
    if t.startswith("(") and t.endswith(")"): t = t[1:-1]
    parts = split_top(t, "×")
    if len(parts) > 1: return b"".join(enc(a, x) for a, x in zip(parts, v, strict=True))
    if t == "u64": return be(8, v)
    if t == "dig": return be(L, v)
    if t == "Bytes": return be(8, len(v)) + bytes(v)
    if t == "Text":
        b = "".join(map(chr, v)).encode("utf-8"); return be(8, len(b)) + b
    head, _, arg = t.partition(" ")
    if head in ("list", "set"):
        items = [enc(arg, x) for x in v]
        assert head == "list" or all(a < b for a, b in zip(items, items[1:])), "set order"
        return be(8, len(v)) + b"".join(items)
    if head in ("Option", "Pat"):
        num, args = SUMS[head][v[0]]
        return bytes([num]) + b"".join(enc(a.replace("T", arg) if a != "Text" else a, x)
                                       for a, x in zip(args, v[1:], strict=True))
    if t == "SItem":
        kind, pid, *f = v
        if kind == "SQ": tag, body = 0, enc("dig", f[0]) + be(8, f[1]) + be(8, f[2]) + enc("Option PageRequest", f[3])
        elif kind == "ST": tag, body = 1, be(8, f[0])
        else: tag, body = f[0], bytes(f[1])
        return be(8, tag) + be(8, pid) + enc("Bytes", body)
    if "∖" in t:
        base, drop = t.split("∖"); assert RECORDS[base][0][0] == drop
        return b"".join(enc(ty, v[f]) for f, ty in RECORDS[base][1:])
    if t in RECORDS:
        assert set(v) == {f for f, _ in RECORDS[t]}, (t, set(v) ^ {f for f, _ in RECORDS[t]})
        return b"".join(enc(ty, v[f]) for f, ty in RECORDS[t])
    if t in SUMS:
        num, args = SUMS[t][v[0]]
        return bytes([num]) + b"".join(enc(a, x) for a, x in zip(args, v[1:], strict=True))
    raise KeyError(t)
def obj(label, v):
    ds = label.encode("ascii")
    return enc("Bytes", ds) + be(8, N) + enc(LABELS[label], v)

# ---------- The probes of CheckFormat.v, by the field names of A1-r5 ----------
# Constructors are named here in the order of A1-r5 (§§1.4, 3.3, 5.1, 9.2), not read from the
# tables: a table that gives a constructor another number changes the bytes.
ORDER = {
    "Op": "citation translation derived_display external_model ocr acquisition storage index discovery "
          "remote_view export log debug cache offline redistribution",
    "Effect": "Allow Deny", "AnchorStatus": "verified candidate unavailable", "Bool": "false true",
    "Reason": "malformed_unit invalid_snapshot invalid_policy stale_policy invalid_context invalid_unit "
              "missing_entry evidence_revoked bad_span unverified_boundary context_mismatch permission_denied "
              "permission_unknown permission_revoked unverified_page unsupported_type missing_basis "
              "missing_payload missing_record ambiguous_payload ambiguous_record malformed_payload "
              "malformed_response bad_segmentation record_mismatch invalid_record"}
ORDER = {t: names.split() for t, names in ORDER.items()}
none, some = ("None",), lambda x: ("Some", x)
entry = dict(id=1, rev=2, rlen=some(3), obj=4, base=5, txt=[6, 1576], cl=[8, 1577], cr=[9, 128512], att=[12, 13, 12], orig=14)
anchor = dict(aid=1, rev=2, off=3, len=4, fac=5, page=6, label=[1633], st=("candidate",),
              basis=dict(method=8, reviewer=some(9), prov=10))
anchor2 = dict(aid=256, rev=2, off=3, len=4, fac=5, page=6, label=[], st=("unavailable",),
               basis=dict(method=8, reviewer=none, prov=10))
manifest = dict(schema=1, E=[entry], A=[anchor, anchor2])
rule = {"rid": 1, "eff": ("Deny",), "subj": ("OneOf", [2]), "obj": ("OneOf", [4, 3]), "ter": ("Any",),
        "pur": ("OneOf", []), "op": ("external_model",), "prv": ("OneOf", [6]), "basis": 7, "from": 8, "until": 9}
rule2 = {"rid": 10, "eff": ("Allow",), "subj": ("Any",), "obj": ("Any",), "ter": ("OneOf", [11]),
         "pur": ("OneOf", [12, 13]), "op": ("citation",), "prv": ("Any",), "basis": 14, "from": 15, "until": 16}
auth = {"reviewer": 1, "key": 2, "proto": 3, "tl": ("OneOf", [4, 5]), "from": 6, "until": 7, "revoked": some(8)}
policy = dict(pid=1, iss=2, Δ=3, rules=[rule, rule2], rvb=[(4, 5)], rvo=[(6, 7)], rve=[(8, 9), (10, 11)], rva=[(12, 13)], auth=[auth])
context = dict(subj=1, ter=2, pur=3, loc=4, sel=some(5))
sk = dict(uid=1, items=[("SQ", 2, 3, 4, 5, some(dict(fac=6, fb=("true",)))), ("ST", 7, 2), ("SX", 8, 99, [1, 2, 203])])
sk1 = dict(uid=1, items=[("SQ", 1, 1, 0, 1, none), ("ST", 2, 1)])
record = dict(rid=1, op=("ocr",), subj=2, obj=3, ter=4, pur=5, aoff=6, len=7, tlang=8, gl=some(9), prov=10, mver=11,
              reqd=12, resp=[13, 202], top=15, ppid=16)
seg = dict(off=1, len=2, tgt=[3, 1088])
quote = lambda pg: dict(pid=1, txt=[2, 1576], ev=4, off=5, len=6, rev=7, obj=8, orig=9, aoff=10, kid=11, ppid=12, page=pg, vu=18)
page = ("Verified", 13, [15, 14, 15], [16, 17])
trans = dict(pid=1, qref=2, rev=3, aoff=4, len=5, tlang=6, segs=[seg], st=("Unreviewed",), rid=7, prov=8, mver=9, gl=some(10), vu=11)
item = lambda k, d: dict(pid=1, κ=k, d=d)
dw = lambda w: ("DW", (w,))
unit = ("UnitOk", dict(uid=1, kid=2, ppid=3, c=context, t=4),
        [item(("KQ",), ("DQ", quote(p))) for p in (page, ("NoClaim",), ("TextOnly", 13))] +
        [item(("KT", 2), ("DT", trans)), item(("KX", 0), dw("unsupported_type"))] +
        [item(("KX", 99), dw(w)) for w in ORDER["Reason"]])
mine = {
    "sk1": enc("Sk", sk1),
    "numbers": b"".join(enc("list " + t, [(c,) for c in ORDER[t]]) for t in ("Op", "Effect", "AnchorStatus", "Bool")),
    "entry": obj("idris:e0:entry", entry), "anchor": obj("idris:e0:anchor", anchor),
    "manifest": obj("idris:e0:manifest", manifest), "policy": obj("idris:e0:policy", policy),
    "pep-record": obj("idris:e0:pep-record", record), "skeleton": obj("idris:e0:skeleton", enc("Sk", sk)),
    "raw-unit": enc("RawUnit", dict(sb=[1, 200], pay=[(3, [201]), (5, [])])),
    "tpayload": obj("idris:e0:tpayload", [(2, enc("TP", dict(proc=1, tlang=2))), (2, [203])]),
    "quote": obj("idris:e0:quote", quote(page)), "translation": obj("idris:e0:translation", trans),
    "unit": obj("idris:e0:unit", unit), "input-O": obj("idris:e0:input-O", (1, [record, record])),
    "input-H": obj("idris:e0:input-H", (1, [policy, policy])), "input-Rv": obj("idris:e0:input-Rv", (1, none)),
    "pep-source": obj("idris:e0:pep-source", (1, 2, 3, [1576, 1614])),
}
assert re.findall(r"(\w+): set ", doc) == ["E", "A", "anchors"], "set fields"
listing = re.search(r"```text\n(0{15}1 .*?)```", doc, re.S).group(1)
listing = "".join(re.match(r"\s*((?:[0-9a-f…]+ )+)", l).group(1) for l in listing.splitlines())
assert bytes.fromhex(listing.replace("…", "00" * (L - 2))) == mine["sk1"], "listing of sk1"
theirs = {k: bytes.fromhex(h) for k, h in re.findall(r"\(\"([\w-]+)\"(?:%string)?,\s*\"([0-9a-f]+)\"", rocq)}
assert set(mine) == set(theirs), set(mine) ^ set(theirs)
assert len(LABELS) == 14 and set(mine) - {"sk1", "numbers", "raw-unit"} == {l.split(":")[2] for l in LABELS}
bad = [k for k in mine if mine[k] != theirs[k]]
for k in mine:
    print(f"{'DIFF' if k in bad else 'ok  '} {k:12} {len(mine[k]):5} {hashlib.sha256(mine[k]).hexdigest()}")
print(f"{len(RECORDS)} record types, {len(SUMS)} sums, {len(LABELS)} labels, {len(mine)} vectors, {len(bad)} differences")
sys.exit(bool(bad))
