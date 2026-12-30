# SPDX-License-Identifier: MPL-2.0
"""The values of bytes.txt, encoded from the tables of CODEC.md, and bytes.txt itself.

The encoder is that of check_tables.py: it reads the order of the fields, the kinds,
the numbers of the constructors and the labels from the document. The types of
docs/specs/signer.md are added to these tables, and the objects of the three labels that
docs/specs/codec.md adds are written out by hand. The values are those of values.v,
under the same names; the bytes of both have to agree.
The values "limit-*" are here alone: nat of Rocq cannot hold numbers near 2^64.

The fields of a value differ from each other, so that no two of them can be
exchanged unnoticed.
Usage: values.py CODEC.md check_tables.py OUTPUT_OF_values.v > bytes.txt
"""
import hashlib, os, sys

codec, tables, model = sys.argv[1:]

# The part of check_tables.py above its own probes; the script takes its input from argv.
source = open(tables, encoding="utf-8").read()
encoder, marker, _ = source.partition("# ---------- The probes of CheckFormat.v")
assert marker, "check_tables.py has another form"
sys.argv = [tables, codec, os.devnull]
exec(compile(encoder, tables, "exec"))  # defines enc and obj

none, some, any_, one_of = ("None",), lambda x: ("Some", x), ("Any",), lambda *l: ("OneOf", list(l))
reasons = """malformed_unit invalid_snapshot invalid_policy stale_policy invalid_context invalid_unit
    missing_entry evidence_revoked bad_span unverified_boundary context_mismatch permission_denied
    permission_unknown permission_revoked unverified_page unsupported_type missing_basis missing_payload
    missing_record ambiguous_payload ambiguous_record malformed_payload malformed_response
    bad_segmentation record_mismatch invalid_record""".split()
operations = """citation translation derived_display external_model ocr acquisition storage index discovery
    remote_view export log debug cache offline redistribution""".split()

# ---------- Entries, Anchors, the manifest ----------
def entry(id, rev, rlen, obj, base, txt, cl, cr, att, orig):
    return dict(id=id, rev=rev, rlen=rlen, obj=obj, base=base, txt=txt, cl=cl, cr=cr, att=att, orig=orig)
def anchor(aid, rev, off, len, fac, page, label, st, method, reviewer, prov):
    return dict(aid=aid, rev=rev, off=off, len=len, fac=fac, page=page, label=label, st=(st,),
                basis=dict(method=method, reviewer=reviewer, prov=prov))
def manifest(E, A):
    return dict(schema=1, E=E, A=A)
entry_1 = entry(1, 2, some(3), 4, 5, [65, 1576, 2325, 128512], [66, 1577], [65279, 67], [12, 13, 12], 14)
entry_empty = entry(256, 2, none, 4, 0, [], [], [], [], 14)
entry_again = entry(1, 3, none, 4, 5, [65], [], [], [], 14)
anchor_1 = anchor(1, 2, 3, 4, 5, 6, [1633, 7], "candidate", 8, some(9), 10)
anchor_verified = anchor(2, 2, 3, 4, 5, 6, [49], "verified", 8, none, 10)
anchor_unavailable = anchor(256, 2, 3, 4, 5, 6, [], "unavailable", 8, some(9), 10)

# ---------- The policy ----------
def rule(rid, eff, subj, obj, ter, pur, op, prv, basis, start, until):
    return {"rid": rid, "eff": (eff,), "subj": subj, "obj": obj, "ter": ter, "pur": pur, "op": (op,),
            "prv": prv, "basis": basis, "from": start, "until": until}
def auth(reviewer, key, proto, tl, start, until, revoked):
    return {"reviewer": reviewer, "key": key, "proto": proto, "tl": tl, "from": start, "until": until,
            "revoked": revoked}
def policy(iss, delta, rules=(), rvb=(), rvo=(), rve=(), rva=(), auth=()):
    return dict(pid=1, iss=iss, Δ=delta, rules=rules, rvb=rvb, rvo=rvo, rve=rve, rva=rva, auth=auth)
policy_1 = policy(
    2, 3,
    rules=[rule(1, "Deny", one_of(2), one_of(4, 3), any_, one_of(), "external_model", one_of(6), 7, 8, 9),
           rule(10, "Allow", any_, any_, one_of(11), one_of(12, 13), "citation", any_, 14, 15, 16)],
    rvb=[(4, 5)], rvo=[(6, 7)], rve=[(8, 9), (10, 11)], rva=[(12, 13)],
    auth=[auth(14, 15, 16, one_of(17, 18), 19, 20, some(21)), auth(22, 23, 24, any_, 25, 26, none)])
policy_operations = policy(2, 3, rules=[rule(i, "Allow", any_, any_, any_, any_, op, any_, 20, 21, 22)
                                        for i, op in enumerate(operations)])

# ---------- The skeleton ----------
page = lambda fac, fallback: some(dict(fac=fac, fb=("true" if fallback else "false",)))
skeleton = dict(uid=1, items=[("SQ", 2, 3, 4, 5, page(6, True)), ("SQ", 7, 8, 9, 10, page(11, False)),
                              ("SQ", 12, 13, 14, 15, none), ("SX", 16, 99, [1, 2, 203]), ("SX", 17, 2, [])])
# sk₁ of A1-r5 §13.5: a quote and its translation.
skeleton_translation = dict(uid=1, items=[("SQ", 1, 1, 0, 1, none), ("ST", 2, 1)])

# ---------- The unit ----------
def quote(page):
    return dict(pid=31, txt=[65, 1576], ev=32, off=33, len=34, rev=35, obj=36, orig=37, aoff=38, kid=39,
                ppid=40, page=page, vu=41)
def item(pid, kind, decision):
    return dict(pid=pid, κ=kind, d=decision)
def header(sel):
    return dict(uid=1, kid=2, ppid=3, c=dict(subj=4, ter=5, pur=6, loc=7, sel=sel), t=9)
withheld = lambda reason: ("DW", (reason,))
decisions = [(("KQ",), ("DQ", quote(p))) for p in
             (("Verified", 42, [44, 43, 44], [45, 46, 256]), ("NoClaim",), ("TextOnly", 42))]
decisions += [(("KQ",), withheld(w)) for w in reasons[6:15]]
decisions += [(("KX", tag), withheld("unsupported_type")) for tag in (99, 0)]
unit = ("UnitOk", header(some(8)), [item(11 + i, k, d) for i, (k, d) in enumerate(decisions)])

# ---------- Limits: numbers near 2^64, digests of 32 different bytes ----------
u = lambda k: 2**64 - 1 - k
d = lambda first: int.from_bytes(bytes(range(first, first + 32)), "big")
# The first and the last scalar of each width of UTF-8, those around the surrogates, U+FEFF.
edges = [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFEFF, 0xFFFF, 0x10000, 0x10FFFF]
limit_entry = entry(d(0x10), d(0x20), some(u(0)), d(0x30), u(1), edges, [0x10FFFF], [0], [u(2), u(3)], d(0x40))
limit_anchor = anchor(d(0x10), d(0x20), u(0), u(1), d(0x30), u(2), edges, "verified", u(3), some(u(4)), d(0x40))
# Addresses whose order is decided by the first byte, against the order of the last one.
low, high = int("00" + "ff" * 31, 16), int("01" + "00" * 31, 16)
limit_manifest = manifest([{**limit_entry, "id": low}, {**limit_entry, "id": high}],
                          [{**limit_anchor, "aid": low}, {**limit_anchor, "aid": high}])
limit_policy = policy(
    u(0), u(1),
    rules=[rule(u(2), "Deny", one_of(u(3), u(4)), one_of(d(0x10), d(0x20)), one_of(u(5)), one_of(u(6)),
                "redistribution", one_of(u(7)), u(8), u(9), u(10))],
    rvb=[(u(11), u(12))], rvo=[(d(0x30), u(13))], rve=[(d(0x40), u(14))], rva=[(d(0x50), u(15))],
    auth=[auth(u(16), d(0x60), d(0x70), one_of(u(17)), u(18), u(19), some(u(20)))])
limit_skeleton = dict(uid=u(0), items=[("SQ", u(1), d(0x10), u(2), u(3), page(d(0x20), True)),
                                       ("SX", u(4), u(5), [0, 255])])
limit_quote = dict(pid=u(8), txt=edges, ev=d(0x40), off=u(9), len=u(10), rev=d(0x50), obj=d(0x60), orig=d(0x70),
                   aoff=u(11), kid=d(0x80), ppid=d(0x90), vu=u(12),
                   page=("Verified", d(0xA0), [u(13), u(14)], [low, high]))
limit_unit = ("UnitOk",
              dict(uid=u(0), kid=d(0x10), ppid=d(0x20), t=u(5),
                   c=dict(subj=u(1), ter=u(2), pur=u(3), loc=u(4), sel=some(d(0x30)))),
              [item(u(6), ("KQ",), ("DQ", limit_quote)), item(u(7), ("KX", u(15)), withheld("unsupported_type"))])

# ---------- The labels of docs/specs/codec.md, written by hand ----------
# obj(m, v): the length of the label, the label, the number of the scheme, the value.
def by_hand(*parts):
    return bytes.fromhex("".join(parts))
ORIGIN = "000000000000000f" "69647269733a65303a6f726967696e" "0000000000000001"  # idris:e0:origin
CONTENT = "0000000000000010" "69647269733a65303a636f6e74656e74" "0000000000000001"  # idris:e0:content
TEXT_REVISION = ("0000000000000016" "69647269733a65303a" "746578742d7265766973696f6e"
                 "0000000000000001")  # idris:e0:text-revision
SOURCE = "00" * 31 + "02"
CORE = "0000000000000005" "302e302e31"  # 0.0.1
T = "0000000000000003"
EDGES = ("000000000000001d" "00" "7f" "c280" "dfbf" "e0a080" "ed9fbf" "ee8080" "efbbbf" "efbfbf" "f0908080"
         "f48fbfbf")
hand = {
    # kind, method and for an acquisition the number of the run, core and t; source
    "origin-text_revision": by_hand(ORIGIN, "00", "00", SOURCE),
    "origin-facsimile_revision": by_hand(ORIGIN, "01", "01" "0000000000000005", CORE, T, SOURCE),
    "origin-anchor": by_hand(ORIGIN, "02", "00", SOURCE),
    "origin-entry": by_hand(ORIGIN, "03", "01" "0000000000000004", CORE, T, SOURCE),
    "content": by_hand(CONTENT, "0000000000000002" "01c8"),
    "content-empty": by_hand(CONTENT, "0000000000000000"),
    "limit-origin": by_hand(ORIGIN, "03", "01" "ffffffffffffffff", EDGES, "fffffffffffffffe",
                            bytes(range(0x10, 0x30)).hex()),
    # The digital object, the text taken from it
    "text-revision": by_hand(TEXT_REVISION, SOURCE, "000000000000000a" "41" "d8a8" "e0a495" "f09f9880"),
    "limit-text-revision": by_hand(TEXT_REVISION, bytes(range(0x10, 0x30)).hex(), EDGES),
}
# The model does not have these two; their numbers, digests and texts are kinds of the tables.
assert hand["limit-origin"] == b"".join([
    enc("Bytes", b"idris:e0:origin"), enc("u64", 1), bytes([3, 1]), enc("u64", u(0)), enc("Text", edges),
    enc("u64", u(1)), enc("dig", d(0x10))]), "limit-origin by hand and by the kinds of the tables differ"
assert hand["limit-text-revision"] == b"".join([
    enc("Bytes", b"idris:e0:text-revision"), enc("u64", 1), enc("dig", d(0x10)), enc("Text", edges)]), \
    "limit-text-revision by hand and by the kinds of the tables differ"

# ---------- The labels of docs/specs/signer.md, "Типы и байты" ----------
def fields(row):
    return [tuple(x.strip() for x in f.split(":", 1)) for f in split_top(row)]
SUMS["Route"] = {"quote": (0, [])}
RECORDS["Meta"] = fields("ns: u64, schema: u64, rqid: dig, c: Context, t_s: u64, ppid: dig, kid: dig")
RECORDS["ReqAPI"] = fields("ns: u64, schema: u64, route: Route, rqid: dig, c: Context, "
                           "rev: dig, aoff: u64, len: u64, preq: Option PageRequest")
RECORDS["SU"] = fields("meta: Meta, unit: Unit, dsk: dig, dpay: dig, dreq: dig, "
                       "dO: dig, dH: dig, dRv: dig, dX: dig, key_id: dig")
signer_labels = {"idris:e0:release-key": "Bytes", "idris:e0:request": "ReqAPI",
                 "idris:e0:signed-unit": "SU", "idris:e0:input-X": "u64 × list X"}
assert not signer_labels.keys() & LABELS.keys(), "CODEC.md has a type for a label of signer.md"
LABELS.update(signer_labels)

def context(subj, ter, pur, loc, sel):
    return dict(subj=subj, ter=ter, pur=pur, loc=loc, sel=sel)
def request(rqid, c, rev, aoff, len, preq):
    return dict(ns=0, schema=1, route=("quote",), rqid=rqid, c=c, rev=rev, aoff=aoff, len=len, preq=preq)
def signed(meta, unit, **digests):
    return dict(meta=dict(ns=0, schema=1, **meta), unit=unit, **digests)
request_page = request(51, context(52, 53, 54, 55, some(56)), 57, 58, 59, page(60, True))
request_no_page = request(51, context(52, 53, 54, 55, none), 57, 58, 59, none)
def signed_small(unit, sel):
    return signed(dict(rqid=61, c=context(62, 63, 64, 65, sel), t_s=67, ppid=68, kid=69), unit,
                  dsk=70, dpay=71, dreq=72, dO=73, dH=74, dRv=75, dX=76, key_id=77)
limit_request = request(d(0x10), context(u(0), u(1), u(2), u(3), some(d(0x20))), d(0x30), u(4), u(5),
                        page(d(0x40), True))
limit_signed = signed(dict(rqid=d(0x10), c=context(u(0), u(1), u(2), u(3), some(d(0x20))), t_s=u(4),
                           ppid=d(0x30), kid=d(0x40)), limit_unit,
                      dsk=d(0x50), dpay=d(0x60), dreq=d(0x70), dO=d(0x80), dH=d(0x90), dRv=d(0xA0),
                      dX=d(0xB0), key_id=d(0xC0))

# ---------- The lines ----------
objects = {
    "entry": obj("idris:e0:entry", entry_1),
    "entry-empty": obj("idris:e0:entry", entry_empty),
    "anchor": obj("idris:e0:anchor", anchor_1),
    "anchor-verified": obj("idris:e0:anchor", anchor_verified),
    "anchor-unavailable": obj("idris:e0:anchor", anchor_unavailable),
    "manifest": obj("idris:e0:manifest", manifest([entry_1, entry_again, entry_empty],
                                                  [anchor_1, anchor_verified, anchor_unavailable])),
    "manifest-empty": obj("idris:e0:manifest", manifest([], [])),
    "policy": obj("idris:e0:policy", policy_1),
    "policy-empty": obj("idris:e0:policy", policy(2, 3)),
    "policy-operations": obj("idris:e0:policy", policy_operations),
    "skeleton-object": obj("idris:e0:skeleton", enc("Sk", skeleton)),
    "skeleton-object-any": obj("idris:e0:skeleton", bytes([1, 200])),
    "unit": obj("idris:e0:unit", unit),
    "unit-empty": obj("idris:e0:unit", ("UnitOk", header(none), [])),
    **{f"unit-{w}": obj("idris:e0:unit", ("UnitW", (w,))) for w in reasons[:6] if w != "invalid_context"},
    "limit-entry": obj("idris:e0:entry", limit_entry),
    "limit-anchor": obj("idris:e0:anchor", limit_anchor),
    "limit-manifest": obj("idris:e0:manifest", limit_manifest),
    "limit-policy": obj("idris:e0:policy", limit_policy),
    "limit-unit": obj("idris:e0:unit", limit_unit),
    **hand,
    "release-key": obj("idris:e0:release-key", range(0x10, 0x30)),
    "request": obj("idris:e0:request", request_page),
    "request-no-page": obj("idris:e0:request", request_no_page),
    "signed-unit": obj("idris:e0:signed-unit", signed_small(unit, some(66))),
    "signed-unit-withheld": obj("idris:e0:signed-unit", signed_small(("UnitW", ("stale_policy",)), none)),
    "limit-request": obj("idris:e0:request", limit_request),
    "limit-signed-unit": obj("idris:e0:signed-unit", limit_signed),
    # The inputs of a unit without translations.
    "tpayload-empty": obj("idris:e0:tpayload", []),
    "input-O-empty": obj("idris:e0:input-O", (1, [])),
    "input-H-empty": obj("idris:e0:input-H", (1, [])),
    "input-Rv-none": obj("idris:e0:input-Rv", (1, none)),
    "input-X-empty": obj("idris:e0:input-X", (1, [])),
}
encodings = {
    "skeleton": enc("Sk", skeleton),
    "skeleton-empty": enc("Sk", dict(uid=1, items=[])),
    "skeleton-translation": enc("Sk", skeleton_translation),
    "limit-skeleton": enc("Sk", limit_skeleton),
    **{f"reason-{w}": enc("Reason", (w,)) for w in reasons},
}
mine = {**objects, **encodings}

theirs = dict(line.split(" ") for line in open(model, encoding="utf-8").read().splitlines())
shared = {name for name in mine if not name.startswith("limit-")}
if shared != set(theirs):
    sys.exit(f"only in one of values.py and values.v: {sorted(shared ^ set(theirs))}")
different = [name for name in mine if name in shared and mine[name].hex() != theirs[name]]
if different:
    sys.exit(f"values.py and values.v give other bytes for: {', '.join(different)}")

print("""\
# Generated by generate.sh; do not edit. The bytes of the scheme 1 that the codec and
# the verifier have to agree with; the values are in values.v and values.py.
# <name> <address> <bytes>: an object obj(m, v) of CODEC.md and its SHA-256
# <name> - <bytes>: the encoding enc(v) alone, of a skeleton or of a reason""")
for name in sorted(mine):
    address = hashlib.sha256(mine[name]).hexdigest() if name in objects else "-"
    print(name, address, mine[name].hex())
print(f"{len(shared)} strings agree with the model, {len(mine) - len(shared)} are of the tables alone",
      file=sys.stderr)
