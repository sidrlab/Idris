# SPDX-License-Identifier: Apache-2.0
"""signed.txt: the signed units that the check V4 is tested on.

The bytes come from the encoder of check_tables.py, which reads the tables of CODEC.md; the
types of docs/specs/signer.md, "Типы и байты", are added to them here. The signatures are
of the Python library `cryptography` (50.0.0), not of the one that the product uses. What
docs/specs/signer-examples.md says of these units is checked below.

Usage, from the root of the repository:
  python3 crates/verifier/tests/units/units.py > crates/verifier/tests/units/signed.txt
"""
import hashlib, os, sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

codec = "research/evidence-agent/CODEC.md"
tables = "research/evidence-agent/codec-review/check_tables.py"
encoder, marker, _ = open(tables, encoding="utf-8").read().partition("# ---------- The probes of CheckFormat.v")
assert marker, "check_tables.py has another form"
sys.argv = [tables, codec, os.devnull]
exec(compile(encoder, tables, "exec"))  # defines enc and obj

def fields(row):
    return [tuple(x.strip() for x in f.split(":", 1)) for f in split_top(row)]
SUMS["Route"] = {"quote": (0, [])}
RECORDS["Meta"] = fields("ns: u64, schema: u64, rqid: dig, c: Context, t_s: u64, ppid: dig, kid: dig")
RECORDS["ReqAPI"] = fields("ns: u64, schema: u64, route: Route, rqid: dig, c: Context, "
                           "rev: dig, aoff: u64, len: u64, preq: Option PageRequest")
RECORDS["SU"] = fields("meta: Meta, unit: Unit, dsk: dig, dpay: dig, dreq: dig, "
                       "dO: dig, dH: dig, dRv: dig, dX: dig, key_id: dig")
LABELS.update({"idris:e0:release-key": "Bytes", "idris:e0:request": "ReqAPI",
               "idris:e0:signed-unit": "SU", "idris:e0:input-X": "u64 × list X"})
none, some = ("None",), lambda x: ("Some", x)
def digest(label, value):
    return int.from_bytes(hashlib.sha256(obj(label, value)).digest(), "big")

# ---------- The values of the examples ----------
# The secret keys of the first two vectors of RFC 8032, section 7.1; they are public.
KEYS = [Ed25519PrivateKey.from_private_bytes(bytes.fromhex(seed)) for seed in (
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
    "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")]
KEY_ID = [digest("idris:e0:release-key", k.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)) for k in KEYS]
entry = dict(id=0, rev=2, rlen=some(3), obj=4, base=0, txt=[ord(c) for c in "قلم"], cl=[], cr=[], att=[], orig=5)
entry["id"] = digest("idris:e0:entry", entry)
kid = digest("idris:e0:manifest", dict(schema=1, E=[entry], A=[]))
dsk = digest("idris:e0:skeleton", enc("Sk", dict(uid=1, items=[("SQ", 1, entry["id"], 0, 3, none)])))
constant = dict(dpay=digest("idris:e0:tpayload", []), dO=digest("idris:e0:input-O", (1, [])),
                dH=digest("idris:e0:input-H", (1, [])), dRv=digest("idris:e0:input-Rv", (1, none)),
                dX=digest("idris:e0:input-X", (1, [])))
rus = 0x727573

def context(key):
    return dict(subj=KEY_ID[key] >> 192, ter=0, pur=0, loc=rus, sel=some(2))
def dreq(key, rqid, len=3):
    return digest("idris:e0:request", dict(ns=0, schema=1, route=("quote",), rqid=rqid, c=context(key), rev=2,
                                           aoff=0, len=len, preq=none))
def quote(pid, **other):
    return dict(dict(pid=pid, txt=entry["txt"], ev=entry["id"], off=0, len=3, rev=2, obj=4, orig=5, aoff=0,
                     kid=kid, ppid=9, page=("NoClaim",), vu=2000), **other)
def item(pid, kind, decision):
    return dict(pid=pid, κ=kind, d=decision)
def released(*items, key=0, t=1000):
    return ("UnitOk", dict(uid=1, kid=kid, ppid=9, c=context(key), t=t), list(items))
withheld = lambda reason: ("DW", (reason,))

def signed(unit, key=0, rqid=7, t=1000, key_id=None, ns=0, schema=1, by=None):
    meta = dict(ns=ns, schema=schema, rqid=rqid, c=context(key), t_s=t, ppid=9, kid=kid)
    su = obj("idris:e0:signed-unit", dict(meta=meta, unit=unit, dsk=dsk, dreq=dreq(key, rqid), **constant,
                                          key_id=KEY_ID[key if key_id is None else key_id]))
    return su, KEYS[key if by is None else by].sign(su)

# ---------- The units ----------
word = item(1, ("KQ",), ("DQ", quote(1)))
translation = item(2, ("KT", 1), ("DT", dict(pid=2, qref=1, rev=2, aoff=0, len=3, tlang=rus, st=("Unreviewed",),
                                             segs=[dict(off=0, len=3, tgt=[ord(c) for c in "перо"])], rid=21,
                                             prov=22, mver=23, gl=none, vu=2000)))
units = {
    "quote": signed(released(word)),
    "quote-by-another-key": signed(released(word), by=1),
    "quote-with-another-key-id": signed(released(word), key_id=1),
    "quote-again": signed(released(word, key=1, t=1500), key=1, rqid=8, t=1500),
    "quote-stale-policy": signed(released(item(1, ("KQ",), withheld("stale_policy")))),
    # Two refusals at once: the translation and the key_id.
    "translation-with-another-key-id": signed(released(word, translation), key_id=1),
    "stale-policy": signed(("UnitW", ("stale_policy",))),
    "another-ns": signed(released(word), ns=1),
    "another-schema": signed(released(word), schema=2),
    # Every kind of an item and of a page. No two fields of a quote are equal.
    "items": signed(released(
        word,
        item(31, ("KQ",), ("DQ", quote(31, txt=[65, 1576, 128512], ev=32, off=33, len=34, rev=35, obj=36, orig=37,
                                       aoff=38, vu=3000, page=("Verified", 42, [44, 43, 44], [45, 46, 256])))),
        item(41, ("KQ",), ("DQ", quote(41, vu=2001, page=("TextOnly", 42)))),
        item(51, ("KQ",), withheld("permission_denied")),
        item(61, ("KX", 99), withheld("unsupported_type")))),
}
def check(name, length, address, signature):
    su, sig = units[name]
    got = len(su), hashlib.sha256(su).hexdigest()[:8], sig.hex()[:8]
    assert got == (length, address, signature), (name, got)
check("quote", 888, "9e87d1ee", "b96f4280")
check("stale-policy", 479, "a351297d", "80369bdf")
check("quote-again", 888, "ac1b49ce", "31dd6a86")

digests = {"ev": entry["id"], "dreq": dreq(0, 7), "dreq-of-length-2": dreq(0, 7, len=2), "dreq-again": dreq(1, 8)}
print("""\
# Generated by units.py; do not edit.
# <name> <the object of a signed unit> <signature>
# <name> <digest> -""")
for name, (su, sig) in units.items():
    print(name, su.hex(), sig.hex())
for name, d in digests.items():
    print(name, f"{d:064x}", "-")
