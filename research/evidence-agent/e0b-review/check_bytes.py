#!/usr/bin/env python3
"""Compare the tables of E0B.md with CheckBytes.v byte by byte.

The encoder is the one of codec-review/check_tables.py, driven by the tables of CODEC.md; the tables
of E0B.md are added to it: records, constructor numbers and labels. Written here and not read from
the document: the values, the fields of sig, the names of the constructors.
Usage: check_bytes.py CODEC.md E0B.md OUTPUT_OF_CheckBytes
"""
import re, sys
from pathlib import Path

codec, doc, out = sys.argv[1:]
source = (Path(__file__).resolve().parent.parent / "codec-review/check_tables.py").read_text(encoding="utf-8")
encoder, probes = source.split("# ---------- The probes of CheckFormat.v")
sys.argv[1:] = [codec, out]
c = {"__name__": "encoder"}
exec(compile(encoder, "check_tables.py", "exec"), c)
enc, obj, split_top = c["enc"], c["obj"], c["split_top"]
doc, out = (Path(name).read_text(encoding="utf-8") for name in (doc, out))

def rows(title):
    part = re.split(r"\n#{2,3} ", doc.split(f"\n### {title}\n", 1)[1], maxsplit=1)[0]
    table = [[x.strip().replace("`", "") for x in line.strip("| ").split("|")]
             for line in part.splitlines() if line.startswith("|") and not line.startswith("|---")]
    return table[1:]
records = {name: [tuple(x.strip() for x in f.split(":", 1)) for f in split_top(fields)]
           for name, fields in rows("Типы")}
assert not records.keys() & c["RECORDS"].keys(), "a record of CODEC.md is given again"
c["RECORDS"].update(records)
for name, constructors in rows("Номера конструкторов"):
    total = c["SUMS"].setdefault(name, {})
    for text in split_top(constructors):
        number, con, args = re.fullmatch(r"(\d+) (\w+)(?:\((.*)\))?", text).groups()
        assert int(number) == len(total) and con not in total, (name, text)
        total[con] = int(number), [a.split(":", 1)[-1].strip() for a in split_top(args or "")]
labels = {row[0]: row[1] for title in ("Адреса и подписи", "Метки") for row in rows(title)}
changed = labels.keys() & c["LABELS"].keys()
c["LABELS"].update(labels)

none, some = ("None",), lambda x: ("Some", x)
seg = dict(off=1, len=2, tgt=[3, 1088])
cc = dict(rev=1, aoff=2, len=3, src=[4, 1576], tlang=5, segs=[seg], prov=6, mver=7, gl=some(8))
core = lambda v: dict(claim=1, tlang=2, reviewer=3, proto=4, key=5, verdict=(v,), iss=6, exp=7, why=8)
report = lambda v: dict(repid=9, core=core(v), sig=[10, 200])
by_event = lambda a: dict(target=1, act=a, actor=2, key=3, iss=4, why=5)
event = lambda a: dict(core=by_event(a), sig=[6])
withdraw, supersede = ("Withdraw",), ("Supersede", 7)
editor = {"reviewer": 1, "key": 2, "proto": 3, "tl": ("OneOf", [4]), "from": 5, "until": 6, "revoked": some(7)}
registry = dict(ppid=1, editors=[editor], rows=[
    ("RowR", 2, report("Accept")), ("RowR", 3, report("Reject")), ("RowR", 4, report("Contested")),
    ("RowE", 5, event(withdraw)), ("RowE", 6, event(supersede))])
trans = lambda st: dict(pid=1, qref=2, rev=3, aoff=4, len=5, tlang=6, segs=[seg], st=st, rid=7, prov=8,
                        mver=9, gl=some(10), vu=11)
reviewed = ("Reviewed", [(1, 300), (2, 5), (2, 6)])
quote = dict(pid=1, txt=[2, 1576], ev=4, off=5, len=6, rev=7, obj=8, orig=9, aoff=10, kid=11, ppid=12,
             page=("NoClaim",), vu=18)
item = lambda pid, k, d: dict(pid=pid, κ=k, d=d)
# The old reasons in the order of A1-r5 §9.2, as check_tables.py lists them.
reasons = re.search(r'"Reason": ((?:"[^"]*"\s*)+)', probes).group(1).replace('"', "").split()
reasons += ["review_unavailable", "review_negative"]
unit = ("UnitOk", dict(uid=1, kid=2, ppid=3, c=dict(subj=1, ter=2, pur=3, loc=4, sel=none), t=4),
        [item(1, ("KQ",), ("DQ", quote)), item(2, ("KT", 1), ("DT", trans(("Unreviewed",)))),
         item(3, ("KT", 1), ("DT", trans(reviewed)))] + [item(4, ("KT", 1), ("DW", (w,))) for w in reasons])
mine = {
    "claim-t": obj("idris:e0b:claim-t", cc), "report": obj("idris:e0b:report", core("Reject")),
    "review-event": obj("idris:e0b:review-event", by_event(supersede)),
    "review-note": obj("idris:e0b:review-note", [1, 1576]), "review-key": obj("idris:e0b:review-key", [1, 200]),
    "review-registry": obj("idris:e0b:review-registry", registry),
    "input-Rv of E0a": obj("idris:e0:input-Rv", (1, none)),
    "input-Rv without a registry": obj("idris:e0:input-Rv", (1, some(none))),
    "input-Rv": obj("idris:e0:input-Rv", (1, some(some(registry)))),
    "translation": obj("idris:e0:translation", trans(reviewed)), "unit": obj("idris:e0:unit", unit),
    "refused unit": obj("idris:e0:unit", ("UnitW", ("malformed_unit",))),
    "sig": enc("Bytes", [1, 2]) + enc("Bytes", [3]),
}
theirs = {name: bytes(map(int, re.findall(r"\d+", numbers)))
          for name, numbers in re.findall(r'\("([^"]+)"(?:%string)?,\s*\[([\d;\s]*)\]\)', out)}
assert mine.keys() == theirs.keys(), mine.keys() ^ theirs.keys()
assert len(reasons) == len(c["SUMS"]["Reason"]) and changed == {"idris:e0:input-Rv"}
assert {l.split(":")[2] for l in labels} <= mine.keys(), "a label without a value"
bad = [name for name in mine if mine[name] != theirs[name]]
print(f"bytes: {len(records)} record types, {len(labels)} labels, {len(mine)} values, differ: {bad or 'none'}")
sys.exit(bool(bad))
