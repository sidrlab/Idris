#!/usr/bin/env python3
"""Independent W11 definitions review: the tables of CODEC.md as Rocq statements.

Reads the registry, the constructor numbers and the labels from the text of
CODEC.md (argv[1]) and prints a Rocq file. Every row becomes statements about
CodecSpec for ALL values: the bytes of enc and the conditions of Enc, field by
field in the order of the document. The order of the names is compared with the
accessors of the records in the .v files of argv[2] (positions alone would not
see an exchange of two fields of one kind). Kinds are the K-library of IndependentW11.v,
not the combinators of CodecSpec. Names of Rocq constructors are the only
information that is not taken from the document.
"""
import re
import sys

text = open(sys.argv[1], encoding="utf-8").read()


def table(title):
    """Rows (lists of cells) of the first table after the heading."""
    part = text[text.index(title):]
    rows, started = [], False
    for line in part.splitlines()[1:]:
        if line.startswith("|"):
            started = True
            rows.append([c.strip() for c in line.strip().strip("|").split("|")])
        elif started:
            break
    return rows[2:]


def split_top(s, sep=","):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "(":
            depth += 1
        if ch in ")":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


SOURCES = "".join(open(f"{sys.argv[2]}/{f}.v", encoding="utf-8").read()
                  for f in ("Types", "PolicyTypes", "W2Types"))
# Accessor -> name of the document, where it is not a prefix with "_".
ACCESSOR = {"eid": "id", "erev": "rev", "eobj": "obj", "arev": "rev", "aoff": "off", "alen": "len",
            "ast": "st", "entries": "E", "anchors": "A", "policy_id": "pid", "ttl": "Δ",
            "requested_fac": "fac", "fallback": "fb", "rec_id": "rid", "item_kind": "κ", "item_dec": "d"}
PREFIX = ("rule_", "auth_", "c_", "sk_", "tp_", "rec_", "seg_", "q_", "tr_", "item_", "h_")


def accessors(rocq):
    body = re.search(r"Record %s := \w+ \{(.*?)\}\." % rocq, SOURCES, re.S)[1]
    out = []
    for f in body.split(";"):
        for name in f.split(":")[0].split():
            short = next((name[len(p):] for p in PREFIX if name.startswith(p)), name)
            out.append(ACCESSOR.get(name, short))
    return out
FMT = {  # name of the document -> format of CodecSpec
    "Entry": "fEntry s", "Basis": "fBasis s", "Anchor": "fAnchor s",
    "Manifest": "fManifest s", "Rule": "fRule s", "AuthEntry": "fAuthEntry s",
    "Policy": "fPolicy s", "Context": "fContext s", "RawUnit": "fRawUnit",
    "PageRequest": "fPageRequest s", "Sk": "fSk s", "TP": "fTP s",
    "Record": "fRecord s", "Seg": "fSeg", "QuoteOut": "fQuoteOut s",
    "TransOut": "fTransOut s", "Item": "fItem s", "Header": "fHeader s",
    "Bool": "fBool", "AnchorStatus": "fAnchorStatus", "Effect": "fEffect",
    "Op": "fOp", "PageSt": "fPageSt s", "TSt": "fTSt", "Kind": "fKind",
    "Decision": "fDecision s", "Unit": "fUnit s", "Reason": "fReason",
    "SItem": "fSItem s", "Empty": "fEmpty",
}


def kind(k, setlt=None):
    k = k.strip()
    if k.startswith("(") and k.endswith(")"):
        return kind(k[1:-1], setlt)
    parts = split_top(k, "×")
    if len(parts) > 1:
        out = kind(parts[-1])
        for p in reversed(parts[:-1]):
            out = f"(kpair {kind(p)} {out})"
        return out
    m = re.fullmatch(r"(Option|Pat|list|set) (.+)", k)
    if m:
        inner = kind(m[2])
        if m[1] == "set":
            if m[2] in ("Entry", "Anchor"):
                return f"(kset (fun x y => lexless (fst {inner} x) (fst {inner} y)) {inner})"
            return f"(kset (fun x y => num x < num y) {inner})"
        return {"Option": f"(kopt {inner})", "Pat": f"(kpat {inner})",
                "list": f"(klist {inner})"}[m[1]]
    if k == "u64":
        return "(knum 8)"
    if k == "dig":
        return "(knum (hash_bytes s))"
    if k in ("Text", "Bytes"):
        return "k" + k
    return f"(kof ({FMT[k]}))"


def statement(name, fmt, value, kinds, prefix="", binders=None):
    xs = [f"x{i}" for i in range(len(kinds))]
    enc = " ++ ".join([prefix] * bool(prefix) + [f"fst {k} {x}" for k, x in zip(kinds, xs)]) or "[]"
    area = " /\\ ".join(f"snd {k} {x}" for k, x in zip(kinds, xs)) or "True"
    val = value(xs)
    bind = f"forall (s : Scheme) {' '.join(xs)}, " if xs else "forall (s : Scheme), "
    print(f"Example {name}_bytes : {bind}enc ({fmt}) ({val}) =\n  {enc}.\nProof. reflexivity. Qed.")
    print(f"Example {name}_area : {bind}Enc ({fmt}) ({val}) <->\n  ({area}).\nProof. reflexivity. Qed.")
    print(f"Print Assumptions {name}_bytes.\nPrint Assumptions {name}_area.")


MK = {"AnchorBasis": "mkBasis", "RequestContext": "mkContext", "QuoteOut": "mkQuote",
      "TransOut": "mkTrans"}
print("""(* Generated from CODEC.md by tables_to_rocq.py; not stored in the repository. *)
From Stdlib Require Import List Arith String.
From Idris Require Import Types PolicyTypes W2Types TextSpec CodecSpec IndependentW11.
Import ListNotations.
Local Open Scope list_scope. Local Open Scope nat_scope.""")

records, counts = {}, {"fields": 0, "constructors": 0, "labels": 0}
for typ, definition, fields in table("## Реестр типов"):
    typ = typ.strip("`")
    rocq = re.search(r"`(?:Types|PolicyTypes|W2Types)\.(\w+)`", definition)[1]
    kinds = [kind(f.split(":", 1)[1]) for f in split_top(fields.strip("`"))]
    names = [f.split(":", 1)[0].strip() for f in split_top(fields.strip("`"))]
    if names != accessors(rocq):
        sys.exit(f"field names of {typ}: {names} != {accessors(rocq)}")
    records[typ] = (rocq, kinds)
    counts["fields"] += len(kinds)
    mk = MK.get(rocq, "mk" + rocq)
    statement(f"row_{typ}", FMT[typ], lambda xs: " ".join([mk] + xs), kinds)

CTOR = {"Allow": "AllowRule", "Deny": "DenyRule"}
for typ, ctors in table("### Номера конструкторов"):
    typ = typ.strip("`")
    for row in split_top(ctors.strip("`")):
        num, rest = row.split(" ", 1)
        m = re.fullmatch(r"(\w+)(?:\((.*)\))?", rest)
        args = [a.split(":", 1)[-1] for a in split_top(m[2])] if m[2] else []
        counts["constructors"] += 1
        if typ in ("Option T", "Pat T"):
            f = "fOption" if typ == "Option T" else "fPat"
            c = m[1]
            arg = {"None": "", "Any": "", "Some": " x", "OneOf": " x"}[c]
            inner = {"Some": "enc F x", "OneOf": "fst (klist (kof F)) x"}.get(c)
            area = {"Some": "Enc F x", "OneOf": "snd (klist (kof F)) x"}.get(c, "True")
            assert args == {"None": [], "Any": [], "Some": ["T"], "OneOf": ["list T"]}[c]
            b = " x" if arg else ""
            rhs = f"byte {num} :: " + (inner or "[]")
            val = f"@{c} A" + arg if c in ("None", "Any") else f"{c}{arg}"
            print(f"Example sum_{f}_{c} : forall A (F : Format A){b},\n"
                  f"  enc ({f} F) ({val}) = {rhs} /\\ (Enc ({f} F) ({val}) <-> {area}).\n"
                  f"Proof. split; reflexivity. Qed.\nPrint Assumptions sum_{f}_{c}.")
            continue
        c = CTOR.get(m[1], m[1])
        ks = [kind(a) for a in args]
        statement(f"sum_{typ}_{c}", FMT[typ], lambda xs: " ".join([c] + xs), ks, prefix=f"[byte {num}]")

LAB = {"entry": "LEntry", "anchor": "LAnchor", "manifest": "LManifest", "policy": "LPolicy",
       "pep-record": "LPepRecord", "skeleton": "LSkeleton", "tpayload": "LTPayload",
       "quote": "LQuote", "translation": "LTranslation", "unit": "LUnit",
       "input-O": "LInputO", "input-H": "LInputH", "input-Rv": "LInputRv",
       "pep-source": "LPepSource"}
used = []
for label, typ, _ in table("## Метки и адреса"):
    label, typ = label.strip("`"), typ.strip("`")
    used.append(label)
    counts["labels"] += 1
    m = LAB[label.removeprefix("idris:e0:")]
    if "∖" in typ:
        ks = records[typ.split("∖")[0]][1][1:]
    else:
        ks = [kind(p) for p in split_top(typ, "×")]
    xs = [f"x{i}" for i in range(len(ks))]
    val = "(" * 0 + ", (".join(xs) + ")" * (len(xs) - 1)
    code = "[" + "; ".join(f"byte {ord(ch)}" for ch in label) + "]"
    head = f"be 8 {len(label)} ++ {code} ++ be 8 n"
    print(f"Example obj_{m} : forall s n {' '.join(xs)}, obj s n {m} ({val}) =\n  ({head}) ++ "
          + " ++ ".join(f"fst {k} {x}" for k, x in zip(ks, xs)) + ".\nProof. reflexivity. Qed.")
    print(f"Example obj_{m}_area : forall s {' '.join(xs)}, Enc (label_fmt s {m}) ({val}) <->\n  ("
          + " /\\ ".join(f"snd {k} {x}" for k, x in zip(ks, xs)) + ").\nProof. reflexivity. Qed.")
    print(f"Print Assumptions obj_{m}.\nPrint Assumptions obj_{m}_area.")
part = text[text.index("Заняты и не могут"):]
reserved = re.findall(r"`(idris:e0b?:[\w-]+)`", part[:part.index("Новая метка")])
strs = "; ".join(f'"{x}"' for x in reserved)
print(f"Example reserved_doc : reserved_labels = [{strs}]%string.\nProof. reflexivity. Qed.")
print("Print Assumptions reserved_doc.")
allb = "; ".join(f'"{x}"' for x in used + reserved)
print(f"Example all_labels : NoDup [{allb}]%string.\n"
      "Proof. repeat constructor; simpl; intuition discriminate. Qed.\nPrint Assumptions all_labels.")
print(f"(* {counts}, reserved {len(reserved)} *)")
