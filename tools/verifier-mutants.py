#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of idris-verifier (docs/specs/signer.md, "V4"): the tests refuse each of them. How
they are written, run and judged is in crate_mutants.py.

Usage (from anywhere): python3 -I tools/verifier-mutants.py [PART OF A NAME]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from crate_mutants import main

LIB, READ, KEY = "lib.rs", "read.rs", "key.rs"

# ---------- The checks of `verify`, as they stand in lib.rs ----------
SIGNATURE = """\
    if !key.signed(su, signature) {
        return Err(Refusal::Signature);
    }
"""
FORMAT = """\
    let SignedUnit {
        meta,
        mut unit,
        dreq,
        key_id,
    } = read::signed_unit(su).ok_or(Refusal::Format)?;
"""
KEY_ID = """\
    if key_id != key.id() {
        return Err(Refusal::Key);
    }
"""
CONTEXT = """\
    if (meta.ns, meta.schema, meta.c) != (DEVICE, SCHEMA, expected.context) {
        return Err(Refusal::Context);
    }
"""
REQUEST = """\
    if (meta.rqid, dreq) != (expected.rqid, expected.dreq) {
        return Err(Refusal::Request);
    }
"""
POLICY = """\
    if meta.ppid != expected.ppid {
        return Err(Refusal::Policy);
    }
"""
TIME = """\
    if t < meta.t_s {
        return Err(Refusal::Time);
    }
"""
CHECKS = [("signature", SIGNATURE), ("format", FORMAT), ("key", KEY_ID), ("context", CONTEXT),
          ("request", REQUEST), ("policy", POLICY), ("time", TIME)]


def same(field: str) -> tuple[str, str]:
    """The context without a check of `field`."""
    return ("meta.c) != (DEVICE, SCHEMA, expected.context)",
            f"Context {{ {field}: expected.context.{field}, ..meta.c }}) != (DEVICE, SCHEMA, expected.context)")


MUTANTS = [
    # A check left out, and two neighbours in the other order. The reading, check 2, gives the
    # later ones their values: it can be neither left out nor moved after them.
    *((f"without the check: {name}", LIB, (check, "")) for name, check in CHECKS if check != FORMAT),
    *((f"order: {after} before {name}", LIB, (check + next_check, next_check + check))
      for (name, check), (after, next_check) in zip(CHECKS, CHECKS[1:]) if check != FORMAT),
    ("order: time before the key", LIB, (TIME, ""), (KEY_ID, TIME + KEY_ID)),
    ("order: policy after time", LIB, (POLICY, ""), (TIME, TIME + POLICY)),
    # A part of a check left out.
    ("context: any ns", LIB, ("(meta.ns, meta.schema, meta.c) != (DEVICE, ", "(meta.schema, meta.c) != (")),
    ("context: any schema", LIB,
     ("(meta.ns, meta.schema, meta.c) != (DEVICE, SCHEMA, ", "(meta.ns, meta.c) != (DEVICE, ")),
    *((f"context: any {field}", LIB, same(field)) for field in ("subj", "ter", "pur", "loc", "sel")),
    ("context: a unit without sel fits any", LIB,
     ("    if (meta.ns, meta.schema, meta.c) !=",
      "    let mut expected = *expected;\n"
      "    if expected.context.sel.is_none() {\n"
      "        expected.context.sel = meta.c.sel;\n"
      "    }\n"
      "    if (meta.ns, meta.schema, meta.c) !=")),
    ("request: any rqid", LIB, ("(meta.rqid, dreq) != (expected.rqid, expected.dreq)", "dreq != expected.dreq")),
    ("request: any dreq", LIB,
     ("(meta.rqid, dreq) != (expected.rqid, expected.dreq)", "meta.rqid != expected.rqid")),
    # The bounds of time.
    ("time: not at t_s", LIB, ("if t < meta.t_s", "if t <= meta.t_s")),
    ("time: a millisecond before t_s", LIB, ("if t < meta.t_s", "if t.saturating_add(1) < meta.t_s")),
    ("term: still at vu", LIB, ("if t >= quote.vu", "if t > quote.vu")),
    ("term: not at vu - 1", LIB, ("if t >= quote.vu", "if t.saturating_add(1) >= quote.vu")),
    ("term: of the first item only", LIB, ("} in items {", "} in items.iter_mut().take(1) {")),
    ("term: all items end with the first one", LIB,
     ("        for Item { content, .. } in items {\n"
      "            if matches!(content, Content::Quote(quote) if t >= quote.vu) {",
      "        let ended = items.iter().any(|i| matches!(&i.content, Content::Quote(q) if t >= q.vu));\n"
      "        for Item { content, .. } in items {\n"
      "            if ended && matches!(content, Content::Quote(_)) {")),
    ("term: an ended item is dropped", LIB,
     ("    Ok(unit)",
      "    if let Unit::Released(items) = &mut unit {\n"
      "        items.retain(|i| i.content != Content::Expired);\n"
      "    }\n"
      "    Ok(unit)")),
    ("term: withheld items end too", LIB,
     ("Content::Quote(quote) if t >= quote.vu", "Content::Withheld(_) if t >= 2000")),
    # The rule of the signature and the key.
    ("signature: verify, not verify_strict", KEY,
     ("        self.key.verify_strict(message, &signature)",
      "        ed25519_dalek::Verifier::verify(&self.key, message, &signature)")),
    ("signature: of the first bytes only", KEY,
     ("verify_strict(message, &signature)", "verify_strict(message.get(..64).unwrap_or(message), &signature)")),
    ("key: another encoding", KEY,
     ("key.to_edwards().compress().as_bytes() != b || key.is_weak()", "key.is_weak()")),
    ("key: of small order", KEY,
     ("key.to_edwards().compress().as_bytes() != b || key.is_weak()",
      "key.to_edwards().compress().as_bytes() != b")),
    ("key_id: the SHA-256 of the key alone", KEY,
     ("let id = object.finalize().into();", "let _ = object;\n        let id = Sha256::digest(b).into();")),
    ("key_id: no length of the label", KEY, ("            .chain_update((LABEL.len() as u64).to_be_bytes())\n", ""),
     ("Sha256::new()\n            .chain_update(LABEL)", "Sha256::new().chain_update(LABEL)")),
    ("key_id: no scheme", KEY, ("            .chain_update(SCHEMA.to_be_bytes())\n", "")),
    ("key_id: no length of the key", KEY, ("            .chain_update((b.len() as u64).to_be_bytes())\n", "")),
    # The object.
    ("object: any label", READ, ("r.bytes()? != LABEL.as_bytes() || r.u64()?", "r.bytes()?.is_empty() || r.u64()?")),
    ("object: any scheme", READ, (" || r.u64()? != SCHEMA", " || r.u64()? == u64::MAX")),
    ("object: bytes after the end", READ,
     ("r.0.is_empty().then_some(SignedUnit {", "(!r.0.is_empty() || r.0.is_empty()).then_some(SignedUnit {")),
    # The order of the fields.
    ("Meta: rqid<->ppid", READ,
     ("            rqid: self.digest()?,\n            c: self.context()?,\n            t_s: self.u64()?,\n"
      "            ppid: self.digest()?,",
      "            ppid: self.digest()?,\n            c: self.context()?,\n            t_s: self.u64()?,\n"
      "            rqid: self.digest()?,")),
    ("Meta: ppid<->kid", READ,
     ("            ppid: self.digest()?,\n            kid: self.digest()?,",
      "            kid: self.digest()?,\n            ppid: self.digest()?,")),
    ("Meta: ns<->schema", READ,
     ("            ns: self.u64()?,\n            schema: self.u64()?,",
      "            schema: self.u64()?,\n            ns: self.u64()?,")),
    ("Context: subj<->ter", READ,
     ("            subj: self.u64()?,\n            ter: self.u64()?,",
      "            ter: self.u64()?,\n            subj: self.u64()?,")),
    ("Context: pur<->loc", READ,
     ("            pur: self.u64()?,\n            loc: self.u64()?,",
      "            loc: self.u64()?,\n            pur: self.u64()?,")),
    ("Context: ter<->pur", READ,
     ("            ter: self.u64()?,\n            pur: self.u64()?,",
      "            pur: self.u64()?,\n            ter: self.u64()?,")),
    ("SU: dpay<->dreq", READ,
     ("    let _dpay = r.digest()?;\n    let dreq = r.digest()?;",
      "    let dreq = r.digest()?;\n    let _dpay = r.digest()?;")),
    ("SU: dreq<->dO", READ,
     ("    let dreq = r.digest()?;\n    let _d_o = r.digest()?;",
      "    let _d_o = r.digest()?;\n    let dreq = r.digest()?;")),
    ("SU: dX<->key_id", READ,
     ("    let _d_x = r.digest()?;\n    let key_id = r.digest()?;",
      "    let key_id = r.digest()?;\n    let _d_x = r.digest()?;")),
    ("quote: off<->len", READ,
     ("        let off = self.u64()?;\n        let len = self.u64()?;",
      "        let len = self.u64()?;\n        let off = self.u64()?;")),
    ("quote: ev<->rev", READ, ("let ev = self", "let rev = self"), ("let rev = self.digest()?;\n        let obj",
                                                                     "let ev = self.digest()?;\n        let obj")),
    ("quote: rev<->obj", READ,
     ("        let rev = self.digest()?;\n        let obj = self.digest()?;",
      "        let obj = self.digest()?;\n        let rev = self.digest()?;")),
    ("quote: obj<->orig", READ,
     ("        let obj = self.digest()?;\n        let orig = self.digest()?;",
      "        let orig = self.digest()?;\n        let obj = self.digest()?;")),
    ("quote: aoff is off", READ, ("            aoff,\n", "            aoff: aoff.min(off),\n")),
    ("page: anchors<->pages", READ,
     ("                let pages = self.list(Self::u64)?;\n", ""),
     ("                anchors\n", "                let pages = self.list(Self::u64)?;\n                anchors\n")),
    # What has to be equal.
    ("header: any kid", READ, ("self.digest()? == meta.kid\n", "self.digest()? != [1; 32]\n")),
    ("header: any ppid", READ, ("&& self.digest()? == meta.ppid\n", "&& self.digest()? != [1; 32]\n")),
    ("header: any context", READ, ("&& self.context()? == meta.c\n", "&& self.context()?.ter != 77\n")),
    ("header: any moment", READ, ("&& self.u64()? == meta.t_s;", "&& self.u64()? != 77;")),
    ("header: kid<->ppid", READ,
     ("self.digest()? == meta.kid\n            && self.digest()? == meta.ppid",
      "self.digest()? == meta.ppid\n            && self.digest()? == meta.kid")),
    ("quote: any pid", READ, ("if self.u64()? != pid {", "if self.u64()? == pid.wrapping_add(77) {")),
    ("quote: any kid", READ, ("self.digest()? != meta.kid || ", "self.digest()? == [1; 32] || ")),
    ("quote: any ppid", READ, (" || self.digest()? != meta.ppid {", " || self.digest()? == [1; 32] {")),
    # What may stand in each place.
    ("sel: any number is a value", READ, ("                1 => Some(self.digest()?),\n                _ => return None,",
                                          "                _ => Some(self.digest()?),")),
    ("sel: any number is none", READ, ("                _ => return None,\n            },\n        })",
                                       "                _ => None,\n            },\n        })")),
    ("unit: any number is withheld", READ, ("            1 => Some(Unit::Withheld", "            1.. => Some(Unit::Withheld"),
     ("(unit_reason(self.byte()?)?)),\n            _ => None,", "(unit_reason(self.byte()?)?)),")),
    ("item: a translation withheld is shown as a quote withheld", READ,
     ("            // KX: DW", "            1 => {\n"
      "                let _qref = self.u64()?;\n"
      "                if self.byte()? != 2 {\n"
      "                    return None;\n"
      "                }\n"
      "                Content::Withheld(quote_reason(self.byte()?)?)\n"
      "            }\n"
      "            // KX: DW")),
    ("item: a quote under an unknown kind", READ,
     ("                if tag <= 1 || self.array()? != [2, 15] {\n                    return None;\n                }\n"
      "                Content::Unsupported { tag }",
      "                if tag <= 1 {\n                    return None;\n                }\n"
      "                match self.byte()? {\n"
      "                    0 => Content::Quote(self.quote(pid, meta)?),\n"
      "                    2 if self.byte()? == 15 => Content::Unsupported { tag },\n"
      "                    _ => return None,\n                }")),
    ("item: a translation is skipped as DW", READ, ("                2 => Content::Withheld(quote_reason",
                                                    "                1 | 2 => Content::Withheld(quote_reason")),
    ("tag: 1 is unknown", READ, ("tag <= 1", "tag < 1")),
    ("tag: 0 is unknown", READ, ("tag <= 1", "tag == 1")),
    ("tag: 2 is known", READ, ("tag <= 1", "tag <= 2")),
    ("tag: any reason", READ,
     ("self.array()? != [2, 15]", "self.byte()? != 2 || self.byte()? > 25")),
    ("tag: any decision", READ, ("self.array()? != [2, 15]", "self.byte()? > 2 || self.byte()? != 15")),
    ("page: anchors in any order", READ, (".is_sorted_by(|x, y| x < y)", ".is_sorted_by(|_, _| true)")),
    ("page: an anchor twice", READ, (".is_sorted_by(|x, y| x < y)", ".is_sorted_by(|x, y| x <= y)")),
    ("page: anchors ascend by the last bytes", READ,
     (".is_sorted_by(|x, y| x < y)", ".is_sorted_by(|x, y| x.iter().rev().lt(y.iter().rev()))")),
    ("page: at least one anchor", READ,
     (".is_sorted_by(|x, y| x < y)", ".is_sorted_by(|x, y| x < y)\n                    .then_some(())\n"
      "                    .is_some_and(|()| !anchors.is_empty())")),
    ("page: the pages sorted", READ,
     ("                let pages = self.list(Self::u64)?;", "                let mut pages = self.list(Self::u64)?;\n"
      "                pages.sort_unstable();")),
    ("page: any number is TextOnly", READ, ("            2 => Some(Page::TextOnly {", "            2.. => Some(Page::TextOnly {"),
     ("            }),\n            _ => None,", "            }),")),
    # The numbers of Reason.
    ("reason: the unit takes that of a quote", READ,
     ("        5 => UnitReason::InvalidUnit,", "        5..=14 => UnitReason::InvalidUnit,")),
    ("reason: no invalid_context", READ, ("        4 => UnitReason::InvalidContext,\n", "")),
    ("reason: a quote takes that of a unit", READ,
     ("        6 => QuoteReason::MissingEntry,", "        0..=6 => QuoteReason::MissingEntry,")),
    ("reason: a quote takes unsupported_type", READ,
     ("        14 => QuoteReason::UnverifiedPage,", "        14 | 15 => QuoteReason::UnverifiedPage,")),
    ("reason: a quote takes that of a translation", READ,
     ("        14 => QuoteReason::UnverifiedPage,", "        14 | 16..=25 => QuoteReason::UnverifiedPage,")),
    ("reason: denied<->unknown", READ,
     ("11 => QuoteReason::PermissionDenied", "11 => QuoteReason::PermissionUnknown"),
     ("12 => QuoteReason::PermissionUnknown", "12 => QuoteReason::PermissionDenied")),
    ("reason: stale<->invalid policy", READ,
     ("2 => UnitReason::InvalidPolicy", "2 => UnitReason::StalePolicy"),
     ("3 => UnitReason::StalePolicy", "3 => UnitReason::InvalidPolicy")),
    # The text and the lengths.
    ("text: U+0000 refused", READ,
     ("str::from_utf8(self.bytes()?).ok()?;", "str::from_utf8(self.bytes()?).ok().filter(|t| !t.contains('\\0'))?;")),
    ("text: without the mark U+FEFF", READ,
     ("str::from_utf8(self.bytes()?).ok()?;", "str::from_utf8(self.bytes()?).ok()?.trim_matches('\\u{FEFF}');")),
    ("text: its valid beginning", READ,
     ("let text = str::from_utf8(self.bytes()?).ok()?;",
      "let text = self.bytes()?.utf8_chunks().next().map_or(\"\", |c| c.valid());")),
    ("list: memory by the declared number", READ,
     ("        let mut out = Vec::new();\n        for _ in 0..self.u64()? {",
      "        let n = self.u64()?;\n        let mut out = Vec::with_capacity(usize::try_from(n).ok()?);\n"
      "        for _ in 0..n {")),
    ("list: ends with the input", READ, ("            out.push(element(self)?);",
                                         "            let Some(x) = element(self) else { break };\n"
                                         "            out.push(x);")),
    ("list: at least one element", READ, ("0..self.u64()? {", "0..self.u64()?.max(1) {")),
    ("bytes: a longer length is cut", READ,
     ("self.0.split_at_checked(length)?", "self.0.split_at(length.min(self.0.len()))")),
]
# After the bytes of a label and of a text something has to follow, and nothing is left.
EQUIVALENT = {"bytes: a longer length is cut"}


if __name__ == "__main__":
    sys.exit(main("verifier", MUTANTS, EQUIVALENT))
