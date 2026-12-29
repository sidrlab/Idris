#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of idris-codec (docs/specs/codec.md): the tests refuse each of them.

Usage (from anywhere): python3 -I tools/codec-mutants.py [PART OF A NAME]
  With an argument only the mutants with this text in their names.

A mutant is a name, a file of crates/codec/src and replacements in it, each of a text
that stands there exactly once. The script copies the crates it needs from the
working folder, uncommitted changes included, into a temporary folder and runs the
tests of the crate there on every mutant, WORKERS at a time. The working folder is
not touched. Each copy builds in a folder of its own: in a common CARGO_TARGET_DIR
the copies run the binaries of each other, and every mutant looks refused.

When the code changes, a mutant may not find its text: this is a failure too, and
the mutant is to be written anew, not dropped. Mutants made by an operator, as those
of cargo-mutants, are not here.
Exit code 0 only if the unchanged code passes, every mutant compiles and is refused,
and those in EQUIVALENT, which answer as the code does, are not.
"""
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Queue

ROOT = Path(__file__).resolve().parent.parent
CRATES = ["crates/core", "crates/evidence-core", "crates/codec"]
# Read by the tests of the crate.
OTHER = ["research/evidence-agent/CODEC.md", "Cargo.lock", "rust-toolchain.toml"]
WORKERS = 4
# A mutant that reserves memory by a declared length has to fail, not to fill the machine.
MEMORY = 8 << 30
SECONDS = 300

KINDS, TYPES, OBJECT, SKELETON, LIB = "kinds.rs", "types.rs", "object.rs", "skeleton.rs", "lib.rs"
MUTANTS = [
    # Writing.
    ("Entry: rev<->obj", TYPES,
     ("rev, rlen, obj, base, txt, cl, cr, att, orig", "obj, rlen, rev, base, txt, cl, cr, att, orig")),
    ("Entry: cl<->cr", TYPES,
     ("rev, rlen, obj, base, txt, cl, cr, att, orig", "rev, rlen, obj, base, txt, cr, cl, att, orig")),
    ("Entry: txt<->cl", TYPES,
     ("rev, rlen, obj, base, txt, cl, cr, att, orig", "rev, rlen, obj, base, cl, txt, cr, att, orig")),
    ("Anchor: off<->len", TYPES,
     ("rev, off, len, fac, page, label, st, basis", "rev, len, off, fac, page, label, st, basis")),
    ("Anchor: rev<->fac", TYPES,
     ("rev, off, len, fac, page, label, st, basis", "fac, off, len, rev, page, label, st, basis")),
    ("Policy: iss<->delta", TYPES, ("iss, delta, rules", "delta, iss, rules")),
    ("Policy: rvb..: rve<->rva", TYPES, ("rvb, rvo, rve, rva, auth", "rvb, rvo, rva, rve, auth")),
    ("Policy: rvo<->rve", TYPES, ("rvb, rvo, rve, rva, auth", "rvb, rve, rvo, rva, auth")),
    ("Rule: ter<->pur", TYPES, ("subj, obj, ter, pur, op", "subj, obj, pur, ter, op")),
    ("Rule: from<->until", TYPES, ("basis, from, until }", "basis, until, from }")),
    ("Rule: rid<->basis", TYPES,
     ("{ rid, eff, subj, obj, ter, pur, op, prv, basis,",
      "{ basis, eff, subj, obj, ter, pur, op, prv, rid,")),
    ("Auth: key<->proto", TYPES, ("reviewer, key, proto, tl", "reviewer, proto, key, tl")),
    ("Auth: from<->until", TYPES, ("tl, from, until, revoked", "tl, until, from, revoked")),
    ("Header: kid<->ppid", TYPES, ("{ uid, kid, ppid, c, at }", "{ uid, ppid, kid, c, at }")),
    ("Context: subj<->ter", TYPES, ("{ subj, ter, pur, loc, sel }", "{ ter, subj, pur, loc, sel }")),
    ("Context: pur<->loc", TYPES, ("{ subj, ter, pur, loc, sel }", "{ subj, ter, loc, pur, sel }")),
    ("QuoteOut: off<->len", TYPES,
     ("txt, ev, off, len, rev, obj, orig", "txt, ev, len, off, rev, obj, orig")),
    ("QuoteOut: rev<->obj", TYPES, ("ev, off, len, rev, obj, orig", "ev, off, len, obj, rev, orig")),
    ("QuoteOut: kid<->ppid", TYPES, ("aoff, kid, ppid, page", "aoff, ppid, kid, page")),
    ("QuoteOut: page<->vu", TYPES, ("ppid, page, vu }", "ppid, vu, page }")),
    ("Origin: kind<->method", TYPES,
     ("{ kind, method, source, core, t }", "{ method, kind, source, core, t }")),
    # What is signed.
    ("issuer: ns<->schema", TYPES,
     ("    0u64.put(out);\n    SCHEMA.put(out);", "    SCHEMA.put(out);\n    0u64.put(out);")),
    ("issuer: ns 1", TYPES, ("    0u64.put(out);\n", "    1u64.put(out);\n")),
    ("issuer: no schema", TYPES, ("    0u64.put(out);\n    SCHEMA.put(out);", "    0u64.put(out);")),
    ("ReqAPI: aoff<->len", TYPES,
     ("        aoff.put(out);\n        len.put(out);", "        len.put(out);\n        aoff.put(out);")),
    ("ReqAPI: rqid<->rev", TYPES,
     ("        rqid.put(out);\n        c.put(out);\n        rev.put(out);",
      "        rev.put(out);\n        c.put(out);\n        rqid.put(out);")),
    ("ReqAPI: the route after c", TYPES,
     ("        out.push(0);\n        rqid.put(out);\n        c.put(out);\n",
      "        rqid.put(out);\n        c.put(out);\n        out.push(0);\n")),
    ("ReqAPI: no route", TYPES, ("        out.push(0);\n        rqid.put(out);", "        rqid.put(out);")),
    ("ReqAPI: the page before the place", TYPES,
     ("        rev.put(out);\n        aoff.put(out);\n        len.put(out);\n        preq.put(out);",
      "        preq.put(out);\n        rev.put(out);\n        aoff.put(out);\n        len.put(out);")),
    ("Meta: ppid<->kid", TYPES,
     ("        ppid.put(out);\n        kid.put(out);", "        kid.put(out);\n        ppid.put(out);")),
    ("Meta: t_s before c", TYPES,
     ("        c.put(out);\n        t_s.put(out);", "        t_s.put(out);\n        c.put(out);")),
    ("SU: meta<->unit", TYPES,
     ("        meta.put(out);\n        unit.put(out);", "        unit.put(out);\n        meta.put(out);")),
    ("SU: dsk<->dpay", TYPES,
     ("        dsk.put(out);\n        inputs.dpay.put(out);",
      "        inputs.dpay.put(out);\n        dsk.put(out);")),
    ("SU: dpay<->dreq", TYPES,
     ("        inputs.dpay.put(out);\n        dreq.put(out);",
      "        dreq.put(out);\n        inputs.dpay.put(out);")),
    ("SU: dreq<->dO", TYPES,
     ("        dreq.put(out);\n        inputs.d_o.put(out);",
      "        inputs.d_o.put(out);\n        dreq.put(out);")),
    ("SU: dO<->dH", TYPES,
     ("        inputs.d_o.put(out);\n        inputs.d_h.put(out);",
      "        inputs.d_h.put(out);\n        inputs.d_o.put(out);")),
    ("SU: dRv<->dX", TYPES,
     ("        inputs.d_rv.put(out);\n        inputs.d_x.put(out);",
      "        inputs.d_x.put(out);\n        inputs.d_rv.put(out);")),
    ("SU: dX<->key_id", TYPES,
     ("        inputs.d_x.put(out);\n        key_id.put(out);",
      "        key_id.put(out);\n        inputs.d_x.put(out);")),
    ("SU: no key_id", TYPES,
     ("        inputs.d_x.put(out);\n        key_id.put(out);",
      "        inputs.d_x.put(out);\n        let _ = key_id;")),
    ("SU: under the label of a unit", OBJECT, ("write(SIGNED_UNIT, x)", "write(UNIT, x)")),
    ("SU: the unit alone", OBJECT, ("write(SIGNED_UNIT, x)", "write(SIGNED_UNIT, &x.unit)")),
    ("request under the label of a signed unit", OBJECT, ("write(REQUEST, x)", "write(SIGNED_UNIT, x)")),
    ("release key: no length", OBJECT,
     ("put_bytes(key, &mut out);", "out.extend_from_slice(key);")),
    ("release key: SHA-256 of the key alone", OBJECT,
     ("    let mut out = head(RELEASE_KEY);\n    put_bytes(key, &mut out);\n    address(&out)",
      "    let _ = RELEASE_KEY;\n    address(key)")),
    ("label: release-key", OBJECT, ('"idris:e0:release-key"', '"idris:e0:release_key"')),
    ("inputs: dpay with the scheme", OBJECT,
     ("write(PAYLOAD, &EMPTY)", "write(PAYLOAD, &(SCHEMA, EMPTY))")),
    ("inputs: dO<->dH", OBJECT, ("write(INPUT_O,", "write(INPUT_H,"), ("d_h: write(INPUT_H,", "d_h: write(INPUT_O,")),
    ("inputs: dX as dO", OBJECT, ("write(INPUT_X,", "write(INPUT_O,")),
    ("inputs: dRv as an empty list", OBJECT, ("(SCHEMA, ABSENT)", "(SCHEMA, EMPTY)")),
    ("inputs: dH without the scheme", OBJECT, ("write(INPUT_H, &(SCHEMA, EMPTY))", "write(INPUT_H, &EMPTY)")),
    ("SQ: off<->len, both ways", SKELETON,
     ("            off.put(&mut body);\n"
      "            len.put(&mut body);",
      "            len.put(&mut body);\n"
      "            off.put(&mut body);"),
     ("let off = Decode::get(&mut fields)?;\n"
      "            let len = Decode",
      "let len = Decode::get(&mut fields)?;\n"
      "            let off = Decode")),
    ("SQ write only: off<->len", SKELETON,
     ("            off.put(&mut body);\n"
      "            len.put(&mut body);",
      "            len.put(&mut body);\n"
      "            off.put(&mut body);")),
    ("SQ read only: off<->len", SKELETON,
     ("let off = Decode::get(&mut fields)?;\n"
      "            let len = Decode",
      "let len = Decode::get(&mut fields)?;\n"
      "            let off = Decode")),
    ("frame: pid<->tag of unknown", SKELETON,
     ("            tag.put(out);\n            pid.put(out);",
      "            pid.put(out);\n            tag.put(out);")),
    ("little-endian", KINDS, ("to_be_bytes", "to_le_bytes")),
    ("little-endian both", KINDS, ("to_be_bytes", "to_le_bytes"), ("from_be_bytes", "from_le_bytes")),
    ("length of a text in scalars", KINDS,
     ("put_bytes(&write_text(self), out);",
      "(self.len() as u64).put(out);\n"
      "        out.extend(write_text(self));")),
    ("object without the label", OBJECT,
     ("    put_bytes(label.as_bytes(), &mut out);\n    SCHEMA", "    SCHEMA")),
    ("label without its length", OBJECT,
     ("put_bytes(label.as_bytes(), &mut out);", "out.extend_from_slice(label.as_bytes());")),
    ("object without the scheme", OBJECT, ("    SCHEMA.put(&mut out);\n", "")),
    ("address inside the object", TYPES,
     ("let $name { $address: _, $($field),* } = self;",
      "let $name { $address, $($field),* } = self;\n"
      "                $address.put(out);")),
    ("manifest without the addresses of entries", TYPES, ("        self.id.put(out);\n", "")),
    ("manifest without the addresses of Anchors", TYPES, ("        self.aid.put(out);\n", "")),
    ("manifest without schema", OBJECT, ("    m.schema.put(&mut out);\n", "")),
    ("manifest: anchors before entries", OBJECT,
     ("    put_set(&m.entries, &mut out)?;\n"
      "    put_set(&m.anchors, &mut out)?;",
      "    put_set(&m.anchors, &mut out)?;\n"
      "    put_set(&m.entries, &mut out)?;")),
    ("write_manifest: no check of schema", OBJECT, ("if m.schema != SCHEMA {", "if false {")),
    ("write_manifest: schema 0 allowed", OBJECT, ("if m.schema != SCHEMA {", "if m.schema > SCHEMA {")),
    ("reason of a unit: InvalidUnit 4", TYPES, ("InvalidUnit => 5", "InvalidUnit => 4")),
    ("reason of a quote from 0", TYPES, ("MissingEntry => 6", "MissingEntry => 0")),
    ("reason of a quote: 11<->12", TYPES,
     ("PermissionDenied => 11,\n"
      "            QuoteRefusal::PermissionUnknown => 12",
      "PermissionDenied => 12,\n"
      "            QuoteRefusal::PermissionUnknown => 11")),
    ("reason of a quote: 13<->14", TYPES,
     ("PermissionRevoked => 13,\n"
      "            QuoteRefusal::UnverifiedPage => 14",
      "PermissionRevoked => 14,\n"
      "            QuoteRefusal::UnverifiedPage => 13")),
    ("unsupported_type 14", TYPES, ("&[2, 15]", "&[2, 14]")),
    ("DW as DT", TYPES, ("&[2, 15]", "&[1, 15]")),
    ("refusal as DT", TYPES,
     ("                        out.push(2);\n"
      "                        reason",
      "                        out.push(1);\n"
      "                        reason")),
    ("KX 1", TYPES,
     ("                out.push(2);\n"
      "                tag.put(out);",
      "                out.push(1);\n"
      "                tag.put(out);")),
    ("KX without tag", TYPES,
     ("                out.push(2);\n                tag.put(out);", "                out.push(2);")),
    ("PageState: 1<->2", TYPES,
     ("                out.push(1);\n"
      "                fac.put(out);\n"
      "                pages",
      "                out.push(2);\n"
      "                fac.put(out);\n"
      "                pages"),
     ("            PageState::TextOnly { fac } => {\n"
      "                out.push(2);",
      "            PageState::TextOnly { fac } => {\n"
      "                out.push(1);")),
    ("AnchorStatus 0<->1", TYPES, ("0 Verified, 1 Candidate", "1 Verified, 0 Candidate")),
    ("AnchorStatus 1<->2", TYPES, ("1 Candidate, 2 Unavailable", "2 Candidate, 1 Unavailable")),
    ("Effect", TYPES, ("0 Allow, 1 Deny", "1 Allow, 0 Deny")),
    ("OriginKind 2<->3", TYPES, ("2 Anchor, 3 Entry", "3 Anchor, 2 Entry")),
    ("OriginKind 0<->1", TYPES, ("0 TextRevision, 1 Facsimile", "1 TextRevision, 0 Facsimile")),
    ("OriginKind from 1, as in SQL", TYPES,
     ("0 TextRevision, 1 FacsimileRevision, 2 Anchor, 3 Entry",
      "1 TextRevision, 2 FacsimileRevision, 3 Anchor, 4 Entry")),
    ("Op from 1", TYPES, ("out.push(self.code());", "out.push(self.code().wrapping_add(1));")),
    ("bool inverted", KINDS, ("out.push(u8::from(*self));", "out.push(u8::from(!*self));")),
    ("write_skeleton: tag 0 allowed", SKELETON, ("tag: SQ | ST, ..", "tag: ST, ..")),
    ("write_skeleton: tag 1 allowed", SKELETON, ("tag: SQ | ST, ..", "tag: SQ, ..")),
    ("write_skeleton: 101 items", SKELETON,
     ("    if count > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut out",
      "    if count > N_MAX.saturating_add(1) {\n"
      "        return None;\n"
      "    }\n"
      "    let mut out")),
    ("write_skeleton: 99 items", SKELETON,
     ("    if count > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut out",
      "    if count >= N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut out")),
    ("write_skeleton: one byte less", SKELETON,
     ("(out.len() <= SKELETON_BYTES_MAX)", "(out.len() < SKELETON_BYTES_MAX)")),
    ("write_skeleton: no limit of bytes", SKELETON,
     ("(out.len() <= SKELETON_BYTES_MAX)", "(!out.is_empty())")),
    ("label: origin", OBJECT, ('"idris:e0:origin"', '"idris:e0:orig"')),
    ("label: content is ext-id", OBJECT, ('"idris:e0:content"', '"idris:e0:ext-id"')),
    ("label: manifest", OBJECT, ('"idris:e0:manifest"', '"idris:e0:Manifest"')),
    ("label: entry is anchor", TYPES, ('"idris:e0:entry"', '"idris:e0:anchor"')),
    ("scheme 2", LIB, ("SCHEMA: u64 = 1", "SCHEMA: u64 = 2")),
    ("content: no length", OBJECT, ("    (b.len() as u64).put(&mut start);\n", "")),
    ("content: no start", OBJECT, ("Sha256::new_with_prefix(start)", "{ let _ = start; Sha256::new() }")),
    ("content: under the label of a skeleton", OBJECT,
     ("let mut start = head(CONTENT);", "let mut start = head(SKELETON);")),
    # Text.
    ("text: U+FEFF skipped", LIB,
     ("Some(std::str::from_utf8(b).ok()?.chars().collect())",
      "Some(std::str::from_utf8(b).ok()?.trim_start_matches('\\u{FEFF}').chars().collect())")),
    ("text: lossy", LIB,
     ("Some(std::str::from_utf8(b).ok()?.chars().collect())",
      "Some(String::from_utf8_lossy(b).chars().collect())")),
    ("text: U+0000 skipped", LIB,
     ("Some(std::str::from_utf8(b).ok()?.chars().collect())",
      "Some(std::str::from_utf8(b).ok()?.chars().filter(|c| *c != '\\0').collect())")),
    ("write_text: U+FEFF skipped", LIB,
     ("x.iter().collect", "x.iter().filter(|c| **c != '\\u{FEFF}').collect")),
    ("write_text: CRLF as LF", LIB,
     ("x.iter().collect::<String>().into_bytes()",
      'x.iter().collect::<String>().replace("\\r\\n", "\\n").into_bytes()')),
    # Reading.
    ("label: a longer one is read", OBJECT,
     ("r.bytes()? != label.as_bytes()", "!r.bytes()?.starts_with(label.as_bytes())")),
    ("label: a part of it is read", OBJECT,
     ("r.bytes()? != label.as_bytes()", "!label.as_bytes().starts_with(r.bytes()?)")),
    ("label: an empty one is read", OBJECT,
     ("if r.bytes()? != label.as_bytes()",
      "let l = r.bytes()?; if (!l.is_empty() && l != label.as_bytes())")),
    ("trailing bytes of any object", OBJECT, ("    r.end()?;\n    Some(x)", "    Some(x)")),
    ("trailing bytes of an addressed object", OBJECT,
     ("    read(T::LABEL, b, |r| T::get_rest(address(b), r))",
      "    read(T::LABEL, b, |r| { let x = T::get_rest(address(b), r)?; while r.byte().is_some() {} Some(x) })")),
    ("trailing bytes of an origin", OBJECT,
     ("read(ORIGIN, b, Origin::get)?",
      "read(ORIGIN, b, |r| { let x = Origin::get(r)?; while r.byte().is_some() {} Some(x) })?")),
    ("trailing bytes of a stored skeleton", OBJECT,
     ("read(SKELETON, b, Reader::bytes)?",
      "read(SKELETON, b, |r| { let x = r.bytes()?; while r.byte().is_some() {} Some(x) })?")),
    ("read: any label", OBJECT,
     ("if r.bytes()? != label.as_bytes() || u64::get", "let _ = (r.bytes()?, label); if u64::get")),
    ("read: any scheme", OBJECT, (" || u64::get(&mut r)? != SCHEMA {", " || u64::get(&mut r).is_none() {")),
    ("read: scheme at most 1", OBJECT, ("u64::get(&mut r)? != SCHEMA", "u64::get(&mut r)? > SCHEMA")),
    ("read: label by its length", OBJECT,
     ("r.bytes()? != label.as_bytes()", "r.bytes()?.len() != label.len()")),
    ("read: label by its start", OBJECT,
     ("r.bytes()? != label.as_bytes()", '!r.bytes()?.starts_with(b"idris:e0:")')),
    ("address of the value only: addressed", OBJECT,
     ("|r| T::get_rest(address(b), r)", "|r| T::get_rest(address(r.0), r)")),
    ("address of the value only: origin", OBJECT,
     ("Some((read(ORIGIN, b, Origin::get)?, OriginId(address(b))))",
      "read(ORIGIN, b, |r| { let a = address(r.0); Some((Origin::get(r)?, OriginId(a))) })")),
    ("address of the value only: skeleton", OBJECT,
     ("Some((read(SKELETON, b, Reader::bytes)?, address(b)))",
      "read(SKELETON, b, |r| { let a = address(r.0); Some((r.bytes()?, a)) })")),
    ("byte: the last of two", KINDS, ("let [b] = self.array()?;", "let [_, b] = self.array()?;")),
    ("trailing bytes of a skeleton", SKELETON, ("    r.end()?;\n    Some(if", "    Some(if")),
    ("trailing bytes of SQ", SKELETON,
     ("            fields.end()?;\n            let quote", "            let quote")),
    ("trailing bytes of ST", SKELETON,
     ("            fields.end()?;\n"
      "            Some(Item::Translation)",
      "            Some(Item::Translation)")),
    ("wrong SQ is an unknown item", SKELETON,
     ("let ev = Decode::get(&mut fields)?;",
      "let Some(ev) = Decode::get(&mut fields) else {\n"
      "                let body = body.to_vec();\n"
      "                return Some(Item::Of(SkeletonItem::Unknown { pid, tag, body }));\n"
      "            };")),
    ("body of ST not read", SKELETON,
     ("            u64::get(&mut fields)?;\n            fields.end()?;\n", "")),
    ("ST is an unknown item", SKELETON, ("        ST => {", "        ST if false => {")),
    ("a wrong ST is an unknown item", SKELETON, ("        ST => {", "        ST if body.len() == 8 => {")),
    ("after ST the reading stops", SKELETON,
     ("Item::Translation => translation = true,",
      "Item::Translation => return Some(SkeletonRead::Translation),")),
    ("ST is dropped", SKELETON,
     ("Item::Translation => translation = true,", "Item::Translation => translation = false,")),
    ("bool: any number is true", KINDS,
     ("            1 => Some(true),\n            _ => None,", "            _ => Some(true),")),
    ("Option: any number is Some", KINDS,
     ("            1 => Some(Some(T::get(r)?)),\n"
      "            _ => None,",
      "            _ => Some(Some(T::get(r)?)),")),
    ("Pat: any number is OneOf", TYPES,
     ("            1 => Some(Pat::OneOf(Decode::get(r)?)),\n"
      "            _ => None,",
      "            _ => Some(Pat::OneOf(Decode::get(r)?)),")),
    ("OriginMethod: any number is a run", TYPES,
     ("            1 => Some(OriginMethod::Acquisition {\n"
      "                run: Decode::get(r)?,\n"
      "            }),\n"
      "            _ => None,",
      "            _ => Some(OriginMethod::Acquisition {\n"
      "                run: Decode::get(r)?,\n"
      "            }),")),
    ("Op: 16 is 0", TYPES, ("Op::from_code(r.byte()?)", "Op::from_code(r.byte()? % 16)")),
    ("numbered: a byte more before the refusal", TYPES,
     ("                    _ => None,\n"
      "                }\n"
      "            }\n"
      "        }\n"
      "    };",
      "                    _ => { r.byte()?; None }\n"
      "                }\n"
      "            }\n"
      "        }\n"
      "    };")),
    ("address without the last byte", OBJECT,
     ("Digest(Sha256::digest(b).into())",
      "Digest(Sha256::digest(b.split_last().map_or(b, |(_, x)| x)).into())")),
    ("memory by the declared number", KINDS,
     ("        let mut out = Vec::new();\n"
      "        for _ in 0..u64::get(r)? {",
      "        let n = u64::get(r)?;\n"
      "        let mut out = Vec::with_capacity(n as usize);\n"
      "        for _ in 0..n {")),
    ("bytes: a short string is accepted", KINDS,
     ("let (first, rest) = self.0.split_at_checked(length)?;",
      "let (first, rest) = self.0.split_at_checked(length.min(self.0.len()))?;")),
    # Order.
    ("sets: <=", KINDS, ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| x <= y)")),
    ("sets: only the addresses, <", KINDS,
     ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| x.get(..32) < y.get(..32))")),
    ("sets: only the addresses, <=", KINDS,
     ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| x.get(..32) <= y.get(..32))")),
    ("sets: shorter first", KINDS,
     ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| (x.len(), x) < (y.len(), y))")),
    ("sets: no check", KINDS, ("if !encodings.is_sorted_by(|x, y| x < y) {", "if false {")),
    ("anchors of a page: <=", OBJECT,
     ("anchors.is_sorted_by(|x, y| x < y)", "anchors.is_sorted_by(|x, y| x <= y)")),
    ("anchors of a page: no check", OBJECT, ("anchors.is_sorted_by(|x, y| x < y)", "anchors.len() < 1000")),
    ("anchors: any item is enough", OBJECT,
     ("items.iter().all(anchors_ascend)", "items.iter().any(anchors_ascend)")),
    ("anchors: a signed unit is not checked", OBJECT,
     ("all_anchors_ascend(&x.unit).then(|| write(SIGNED_UNIT, x))", "Some(write(SIGNED_UNIT, x))")),
    ("anchors: a unit alone is not checked", OBJECT,
     ("all_anchors_ascend(u).then(|| write(UNIT, u))", "Some(write(UNIT, u))")),
    ("anchors: a withheld unit is not written", OBJECT,
     ("ReleaseUnit::Withheld(_) => true,", "ReleaseUnit::Withheld(_) => false,")),
    ("set: the first 72 bytes", KINDS,
     ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| x[..72.min(x.len())] < y[..72.min(y.len())])")),
    ("set: the first 200 bytes", KINDS,
     ("is_sorted_by(|x, y| x < y)", "is_sorted_by(|x, y| x[..200.min(x.len())] < y[..200.min(y.len())])")),
    ("set: the encodings in reverse", KINDS, ("for b in &encodings {", "for b in encodings.iter().rev() {")),
    ("set: without the first encoding", KINDS,
     ("for b in &encodings {", "for b in encodings.iter().skip(1) {")),
    ("set: no number of elements", KINDS, ("    (l.len() as u64).put(out);\n    for b", "    for b")),
    # Limits.
    ("read: 101 items", SKELETON,
     ("    if count > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut items",
      "    if count > N_MAX.saturating_add(1) {\n"
      "        return None;\n"
      "    }\n"
      "    let mut items")),
    ("read: 99 items", SKELETON,
     ("    if count > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut items",
      "    if count >= N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    let mut items")),
    ("read: 65537 bytes", SKELETON,
     ("if sb.len() > SKELETON_BYTES_MAX {", "if sb.len() > SKELETON_BYTES_MAX.saturating_add(1) {")),
    ("read: 65535 bytes", SKELETON,
     ("if sb.len() > SKELETON_BYTES_MAX {", "if sb.len() >= SKELETON_BYTES_MAX {")),
    ("read: unknown items not counted", SKELETON,
     ("    if count > N_MAX {\n        return None;\n    }\n    let mut items", "    let mut items"),
     ("    r.end()?;\n    Some(if",
      "    r.end()?;\n"
      "    if items.iter().filter(|x| matches!(x, SkeletonItem::Quote(_))).count() as u64 > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    Some(if")),
    ("read: ST before the limit of items", SKELETON,
     ("    if count > N_MAX {\n        return None;\n    }\n    let mut items", "    let mut items"),
     ("    r.end()?;\n    Some(if",
      "    r.end()?;\n"
      "    if !translation && count > N_MAX {\n"
      "        return None;\n"
      "    }\n"
      "    Some(if")),
    ("read: a repeated pid refused", SKELETON,
     ("            Item::Of(item) => items.push(item),",
      "            Item::Of(item) => {\n"
      "                if items.contains(&item) {\n"
      "                    return None;\n"
      "                }\n"
      "                items.push(item);\n"
      "            }")),
    ("N_MAX 101", SKELETON, ("N_MAX: u64 = 100", "N_MAX: u64 = 101")),
    ("no limit of bytes when ST is the first", SKELETON,
     ("if sb.len() > SKELETON_BYTES_MAX {", "if sb.len() > SKELETON_BYTES_MAX && sb.get(23) != Some(&1) {")),
]
# It reads one byte more before it refuses, and after a refusal nobody reads on.
EQUIVALENT = {"numbered: a byte more before the refusal"}


def workspace(parent: Path, number: int) -> Path:
    """A copy of the crates that the tests of the codec need, a workspace of its own."""
    w = parent / f"copy-{number}"
    for crate in CRATES:
        shutil.copytree(ROOT / crate, w / crate)
    for name in OTHER:
        (w / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / name, w / name)
    manifest = (ROOT / "Cargo.toml").read_text(encoding="utf-8")
    members = ", ".join(f'"{c}"' for c in CRATES)
    manifest, n = re.subn(r"^members = \[.*?\]", f"members = [{members}]", manifest, flags=re.S | re.M)
    assert n == 1, "no list of members in Cargo.toml"
    (w / "Cargo.toml").write_text(manifest, encoding="utf-8")
    return w


def outcome(w: Path) -> tuple[str, str]:
    """How the tests end in the copy `w`, and the tests that failed."""
    # Optimized, the tests take a second instead of fourteen.
    env = dict(os.environ, CARGO_TARGET_DIR=str(w / "target"), CARGO_PROFILE_DEV_OPT_LEVEL="1",
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_TERM_COLOR="never")
    try:
        run = subprocess.run(["cargo", "test", "-q", "--offline", "-p", "idris-codec", "--test", "codec"],
                             cwd=w, env=env, capture_output=True, text=True, errors="replace", timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return "refused", f"no end in {SECONDS} s"
    if run.returncode == 0:
        return "SURVIVED", ""
    text = run.stdout + run.stderr
    if "could not compile" in text:
        return "DOES NOT COMPILE", "; ".join(re.findall(r"^error.*", text, re.M)[:2])
    failed = sorted(set(re.findall(r"^([\w:]+) --- FAILED", text, re.M)))
    if failed:
        return "refused", ", ".join(failed)
    # Not a failed test: only an abort of the tests themselves counts.
    if "signal" in text and "running " in text:
        return "refused", "the tests were aborted"
    return "FAILED", text[-300:].replace("\n", " | ")


def main() -> int:
    part = sys.argv[1] if len(sys.argv) > 1 else ""
    chosen = [m for m in MUTANTS if part in m[0]]
    names = [m[0] for m in MUTANTS]
    assert len(set(names)) == len(names), "two mutants with one name"
    assert EQUIVALENT <= set(names), "EQUIVALENT names no mutant"
    if not chosen:
        print(f"no mutant with {part!r} in its name", file=sys.stderr)
        return 1
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    free = Queue()

    def judge(mutant) -> tuple[str, str, str]:
        name, file, *replacements = mutant
        w = free.get()
        path = w / "crates/codec/src" / file
        original = path.read_text(encoding="utf-8")
        try:
            text = original
            for old, new in replacements:
                if text.count(old) != 1:
                    return name, "NOT APPLIED", f"{file} has {text.count(old)} times: {old!r}"
                text = text.replace(old, new)
            path.write_text(text, encoding="utf-8")
            return name, *outcome(w)
        finally:
            path.write_text(original, encoding="utf-8")
            free.put(w)

    with tempfile.TemporaryDirectory(prefix="idris-codec-mutants.") as parent:
        with ThreadPoolExecutor(WORKERS) as pool:
            for w in pool.map(lambda i: workspace(Path(parent), i), range(WORKERS)):
                free.put(w)
            w = free.get()
            unchanged = outcome(w)
            free.put(w)
            if unchanged[0] != "SURVIVED":
                print(f"the tests fail on the unchanged code: {unchanged}", file=sys.stderr)
                return 1
            wrong = 0
            for name, result, why in pool.map(judge, chosen):
                expected = "SURVIVED" if name in EQUIVALENT else "refused"
                if result != expected:
                    wrong += 1
                    print(f"{result}: {name}. {why}", flush=True)
    equivalent = sum(m[0] in EQUIVALENT for m in chosen)
    print(f"mutants {len(chosen)}: to be refused {len(chosen) - equivalent}, equivalent {equivalent}, "
          f"not as expected {wrong}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
