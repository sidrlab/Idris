#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of idris-signer (docs/specs/signer.md, «Выпуск» and «Ключ»): the tests refuse each
of them. How they are written, run and judged is in crate_mutants.py.

Usage (from anywhere): python3 -I tools/signer-mutants.py [PART OF A NAME]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from crate_mutants import main

LIB, RELEASE, KEY, ASSEMBLE = "lib.rs", "release.rs", "key.rs", "assemble.rs"

# ---------- The checks of `sign` inside the transition, as they stand in release.rs ----------
CLOCK = """\
    if t_sig < prepared.t_s {
        return Err(Refusal::Clock);
    }
"""
CURRENT_KEY = """\
    // `record_release` refuses another key and another policy too, but with one error for
    // both, and the caller has to tell them apart.
    let key = transition.current_release_key()?;
    if key.is_none_or(|key| key.key_id != key_id) {
        return Err(Refusal::KeyChanged);
    }
"""
CURRENT_POLICY = """\
    let policy = transition.current_policy()?;
    if policy.is_none_or(|policy| policy.pid != prepared.release.ppid)
        || prepared.deadline.is_some_and(|deadline| t_sig >= deadline)
    {
        return Err(Refusal::Changed);
    }
"""
SEED = "    let seed = keys.get(&key_id)?;\n"
SNAPSHOT = """\
    loop {
        // The Anchors are of one moment with Cur: read apart from it, they could miss an
        // import in between, and with it a dispute about the page. The other revisions are not
        // needed: a quote of theirs is refused before its page.
        let Snapshot {
            t,
            policy,
            key,
            anchors,
        } = lock(store).snapshot(&clock, rq.rev)?;
"""
# The clock is read too early: its moment, `now`, is past when it is used.
EARLY = "    let now = clock();\n    let clock = || now;\n"
LOST = """\
            Some(key) if key.key_id == key_id => Refusal::KeyLost,
            _ => Refusal::KeyChanged,
"""

# ---------- The steps of `create_key`, as they stand in key.rs ----------
PUT = "    keys.put(&key_id, &seed)?;\n"
READ_BACK = """\
    let kept = keys.get(&key_id)?;
    if kept.is_none_or(|kept| kept.public() != public) {
        return Err(Refusal::KeyUnavailable);
    }
"""
UNUSED = "    if let Some(key_id) = unused {\n"
COMMIT = "                transition.commit()?;\n"


def source(name: str, old: str, new: str) -> tuple:
    """A field that is signed or recorded, from a wrong source."""
    return f"field: {name}", RELEASE, (old, new)


META = """\
            rqid: rq.rqid,
            c,
            t_s,
            ppid: policy.pid,
            kid,
"""
REQUEST = """\
        rqid: rq.rqid,
        c,
        rev: rq.rev,
        aoff: rq.aoff,
        len: rq.len,
        preq: rq.preq,
"""
RECORD = """\
            ppid: policy.pid,
            rqid: rq.rqid,
            key_id: key.key_id,
            reason,
"""

MUTANTS = [
    # `sign`: a check left out, two in the other order, the bounds of time.
    ("sign: without the moment of the snapshot", RELEASE, (CLOCK, "")),
    ("sign: without the current key", RELEASE, (CURRENT_KEY, "")),
    ("sign: without the current policy", RELEASE,
     ("policy.is_none_or(|policy| policy.pid != prepared.release.ppid)\n        || ", "")),
    ("sign: without the deadline", RELEASE,
     ("\n        || prepared.deadline.is_some_and(|deadline| t_sig >= deadline)\n    {", " {")),
    ("sign: the key before the clock", RELEASE, (CLOCK + CURRENT_KEY, CURRENT_KEY + CLOCK)),
    ("sign: the policy before the clock", RELEASE,
     (CLOCK, ""), (CURRENT_KEY + CURRENT_POLICY, CURRENT_POLICY + CLOCK + CURRENT_KEY)),
    ("sign: the policy before the key", RELEASE,
     (CURRENT_KEY + CURRENT_POLICY, CURRENT_POLICY + CURRENT_KEY)),
    ("sign: a millisecond before the snapshot", RELEASE,
     ("if t_sig < prepared.t_s {", "if t_sig.0 + 1 < prepared.t_s.0 {")),
    ("sign: at the moment of the deadline", RELEASE, ("t_sig >= deadline", "t_sig > deadline")),
    # `sign`: the key.
    ("sign: any seed under the key_id", RELEASE,
     ("seed.filter(|seed| seed.public() == prepared.public)", "seed")),
    ("sign: every missing seed is a lost key", RELEASE, (LOST, "            _ => Refusal::KeyLost,\n")),
    ("sign: no seed is a lost key", RELEASE, (LOST, "            _ => Refusal::KeyChanged,\n")),
    ("sign: the database waits for the key store", RELEASE,
     (SEED, "    let guard = lock(store);\n" + SEED + "    drop(guard);\n")),
    ("sign: a failed database is a replaced key", RELEASE,
     ("let current = lock(store).current_release_key()?;", "let current = lock(store).current_release_key().ok().flatten();")),
    # The moment of a transition.
    ("sign: the clock before the key store", RELEASE, (SEED, EARLY + SEED)),
    ("sign: the clock before the wait for the database", RELEASE,
     ("    let mut store = lock(store);\n", EARLY + "    let mut store = lock(store);\n")),
    ("key: the clock before the key store", KEY, (PUT, EARLY + PUT)),
    ("prepare: the key is of the moment of the snapshot", RELEASE,
     ("create_key(store, keys, &clock, false)?;", "create_key(store, keys, || t, false)?;")),
    ("prepare: the unit is of the moment before the creation of the key", RELEASE,
     (SNAPSHOT, "    let first = lock(store).snapshot(&clock, rq.rev)?.t;\n" + SNAPSHOT + "        let t = t.min(first);\n")),
    # `sign`: what is signed, recorded and given.
    ("sign: the manifest is signed", RELEASE,
     ("seed.sign(&prepared.su)", "seed.sign(&prepared.manifest.bytes)")),
    ("sign: no record", RELEASE, ("    transition.record_release(&prepared.release)?;\n", "")),
    ("sign: a signature without the COMMIT", RELEASE,
     ("    transition.commit()?;\n", "    let _ = transition.commit();\n")),
    # `prepare`.
    ("prepare: any stored key", RELEASE, ("ReleaseKey::from_bytes(&key.public).is_none()", "false")),
    ("prepare: the key before the policy", RELEASE,
     ("        let policy = policy.ok_or(Refusal::NoPolicy)?;\n        if let Some(key) = key {\n",
      "        if let Some(key) = key {\n            let policy = policy.ok_or(Refusal::NoPolicy)?;\n")),
    ("prepare: the translation before the key", RELEASE,
     ("    loop {\n", "    if matches!(read_skeleton(rq.skeleton), SkeletonRead::Translation) {\n"
      "        return Err(Refusal::Translation);\n    }\n    loop {\n")),
    ("prepare: a clock behind the watermark is an error of the database", LIB,
     ("            Error::ClockBehindWatermark => Refusal::Clock,\n", "")),
    ("prepare: without the Anchors", RELEASE, ("&key, &anchors, rq)", "&key, &[], rq)")),
    ("prepare: the Anchors of no revision", RELEASE, ("snapshot(&clock, rq.rev)", "snapshot(&clock, RevId(rq.rqid))")),
    ("prepare: the Anchors of the revision of the first entry", RELEASE,
     ("snapshot(&clock, rq.rev)", "snapshot(&clock, rq.entries.first().map_or(rq.rev, |e| e.rev))")),
    ("prepare: the Anchors of the revision of the last entry", RELEASE,
     ("snapshot(&clock, rq.rev)", "snapshot(&clock, rq.entries.last().map_or(rq.rev, |e| e.rev))")),
    # `compute`: every field from another source.
    ("gate: a limit of one item", RELEASE, ("gate_a(&Unicode18, N_MAX,", "gate_a(&Unicode18, 1,")),
    source("Meta.rqid", META, META.replace("rq.rqid", "key.key_id")),
    source("Meta.c", META, META.replace("c,", "c: RequestContext { sel: None, ..c },", 1)),
    source("Meta.t_s", META, META.replace("t_s,", "t_s: policy.iss,")),
    source("Meta.ppid", META, META.replace("policy.pid", "idris_core::PolicyId(kid)")),
    source("Meta.kid", META, META.replace("kid,", "kid: request.address,")),
    source("ReqAPI.rqid", REQUEST, REQUEST.replace("rq.rqid", "key.key_id")),
    source("ReqAPI.c", REQUEST, REQUEST.replace("c,", "c: RequestContext { loc: Lang(0), ..c },", 1)),
    source("ReqAPI.rev", REQUEST, REQUEST.replace("rq.rev", "RevId(rq.rqid)")),
    source("ReqAPI.aoff", REQUEST, REQUEST.replace("rq.aoff", "0")),
    source("ReqAPI.len", REQUEST, REQUEST.replace("rq.len", "rq.aoff")),
    source("ReqAPI.preq", REQUEST, REQUEST.replace("rq.preq", "None")),
    source("dsk", "skeleton_object(rq.skeleton).address", "kid"),
    source("dsk of an empty skeleton", "skeleton_object(rq.skeleton)", "skeleton_object(&[])"),
    source("dreq", "dreq: request.address", "dreq: kid"),
    source("key_id", "        key_id: key.key_id,\n    });", "        key_id: rq.rqid,\n    });"),
    source("c.subj, the last bytes",
           "let Digest([a, b, c, d, e, f, g, h, ..]) = key_id;", "let Digest([.., a, b, c, d, e, f, g, h]) = key_id;"),
    source("c.subj, the order of the bytes", "from_be_bytes", "from_le_bytes"),
    source("c.ter", "TerrId(0)", "TerrId(1)"),
    source("c.pur", "PurpId(0)", "PurpId(1)"),
    source("c.loc", "loc: rq.loc", "loc: Lang(0)"),
    source("c.sel", "sel: Some(rq.rev)", "sel: None"),
    source("AuditLog.rqid", RECORD, RECORD.replace("rq.rqid", "key.key_id")),
    source("AuditLog.reason", RECORD, RECORD.replace("reason,", "reason: None,")),
    # The deadline.
    ("deadline: of a withheld unit too", RELEASE,
     ("        return None;\n    };\n", "        return Some(Time(policy.iss.0.saturating_add(policy.delta)));\n    };\n")),
    ("deadline: without the end of the policy", RELEASE,
     ("Some(terms.fold(end, Time::min))", "let _ = end;\n    terms.min()")),
    ("deadline: the last term", RELEASE, ("terms.fold(end, Time::min)", "terms.max().map_or(end, |t| t.min(end))")),
    # `assemble`. That revoked Anchors are left out cannot be written: it has no policy.
    ("assemble: any status", ASSEMBLE, ("matches!(a.st, AnchorStatus::Verified)\n        && ", "")),
    ("assemble: a candidate too", ASSEMBLE,
     ("AnchorStatus::Verified)", "AnchorStatus::Verified | AnchorStatus::Candidate)")),
    ("assemble: any revision", ASSEMBLE, ("        && a.rev == e.rev\n", "")),
    ("assemble: any facsimile", ASSEMBLE, ("        && a.fac == p.fac\n", "")),
    ("assemble: an Anchor that holds the whole quote", ASSEMBLE,
     ("start.max(a_start) < end.min(a_end)", "a_start <= start && end <= a_end && start < end")),
    ("assemble: the end wraps", ASSEMBLE,
     ("at.saturating_add(u128::from(n))", "u128::from((at as u64).wrapping_add(n))")),
    ("assemble: the base is left out", ASSEMBLE, ("after(u128::from(e.base), q.off)", "u128::from(q.off)")),
    ("assemble: only the first quote", ASSEMBLE, ("for item in &sk.items {", "for item in sk.items.iter().take(1) {")),
    ("assemble: the Anchors of the first quote alone", ASSEMBLE,
     ("if let Some(p) = &q.preq {", "if let Some(p) = q.preq.as_ref().filter(|_| used_anchors.is_empty()) {")),
    ("assemble: the Anchors of the last quote alone", ASSEMBLE,
     ("            used_anchors.extend(", "            used_anchors.clear();\n            used_anchors.extend(")),
    # `create_key` and `replace_key`.
    ("key: without the reading back", KEY, (READ_BACK, "")),
    ("key: any seed is read back", KEY, ("kept.is_none_or(|kept| kept.public() != public)", "kept.is_none()")),
    ("key: the database before the key store", KEY,
     (PUT + READ_BACK, ""), (UNUSED, PUT + READ_BACK + UNUSED)),
    ("key: the database waits for the key store", KEY,
     (PUT, "    let guard = lock(store);\n" + PUT + "    drop(guard);\n")),
    ("key: the unused seed is left", KEY, ("Some(_) if !replace => Some(key_id),", "Some(_) if !replace => None,")),
    ("key: the replaced seed is left", KEY,
     ("                previous.map(|key| key.key_id)\n", "                let _ = previous;\n                None\n")),
    ("key: the seed of the key before the transition is removed", KEY,
     (PUT, "    let before = lock(store).current_release_key()?;\n" + PUT),
     ("previous.map(|key| key.key_id)", "previous.and(before).map(|key| key.key_id)")),
    ("key: the old seed is removed first", KEY,
     (PUT, "    let before = lock(store).current_release_key()?;\n"
      "    if let Some(before) = before.filter(|_| replace) {\n"
      "        keys.delete(&before.key_id)?;\n    }\n" + PUT)),
    ("key: a seed that is not removed is an error", KEY,
     ("let _ = keys.delete(&key_id);", "keys.delete(&key_id)?;")),
    # At the first start it would try without an end.
    ("key: replaced without the COMMIT", KEY,
     (COMMIT, "                let done = transition.commit();\n"
      "                if !replace {\n                    done?;\n                }\n")),
    ("key: its own seed is removed after a failed COMMIT", KEY,
     (COMMIT, "                if let Err(e) = transition.commit() {\n                    drop(store);\n"
      "                    let _ = keys.delete(&key_id);\n"
      "                    return Err(e.into());\n                }\n")),
    ("lock: closed by a panic", KEY, ("unwrap_or_else(PoisonError::into_inner)", "expect(\"a mutant\")")),
]


if __name__ == "__main__":
    sys.exit(main("signer", MUTANTS, set(),
                  needs=[f"crates/{c}" for c in ("core", "evidence-core", "codec", "package", "graphemes", "storage", "verifier")]))
