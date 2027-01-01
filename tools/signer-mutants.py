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
# ReqAPI is made by the store, for the release and for V4 alike.
REQUEST = "../../storage/src/snapshot.rs"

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
SEED = "    let Some(seed) = seed_of(keys, &key_id, &prepared.public)? else {\n"
SNAPSHOT = "    let snapshot = lock(store).snapshot(clock, rqid)?;\n"
# The clock is read too early: its moment, `now`, is past when it is used.
EARLY = "    let now = clock();\n    let clock = || now;\n"
BEFORE = "    let before = lock(store).current_release_key()?;\n"
LOST = """\
            Some(key) if key.key_id == key_id => Refusal::KeyLost,
            _ => Refusal::KeyChanged,
"""

# ---------- The checks of `prepare`, as they stand in release.rs ----------
POLICY = "    let policy = snapshot.policy.ok_or(Refusal::NoPolicy)?;\n"
STORED = """\
    let (Some(key), Some(records)) = (snapshot.key, snapshot.request) else {
        return Err(Refusal::NoRequest);
    };
"""
TRANSLATION = """\
    if matches!(read_skeleton(skeleton), SkeletonRead::Translation) {
        return Err(Refusal::Translation);
    }
"""

# ---------- The steps of `ensure_key` and `replace_key`, as they stand in key.rs ----------
CREATE = "    create_key(store, keys, clock, None)\n"
WORKS = """\
    if seed_of(keys, &key.key_id, &key.public)?.is_some() {
        return Ok(());
    }
"""
NO_KEY = """\
    let Some(key) = lock(store).current_release_key()? else {
        return Ok(());
    };
"""

# ---------- The steps of `create_key`, as they stand in key.rs ----------
PUT = "    keys.put(&key_id, &seed)?;\n"
READ_BACK = """\
    if seed_of(keys, &key_id, &public)?.is_none() {
        return Err(Refusal::KeyUnavailable);
    }
"""
DATABASE = "        let mut store = lock(store);\n"
STILL = "if current.map(|key| key.key_id) == replaced {"
UNUSED = "    if let Some(key_id) = unused {\n"
COMMIT = "            transition.commit()?;\n"


def source(name: str, old: str, new: str) -> tuple:
    """A field that is signed or recorded, from a wrong source."""
    return f"field: {name}", RELEASE, (old, new)


def request(name: str, old: str, new: str) -> tuple:
    """A field of ReqAPI from a wrong source."""
    return f"field: {name}", REQUEST, (old, new)


META = """\
            rqid: rq.rqid,
            c: rq.c,
            t_s,
            ppid: policy.pid,
            kid,
"""
RECORD = """\
            ppid: policy.pid,
            rqid: rq.rqid,
            key_id: key.key_id,
            reason,
"""
GATE = "gate_a(&Unicode18, N_MAX, kid, &m, policy, &rq.c, t_s, sk.as_ref())"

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
     ("seed_of(keys, &key_id, &prepared.public)?", "keys.get(&key_id)?")),
    ("sign: every missing seed is a lost key", RELEASE, (LOST, "            _ => Refusal::KeyLost,\n")),
    ("sign: no seed is a lost key", RELEASE, (LOST, "            _ => Refusal::KeyChanged,\n")),
    ("sign: a closed key store is a lost key", RELEASE,
     ("seed_of(keys, &key_id, &prepared.public)?", "seed_of(keys, &key_id, &prepared.public).ok().flatten()")),
    ("sign: the database waits for the key store", RELEASE,
     (SEED, "    let guard = lock(store);\n    let seed = seed_of(keys, &key_id, &prepared.public)?;\n"
      "    drop(guard);\n    let Some(seed) = seed else {\n")),
    ("sign: a failed database is a replaced key", RELEASE,
     ("let current = lock(store).current_release_key()?;", "let current = lock(store).current_release_key().ok().flatten();")),
    ("sign: a closed key store is asked again", RELEASE,
     ("seed_of(keys, &key_id, &prepared.public)?",
      "seed_of(keys, &key_id, &prepared.public).or_else(|_| seed_of(keys, &key_id, &prepared.public))?")),
    ("sign: another policy before the lost key", RELEASE,
     (SEED, "    if lock(store).current_policy()?.is_none_or(|policy| policy.pid != prepared.release.ppid) {\n"
      "        return Err(Refusal::Changed);\n    }\n" + SEED)),
    ("sign: the key that was current before the key store", RELEASE,
     (SEED, BEFORE + SEED), ("let key = transition.current_release_key()?;", "let key = before;")),
    ("sign: lost is the key that was current before the key store", RELEASE,
     (SEED, BEFORE + SEED), ("let current = lock(store).current_release_key()?;", "let current = before;")),
    ("sign: the policy that was current before the key store", RELEASE,
     (SEED, "    let before = lock(store).current_policy()?;\n" + SEED),
     ("let policy = transition.current_policy()?;", "let policy = before;")),
    ("sign: the watermark moves without a release", RELEASE,
     (CURRENT_KEY, CURRENT_KEY.replace("        return", "        transition.commit()?;\n        return"))),
    # The moment of a transition and of the snapshot.
    ("sign: the clock before the key store", RELEASE, (SEED, EARLY + SEED)),
    ("sign: the clock before the wait for the database", RELEASE,
     ("    let mut store = lock(store);\n", EARLY + "    let mut store = lock(store);\n")),
    ("prepare: the clock before the wait for the database", RELEASE, (SNAPSHOT, EARLY + SNAPSHOT)),
    ("ensure: the clock before the key store", KEY, (CREATE, EARLY + CREATE)),
    ("replace: the clock before the key store", KEY, (WORKS, EARLY + WORKS)),
    ("key: the clock before the key store", KEY, (PUT, EARLY + PUT)),
    ("key: the clock before the wait for the database", KEY, (DATABASE, EARLY + DATABASE)),
    # `sign`: what is signed, recorded and given.
    ("sign: the manifest is signed", RELEASE,
     ("seed.sign(&prepared.su)", "seed.sign(&prepared.manifest.bytes)")),
    ("sign: no record", RELEASE, ("    transition.record_release(&prepared.release)?;\n", "")),
    ("sign: a signature without the COMMIT", RELEASE,
     ("    transition.commit()?;\n", "    let _ = transition.commit();\n")),
    # `prepare`.
    ("prepare: any stored key", RELEASE, ("ReleaseKey::from_bytes(&key.public).is_none()", "false")),
    ("prepare: the request before the policy", RELEASE, (POLICY + STORED, STORED + POLICY)),
    ("prepare: the trust in the key before the request", RELEASE,
     (STORED, "    if snapshot.key.as_ref().is_some_and(|key| ReleaseKey::from_bytes(&key.public).is_none()) {\n"
      "        return Err(Refusal::Store(Error::Corrupt(\"release key\")));\n    }\n" + STORED)),
    ("prepare: the translation before the clock", RELEASE, (SNAPSHOT, TRANSLATION + SNAPSHOT)),
    ("prepare: the translation before the policy", RELEASE, (POLICY, TRANSLATION + POLICY)),
    ("prepare: the translation before the request", RELEASE, (STORED, TRANSLATION + STORED)),
    ("prepare: the translation before the trust in the key", RELEASE, (STORED, STORED + TRANSLATION)),
    ("prepare: a clock behind the watermark is an error of the database", LIB,
     ("            Error::ClockBehindWatermark => Refusal::Clock,\n", "")),
    ("prepare: without the Anchors", RELEASE, ("(&records.entry, &records.anchors)", "(&records.entry, &vec![])")),
    # `compute` and `RequestRecords::quote_request`: every field from another source.
    ("gate: a limit of one item", RELEASE, (GATE, GATE.replace("N_MAX", "1"))),
    ("gate: a limit of 99 items", RELEASE, (GATE, GATE.replace("N_MAX", "N_MAX - 1"))),
    ("gate: another address of M", RELEASE, (GATE, GATE.replace("kid", "rq.rqid"))),
    ("gate: any revision", RELEASE, (GATE, GATE.replace("&rq.c", "&idris_evidence_core::RequestContext { sel: None, ..rq.c }"))),
    ("gate: another moment", RELEASE, (GATE, GATE.replace("t_s", "policy.iss"))),
    source("Meta.rqid", META, META.replace("rq.rqid", "key.key_id")),
    source("Meta.c", META, META.replace("rq.c,", "idris_evidence_core::RequestContext { sel: None, ..rq.c },")),
    source("Meta.t_s", META, META.replace("t_s,", "t_s: policy.iss,")),
    source("Meta.ppid", META, META.replace("policy.pid", "idris_core::PolicyId(kid)")),
    source("Meta.kid", META, META.replace("kid,", "kid: rq.rqid,")),
    request("ReqAPI.rqid", "            rqid,\n", "            rqid: key.key_id,\n"),
    source("ReqAPI.c", "write_request(rq)",
           "write_request(&QuoteRequest { c: idris_evidence_core::RequestContext { loc: idris_core::Lang(0), ..rq.c }, ..*rq })"),
    request("ReqAPI.rev", "            rev: place.rev,\n", "            rev: idris_core::RevId(self.entry.obj.0),\n"),
    request("ReqAPI.aoff", "aoff: place.aoff", "aoff: 0"),
    request("ReqAPI.len", "len: place.len", "len: place.aoff"),
    request("ReqAPI.preq.fac", "fac: FacId(self.entry.obj.0)", "fac: FacId(place.rev.0)"),
    request("ReqAPI.preq.fb, always", "fallback: fb", "fallback: true"),
    request("ReqAPI.preq.fb, never", "fallback: fb", "fallback: false"),
    source("dsk", "skeleton_object(skeleton).address", "kid"),
    source("dsk of an empty skeleton", "skeleton_object(skeleton)", "skeleton_object(&[])"),
    source("dreq", "dreq: write_request(rq).address", "dreq: kid"),
    source("key_id", "        key_id: key.key_id,\n    });", "        key_id: rq.rqid,\n    });"),
    request("c.subj", "user.subj", "idris_core::SubjId(0)"),
    request("c.ter", "user.ter", "idris_core::TerrId(1)"),
    request("c.pur", "user.pur", "idris_core::PurpId(1)"),
    request("c.loc", "                loc,\n", "                loc: idris_core::Lang(0),\n"),
    request("c.loc, always Russian", "                loc,\n", "                loc: idris_core::Lang(0x72_7573),\n"),
    request("c.sel", "sel: Some(place.rev)", "sel: None"),
    source("AuditLog.rqid", RECORD, RECORD.replace("rq.rqid", "key.key_id")),
    source("AuditLog.reason", RECORD, RECORD.replace("reason,", "reason: None,")),
    ("compute: M of an unreadable skeleton has the Entry", RELEASE,
     ("entries: vec![],", "entries: vec![entry.clone()],")),
    ("compute: M of an unreadable skeleton has the Anchors", RELEASE,
     ("anchors: vec![],", "anchors: anchors.to_vec(),")),
    # The deadline.
    ("deadline: of a withheld unit too", RELEASE,
     ("        return None;\n    }\n", "        return Some(Time(policy.iss.0.saturating_add(policy.delta)));\n    }\n")),
    ("deadline: without the end of the policy", RELEASE,
     ("Some(terms.fold(end, Time::min))", "let _ = end;\n    terms.min()")),
    ("deadline: the last term", RELEASE, ("terms.fold(end, Time::min)", "terms.max().map_or(end, |t| t.min(end))")),
    ("deadline: of the quotes before a withheld one", RELEASE, ("items.iter().filter_map(", "items.iter().map_while(")),
    # Whether there is a quote to save.
    ("has_quote: a withheld one counts", RELEASE,
     ("quotes(&unit).next().is_some()", "matches!(unit, ReleaseUnit::Released { .. })")),
    ("has_quote: none", RELEASE, ("quotes(&unit).next().is_some()", "false")),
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
    ("assemble: the Entry for a quote of any other", ASSEMBLE, ("Quote(q) if q.ev == entry.id =>", "Quote(q) =>")),
    ("assemble: the Entry without a quote of it", ASSEMBLE, ("if quotes.is_empty() {", "if sk.items.is_empty() {")),
    ("assemble: the Entry only with an Anchor", ASSEMBLE,
     ("if quotes.is_empty() {", "if quotes.iter().all(|q| q.preq.is_none()) {")),
    ("assemble: the Anchors of the first quote alone", ASSEMBLE, (".iter()\n            .any(", ".iter().take(1)\n            .any(")),
    ("assemble: the Anchors of the last quote alone", ASSEMBLE,
     (".iter()\n            .any(", ".iter().rev().take(1)\n            .any(")),
    ("assemble: the place of one quote, the page of another", ASSEMBLE,
     ("q.preq.is_some_and(|p| meets(a, entry, q, &p))",
      "quotes.iter().any(|r| r.preq.is_some_and(|p| meets(a, entry, q, &p)))")),
    # `ensure_key` and `replace_key`.
    ("ensure: a key that is there is not looked for", KEY,
     ("    if lock(store).current_release_key()?.is_some() {\n        return Ok(());\n    }\n", "")),
    ("ensure: a lost key is replaced too", KEY,
     ("    if lock(store).current_release_key()?.is_some() {\n        return Ok(());\n    }\n",
      "    if lock(store).current_release_key()?.is_some() {\n        return replace_key(store, keys, clock);\n    }\n")),
    ("ensure: the key store is asked", KEY,
     ("    if lock(store).current_release_key()?.is_some() {\n",
      "    let _ = keys.get(&Digest([0; 32]));\n    if lock(store).current_release_key()?.is_some() {\n")),
    ("ensure: a key that cannot be read is there", KEY,
     ("if lock(store).current_release_key()?.is_some() {", "if !matches!(lock(store).current_release_key(), Ok(None)) {")),
    ("replace: a key that cannot be read is none", KEY,
     ("lock(store).current_release_key()? else {", "lock(store).current_release_key().ok().flatten() else {")),
    ("replace: the key that is current after the wait", KEY,
     ("    create_key(store, keys, clock, Some(key.key_id))\n",
      "    let key = lock(store).current_release_key()?;\n"
      "    create_key(store, keys, clock, key.map(|key| key.key_id))\n")),
    ("replace: a key that works", KEY, (WORKS, "")),
    ("replace: a seed of another key is taken for its own", KEY,
     ("seed_of(keys, &key.key_id, &key.public)?.is_some()", "keys.get(&key.key_id)?.is_some()")),
    ("replace: a closed key store is a lost key", KEY,
     ("seed_of(keys, &key.key_id, &key.public)?.is_some()",
      "seed_of(keys, &key.key_id, &key.public).is_ok_and(|seed| seed.is_some())")),
    ("replace: the first key is created", KEY,
     (NO_KEY, NO_KEY.replace("return Ok(());", "return create_key(store, keys, clock, None);"))),
    ("replace: the database waits for the key store", KEY,
     (WORKS, "    let guard = lock(store);\n    let kept = seed_of(keys, &key.key_id, &key.public)?;\n"
      "    drop(guard);\n    if kept.is_some() {\n        return Ok(());\n    }\n")),
    # `create_key`.
    ("key: without the reading back", KEY, (READ_BACK, "")),
    ("key: any seed is read back", KEY,
     ("seed_of(keys, &key_id, &public)?.is_none()", "keys.get(&key_id)?.is_none()")),
    ("key: a key store closed before the reading back", KEY,
     ("seed_of(keys, &key_id, &public)?.is_none()", "seed_of(keys, &key_id, &public).is_ok_and(|seed| seed.is_none())")),
    ("key: a closed key store is asked again to keep the seed", KEY,
     (PUT, PUT.replace("?;", ".or_else(|_| keys.put(&key_id, &seed))?;"))),
    ("key: a closed key store is asked again for the reading back", KEY,
     ("seed_of(keys, &key_id, &public)?.is_none()",
      "seed_of(keys, &key_id, &public).or_else(|_| seed_of(keys, &key_id, &public))?.is_none()")),
    ("key: the watermark moves without a key", KEY,
     ("            Some(key_id)\n", "            transition.commit()?;\n            Some(key_id)\n")),
    ("key: the rest of the old seed is removed before the key", KEY,
     (PUT, "    if let Some(old) = replaced {\n        let _ = keys.delete(&old);\n    }\n" + PUT)),
    ("key: the rest of the old seed is removed after a failed COMMIT", KEY,
     (COMMIT, "            if let Err(e) = transition.commit() {\n                drop(store);\n"
      "                let _ = replaced.map(|old| keys.delete(&old));\n"
      "                return Err(e.into());\n            }\n")),
    ("key: the database before the key store", KEY,
     (PUT + READ_BACK, ""), (UNUSED, PUT + READ_BACK + UNUSED)),
    ("key: the database waits for the key store", KEY,
     (PUT, "    let guard = lock(store);\n" + PUT + "    drop(guard);\n")),
    ("key: the first key of another thread is replaced", KEY, (STILL, STILL.replace(" {", " || replaced.is_none() {"))),
    ("key: the new key of another call is replaced", KEY, (STILL, STILL.replace(" {", " || replaced.is_some() {"))),
    ("key: the unused seed is left", KEY, ("            Some(key_id)\n", "            None\n")),
    ("key: the replaced seed is left", KEY, ("            replaced\n", "            None\n")),
    ("key: the old seed is removed first", KEY,
     (PUT, "    if let Some(old) = replaced {\n        keys.delete(&old)?;\n    }\n" + PUT)),
    ("key: a seed that is not removed is an error", KEY,
     ("let _ = keys.delete(&key_id);", "keys.delete(&key_id)?;")),
    ("key: replaced without the COMMIT", KEY,
     (COMMIT, "            let done = transition.commit();\n"
      "            if replaced.is_none() {\n                done?;\n            }\n")),
    ("key: its own seed is removed after a failed COMMIT", KEY,
     (COMMIT, "            if let Err(e) = transition.commit() {\n                drop(store);\n"
      "                let _ = keys.delete(&key_id);\n"
      "                return Err(e.into());\n            }\n")),
    ("lock: closed by a panic", KEY, ("unwrap_or_else(PoisonError::into_inner)", "expect(\"a mutant\")")),
]


if __name__ == "__main__":
    sys.exit(main("signer", MUTANTS, set(), opt=0,
                  needs=[f"crates/{c}" for c in ("core", "evidence-core", "codec", "package", "graphemes", "storage", "verifier")]))
