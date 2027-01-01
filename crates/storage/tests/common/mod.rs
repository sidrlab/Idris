// SPDX-License-Identifier: MPL-2.0
//! Helpers shared by the storage tests.
#![allow(dead_code, reason = "each test program uses a part of it")]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// A fresh empty directory under the system temp dir, removed on drop.
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(name: &str) -> TempDir {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "idris-storage-{}-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed),
            name
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        TempDir(dir)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn db(&self) -> PathBuf {
        self.0.join("core.sqlite")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

use idris_codec::{Object, write_policy};
use idris_core::{
    AnchorId, BasisId, Context, Digest, EvId, Op, PolicyId, PurpId, RevId, RuleId, SubjId, TerrId,
    Time,
};
use idris_evidence_core::{Effect, Pat, Policy, Rule};
use idris_package::{Package, read_package};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

pub fn ev(n: u8) -> EvId {
    EvId(Digest([n; 32]))
}

pub fn anchor(n: u8) -> AnchorId {
    AnchorId(Digest([n; 32]))
}

/// The object of a revision of Π with Δ = [`DELTA`] and these revocations.
pub fn policy(iss: u64, rve: &[(EvId, u64)], rva: &[(AnchorId, u64)]) -> Object {
    policy_with_delta(iss, DELTA, rve, rva)
}

pub fn policy_with_delta(
    iss: u64,
    delta: u64,
    rve: &[(EvId, u64)],
    rva: &[(AnchorId, u64)],
) -> Object {
    write_policy(&Policy {
        rve: rve.iter().map(|&(e, t)| (e, Time(t))).collect(),
        rva: rva.iter().map(|&(a, t)| (a, Time(t))).collect(),
        ..with_rules(iss, delta, vec![])
    })
}

/// Π without revocations.
pub fn with_rules(iss: u64, delta: u64, rules: Vec<Rule>) -> Policy {
    Policy {
        pid: PolicyId(Digest([0; 32])),
        iss: Time(iss),
        delta,
        rules,
        rvb: vec![],
        rvo: vec![],
        rve: vec![],
        rva: vec![],
        auth: vec![],
    }
}

/// The rule `rid` about `op` with `obj` for everyone, in force in [0, `until`).
pub fn rule(rid: u64, eff: Effect, op: Op, obj: RevId, until: u64) -> Rule {
    Rule {
        rid: RuleId(rid),
        eff,
        subj: Pat::Any,
        obj: Pat::OneOf(vec![obj]),
        ter: Pat::Any,
        pur: Pat::Any,
        op,
        prv: Pat::Any,
        basis: BasisId(1),
        from: Time(0),
        until: Time(until),
    }
}

pub fn rev(n: u8) -> RevId {
    RevId(Digest([n; 32]))
}

pub fn pid(object: &Object) -> PolicyId {
    PolicyId(object.address)
}

pub const DELTA: u64 = 100_000;

/// ε of the tests (ticks): large, so only the dedicated test hits it.
pub const EPS: u64 = 1_000_000;

/// The context of the first installation: no release key yet, the purpose «personal».
pub const CTX: Context = Context {
    subj: SubjId(0),
    ter: TerrId(0),
    pur: PurpId(0),
};

/// The last moment of the store: a rule with this `until` does not end.
pub const FOREVER: u64 = i64::MAX as u64;

/// Π from `iss` for `delta` that allows storage of every revision of `texts` until the moment
/// beside it, with the revocations `rvo` of revisions.
pub fn storage_policy(
    iss: u64,
    delta: u64,
    texts: &[(RevId, u64)],
    rvo: &[(RevId, u64)],
) -> Policy {
    let rules = (1..)
        .zip(texts)
        .map(|(rid, (rev, until))| rule(rid, Effect::Allow, Op::Storage, *rev, *until))
        .collect();
    Policy {
        rvo: rvo.iter().map(|&(rev, t)| (rev, Time(t))).collect(),
        ..with_rules(iss, delta, rules)
    }
}

const PAIR: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../fixtures/source/islamhouse-2832482"
);

/// The Anchors of the pair in its manifest.
const SPANS: &str = "/text_revisions/1/page_anchors/spans";

/// The pair 2832482 as it is in git.
pub fn pair() -> Package {
    let manifest = std::fs::read(Path::new(PAIR).join("manifest.json")).unwrap();
    read_package(manifest, pair_file).unwrap()
}

/// The pair with a mistake: the text of the page 12 is tied to the page 13.
pub fn pair_with_a_wrong_page() -> Package {
    let manifest = std::fs::read(Path::new(PAIR).join("manifest.json")).unwrap();
    let mut manifest: Value = serde_json::from_slice(&manifest).unwrap();
    let span = &mut manifest.pointer_mut(SPANS).unwrap()[9];
    assert_eq!(span["page"], 12);
    span["page"] = 13.into();
    span["label"] = "١٢".into();
    read_package(manifest.to_string().into_bytes(), pair_file).unwrap()
}

fn pair_file(path: &str) -> Option<Vec<u8>> {
    std::fs::read(Path::new(PAIR).join(path)).ok()
}

/// A package with an Anchor on the first page for each range [start, end) of `spans`; `name`
/// is only in the manifest, as the line of the source, so it gives another version of the same
/// package.
pub fn package(name: &str, pdf: &[u8], text: &str, spans: &[(u64, u64)]) -> Package {
    package_with_label(name, pdf, text, spans, "1")
}

/// As [`package`]; with another `label` every Anchor has another address.
pub fn package_with_label(
    name: &str,
    pdf: &[u8],
    text: &str,
    spans: &[(u64, u64)],
    label: &str,
) -> Package {
    let spans: Vec<_> = spans.iter().map(|&(s, e)| (1, s, e, label)).collect();
    package_with_pages(name, pdf, text, &spans)
}

/// As [`package`]; each of `spans` is a page, counted from 1, its range and its label.
pub fn package_with_pages(
    name: &str,
    pdf: &[u8],
    text: &str,
    spans: &[(u64, u64, u64, &str)],
) -> Package {
    let pages = spans.iter().map(|(page, ..)| *page).max();
    let sha256 = |b: &[u8]| -> String {
        let digest = Sha256::digest(b);
        digest.iter().map(|b| format!("{b:02x}")).collect()
    };
    let operations = [
        "discovery",
        "remote view",
        "citation",
        "storage",
        "index",
        "OCR",
        "external model",
        "translation",
        "offline",
        "export",
        "redistribution",
    ];
    let rights: Vec<Value> = operations
        .iter()
        .map(|op| json!({ "operation": op, "decision": "unknown", "conditions": [] }))
        .collect();
    let spans: Vec<Value> = spans
        .iter()
        .map(|(page, start, end, label)| {
            json!({ "page": page, "start": start, "end": end, "label": label })
        })
        .collect();
    let manifest = json!({
        "package": { "format": 1, "text_revision": "text", "attribution": name },
        "facsimile_revision": {
            "path": "book.pdf", "bytes": pdf.len(), "sha256": sha256(pdf), "pages": pages,
        },
        "bases": { "B1": 1 },
        "rights": rights,
        "text_revisions": [{
            "id": "text", "path": "text.txt", "sha256": sha256(text.as_bytes()),
            "scalars": text.chars().count(),
            "page_anchors": { "status": "verified", "method": 1, "reviewer": 1, "spans": spans },
        }],
    });
    let file = |path: &str| match path {
        "book.pdf" => Some(pdf.to_vec()),
        "text.txt" => Some(text.as_bytes().to_vec()),
        _ => None,
    };
    read_package(manifest.to_string().into_bytes(), file).unwrap()
}

/// Whether some piece of `content` is in one of the files of the database `db`. SQLite cuts a
/// long value into pages, so the pieces are short.
pub fn leaves_a_trace(db: &Path, content: &[u8]) -> bool {
    const PIECE: usize = 48;
    let pieces: std::collections::HashSet<&[u8]> = content
        .as_chunks::<PIECE>()
        .0
        .iter()
        .filter(|piece| piece.iter().any(|b| *b != piece[0]))
        .map(|piece| &piece[..])
        .collect();
    assert!(!pieces.is_empty());
    let files = std::fs::read_dir(db.parent().unwrap()).unwrap();
    files
        .map(|file| std::fs::read(file.unwrap().path()).unwrap())
        .any(|bytes| bytes.windows(PIECE).any(|window| pieces.contains(window)))
}
