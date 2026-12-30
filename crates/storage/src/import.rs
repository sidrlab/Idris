// SPDX-License-Identifier: MPL-2.0
//! The import of a book package (docs/specs/book-package.md «Импорт»): one transition that
//! writes the whole package or nothing of it.

use idris_codec::{Object, content_address, text_revision_address, write_anchor};
use idris_core::{Context, Digest, FacId, ObjId, Op, RevId, Time};
use idris_evidence_core::{Anchor, PolicyDecision};
use idris_package::Package;
use rusqlite::{Connection, params};

use crate::content::{
    VERIFIED, has_anchor, read_anchors, read_facsimile, read_manifest, read_text_revision,
};
use crate::provenance::{has_provenance, insert_provenance};
use crate::{Error, Execution, Method, ObjectKind, Provenance, Shown, Store, Transition};

// The limit of Anchors (docs/specs/evidence-core.md «Пределы записей»).
/// The length of a stretch of the text, in scalars.
const STRETCH: u64 = 10_000;
/// How many Anchors of one facsimile a stretch may meet.
const ANCHORS_MAX: usize = 100;

/// The answer to an import.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Import {
    /// Everything of this package is already stored. There was no decision.
    Present,
    /// Cur does not allow to store the text, the outcome says why. Only the decision is
    /// recorded.
    Refused(PolicyDecision),
    /// The package is stored: what was not there yet was written.
    Imported,
}

/// A record of a package, under the address that the store counted from the bytes.
enum Item<'a> {
    Text(RevId, ObjId, &'a str),
    Facsimile(FacId, &'a [u8]),
    Manifest(Digest, &'a [u8]),
    Anchor(&'a Anchor, Object),
    Provenance(Provenance),
}

impl Item<'_> {
    /// Whether the record is stored. [`Error::Corrupt`] if what stands under its address is
    /// something else.
    fn is_stored(&self, conn: &Connection) -> Result<bool, Error> {
        Ok(match self {
            Item::Text(rev, ..) => read_text_revision(conn, *rev)?.is_some(),
            Item::Facsimile(fac, _) => read_facsimile(conn, *fac)?.is_some(),
            Item::Manifest(digest, _) => read_manifest(conn, *digest)?.is_some(),
            Item::Anchor(_, object) => has_anchor(conn, object.address)?,
            Item::Provenance(p) => has_provenance(conn, p)?,
        })
    }

    fn insert(&self, conn: &Connection, t: Time) -> Result<(), Error> {
        match self {
            Item::Text(rev, obj, text) => conn.execute(
                "INSERT INTO text_revision (rev, obj, body) VALUES (?1, ?2, ?3)",
                params![&rev.0.0[..], &obj.0.0[..], text.as_bytes()],
            )?,
            Item::Facsimile(fac, pdf) => conn.execute(
                "INSERT INTO facsimile_revision (fac, body) VALUES (?1, ?2)",
                params![&fac.0.0[..], pdf],
            )?,
            Item::Manifest(digest, manifest) => conn.execute(
                "INSERT INTO package_manifest (digest, body) VALUES (?1, ?2)",
                params![&digest.0[..], manifest],
            )?,
            Item::Anchor(a, object) => conn.execute(
                "INSERT INTO anchor (aid, rev, fac, st, body) VALUES (?1, ?2, ?3, ?4, ?5)",
                params![
                    &object.address.0[..],
                    &a.rev.0.0[..],
                    &a.fac.0.0[..],
                    VERIFIED,
                    object.bytes
                ],
            )?,
            Item::Provenance(p) => return insert_provenance(conn, t, p),
        };
        Ok(())
    }
}

/// The records of a package, in the order in which they are written: the schema takes a PDF
/// only after its text.
pub(crate) struct Records<'a> {
    rev: RevId,
    fac: FacId,
    items: Vec<Item<'a>>,
}

impl<'a> Records<'a> {
    pub(crate) fn of(package: &'a Package) -> Records<'a> {
        let digest = content_address(package.manifest());
        let fac = FacId(content_address(package.pdf()));
        let obj = ObjId(fac.0);
        let rev = text_revision_address(obj, package.text());
        let mut objects = vec![
            (ObjectKind::TextRevision, rev.0),
            (ObjectKind::FacsimileRevision, fac.0),
        ];
        let mut items = vec![
            Item::Text(rev, obj, package.text()),
            Item::Facsimile(fac, package.pdf()),
            Item::Manifest(digest, package.manifest()),
        ];
        for anchor in package.anchors() {
            let object = write_anchor(anchor);
            objects.push((ObjectKind::Anchor, object.address));
            items.push(Item::Anchor(anchor, object));
        }
        for (kind, obj) in objects {
            items.push(Item::Provenance(Provenance {
                obj,
                kind,
                method: Method::PackageImport,
                source: digest,
            }));
        }
        Records { rev, fac, items }
    }
}

impl Store {
    /// Store `package` if Cur allows storage of its text in the context `ctx`, all of it in
    /// one transition or nothing.
    ///
    /// What is already stored is read first: [`Error::Corrupt`] if it is damaged, and it is
    /// not replaced by the bytes of the package. If something is missing, Cur decides:
    /// [`Error::NoPolicy`] and [`Error::NotFresh`] as in [`Transition::decide`].
    /// [`Error::AnchorLimit`] if the Anchors of the package together with those of the store,
    /// the revoked ones too, stand too close. An Anchor that Cur has revoked is stored like
    /// any other.
    pub fn import_package(
        &mut self,
        clock: impl FnOnce() -> Time,
        ctx: &Context,
        package: &Package,
    ) -> Result<Import, Error> {
        let records = Records::of(package);
        let mut tr = self.begin(clock)?;
        let answer = tr.import(ctx, &records)?;
        tr.commit()?;
        Ok(answer)
    }
}

impl Transition<'_> {
    pub(crate) fn import(&mut self, ctx: &Context, records: &Records<'_>) -> Result<Import, Error> {
        let missing = self.step(|tx, _| {
            let mut missing = Vec::new();
            for item in &records.items {
                if !item.is_stored(tx)? {
                    missing.push(item);
                }
            }
            Ok(missing)
        })?;
        if missing.is_empty() {
            return Ok(Import::Present);
        }
        let (decision, d) = self.decide(Op::Storage, ctx, records.rev)?;
        if d.outcome != PolicyDecision::Allow {
            return Ok(Import::Refused(d.outcome));
        }
        self.execute(&Execution {
            decision,
            ctx: d.ctx,
            op: d.op,
            obj: d.obj,
            ppid: d.ppid,
            shown: Shown::Object,
        })?;
        self.step(|tx, t| {
            for item in missing {
                item.insert(tx, t)?;
            }
            let mut anchors = read_anchors(tx, records.rev)?;
            anchors.retain(|a| a.fac == records.fac);
            if !within_limit(&anchors) {
                return Err(Error::AnchorLimit);
            }
            Ok(Import::Imported)
        })
    }
}

/// Whether no stretch of [`STRETCH`] scalars meets more than [`ANCHORS_MAX`] of `anchors`,
/// which are of one revision and one facsimile and not empty.
///
/// Moving a stretch to the right loses an Anchor only when the stretch starts at its end, so
/// some fullest stretch starts at the last scalar of an Anchor. It meets the Anchors that
/// start before its end, less those that have ended by its start. For the stretch at the end
/// number i, counted from 0 in ascending order, i Anchors have ended; so there are too many
/// when the start number i + 100 is still before its end. Among equal ends the first one
/// decides, and the others demand less.
pub(crate) fn within_limit(anchors: &[Anchor]) -> bool {
    // A package keeps the Anchors within its text, so off + len does not overflow.
    let mut starts: Vec<u64> = anchors.iter().map(|a| a.off).collect();
    let mut ends: Vec<u64> = anchors.iter().map(|a| a.off + a.len).collect();
    starts.sort_unstable();
    ends.sort_unstable();
    starts
        .iter()
        .skip(ANCHORS_MAX)
        .zip(&ends)
        .all(|(start, end)| *start >= end - 1 + STRETCH)
}
