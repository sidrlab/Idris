// SPDX-License-Identifier: MPL-2.0
//! The checks of a book package, in the order of [`Refusal`], and what comes out of them.

use idris_codec::{
    Origin, OriginKind, OriginMethod, content_address, text_revision_address, write_anchor,
    write_origin,
};
use idris_core::{
    AnchorId, BasisId, Digest, FacId, ObjId, Op, OriginId, PageIdx, RevId, ReviewerId,
};
use idris_evidence_core::{Anchor, AnchorBasis, AnchorStatus};
use sha2::{Digest as _, Sha256};

use crate::form::{Form, PageAnchors, Span};
use crate::json::Json;

// The longest manifest, text and PDF, in bytes. Not part of the scheme: they may grow.
const MANIFEST_MAX: usize = 1 << 20;
const TEXT_MAX: usize = 4 << 20;
const PDF_MAX: usize = 64 << 20;
/// The longest printed number of a page, in scalars.
const LABEL_MAX: usize = 32;

// The numbers of the scheme 1 (the contract, «Номера»), one of each so far.
/// The explicit permission `B1` of the pair 2832482.
const BASIS: u64 = 1;
/// One reader compared the text with the facsimile line by line.
const METHOD: u64 = 1;
/// The owner of the project.
const REVIEWER: u64 = 1;

/// The operations of docs/specs/security.md; a record of rights has each of them once.
const OPERATIONS: [(&str, Op); 11] = [
    ("discovery", Op::Discovery),
    ("remote view", Op::RemoteView),
    ("citation", Op::Citation),
    ("storage", Op::Storage),
    ("index", Op::Index),
    ("OCR", Op::Ocr),
    ("external model", Op::ExternalModel),
    ("translation", Op::Translation),
    ("offline", Op::Offline),
    ("export", Op::Export),
    ("redistribution", Op::Redistribution),
];

/// Why a package is not read: the first check that fails. The variants stand in the order of
/// the checks, except that `TooLarge` is also for the files. `Missing`, `TooLarge` and
/// `Digest` are checked for the text and then for the PDF, and only after both `Text`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The manifest is over 1 MiB, the text over 4 MiB or the PDF over 64 MiB.
    TooLarge,
    /// The manifest is not JSON in UTF-8. A field that is read is not there, is repeated or
    /// has another type; but without `rights` or a needed `basis` it is `Rights`, and without
    /// `page_anchors` `AnchorStatus`. The format is not 1. The attribution is empty or over
    /// 500 scalars. Two text revisions have one `id`, or none has the one that the package
    /// names.
    Manifest,
    /// A path has not the form that [`read_package`] describes and could lead out of the
    /// package.
    Path,
    /// There is no record of rights, or it has not each of the 11 operations exactly once. A
    /// decision or a condition is unknown. An operation is allowed without a basis, or a basis
    /// is not in `bases`. A number in `bases` is not one of the scheme.
    Rights,
    /// The text revision has no `page_anchors`, or their status is not verified, or their
    /// method or reviewer is not one of the scheme.
    AnchorStatus,
    /// The package has no such file.
    Missing,
    /// The SHA-256 of the file or the size of the PDF is not the one of the manifest.
    Digest,
    /// The text is not UTF-8, is empty or has another number of scalars.
    Text,
    /// There are no Anchors. Or one of them is empty, starts before the end of the one before
    /// it, ends after the text, has a page that the PDF does not have, counted from 1, or a
    /// label over 32 scalars.
    Anchor,
}

/// A book package that has passed every check, with the addresses of what is in it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Package {
    manifest: Vec<u8>,
    attribution: String,
    text: String,
    rev: RevId,
    pdf: Vec<u8>,
    obj: ObjId,
    anchors: Vec<Anchor>,
    pub(crate) allowed: Vec<Allowed>,
}

/// A line of the record of rights whose decision is Allow.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Allowed {
    pub(crate) op: Op,
    pub(crate) basis: BasisId,
    pub(crate) conditions: Vec<Condition>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Condition {
    Attribution,
    Unchanged,
    NoTraining,
    OriginalShownUnchanged,
}

impl Package {
    /// The bytes of the manifest, as they came: what is not read in them is kept with them.
    #[must_use]
    pub fn manifest(&self) -> &[u8] {
        &self.manifest
    }

    /// The digest of the package, `source` in Provenance: the address of the manifest, which
    /// has the checksums of both files.
    #[must_use]
    pub fn digest(&self) -> Digest {
        content_address(&self.manifest)
    }

    /// The line that names the source, to be shown with a quote.
    #[must_use]
    pub fn attribution(&self) -> &str {
        &self.attribution
    }

    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// The address of the text together with the PDF that it was taken from.
    #[must_use]
    pub fn rev(&self) -> RevId {
        self.rev
    }

    #[must_use]
    pub fn pdf(&self) -> &[u8] {
        &self.pdf
    }

    /// The address of the PDF as the source of the text.
    #[must_use]
    pub fn obj(&self) -> ObjId {
        self.obj
    }

    /// The address of the PDF as the facsimile: the number is that of [`Package::obj`].
    #[must_use]
    pub fn fac(&self) -> FacId {
        FacId(self.obj.0)
    }

    /// The verified Anchors in the order of the text, at least one. They do not overlap, but
    /// there may be scalars without an Anchor. The page of an Anchor counts from 0.
    #[must_use]
    pub fn anchors(&self) -> &[Anchor] {
        &self.anchors
    }
}

/// The package with the manifest `manifest` and the files that `file` gives by their paths
/// in it, or the first [`Refusal`].
///
/// `file` is asked for the text and then for the PDF, each once at most, and only when the
/// manifest itself is right. A path has only the signs `A–Z a–z 0–9 . _ - /`, does not start
/// with `/` and does not contain `..`; it is relative to the folder of the manifest. `None`
/// means that there is no such file. A failure to read it the caller has to tell apart
/// itself.
///
/// That the PDF is a PDF, has so many pages and shows this text is not checked: that is the
/// word of the manifest.
pub fn read_package(
    manifest: Vec<u8>,
    mut file: impl FnMut(&str) -> Option<Vec<u8>>,
) -> Result<Package, Refusal> {
    if manifest.len() > MANIFEST_MAX {
        return Err(Refusal::TooLarge);
    }
    let json = Json::read(&manifest)?;
    let form = Form::read(&json)?;
    if !is_path(form.text.path) || !is_path(form.pdf.path) {
        return Err(Refusal::Path);
    }
    let allowed = rights(&form).ok_or(Refusal::Rights)?;
    let spans = verified_spans(&form).ok_or(Refusal::AnchorStatus)?;

    let mut take = |path: &str, sha256: &str, max: usize| {
        let bytes = file(path).ok_or(Refusal::Missing)?;
        if bytes.len() > max {
            Err(Refusal::TooLarge)
        } else if hex(&Sha256::digest(&bytes)) != sha256 {
            Err(Refusal::Digest)
        } else {
            Ok(bytes)
        }
    };
    let text = take(form.text.path, form.text.sha256, TEXT_MAX)?;
    let pdf = take(form.pdf.path, form.pdf.sha256, PDF_MAX)?;
    if pdf.len() as u64 != form.pdf.bytes {
        return Err(Refusal::Digest);
    }
    let text = String::from_utf8(text).map_err(|_| Refusal::Text)?;
    if text.is_empty() || text.chars().count() as u64 != form.text.scalars {
        return Err(Refusal::Text);
    }

    let obj = ObjId(content_address(&pdf));
    let rev = text_revision_address(obj, &text);
    let anchors = anchors(spans, &form, rev, FacId(obj.0)).ok_or(Refusal::Anchor)?;
    let attribution = form.attribution.to_owned();
    Ok(Package {
        manifest,
        attribution,
        text,
        rev,
        pdf,
        obj,
        anchors,
        allowed,
    })
}

/// [`Package::attribution`] of a package of which only the manifest is at hand, read as by
/// [`read_package`]. The one refusal is [`Refusal::Manifest`], and the manifest of a package
/// that was read before never has it.
pub fn attribution(manifest: &[u8]) -> Result<String, Refusal> {
    Ok(Form::read(&Json::read(manifest)?)?.attribution.to_owned())
}

fn is_path(path: &str) -> bool {
    let sign = |c: u8| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'-' | b'/');
    !path.is_empty() && !path.starts_with('/') && !path.contains("..") && path.bytes().all(sign)
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// The lines that allow something; `None` when the record is not right.
fn rights(form: &Form) -> Option<Vec<Allowed>> {
    let lines = form.rights.as_ref()?;
    // As many lines as there are operations, and a line for each: none is there twice, and
    // none is unknown.
    if lines.len() != OPERATIONS.len() || form.bases.values().any(|number| *number != BASIS) {
        return None;
    }
    let mut allowed = Vec::new();
    for (name, op) in OPERATIONS {
        let line = lines.iter().find(|line| line.operation == name)?;
        let conditions = line
            .conditions
            .iter()
            .map(|c| condition(c))
            .collect::<Option<_>>()?;
        let basis = match line.basis {
            Some(name) => Some(BasisId(*form.bases.get(name)?)),
            None => None,
        };
        match line.decision {
            "allow" => allowed.push(Allowed {
                op,
                basis: basis?,
                conditions,
            }),
            "deny" | "unknown" => {}
            _ => return None,
        }
    }
    Some(allowed)
}

fn condition(name: &str) -> Option<Condition> {
    match name {
        "attribution" => Some(Condition::Attribution),
        "unchanged" => Some(Condition::Unchanged),
        "no training" => Some(Condition::NoTraining),
        "original shown unchanged" => Some(Condition::OriginalShownUnchanged),
        _ => None,
    }
}

fn verified_spans<'a>(form: &'a Form) -> Option<&'a [Span<'a>]> {
    match form.text.anchors.as_ref()? {
        PageAnchors {
            status: "verified",
            method: METHOD,
            reviewer: REVIEWER,
            spans,
        } => Some(spans),
        _ => None,
    }
}

/// The Anchors of `spans` with their addresses; `None` when there are none or one is wrong.
fn anchors(spans: &[Span], form: &Form, rev: RevId, fac: FacId) -> Option<Vec<Anchor>> {
    let origin = Origin {
        kind: OriginKind::Anchor,
        method: OriginMethod::PackageImport,
        source: fac.0,
    };
    let prov = OriginId(write_origin(&origin).address);
    let mut anchors = Vec::new();
    let mut end_before = 0;
    for span in spans {
        let len = span.end.checked_sub(span.start)?;
        if len == 0
            || span.start < end_before
            || span.end > form.text.scalars
            || span.page > form.pdf.pages
            || span.label.chars().count() > LABEL_MAX
        {
            return None;
        }
        end_before = span.end;
        let mut anchor = Anchor {
            // Set below: the address does not depend on it.
            aid: AnchorId(Digest([0; 32])),
            rev,
            off: span.start,
            len,
            fac,
            page: PageIdx(span.page.checked_sub(1)?),
            label: span.label.chars().collect(),
            st: AnchorStatus::Verified,
            basis: AnchorBasis {
                method: METHOD,
                reviewer: Some(ReviewerId(REVIEWER)),
                prov,
            },
        };
        anchor.aid = AnchorId(write_anchor(&anchor).address);
        anchors.push(anchor);
    }
    (!anchors.is_empty()).then_some(anchors)
}
