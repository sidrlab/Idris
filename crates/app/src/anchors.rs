// SPDX-License-Identifier: MPL-2.0
//! The Anchors in force and the pages that they name (docs/specs/quote-path.md «Страница»).

use idris_core::{FacId, RevId, Time};
use idris_evidence_core::Anchor;
use idris_storage::Transition;

use crate::{Page, Unavailable};

/// An Anchor in force.
pub(crate) struct Held {
    pub(crate) anchor: Anchor,
    /// When Cur revokes it, if it does.
    until: Option<Time>,
}

impl Held {
    /// Whether the scalar number `at` of the text is in it.
    pub(crate) fn covers(&self, at: u64) -> bool {
        at.checked_sub(self.anchor.off)
            .is_some_and(|past| past < self.anchor.len)
    }
}

/// The Anchors of the text `rev` and its PDF `fac` that Cur has not revoked at the moment of
/// `tr`, in the order of the text. [`Unavailable::Missing`] if the text is not stored any more:
/// its Anchors stay.
pub(crate) fn in_force(
    tr: &Transition<'_>,
    rev: RevId,
    fac: FacId,
) -> Result<Vec<Held>, Unavailable> {
    if !tr.has_text_revision(rev)? {
        return Err(Unavailable::Missing);
    }
    // Without Cur no text was ever stored.
    let revoked = tr.policy()?.ok_or(Unavailable::Failed)?.rva;
    let mut anchors = tr.anchors(rev)?;
    anchors.retain(|anchor| anchor.fac == fac);
    anchors.sort_by_key(|anchor| anchor.off);
    let held = anchors.into_iter().filter_map(|anchor| {
        let of_it = revoked.iter().filter(|(aid, _)| *aid == anchor.aid);
        let until = of_it.map(|(_, since)| *since).min();
        until
            .is_none_or(|since| since > tr.time())
            .then_some(Held { anchor, until })
    });
    Ok(held.collect())
}

/// The page that all of `anchors` name, and the moment when the first of them is revoked.
/// `None` if there are none, or they name different pages.
pub(crate) fn page_of<'a>(anchors: impl Iterator<Item = &'a Held>) -> Option<(Page, Option<Time>)> {
    let anchors: Vec<&Held> = anchors.collect();
    let page = anchors.first()?.anchor.page;
    if anchors.iter().any(|held| held.anchor.page != page) {
        return None;
    }
    let labels = labels(anchors.iter().map(|held| &held.anchor));
    let until = anchors.iter().filter_map(|held| held.until).min();
    Some((Page { page, labels }, until))
}

/// The labels of `anchors` in their order, each once; there may be none.
pub(crate) fn labels<'a>(anchors: impl Iterator<Item = &'a Anchor>) -> Vec<String> {
    let mut labels = Vec::new();
    for anchor in anchors {
        let label: String = anchor.label.iter().collect();
        if !label.is_empty() && !labels.contains(&label) {
            labels.push(label);
        }
    }
    labels
}
