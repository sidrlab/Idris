// SPDX-License-Identifier: MPL-2.0
//! The manifest of a skeleton: `assemble` of A1-r5 §16.1.

use idris_codec::SCHEMA;
use idris_evidence_core::{
    Anchor, AnchorStatus, Entry, Manifest, PageRequest, QuoteItem, Skeleton, SkeletonItem,
};

/// assemble(S, sk) of §16.1, where S is `entry` and `anchors`: the entry, if a quote of `sk`
/// names it, and the verified Anchors that one such quote meets in the revision, the facsimile
/// asked for and some scalar. Revoked ones are taken too, for whether they are the gate
/// decides.
///
/// `anchors` have to ascend strictly by address, as [`anchors`](idris_storage::Store::anchors)
/// of the store gives them, and then those of the manifest do.
pub(crate) fn assemble(sk: &Skeleton, entry: &Entry, anchors: &[Anchor]) -> Manifest {
    let quotes: Vec<&QuoteItem> = sk
        .items
        .iter()
        .filter_map(|item| match item {
            SkeletonItem::Quote(q) if q.ev == entry.id => Some(q),
            _ => None,
        })
        .collect();
    let met = |a: &&Anchor| {
        quotes
            .iter()
            .any(|q| q.preq.is_some_and(|p| meets(a, entry, q, &p)))
    };
    Manifest {
        schema: SCHEMA,
        entries: if quotes.is_empty() {
            vec![]
        } else {
            vec![entry.clone()]
        },
        anchors: anchors.iter().filter(met).cloned().collect(),
    }
}

/// The condition of §16.1 on the Anchor `a` for the quote `q` of the entry `e` with the
/// request `p`. The spans [a.off, a.off + a.len) and [e.base + q.off, + q.len) share a
/// scalar when the later start is before the earlier end; an empty one shares none.
fn meets(a: &Anchor, e: &Entry, q: &QuoteItem, p: &PageRequest) -> bool {
    let start = after(u128::from(e.base), q.off);
    let end = after(start, q.len);
    let a_start = u128::from(a.off);
    let a_end = after(a_start, a.len);
    matches!(a.st, AnchorStatus::Verified)
        && a.rev == e.rev
        && a.fac == p.fac
        && start.max(a_start) < end.min(a_end)
}

/// `at` + `n`. Exact: the sum of three u64 is far below the end of u128.
fn after(at: u128, n: u64) -> u128 {
    at.saturating_add(u128::from(n))
}
