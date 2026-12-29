// SPDX-License-Identifier: MPL-2.0
//! The manifest of a skeleton: `assemble` of A1-r5 §16.1.

use std::collections::BTreeMap;

use idris_codec::SCHEMA;
use idris_evidence_core::{
    Anchor, AnchorStatus, Entry, Manifest, PageRequest, QuoteItem, Skeleton, SkeletonItem,
};

/// assemble(S, sk) of §16.1, where S is `entries` and `anchors`: the entries that a quote
/// of `sk` names, and the verified Anchors that one quote and its entry meet in the
/// revision, the facsimile asked for and some scalar. Revoked ones are taken too, for
/// whether they are the gate decides. Both ascend strictly by address, whatever the order
/// and the repetitions in S.
///
/// The address of each record has to be its own, as `read_entry` and `read_anchor` of the
/// codec give it.
pub(crate) fn assemble(sk: &Skeleton, entries: &[Entry], anchors: &[Anchor]) -> Manifest {
    let mut used_entries = BTreeMap::new();
    let mut used_anchors = BTreeMap::new();
    for item in &sk.items {
        let SkeletonItem::Quote(q) = item else {
            continue;
        };
        let Some(e) = entries.iter().find(|e| e.id == q.ev) else {
            continue;
        };
        used_entries.insert(e.id, e);
        if let Some(p) = &q.preq {
            let met = anchors.iter().filter(|a| meets(a, e, q, p));
            used_anchors.extend(met.map(|a| (a.aid, a)));
        }
    }
    Manifest {
        schema: SCHEMA,
        entries: used_entries.into_values().cloned().collect(),
        anchors: used_anchors.into_values().cloned().collect(),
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
