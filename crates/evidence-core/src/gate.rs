// SPDX-License-Identifier: MPL-2.0
//! The release of a unit: gate_a of A1-r5 Def. 10.4, `GateA.gate_a` of the
//! model, for a skeleton without translations.

use idris_core::{Digest, PolicyId, PropId, Time, UnitId};

use crate::admit::admit_q;
use crate::boundary::Graphemes;
use crate::page::contains;
use crate::snapshot::{listed, well_formed};
use crate::{Manifest, Policy, QuoteItem, QuoteOut, QuoteRefusal, RequestContext};

/// The request for a unit, Sk of Def. 7.1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Skeleton {
    pub uid: UnitId,
    pub items: Vec<SkeletonItem>,
}

/// SItem of Def. 7.1 without ST, the request for a translation: this version of
/// the product has none. A skeleton that contains one must not reach the gate:
/// the caller refuses it itself, without a signed unit. Neither `Unknown` nor
/// `None` in its place is right, for A1-r5 knows this kind.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SkeletonItem {
    Quote(QuoteItem),
    /// SX: a kind this schema does not know. The gate does not read `body`.
    Unknown {
        pid: PropId,
        tag: u64,
        body: Vec<u8>,
    },
}

/// Unit of Def. 9.1, the answer of the gate before it is signed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReleaseUnit {
    /// The items answer those of the skeleton one to one, in the same order.
    Released {
        header: UnitHeader,
        items: Vec<ReleaseItem>,
    },
    /// Nothing is released, only the reason.
    Withheld(UnitRefusal),
}

/// What all items of a unit were decided on, h of Def. 9.1.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnitHeader {
    pub uid: UnitId,
    pub kid: Digest,
    pub ppid: PolicyId,
    pub c: RequestContext,
    /// The moment t of the decision; the name is `at` for the translation to
    /// Rocq, as in `policy::Req`.
    pub at: Time,
}

/// Item of Def. 9.1: the kind, KQ or KX, together with the decision. A refusal
/// here withholds this item alone.
#[allow(
    clippy::large_enum_variant,
    reason = "a unit has at most n_max items, and nearly all of them are quotes"
)]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReleaseItem {
    Quote {
        pid: PropId,
        decision: Result<QuoteOut, QuoteRefusal>,
    },
    /// Withheld as unsupported_type.
    Unknown { pid: PropId, tag: u64 },
}

/// The reasons of Def. 9.2 that withhold the whole unit. The model has one more,
/// invalid_context of G5: every `RequestContext` satisfies it by type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnitRefusal {
    /// G1: the bytes of the skeleton were not decoded.
    MalformedUnit,
    /// G2: the manifest violates one of K1-K7, even if in an entry or an Anchor
    /// that no item needs.
    InvalidSnapshot,
    /// G3: a rule number is repeated, the term of a rule or of the policy is
    /// empty, or the end of the policy exceeds u64.
    InvalidPolicy,
    /// G4: the policy has ended at t or has not begun.
    StalePolicy,
    /// G6: an item number is repeated, or there are more than n_max items.
    InvalidUnit,
}

/// wf_Π(Π) of Def. 5.4; the widths, that is the bounds of numbers and lengths,
/// hold by type.
fn valid_policy(pi: &Policy) -> bool {
    if pi.delta == 0 || pi.iss.0.checked_add(pi.delta).is_none() {
        return false;
    }
    let mut seen = Vec::new();
    for r in pi.rules.iter() {
        if listed(&seen, &r.rid) || r.until.0 <= r.from.0 {
            return false;
        }
        seen.push(r.rid);
    }
    true
}

/// wf_unit(sk) of Def. 7.1; the widths hold by type, and the condition on the
/// references of ST has nothing to check.
fn valid_skeleton(n_max: u64, sk: &Skeleton) -> bool {
    // First, so that the work below is at most the square of n_max.
    if sk.items.len() as u64 > n_max {
        return false;
    }
    let mut seen = Vec::new();
    for s in sk.items.iter() {
        let pid = match s {
            SkeletonItem::Quote(q) => q.pid,
            SkeletonItem::Unknown { pid, .. } => *pid,
        };
        if listed(&seen, &pid) {
            return false;
        }
        seen.push(pid);
    }
    true
}

/// G7 and G8: the answer to each item, in order.
fn decide<G: Graphemes>(
    g: &G,
    kid: Digest,
    m: &Manifest,
    pi: &Policy,
    c: &RequestContext,
    t: Time,
    l: &[SkeletonItem],
) -> Vec<ReleaseItem> {
    let mut out = Vec::new();
    for s in l.iter() {
        let item = match s {
            SkeletonItem::Quote(q) => ReleaseItem::Quote {
                pid: q.pid,
                decision: admit_q(g, kid, m, pi, c, t, q),
            },
            SkeletonItem::Unknown { pid, tag, .. } => ReleaseItem::Unknown {
                pid: *pid,
                tag: *tag,
            },
        };
        out.push(item);
    }
    out
}

/// gate_a of Def. 10.4: the unit that answers the skeleton `sk`, or the reason
/// of the first of the steps G1-G6 that fails. `sk` is `None` when its bytes
/// were not decoded, `kid` is the digest of `m`, `g` the parameter gbw and
/// `n_max` the parameter N_max of the schema.
///
/// The answer is that of the model on every input, `g` being pure: where
/// `admit_q` alone differs from the model, G2 has refused. A skeleton with ST
/// has no representation here.
///
/// The answer means what A1-r5 says only if the caller has decoded and
/// addressed all inputs canonically, assembled `m` from this `sk` (the entries
/// that its quotes name and the verified Anchors of the pages they ask for, no
/// others: a fault in any entry or Anchor withholds the whole unit), taken `m`,
/// `pi`, `c` and `t` from one snapshot, and `kid`, `n_max` and `g` belong to `m`
/// and its schema. Nothing here checks that; `m.schema` is not even read.
///
/// The product calls this function and never a step of it, such as `admit_q`:
/// each trusts the checks made before it.
#[allow(
    clippy::too_many_arguments,
    reason = "the inputs of Def. 10.4; no two have the same type"
)]
#[must_use]
pub fn gate_a<G: Graphemes>(
    g: &G,
    n_max: u64,
    kid: Digest,
    m: &Manifest,
    pi: &Policy,
    c: &RequestContext,
    t: Time,
    sk: Option<&Skeleton>,
) -> ReleaseUnit {
    // G1
    let Some(sk) = sk else {
        return ReleaseUnit::Withheld(UnitRefusal::MalformedUnit);
    };
    // G2
    if !well_formed(g, m) {
        return ReleaseUnit::Withheld(UnitRefusal::InvalidSnapshot);
    }
    // G3
    if !valid_policy(pi) {
        return ReleaseUnit::Withheld(UnitRefusal::InvalidPolicy);
    }
    // G4: t ∈ [iss, iss + Δ). G5 holds by type.
    if !contains(pi.iss.0, pi.delta, t.0) {
        return ReleaseUnit::Withheld(UnitRefusal::StalePolicy);
    }
    // G6
    if !valid_skeleton(n_max, sk) {
        return ReleaseUnit::Withheld(UnitRefusal::InvalidUnit);
    }

    // G7-G9
    ReleaseUnit::Released {
        header: UnitHeader {
            uid: sk.uid,
            kid,
            ppid: pi.pid,
            c: *c,
            at: t,
        },
        items: decide(g, kid, m, pi, c, t, &sk.items),
    }
}
