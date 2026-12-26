// SPDX-License-Identifier: MPL-2.0
//! The release manifest M (A1-r5 §3) and the lookup of an Entry by address.
//!
//! Fields stand in the order of the model (rocq/Types.v) under the names of
//! A1-r5 §3; `entries` and `anchors` are E and A there. The model prefixes some
//! names: `eid`, `erev`, `eobj`, `arev`, `aoff`, `alen`, `ast`. Text is an array
//! of Unicode scalar values, so every offset and length counts scalars.

use idris_core::{AnchorId, EvId, FacId, ObjId, OriginId, PageIdx, RevId, ReviewerId};

/// An immutable fragment of a TextRevision R with its context (Def. 3.2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Entry {
    pub id: EvId,
    pub rev: RevId,
    /// Length of R in scalars, if known.
    pub rlen: Option<u64>,
    pub obj: ObjId,
    /// Offset of `txt` in R.
    pub base: u64,
    pub txt: Vec<char>,
    /// Left context, the scalars of R just before `txt`.
    pub cl: Vec<char>,
    /// Right context, the scalars of R just after `txt`.
    pub cr: Vec<char>,
    /// Confirmed grapheme boundaries, absolute positions in R.
    pub att: Vec<u64>,
    pub orig: OriginId,
}

/// Status of an Anchor; only `Verified` supports a page claim (Def. 3.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AnchorStatus {
    Verified,
    Candidate,
    Unavailable,
}

/// How an Anchor was established; its meaning is external to the gate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AnchorBasis {
    pub method: u64,
    pub reviewer: Option<ReviewerId>,
    pub prov: OriginId,
}

/// Ties the scalars [off, off + len) of `rev` to a facsimile page (Def. 3.3).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Anchor {
    pub aid: AnchorId,
    pub rev: RevId,
    pub off: u64,
    pub len: u64,
    pub fac: FacId,
    pub page: PageIdx,
    /// The printed label, an attribute and not a key.
    pub label: Vec<char>,
    pub st: AnchorStatus,
    pub basis: AnchorBasis,
}

/// The release manifest M (Def. 3.4), the lists as given: duplicate
/// addresses are representable, and only the check G2 (K1) rejects them.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Manifest {
    pub schema: u64,
    pub entries: Vec<Entry>,
    pub anchors: Vec<Anchor>,
}

/// lookup(M, ev) of Def. 10.1: the first entry of M.E with e.id = ev, or
/// `None` exactly when there is none. Uniqueness (K1) is neither assumed nor
/// checked.
#[allow(
    clippy::manual_find,
    reason = "Aeneas does not translate Iterator::find (DECISION §66)"
)]
#[must_use]
pub fn lookup(ev: EvId, m: &Manifest) -> Option<&Entry> {
    for e in m.entries.iter() {
        if e.id == ev {
            return Some(e);
        }
    }
    None
}
