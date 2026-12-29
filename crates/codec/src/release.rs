// SPDX-License-Identifier: MPL-2.0
//! What is signed at a release, and the request it answers (docs/specs/signer.md).
//!
//! The fields `ns` and `schema` of A1-r5 §16.2 are not here: the scheme 1 has one value
//! of each, and the codec writes it.

use idris_core::{Digest, PolicyId, RevId, Time};
use idris_evidence_core::{PageRequest, ReleaseUnit, RequestContext};

/// `ReqAPI` on the route `quote`, the only one of the scheme so far. Its address is
/// `dreq`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct QuoteRequest {
    pub rqid: Digest,
    pub c: RequestContext,
    /// The place the user selected: `len` scalars of `rev` from `aoff`, counted from the
    /// start of the revision.
    pub rev: RevId,
    pub aoff: u64,
    pub len: u64,
    /// `None` if no page was asked for.
    pub preq: Option<PageRequest>,
}

/// What the unit was issued for and on: the request, the moment of the snapshot, the
/// policy and the manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub rqid: Digest,
    pub c: RequestContext,
    pub t_s: Time,
    pub ppid: PolicyId,
    /// The address of the manifest.
    pub kid: Digest,
}

/// `SU`: its object is what the release key signs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SignedUnit {
    pub meta: Meta,
    /// The unit itself, not its digest.
    pub unit: ReleaseUnit,
    /// The address of the bytes of the skeleton, readable or not.
    pub dsk: Digest,
    /// The address of the request.
    pub dreq: Digest,
    pub inputs: Inputs,
    /// [`release_key_id`](crate::release_key_id) of the key that signs.
    pub key_id: Digest,
}

/// The digests of the inputs of the gate that only a translation needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Inputs {
    /// The translations.
    pub dpay: Digest,
    /// The records of the PEP.
    pub d_o: Digest,
    /// The former policies.
    pub d_h: Digest,
    /// The reports of the reviewers.
    pub d_rv: Digest,
    /// The attestations of the calls to an external model.
    pub d_x: Digest,
}
