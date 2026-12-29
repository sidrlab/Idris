// SPDX-License-Identifier: MPL-2.0
//! The release of a unit (docs/specs/signer.md, «Выпуск»).

use idris_codec::{
    Inputs, Meta, N_MAX, Object, QuoteRequest, SCHEMA, SignedUnit, SkeletonRead, read_skeleton,
    skeleton_object, write_manifest, write_request, write_signed_unit,
};
use idris_core::{Digest, Lang, PurpId, RevId, SubjId, TerrId, Time};
use idris_evidence_core::{
    Anchor, Entry, Manifest, PageRequest, Policy, ReleaseItem, ReleaseUnit, RequestContext, gate_a,
};
use idris_graphemes::Unicode18;
use idris_storage::{Release, ReleaseKeyRecord};

use crate::Refusal;
use crate::assemble::assemble;

/// What the user asked for, and what the core has for the answer. The moment, the policy,
/// the key and the subject are not here: the crate takes them from the store itself (threat
/// У10 of docs/specs/security.md).
#[derive(Clone, Copy)]
pub struct Request<'a> {
    /// 32 random bytes of the OS. One rqid is of one request: the same place, page, `loc`
    /// and key.
    pub rqid: Digest,
    /// The language of the interface.
    pub loc: Lang,
    /// The place the user selected: `len` scalars of `rev` from `aoff`.
    pub rev: RevId,
    pub aoff: u64,
    pub len: u64,
    /// `None` if no page was asked for.
    pub preq: Option<PageRequest>,
    /// The bytes of the skeleton made for this place. That its quotes lie inside it and ask
    /// for the same page is for the caller.
    pub skeleton: &'a [u8],
    /// The records of the store, each as `read_entry` or `read_anchor` of the codec gives
    /// it; among them every verified Anchor of the facsimile that the quotes meet, for
    /// without one of them a dispute about the page goes unseen.
    pub entries: &'a [Entry],
    pub anchors: &'a [Anchor],
}

/// An answer of the gate, ready to be signed. Only this crate makes one, and nothing else
/// can be signed.
pub struct Prepared {
    /// The object of the signed unit: the bytes to sign.
    pub(crate) su: Vec<u8>,
    /// The object of the manifest M.
    pub(crate) manifest: Object,
    /// The record of this release for AuditLog.
    pub(crate) release: Release,
    /// The first moment at which a released unit may no longer be signed: the end of Π or
    /// of the term of a quote. `None` if the whole unit is withheld.
    pub(crate) deadline: Option<Time>,
}

/// Step 2 of the release: the unit that answers `rq` at `t_s` under `policy`, the current
/// one, with everything that is signed beside it. It depends on the arguments alone.
///
/// A skeleton that cannot be read is answered too, by `malformed_unit` with the empty
/// manifest. The one refusal is [`Refusal::Translation`].
pub(crate) fn compute(
    t_s: Time,
    policy: &Policy,
    key: &ReleaseKeyRecord,
    rq: &Request<'_>,
) -> Result<Prepared, Refusal> {
    let sk = match read_skeleton(rq.skeleton) {
        SkeletonRead::Translation => return Err(Refusal::Translation),
        SkeletonRead::Malformed => None,
        SkeletonRead::Decoded(sk) => Some(sk),
    };
    let m = match &sk {
        Some(sk) => assemble(sk, rq.entries, rq.anchors),
        None => Manifest {
            schema: SCHEMA,
            entries: vec![],
            anchors: vec![],
        },
    };
    #[expect(
        clippy::expect_used,
        reason = "`assemble` gives the scheme 1 and lists that ascend by address"
    )]
    let manifest = write_manifest(&m).expect("a manifest of ascending records");
    let kid = manifest.address;

    let c = context(key.key_id, rq);
    let unit = gate_a(&Unicode18, N_MAX, kid, &m, policy, &c, t_s, sk.as_ref());
    let reason = match &unit {
        ReleaseUnit::Withheld(reason) => Some(*reason),
        ReleaseUnit::Released { .. } => None,
    };
    let request = write_request(&QuoteRequest {
        rqid: rq.rqid,
        c,
        rev: rq.rev,
        aoff: rq.aoff,
        len: rq.len,
        preq: rq.preq,
    });
    let deadline = deadline(policy, &unit);
    let signed_unit = write_signed_unit(&SignedUnit {
        meta: Meta {
            rqid: rq.rqid,
            c,
            t_s,
            ppid: policy.pid,
            kid,
        },
        unit,
        dsk: skeleton_object(rq.skeleton).address,
        dreq: request.address,
        inputs: Inputs::none(),
        key_id: key.key_id,
    });
    #[expect(
        clippy::expect_used,
        reason = "the gate gives the Anchors of a page in ascending order"
    )]
    let su = signed_unit.expect("a unit of the gate").bytes;
    Ok(Prepared {
        su,
        manifest,
        release: Release {
            ppid: policy.pid,
            rqid: rq.rqid,
            key_id: key.key_id,
            reason,
        },
        deadline,
    })
}

/// The context c of Meta and of the request (docs/specs/signer.md, «Типы и байты»): the
/// subject is the first 8 bytes of the key_id, the territory 0, the purpose 0, personal.
fn context(key_id: Digest, rq: &Request<'_>) -> RequestContext {
    let Digest([a, b, c, d, e, f, g, h, ..]) = key_id;
    RequestContext {
        subj: SubjId(u64::from_be_bytes([a, b, c, d, e, f, g, h])),
        ter: TerrId(0),
        pur: PurpId(0),
        loc: rq.loc,
        sel: Some(rq.rev),
    }
}

/// See [`Prepared::deadline`]. The terms are compared with the end of Π too, for a unit may
/// have no quote.
fn deadline(policy: &Policy, unit: &ReleaseUnit) -> Option<Time> {
    let ReleaseUnit::Released { items, .. } = unit else {
        return None;
    };
    // Never beyond u64 here: G3 has refused such a policy.
    let end = Time(policy.iss.0.saturating_add(policy.delta));
    let terms = items.iter().filter_map(|item| match item {
        ReleaseItem::Quote {
            decision: Ok(quote),
            ..
        } => Some(quote.vu),
        _ => None,
    });
    Some(terms.fold(end, Time::min))
}
