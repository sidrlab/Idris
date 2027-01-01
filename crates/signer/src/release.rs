// SPDX-License-Identifier: MPL-2.0
//! The release of a unit (docs/specs/signer.md, «Выпуск»).

use std::sync::Mutex;

use idris_codec::{
    Inputs, Meta, N_MAX, Object, QuoteRequest, SCHEMA, SignedUnit, SkeletonRead, read_skeleton,
    skeleton_object, write_manifest, write_request, write_signed_unit,
};
use idris_core::{Digest, FacId, PurpId, TerrId, Time};
use idris_evidence_core::{
    Anchor, Entry, Manifest, PageRequest, Policy, ReleaseItem, ReleaseUnit, RequestContext, gate_a,
};
use idris_graphemes::Unicode18;
use idris_storage::{Error, Release, ReleaseKeyRecord, RequestRecords, Snapshot, Store};
use idris_verifier::ReleaseKey;

use crate::Refusal;
use crate::assemble::assemble;
use crate::key::{KeyStore, lock, seed_of};

/// An answer of the gate, ready to be signed. Only this crate makes one, and nothing else
/// can be signed.
pub struct Prepared {
    /// The object of the signed unit: the bytes to sign.
    pub(crate) su: Vec<u8>,
    /// The object of the manifest M.
    pub(crate) manifest: Object,
    /// The moment of the snapshot.
    pub(crate) t_s: Time,
    /// The public key of `release.key_id`.
    pub(crate) public: [u8; 32],
    /// The record of this release for AuditLog.
    pub(crate) release: Release,
    /// The first moment at which a released unit may no longer be signed: the end of Π or
    /// of the term of a quote. `None` if the whole unit is withheld.
    pub(crate) deadline: Option<Time>,
}

/// The signed unit. Its bytes and those of the manifest have the text of the quotes: they
/// are to be stored, and only what V4 gives is to be shown.
pub struct Signed {
    /// The object of the signed unit.
    pub su: Vec<u8>,
    /// The signature of `su`.
    pub signature: [u8; 64],
    /// The object of the manifest M.
    pub manifest: Object,
}

/// Steps 1 and 2 of the release: the answer of the gate to the stored request `rqid` on a
/// snapshot of the database at the moment that `clock` gives. Nothing is changed.
///
/// `skeleton` is the bytes of the skeleton made for this request. That its quotes lie inside
/// the place and ask for the same page is for the caller. Of the records of the source only the
/// Entry of the place and the Anchors of its revision are looked at: a quote of another Entry
/// is refused as `missing_entry`. The moment, the policy, the key, the request and these
/// records are of one snapshot and not of the caller (threat У10 of docs/specs/security.md):
/// read apart, they could miss an import in between, and with it a dispute about the page.
///
/// The checks are in this order: the clock; every record of the snapshot can be read, or
/// [`Refusal::Store`]; the policy; the key and the request; V4 can trust the key, or
/// [`Refusal::Store`]; the translation.
pub fn prepare(
    store: &Mutex<Store>,
    clock: impl FnOnce() -> Time,
    rqid: Digest,
    skeleton: &[u8],
) -> Result<Prepared, Refusal> {
    // The only use of the database here: rule 12 of tools/check-workspace.py.
    let snapshot = lock(store).snapshot(clock, rqid)?;
    answer(snapshot, rqid, skeleton)
}

/// [`prepare`] after the snapshot. Without the database nothing newer can get into the answer.
fn answer(snapshot: Snapshot, rqid: Digest, skeleton: &[u8]) -> Result<Prepared, Refusal> {
    let policy = snapshot.policy.ok_or(Refusal::NoPolicy)?;
    let (Some(key), Some(records)) = (snapshot.key, snapshot.request) else {
        return Err(Refusal::NoRequest);
    };
    // V4 has to trust this key, and the rule is written there.
    if ReleaseKey::from_bytes(&key.public).is_none() {
        return Err(Refusal::Store(Error::Corrupt("release key")));
    }
    let rq = quote_request(rqid, &key, &records);
    let (entry, anchors) = (&records.entry, &records.anchors);
    compute(snapshot.t, &policy, &key, &rq, entry, anchors, skeleton)
}

/// ReqAPI of the stored request `rqid` under the current key (docs/specs/signer.md, «Типы и
/// байты»): the territory is 0, the purpose 0, personal, and the page asked for is of the PDF
/// of the revision.
fn quote_request(rqid: Digest, key: &ReleaseKeyRecord, records: &RequestRecords) -> QuoteRequest {
    let RequestRecords { request, entry, .. } = records;
    let place = request.place;
    QuoteRequest {
        rqid,
        c: RequestContext {
            subj: key.subject(),
            ter: TerrId(0),
            pur: PurpId(0),
            loc: request.loc,
            sel: Some(place.rev),
        },
        rev: place.rev,
        aoff: place.aoff,
        len: place.len,
        preq: Some(PageRequest {
            fac: FacId(entry.obj.0),
            fallback: request.fb,
        }),
    }
}

/// Step 3 of the release: sign `prepared` at the moment t_sig that `clock` gives and record
/// it in AuditLog. The signature is given only after the COMMIT.
///
/// The first of these that does not hold is the refusal, and then nothing is signed or
/// recorded; only after [`Refusal::Store`] there may be a record without a signature, if the
/// outcome of the COMMIT is not known:
/// - the key store answers, or [`Refusal::KeyUnavailable`];
/// - it has the seed of the key of the snapshot, or [`Refusal::KeyLost`], but
///   [`Refusal::KeyChanged`] if that key is not the current one any more;
/// - t_sig is not before the watermark or the snapshot, or [`Refusal::Clock`];
/// - the key is still the current one, or [`Refusal::KeyChanged`];
/// - so is the policy, and a released unit has not come to its end, or
///   [`Refusal::Changed`].
pub fn sign(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl FnOnce() -> Time,
    prepared: Prepared,
) -> Result<Signed, Refusal> {
    let key_id = prepared.release.key_id;
    // Before the transition: the key store may wait for the user.
    let Some(seed) = seed_of(keys, &key_id, &prepared.public)? else {
        // The seed of a key that was replaced is removed: this is no lost key.
        let current = lock(store).current_release_key()?;
        return Err(match current {
            Some(key) if key.key_id == key_id => Refusal::KeyLost,
            _ => Refusal::KeyChanged,
        });
    };
    let mut store = lock(store);
    let mut transition = store.begin(clock)?;
    let t_sig = transition.time();
    if t_sig < prepared.t_s {
        return Err(Refusal::Clock);
    }
    // `record_release` refuses another key and another policy too, but with one error for
    // both, and the caller has to tell them apart.
    let key = transition.current_release_key()?;
    if key.is_none_or(|key| key.key_id != key_id) {
        return Err(Refusal::KeyChanged);
    }
    let policy = transition.current_policy()?;
    if policy.is_none_or(|policy| policy.pid != prepared.release.ppid)
        || prepared.deadline.is_some_and(|deadline| t_sig >= deadline)
    {
        return Err(Refusal::Changed);
    }
    let signature = seed.sign(&prepared.su);
    transition.record_release(&prepared.release)?;
    transition.commit()?;
    Ok(Signed {
        su: prepared.su,
        signature,
        manifest: prepared.manifest,
    })
}

/// Step 2 of the release: the unit that answers `rq` at `t_s` under `policy`, the current
/// one, with everything that is signed beside it. `entry` is the one of the place of `rq`, and
/// `anchors` are those of its revision, in the order of [`Store::anchors`]. The unit depends on
/// the arguments alone.
///
/// A skeleton that cannot be read is answered too, by `malformed_unit` with the empty
/// manifest. The one refusal is [`Refusal::Translation`].
pub(crate) fn compute(
    t_s: Time,
    policy: &Policy,
    key: &ReleaseKeyRecord,
    rq: &QuoteRequest,
    entry: &Entry,
    anchors: &[Anchor],
    skeleton: &[u8],
) -> Result<Prepared, Refusal> {
    let sk = match read_skeleton(skeleton) {
        SkeletonRead::Translation => return Err(Refusal::Translation),
        SkeletonRead::Malformed => None,
        SkeletonRead::Decoded(sk) => Some(sk),
    };
    let m = match &sk {
        Some(sk) => assemble(sk, entry, anchors),
        None => Manifest {
            schema: SCHEMA,
            entries: vec![],
            anchors: vec![],
        },
    };
    #[expect(
        clippy::expect_used,
        reason = "`assemble` gives the scheme 1, one entry and Anchors that ascend by address"
    )]
    let manifest = write_manifest(&m).expect("a manifest of ascending records");
    let kid = manifest.address;

    let unit = gate_a(&Unicode18, N_MAX, kid, &m, policy, &rq.c, t_s, sk.as_ref());
    let reason = match &unit {
        ReleaseUnit::Withheld(reason) => Some(*reason),
        ReleaseUnit::Released { .. } => None,
    };
    let deadline = deadline(policy, &unit);
    let signed_unit = write_signed_unit(&SignedUnit {
        meta: Meta {
            rqid: rq.rqid,
            c: rq.c,
            t_s,
            ppid: policy.pid,
            kid,
        },
        unit,
        dsk: skeleton_object(skeleton).address,
        dreq: write_request(rq).address,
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
        t_s,
        public: key.public,
        release: Release {
            ppid: policy.pid,
            rqid: rq.rqid,
            key_id: key.key_id,
            reason,
        },
        deadline,
    })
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
