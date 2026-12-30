// SPDX-License-Identifier: MPL-2.0
//! The release of a unit (docs/specs/signer.md, «Выпуск»).

use std::sync::Mutex;

use idris_codec::{
    Inputs, Meta, N_MAX, Object, QuoteRequest, SCHEMA, SignedUnit, SkeletonRead, read_skeleton,
    skeleton_object, write_manifest, write_request, write_signed_unit,
};
use idris_core::{Digest, Lang, PurpId, RevId, SubjId, TerrId, Time};
use idris_evidence_core::{
    Anchor, Entry, Manifest, PageRequest, Policy, ReleaseItem, ReleaseUnit, RequestContext, gate_a,
};
use idris_graphemes::Unicode18;
use idris_storage::{Error, Release, ReleaseKeyRecord, Snapshot, Store};
use idris_verifier::ReleaseKey;

use crate::Refusal;
use crate::assemble::assemble;
use crate::key::{KeyStore, create_key, lock};

/// What the user asked for, and what the core has for the answer. The moment, the policy,
/// the key, the subject and the Anchors are not here: the crate takes them from the store
/// itself (threat У10 of docs/specs/security.md).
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
    /// The entries that the quotes name, each as `read_entry` of the codec gives it.
    pub entries: &'a [Entry],
}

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

/// Steps 1 and 2 of the release: the answer of the gate to `rq` on a snapshot of the
/// database at the moment that `clock` gives. If there is no key yet, it is created first;
/// nothing else is changed.
///
/// The checks are in this order: the clock, the policy, the key, the translation.
pub fn prepare(
    store: &Mutex<Store>,
    keys: &dyn KeyStore,
    clock: impl Fn() -> Time,
    rq: &Request<'_>,
) -> Result<Prepared, Refusal> {
    loop {
        // The Anchors are of one moment with Cur: read apart from it, they could miss an
        // import in between, and with it a dispute about the page. The other revisions are not
        // needed: a quote of theirs is refused before its page.
        let Snapshot {
            t,
            policy,
            key,
            anchors,
        } = lock(store).snapshot(&clock, rq.rev)?;
        let policy = policy.ok_or(Refusal::NoPolicy)?;
        if let Some(key) = key {
            // V4 has to trust this key, and the rule is written there.
            if ReleaseKey::from_bytes(&key.public).is_none() {
                return Err(Refusal::Store(Error::Corrupt("release key")));
            }
            return compute(t, &policy, &key, &anchors, rq);
        }
        // Then there is a key, and the snapshot is taken anew.
        create_key(store, keys, &clock, false)?;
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
    let seed = keys.get(&key_id)?;
    let Some(seed) = seed.filter(|seed| seed.public() == prepared.public) else {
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
/// one, with everything that is signed beside it. `anchors` are those of `rq.rev`. The unit
/// depends on the arguments alone.
///
/// A skeleton that cannot be read is answered too, by `malformed_unit` with the empty
/// manifest. The one refusal is [`Refusal::Translation`].
pub(crate) fn compute(
    t_s: Time,
    policy: &Policy,
    key: &ReleaseKeyRecord,
    anchors: &[Anchor],
    rq: &Request<'_>,
) -> Result<Prepared, Refusal> {
    let sk = match read_skeleton(rq.skeleton) {
        SkeletonRead::Translation => return Err(Refusal::Translation),
        SkeletonRead::Malformed => None,
        SkeletonRead::Decoded(sk) => Some(sk),
    };
    let m = match &sk {
        Some(sk) => assemble(sk, rq.entries, anchors),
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
