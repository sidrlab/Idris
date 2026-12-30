// SPDX-License-Identifier: MPL-2.0
//! The policy Π, its evaluator and the deadline of a decision (A1-r5 §5).
//!
//! Loops and `match` stand here where std has a shorter form: Aeneas does not
//! translate `Iterator::find` (DECISION §66), nor `==` and `as` of an enum
//! without fields; `<`, `<=` and `!=` of a type of ours give an instance of the
//! trait that refers to itself, which Rocq rejects, and so does `Clone` of
//! `char` in `to_vec` and `extend_from_slice`. So moments are compared as
//! numbers, and text is copied by `span::append`.

use idris_core::{
    AnchorId, BasisId, Context, EvId, KeyId, Lang, Op, PolicyId, ProtoId, ProvId, PurpId, RevId,
    ReviewerId, RuleId, SubjId, TerrId, Time,
};

/// A pattern of a rule (Def. 5.1): every value, or one of the list. An empty
/// list matches nothing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Pat<T> {
    Any,
    OneOf(Vec<T>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    Allow,
    Deny,
}

/// A rule in force in [from, until) (Def. 5.1).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rule {
    pub rid: RuleId,
    pub eff: Effect,
    pub subj: Pat<SubjId>,
    pub obj: Pat<RevId>,
    pub ter: Pat<TerrId>,
    pub pur: Pat<PurpId>,
    pub op: Op,
    /// The provider that receives or produced the text.
    pub prv: Pat<ProvId>,
    /// The ground of the rule; its revocation ends an Allow, never a Deny.
    pub basis: BasisId,
    pub from: Time,
    pub until: Time,
}

/// An entry of the registry of reviewers (A1-r5 §14); E0a does not read it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AuthEntry {
    pub reviewer: ReviewerId,
    pub key: KeyId,
    pub proto: ProtoId,
    pub tl: Pat<Lang>,
    pub from: Time,
    pub until: Time,
    pub revoked: Option<Time>,
}

/// The policy Π (Def. 5.1), fresh in [iss, iss + delta).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Policy {
    pub pid: PolicyId,
    pub iss: Time,
    /// Δ, `ttl` in the model.
    pub delta: u64,
    pub rules: Vec<Rule>,
    /// Revocations of bases, revisions, entries and Anchors, each from its
    /// moment on.
    pub rvb: Vec<(BasisId, Time)>,
    pub rvo: Vec<(RevId, Time)>,
    pub rve: Vec<(EvId, Time)>,
    pub rva: Vec<(AnchorId, Time)>,
    pub auth: Vec<AuthEntry>,
}

/// The request rq (Def. 5.1). Its moment t is `at`: a field `t` would get the
/// name of the type itself in the translation to Rocq.
pub(crate) struct Req {
    pub(crate) subj: SubjId,
    pub(crate) obj: RevId,
    pub(crate) op: Op,
    pub(crate) ter: TerrId,
    pub(crate) pur: PurpId,
    pub(crate) prv: Option<ProvId>,
    pub(crate) at: Time,
}

/// The outcome of a request, the values of eval in Def. 5.3; the two Deny of the
/// model are separate here. Only `Allow` permits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolicyDecision {
    /// The object is not revoked, no rule in force forbids the request, and one
    /// whose basis is not revoked allows it.
    Allow,
    /// The object is revoked, whatever the rules say. Or no rule in force forbids
    /// the request, some allow it, and the basis of each of these is revoked.
    DenyRevoked,
    /// The object is not revoked, and a rule in force forbids the request.
    DenyRule,
    /// The object is not revoked, and no rule in force matches.
    Unknown,
}

/// The answer of [`pep_answer`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PepAnswer {
    pub outcome: PolicyDecision,
    /// Until this moment, not included, the outcome under the same policy stays
    /// the same. It is not after the moment of the request when the policy has
    /// ended by then. After that moment it does not mean that the policy is fresh:
    /// it may not have begun.
    pub lease: Time,
}

impl<T: PartialEq> Pat<T> {
    /// m(pattern, v) of Def. 5.1.
    fn matches(&self, v: &T) -> bool {
        match self {
            Pat::Any => true,
            Pat::OneOf(l) => {
                for x in l.iter() {
                    if x == v {
                        return true;
                    }
                }
                false
            }
        }
    }

    /// mo(pattern, v) of Def. 5.1: without a value only `Any` matches.
    fn matches_option(&self, v: &Option<T>) -> bool {
        match (self, v) {
            (Pat::Any, _) => true,
            (Pat::OneOf(_), Some(v)) => self.matches(v),
            (Pat::OneOf(_), None) => false,
        }
    }
}

impl Rule {
    /// matches(ρ, rq) of Def. 5.2.
    fn matches(&self, rq: &Req) -> bool {
        self.subj.matches(&rq.subj)
            && self.obj.matches(&rq.obj)
            && self.op.code() == rq.op.code()
            && self.ter.matches(&rq.ter)
            && self.pur.matches(&rq.pur)
            && self.prv.matches_option(&rq.prv)
    }

    /// active(ρ, t) of Def. 5.2.
    fn active(&self, t: Time) -> bool {
        self.from.0 <= t.0 && t.0 < self.until.0
    }
}

/// RevB, RevO, RevE and RevA of Def. 5.2: some (x, θ) of the list has θ ≤ t.
pub(crate) fn revoked<T: PartialEq>(l: &[(T, Time)], x: &T, t: Time) -> bool {
    for (y, since) in l.iter() {
        if y == x && since.0 <= t.0 {
            return true;
        }
    }
    false
}

/// eval(Π, rq) of Def. 5.3: a revoked object, then a Deny in force, then an
/// Allow in force on a standing basis, then one on a revoked basis. The order
/// of the rules does not matter. Freshness is G4, not checked here.
pub(crate) fn eval(pi: &Policy, rq: &Req) -> PolicyDecision {
    if revoked(&pi.rvo, &rq.obj, rq.at) {
        return PolicyDecision::DenyRevoked;
    }
    let mut live = false;
    let mut withdrawn = false;
    for r in pi.rules.iter() {
        if r.matches(rq) && r.active(rq.at) {
            match r.eff {
                Effect::Deny => return PolicyDecision::DenyRule,
                Effect::Allow => {
                    if revoked(&pi.rvb, &r.basis, rq.at) {
                        withdrawn = true;
                    } else {
                        live = true;
                    }
                }
            }
        }
    }
    if live {
        PolicyDecision::Allow
    } else if withdrawn {
        PolicyDecision::DenyRevoked
    } else {
        PolicyDecision::Unknown
    }
}

/// min(cap, x) when x is after t, otherwise cap.
fn sooner(t: Time, cap: Time, x: Time) -> Time {
    if t.0 < x.0 && x.0 < cap.0 { x } else { cap }
}

/// The least of cap and the moments after t at which x is revoked.
fn next_revocation<T: PartialEq>(l: &[(T, Time)], x: &T, t: Time, cap: Time) -> Time {
    let mut v = cap;
    for (y, since) in l.iter() {
        if y == x {
            v = sooner(t, v, *since);
        }
    }
    v
}

/// lease(Π, rq) of Def. 5.4: the least of iss + Δ and the moments of Chg after
/// t. Chg takes every matching rule, Allow or Deny, in force or not.
///
/// When iss + Δ exceeds u64 the cap is 2⁶⁴ − 1. After eval = Allow this is
/// exact: the `until` of the rule in force is in Chg, after t and at most
/// 2⁶⁴ − 1. After another outcome the result is 2⁶⁴ − 1 where that of the
/// model is greater. G3 excludes such a policy.
fn lease(pi: &Policy, rq: &Req) -> Time {
    let mut v = match pi.iss.0.checked_add(pi.delta) {
        Some(end) => Time(end),
        None => Time(u64::MAX),
    };
    for r in pi.rules.iter() {
        if r.matches(rq) {
            v = sooner(rq.at, v, r.from);
            v = sooner(rq.at, v, r.until);
            v = next_revocation(&pi.rvb, &r.basis, rq.at, v);
        }
    }
    next_revocation(&pi.rvo, &rq.obj, rq.at, v)
}

/// leaseQ(Π, rq, ev, used) of Def. 5.4: also the revocations of the entry and
/// of the Anchors `used` after t. The answer to rq stays the same until then.
pub(crate) fn lease_q(pi: &Policy, rq: &Req, ev: EvId, used: &[AnchorId]) -> Time {
    let mut v = next_revocation(&pi.rve, &ev, rq.at, lease(pi, rq));
    for a in used.iter() {
        v = next_revocation(&pi.rva, a, rq.at, v);
    }
    v
}

/// What the policy says to the PEP, which permits and records every protected
/// operation (A1-r5 §16.4): whether `c` may do `op` with the revision `obj` at
/// `t`, and until when that answer holds. These are eval and lease of Def. 5.3
/// and 5.4 for the request without a provider: no operation of this version of
/// the product has one. A rule for listed providers does not match here, a Deny
/// neither, so an operation that has a provider, such as external_model, must not
/// be decided by this function.
///
/// The policy must be valid, as G3 demands; that is not checked here, and the
/// caller must not ask with another. If iss + Δ < 2⁶⁴, the answer is that of the
/// model. Beyond, the outcome still is, and the lease is 2⁶⁴ − 1 where that of
/// the model is greater.
///
/// The answer is about `pi` alone: a newer revision of the policy may change it
/// before the lease. The lease is computed with every outcome, not only with
/// Allow: a refusal, too, may end at a known moment.
///
/// Freshness is not checked: a policy that has ended or has not begun may answer
/// Allow too. A decision of the PEP needs a fresh one, and the caller checks that
/// first. The cleanup of the store does not: it deletes a text on every outcome
/// but Allow, and a revocation or the end of a rule counts in a policy that has
/// ended as well. The lease of such a policy is its end, already past, and says
/// nothing of the changes ahead.
///
/// An Allow of citation, translation or derived_display permits no release: that
/// is decided by [`gate_a`](crate::gate_a) alone.
#[must_use]
pub fn pep_answer(pi: &Policy, c: &Context, obj: RevId, op: Op, t: Time) -> PepAnswer {
    let rq = Req {
        subj: c.subj,
        obj,
        op,
        ter: c.ter,
        pur: c.pur,
        prv: None,
        at: t,
    };
    PepAnswer {
        outcome: eval(pi, &rq),
        lease: lease(pi, &rq),
    }
}
