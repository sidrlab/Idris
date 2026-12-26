// SPDX-License-Identifier: MPL-2.0
//! The policy Π, its evaluator and the deadline of a decision (A1-r5 §5).
//!
//! Loops and `match` stand here where std has a shorter form: Aeneas does not
//! translate `Iterator::find` (DECISION §66), nor `==` and `as` of an enum
//! without fields; `<`, `<=` and `!=` of a type of ours give an instance of the
//! trait that refers to itself, which Rocq rejects. So moments are compared as
//! numbers (contract docs/specs/evidence-core.md).

use idris_core::{
    AnchorId, BasisId, EvId, KeyId, Lang, Op, PolicyId, ProtoId, ProvId, PurpId, RevId, ReviewerId,
    RuleId, SubjId, TerrId, Time,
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

/// The answer of [`eval`]; the two Deny of the model are separate here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PolicyDecision {
    Allow,
    DenyRevoked,
    DenyRule,
    Unknown,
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

fn same_op(a: Op, b: Op) -> bool {
    matches!(
        (a, b),
        (Op::Citation, Op::Citation)
            | (Op::Translation, Op::Translation)
            | (Op::DerivedDisplay, Op::DerivedDisplay)
            | (Op::ExternalModel, Op::ExternalModel)
            | (Op::Ocr, Op::Ocr)
            | (Op::Acquisition, Op::Acquisition)
            | (Op::Storage, Op::Storage)
            | (Op::Index, Op::Index)
            | (Op::Discovery, Op::Discovery)
            | (Op::RemoteView, Op::RemoteView)
            | (Op::Export, Op::Export)
            | (Op::Log, Op::Log)
            | (Op::Debug, Op::Debug)
            | (Op::Cache, Op::Cache)
            | (Op::Offline, Op::Offline)
            | (Op::Redistribution, Op::Redistribution)
    )
}

impl Rule {
    /// matches(ρ, rq) of Def. 5.2.
    fn matches(&self, rq: &Req) -> bool {
        self.subj.matches(&rq.subj)
            && self.obj.matches(&rq.obj)
            && same_op(self.op, rq.op)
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
/// 2⁶⁴ − 1. Without an Allow the result means nothing there; G3 excludes such
/// a policy.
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
