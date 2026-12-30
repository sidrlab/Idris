// SPDX-License-Identifier: MPL-2.0
//! The first policy, made of the record of rights of a package.

use idris_codec::write_policy;
use idris_core::{Digest, Op, PolicyId, PurpId, RuleId, Time};
use idris_evidence_core::{Effect, Pat, Policy, Rule};

use crate::Package;
use crate::package::{Allowed, Condition};

/// Δ: 30 days in milliseconds.
const DELTA: u64 = 30 * 24 * 60 * 60 * 1000;
/// The last moment that the store holds, 2⁶³ − 1.
const LAST: u64 = i64::MAX.unsigned_abs();
/// The purpose «personal».
const PERSONAL: PurpId = PurpId(0);

/// The operations of P1 in the order of their rules, each with the operation of the record
/// of rights that decides about it.
const RULES: [(Op, Op); 6] = [
    (Op::Storage, Op::Storage),
    (Op::Cache, Op::Storage),
    (Op::Acquisition, Op::Storage),
    (Op::Index, Op::Index),
    (Op::Offline, Op::Offline),
    (Op::Citation, Op::Citation),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolicyRefusal {
    /// An operation of P1 is allowed on a condition that the product does not fulfil. A rule
    /// cannot hold a condition, so Allow would drop it without a word.
    Condition,
    /// iss + Δ is 2⁶³ or later.
    Moment,
}

/// The policy issued at `iss` for 30 days that allows what the record of rights of `package`
/// allows of the operations of P1, to anyone, everywhere, for the personal purpose, without
/// an end of its own. The rules are numbered from 1 in the order of storage, cache,
/// acquisition, index, offline and citation; the line of storage decides about cache and
/// acquisition too. An operation that the record denies or does not know has no rule, and the
/// answer about it is Unknown.
///
/// The product fulfils `attribution` and `unchanged`: the line of the source is shown with a
/// quote, and the addresses and the gate keep the text as it is.
///
/// Only for a first policy: the lists of revocations are empty, and a policy after one with
/// revocations has to keep them (S9).
pub fn first_policy(package: &Package, iss: Time) -> Result<Policy, PolicyRefusal> {
    if iss.0.checked_add(DELTA).is_none_or(|end| end > LAST) {
        return Err(PolicyRefusal::Moment);
    }
    let allowed: Vec<(Op, &Allowed)> = RULES
        .iter()
        .filter_map(|(op, line)| Some((*op, package.allowed.iter().find(|a| a.op == *line)?)))
        .collect();
    let fulfilled = |c: &Condition| matches!(c, Condition::Attribution | Condition::Unchanged);
    if !allowed
        .iter()
        .all(|(_, a)| a.conditions.iter().all(fulfilled))
    {
        return Err(PolicyRefusal::Condition);
    }
    let rules = (1..).zip(&allowed).map(|(rid, (op, line))| Rule {
        rid: RuleId(rid),
        eff: Effect::Allow,
        subj: Pat::Any,
        obj: Pat::OneOf(vec![package.rev()]),
        ter: Pat::Any,
        pur: Pat::OneOf(vec![PERSONAL]),
        op: *op,
        prv: Pat::Any,
        basis: line.basis,
        from: Time(0),
        until: Time(LAST),
    });
    let mut policy = Policy {
        // Set below: the address does not depend on it.
        pid: PolicyId(Digest([0; 32])),
        iss,
        delta: DELTA,
        rules: rules.collect(),
        rvb: Vec::new(),
        rvo: Vec::new(),
        rve: Vec::new(),
        rva: Vec::new(),
        auth: Vec::new(),
    };
    policy.pid = PolicyId(write_policy(&policy).address);
    Ok(policy)
}
