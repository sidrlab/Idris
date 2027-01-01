// SPDX-License-Identifier: MPL-2.0

use idris_evidence_core::PolicyDecision;
use idris_storage::Error;

use crate::{Closed, Unavailable};
use idris_signer::Refusal;

#[test]
fn outcome_of_the_pep_is_named_as_it_is() {
    for (outcome, why) in [
        (PolicyDecision::DenyRule, Unavailable::Denied),
        (PolicyDecision::DenyRevoked, Unavailable::Revoked),
        (PolicyDecision::Unknown, Unavailable::Unknown),
    ] {
        assert_eq!(Unavailable::from(outcome), why);
    }
}

#[test]
fn refusals_of_the_signer_name_the_clock_and_the_key_and_else_are_failures() {
    let clock = Unavailable::Closed(Closed::Clock);
    for (refusal, why) in [
        (Refusal::Clock, clock),
        (Refusal::KeyUnavailable, Unavailable::KeyUnavailable),
        (Refusal::KeyLost, Unavailable::KeyLost),
        (Refusal::Store(Error::Busy), Unavailable::Failed),
        (Refusal::NoPolicy, Unavailable::Failed),
        (Refusal::NoRequest, Unavailable::Failed),
        (Refusal::Translation, Unavailable::Failed),
        (Refusal::Changed, Unavailable::Failed),
        (Refusal::KeyChanged, Unavailable::Failed),
    ] {
        assert_eq!(Unavailable::from(refusal), why);
    }
}

#[test]
fn errors_of_the_store_are_failures_except_for_the_clock_and_an_ended_policy() {
    let clock = Unavailable::Closed(Closed::Clock);
    for (error, why) in [
        (Error::ClockBehindWatermark, clock),
        (Error::NotFresh, Unavailable::Stale),
        (Error::NoPolicy, Unavailable::Failed),
        (Error::Busy, Unavailable::Failed),
        (Error::Corrupt("text revision"), Unavailable::Failed),
    ] {
        assert_eq!(Unavailable::from(error), why);
    }
}
