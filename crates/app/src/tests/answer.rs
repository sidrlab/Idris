// SPDX-License-Identifier: MPL-2.0

use idris_evidence_core::PolicyDecision;
use idris_signer::Refusal;
use idris_storage::Error;
use idris_verifier::{QuoteReason, UnitReason};

use crate::{Closed, Reason, Unavailable};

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

#[test]
fn reasons_of_the_gate_have_the_names_of_def_9_2() {
    for (reason, name) in [
        (Reason::Unit(UnitReason::MalformedUnit), "malformed_unit"),
        (
            Reason::Unit(UnitReason::InvalidSnapshot),
            "invalid_snapshot",
        ),
        (Reason::Unit(UnitReason::InvalidPolicy), "invalid_policy"),
        (Reason::Unit(UnitReason::StalePolicy), "stale_policy"),
        (Reason::Unit(UnitReason::InvalidContext), "invalid_context"),
        (Reason::Unit(UnitReason::InvalidUnit), "invalid_unit"),
        (Reason::Quote(QuoteReason::MissingEntry), "missing_entry"),
        (
            Reason::Quote(QuoteReason::EvidenceRevoked),
            "evidence_revoked",
        ),
        (Reason::Quote(QuoteReason::BadSpan), "bad_span"),
        (
            Reason::Quote(QuoteReason::UnverifiedBoundary),
            "unverified_boundary",
        ),
        (
            Reason::Quote(QuoteReason::ContextMismatch),
            "context_mismatch",
        ),
        (
            Reason::Quote(QuoteReason::PermissionDenied),
            "permission_denied",
        ),
        (
            Reason::Quote(QuoteReason::PermissionUnknown),
            "permission_unknown",
        ),
        (
            Reason::Quote(QuoteReason::PermissionRevoked),
            "permission_revoked",
        ),
        (
            Reason::Quote(QuoteReason::UnverifiedPage),
            "unverified_page",
        ),
    ] {
        assert_eq!(reason.name(), name);
    }
}

#[test]
fn answers_of_the_core_have_the_names_of_the_contract() {
    for (why, name) in [
        (Unavailable::Closed(Closed::Starting), "starting"),
        (Unavailable::Closed(Closed::Clock), "clock"),
        (Unavailable::Closed(Closed::Busy), "busy"),
        (Unavailable::Closed(Closed::Database), "database"),
        (Unavailable::Closed(Closed::Unchecked), "closed"),
        (Unavailable::Stale, "stale"),
        (Unavailable::Denied, "denied"),
        (Unavailable::Revoked, "revoked"),
        (Unavailable::Unknown, "unknown"),
        (Unavailable::Missing, "missing"),
        (Unavailable::Query, "query"),
        (Unavailable::Place, "place"),
        (Unavailable::NoPage, "no_page"),
        (Unavailable::Pdf, "pdf"),
        (Unavailable::KeyUnavailable, "key_unavailable"),
        (Unavailable::KeyLost, "key_lost"),
        (Unavailable::Failed, "failed"),
    ] {
        assert_eq!(why.name(), name);
    }
}
