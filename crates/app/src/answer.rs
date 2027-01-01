// SPDX-License-Identifier: MPL-2.0
//! What the commands answer (docs/specs/quote-path.md «Ответы»).

use std::ops::Range;

use idris_core::{PageIdx, RevId, Time};
use idris_evidence_core::PolicyDecision;
use idris_pdf::Raster;
use idris_signer::Refusal;
use idris_storage::{Error, Passage, Stretch};
use idris_verifier::{QuoteReason, UnitReason};

use crate::Closed;

/// An answer to a command. What is shown of a source comes with the moment from which on it must
/// not be seen.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Answer {
    /// What a search has found in one text.
    Fragments {
        portion: Portion,
        until: Option<Time>,
    },
    /// The last answer to a search that has begun. Each of its `revisions` has had an answer of
    /// its own before, [`Answer::Fragments`] or [`Answer::Unavailable`].
    SearchEnd {
        revisions: usize,
    },
    Page {
        picture: Picture,
        until: Option<Time>,
    },
    Quote {
        quote: Quote,
        until: Option<Time>,
    },
    /// A quote with its source as plain text, for the user to send. It leaves the app, so there is
    /// no moment from which on it must not be seen.
    Shared(String),
    /// The gate has withheld the quote, for the reason in the signed unit.
    Withheld(Reason),
    /// The key needs no replacement any more.
    Done,
    Unavailable(Unavailable),
}

/// Some of the fragments of one text. They are not quotes: no gate has checked them.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Portion {
    pub rev: RevId,
    /// The line that names the source.
    pub source: String,
    pub fragments: Vec<Fragment>,
    /// How many fragments there are in the text, with those of the other portions.
    pub total: usize,
}

/// See [`idris_search::Fragment`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fragment {
    pub place: Stretch,
    pub text: String,
    /// The scalars of `text` that match the query; the ranges may overlap.
    pub occurrences: Vec<Range<usize>>,
    /// The page on which the first occurrence begins, if the Anchors in force name one and only
    /// one. A hint: only the gate confirms the pages of a quote.
    pub page: Option<Page>,
}

/// A page of the PDF.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Page {
    pub page: PageIdx,
    /// The numbers printed on it, by the Anchors in force, each once and in the order of the
    /// text. There may be none.
    pub labels: Vec<String>,
}

/// A drawn page.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Picture {
    pub raster: Raster,
    pub page: Page,
    /// The nearest pages in both directions that can be asked for.
    pub previous: Option<PageIdx>,
    pub next: Option<PageIdx>,
}

/// A quote that the gate has released and V4 has passed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Quote {
    pub place: Passage,
    pub text: String,
    /// The line that names the source.
    pub source: String,
    /// The pages that the gate has confirmed, in the order of the text; none if it has
    /// confirmed only the text. The labels are those of the Anchors that the gate has used.
    pub pages: Vec<Page>,
}

/// The reason of the gate, Reason of A1-r5 Def. 9.2: for the whole unit or for its quote.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reason {
    Unit(UnitReason),
    Quote(QuoteReason),
}

impl Reason {
    /// The name in Def. 9.2. No two reasons share one, so the level of the reason needs no name.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Reason::Unit(UnitReason::MalformedUnit) => "malformed_unit",
            Reason::Unit(UnitReason::InvalidSnapshot) => "invalid_snapshot",
            Reason::Unit(UnitReason::InvalidPolicy) => "invalid_policy",
            Reason::Unit(UnitReason::StalePolicy) => "stale_policy",
            Reason::Unit(UnitReason::InvalidContext) => "invalid_context",
            Reason::Unit(UnitReason::InvalidUnit) => "invalid_unit",
            Reason::Quote(QuoteReason::MissingEntry) => "missing_entry",
            Reason::Quote(QuoteReason::EvidenceRevoked) => "evidence_revoked",
            Reason::Quote(QuoteReason::BadSpan) => "bad_span",
            Reason::Quote(QuoteReason::UnverifiedBoundary) => "unverified_boundary",
            Reason::Quote(QuoteReason::ContextMismatch) => "context_mismatch",
            Reason::Quote(QuoteReason::PermissionDenied) => "permission_denied",
            Reason::Quote(QuoteReason::PermissionUnknown) => "permission_unknown",
            Reason::Quote(QuoteReason::PermissionRevoked) => "permission_revoked",
            Reason::Quote(QuoteReason::UnverifiedPage) => "unverified_page",
        }
    }
}

/// Why there is no content. It is an answer of the core and not of the gate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unavailable {
    /// The display is closed. [`Closed::Clock`] also if it is open, but the command has found
    /// the clock behind the watermark.
    Closed(Closed),
    /// Cur is not in force.
    Stale,
    /// Cur does not allow an operation of the display: Deny(rule), Deny(revoked), Unknown.
    Denied,
    Revoked,
    Unknown,
    /// The text is not stored: the cleanup has deleted it, or it never was.
    Missing,
    /// The query is empty or too long.
    Query,
    /// The place is empty, not in the text, cuts a grapheme or is too long.
    Place,
    /// The page has no Anchor in force.
    NoPage,
    /// The pdf process did not draw the page.
    Pdf,
    /// The key store of the OS is closed or does not answer, or there is none.
    KeyUnavailable,
    /// The seed of the release key is lost: the user may have the key replaced.
    KeyLost,
    /// An error of the database, a damaged record or a quote that has used up its repetitions.
    Failed,
}

impl Unavailable {
    /// The name for the interface (docs/specs/quote-path.md «Ответы»). None of them is the name
    /// of a [`Reason`].
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Unavailable::Closed(why) => why.name(),
            Unavailable::Stale => "stale",
            Unavailable::Denied => "denied",
            Unavailable::Revoked => "revoked",
            Unavailable::Unknown => "unknown",
            Unavailable::Missing => "missing",
            Unavailable::Query => "query",
            Unavailable::Place => "place",
            Unavailable::NoPage => "no_page",
            Unavailable::Pdf => "pdf",
            Unavailable::KeyUnavailable => "key_unavailable",
            Unavailable::KeyLost => "key_lost",
            Unavailable::Failed => "failed",
        }
    }
}

impl From<Error> for Unavailable {
    fn from(e: Error) -> Unavailable {
        match e {
            Error::ClockBehindWatermark => Unavailable::Closed(Closed::Clock),
            Error::NotFresh => Unavailable::Stale,
            _ => Unavailable::Failed,
        }
    }
}

/// For a refusal after which the command does not go on.
impl From<Refusal> for Unavailable {
    fn from(refusal: Refusal) -> Unavailable {
        match refusal {
            Refusal::Clock => Unavailable::Closed(Closed::Clock),
            Refusal::KeyUnavailable => Unavailable::KeyUnavailable,
            Refusal::KeyLost => Unavailable::KeyLost,
            Refusal::Store(e) => e.into(),
            // Without Cur nothing could have been asked for.
            Refusal::NoPolicy
            | Refusal::NoRequest
            | Refusal::Translation
            | Refusal::Changed
            | Refusal::KeyChanged => Unavailable::Failed,
        }
    }
}

/// For an outcome that refuses; Allow is none.
impl From<PolicyDecision> for Unavailable {
    fn from(outcome: PolicyDecision) -> Unavailable {
        match outcome {
            PolicyDecision::DenyRule => Unavailable::Denied,
            PolicyDecision::DenyRevoked => Unavailable::Revoked,
            PolicyDecision::Unknown => Unavailable::Unknown,
            PolicyDecision::Allow => Unavailable::Failed,
        }
    }
}
