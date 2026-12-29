// SPDX-License-Identifier: Apache-2.0
//! The unit that V4 gives: Unit of A1-r5 Def. 9.1 without translations.

use crate::Digest;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Unit<'a> {
    /// The items in the order of the unit.
    Released(Vec<Item<'a>>),
    /// Nothing was released, only the reason.
    Withheld(UnitReason),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Item<'a> {
    pub pid: u64,
    pub content: Content<'a>,
}

#[expect(
    clippy::large_enum_variant,
    reason = "nearly all items of a unit are quotes"
)]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Content<'a> {
    Quote(Quote<'a>),
    /// A quote whose term has ended.
    Expired,
    Withheld(QuoteReason),
    /// An item of a kind that the scheme does not know, withheld as `unsupported_type`.
    Unsupported {
        tag: u64,
    },
}

/// QuoteOut of Def. 9.1. Its `pid` is that of the item; its `kid` and `ppid` are those of
/// the whole unit and are checked, not given.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Quote<'a> {
    pub text: &'a str,
    /// The entry the text is from, and the place in it, in scalars.
    pub ev: Digest,
    pub off: u64,
    pub len: u64,
    pub rev: Digest,
    pub obj: Digest,
    pub orig: Digest,
    /// The place in the revision, in scalars; the length is `len`.
    pub aoff: u64,
    pub page: Page,
    /// The quote may be shown before this moment only.
    pub vu: u64,
}

/// PageSt of Def. 9.1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Page {
    /// No page was asked for.
    NoClaim,
    /// The quote is on these pages of the facsimile.
    Verified {
        fac: Digest,
        pages: Vec<u64>,
        anchors: Vec<Digest>,
    },
    /// The page in the facsimile is not verified, only the text.
    TextOnly { fac: Digest },
}

/// The reasons of Def. 9.2 that withhold a whole unit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnitReason {
    MalformedUnit,
    InvalidSnapshot,
    InvalidPolicy,
    StalePolicy,
    /// The gate of the product does not give it, but the scheme has it.
    InvalidContext,
    InvalidUnit,
}

/// The reasons of Def. 9.2 that withhold a quote.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuoteReason {
    MissingEntry,
    EvidenceRevoked,
    BadSpan,
    UnverifiedBoundary,
    ContextMismatch,
    PermissionDenied,
    PermissionUnknown,
    PermissionRevoked,
    UnverifiedPage,
}
