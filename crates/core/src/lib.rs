// SPDX-License-Identifier: MPL-2.0
//! Idris core: shared domain identifiers, error types and ports; no HTTP, UI or
//! provider (ARCHITECTURE §3, contract docs/specs/domain.md).
//!
//! Identifier types are not interchangeable (domain.md, A1-r5 §2): digests and
//! content addresses are 32 bytes (SHA-256, ℓ_H = 32, A1-r5 §15), scalar
//! identifiers are u64, moments are u64 ticks whose unit the schema fixes.

/// A SHA-256 digest or content address, ℓ_H = 32 bytes, never truncated.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Digest(pub [u8; 32]);

macro_rules! digest_id {
    ($($(#[$doc:meta])* $name:ident),* $(,)?) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub Digest);
    )*};
}

digest_id!(
    /// Address of a policy revision Π (A1-r5 Def. 5.1, pid).
    PolicyId,
    /// Identifier of a TextRevision (A1-r5 §2, S4).
    RevId,
    /// Address of an Entry (A1-r5 §3).
    EvId,
    /// Address of an Anchor (A1-r5 §3).
    AnchorId,
    /// Identifier of a source DigitalObjectRevision (A1-r5 §2, S4).
    ObjId,
    /// Identifier of a FacsimileRevision (A1-r5 §2, S4).
    FacId,
    /// Address of the observed import or acquisition record (A1-r5 §3).
    OriginId,
    /// Key of a reviewer in the registry of a policy (A1-r5 §2).
    KeyId,
    /// Review protocol (A1-r5 §2).
    ProtoId,
);

macro_rules! scalar_id {
    ($($(#[$doc:meta])* $name:ident),* $(,)?) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub u64);
    )*};
}

scalar_id!(
    /// Subject of the context c (A1-r5 §6).
    SubjId,
    /// Territory of the context c.
    TerrId,
    /// Purpose of the context c.
    PurpId,
    /// 0-based page or file index of a facsimile (A1-r5 §3), not a printed label.
    PageIdx,
    /// Reviewer named by the basis of an Anchor (A1-r5 §3).
    ReviewerId,
    /// Rule of a policy (A1-r5 Def. 5.1).
    RuleId,
    /// Ground of a rule, the unit of revocation of an Allow (Def. 5.1).
    BasisId,
    /// Provider that receives or produced a text (Def. 5.1).
    ProvId,
    /// Language (A1-r5 §2).
    Lang,
    /// Item of a unit (A1-r5 §§7, 9).
    PropId,
    /// Unit, the answer of the gate to one skeleton (A1-r5 §§7, 9).
    UnitId,
);

/// A moment: ticks of the device clock (A1-r5 §2, Time).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Time(pub u64);

/// The context c of a request: set by the core, never by the interface
/// (DECISION §42).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Context {
    pub subj: SubjId,
    pub ter: TerrId,
    pub pur: PurpId,
}

/// The closed list Op of A1-r5 Def. 5.1, in its order; `code` is the
/// constructor number of the schema (§15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Citation,
    Translation,
    DerivedDisplay,
    ExternalModel,
    Ocr,
    Acquisition,
    Storage,
    Index,
    Discovery,
    RemoteView,
    Export,
    Log,
    Debug,
    Cache,
    Offline,
    Redistribution,
}

impl Op {
    const ALL: [Op; 16] = [
        Op::Citation,
        Op::Translation,
        Op::DerivedDisplay,
        Op::ExternalModel,
        Op::Ocr,
        Op::Acquisition,
        Op::Storage,
        Op::Index,
        Op::Discovery,
        Op::RemoteView,
        Op::Export,
        Op::Log,
        Op::Debug,
        Op::Cache,
        Op::Offline,
        Op::Redistribution,
    ];

    /// A `match` and not `self as u8`: Aeneas translates neither `as` nor `==`
    /// of an enum without fields, so kinds are compared by this code.
    pub fn code(self) -> u8 {
        match self {
            Op::Citation => 0,
            Op::Translation => 1,
            Op::DerivedDisplay => 2,
            Op::ExternalModel => 3,
            Op::Ocr => 4,
            Op::Acquisition => 5,
            Op::Storage => 6,
            Op::Index => 7,
            Op::Discovery => 8,
            Op::RemoteView => 9,
            Op::Export => 10,
            Op::Log => 11,
            Op::Debug => 12,
            Op::Cache => 13,
            Op::Offline => 14,
            Op::Redistribution => 15,
        }
    }

    /// The kind whose [`code`](Op::code) is `code`; `None` from 16 on.
    pub fn from_code(code: u8) -> Option<Op> {
        Op::ALL.get(usize::from(code)).copied()
    }

    /// Prot = Op ∖ RelOp: the operations the PEP mediates (A1-r5 §5, §16.4).
    pub fn is_protected(self) -> bool {
        !matches!(self, Op::Citation | Op::Translation | Op::DerivedDisplay)
    }
}
