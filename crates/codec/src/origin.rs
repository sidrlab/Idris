// SPDX-License-Identifier: MPL-2.0
//! The observed origin of an object, the value behind an OriginId.

use idris_core::{Digest, Time};

/// What the core recorded when an object came into being (ADR-0015). Its address is
/// `Entry::orig` and the `prov` of the basis of an Anchor. The address of the object
/// itself is not here: it depends on this one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Origin {
    pub kind: OriginKind,
    pub method: OriginMethod,
    /// The digest of the package or of the revision it was taken from.
    pub source: Digest,
    /// The version of the core that made the record.
    pub core: Vec<char>,
    pub t: Time,
}

/// The kind of the object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OriginKind {
    TextRevision,
    FacsimileRevision,
    Anchor,
    Entry,
}

/// The operation that gave the object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OriginMethod {
    PackageImport,
    /// `run` is the number of the record of this run in the audit log: without it two
    /// runs of one moment over the same source would have one origin.
    Acquisition {
        run: u64,
    },
}
