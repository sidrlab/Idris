// SPDX-License-Identifier: MPL-2.0
//! The observed origin of an object, the value behind an OriginId.

use idris_core::{Digest, Time};

/// Where an object came from (ADR-0015). Its address is `Entry::orig` and the `prov` of
/// the basis of an Anchor, so it cannot name the object itself: the address of an Entry
/// or an Anchor depends on this one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Origin {
    pub kind: OriginKind,
    pub method: OriginMethod,
    /// The address of what the object belongs to: the facsimile of an Anchor, the text
    /// revision of an Entry.
    pub source: Digest,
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
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OriginMethod {
    /// The moment, the build of the core and the package are left out on purpose: the
    /// address of an Anchor then changes only with the Anchor itself. It is the same on
    /// every installation and in every version of the package, so one line of `rva` in a
    /// policy revokes it everywhere. What is left out is in the Provenance of the store.
    PackageImport,
    Acquisition {
        /// The number of the record of this run in the audit log: without it two runs of
        /// one moment over the same source would have one origin.
        run: u64,
        /// The version of the build of the core that made the run.
        core: Vec<char>,
        t: Time,
    },
}
