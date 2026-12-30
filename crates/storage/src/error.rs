// SPDX-License-Identifier: MPL-2.0
//! Errors of the store. A refused check leaves the database as it was: the
//! transition that hit it is rolled back.

use std::fmt;

#[derive(Debug)]
pub enum Error {
    /// Another core process (or connection) holds the database.
    Busy,
    /// The file is an SQLite database, but not the core database of Idris.
    ForeignDatabase,
    /// The database has a newer schema than this build knows; never downgraded.
    SchemaTooNew { found: u32, known: u32 },
    /// The moment of a transition is before the watermark W (S11): refused
    /// without content and without a Reason.
    ClockBehindWatermark,
    /// A number does not fit the stored width (a moment ≥ 2^63, also iss + Δ of a
    /// policy).
    OutOfRange,
    /// A content address is not the one of the bytes (S2).
    AddressMismatch,
    /// The bytes are not the object of a policy of the scheme 1.
    NotAPolicy,
    /// The revision of Π violates WF_Π, and G3 of the gate would refuse every unit.
    InvalidPolicy,
    /// There is no Cur: no revision of Π was ever published.
    NoPolicy,
    /// The revision of Π is not newer than Cur (ADR-0014).
    PolicyNotNewer,
    /// iss of the revision of Π is after t + ε (ADR-0014).
    PolicyFromFuture,
    /// A revocation of Entry or Anchor in Cur is missing or later in the new
    /// revision (S9).
    RevocationsNotMonotone,
    /// An execution or a release names a revision of Π that is not Cur.
    PolicyMismatch,
    /// A release names a key that is not the current one.
    ReleaseKeyMismatch,
    /// Cur has ended or has not begun at the moment of a decision (PEP-1).
    NotFresh,
    /// An execution without an Allow decision of the same operation and
    /// object under the same Cur (PEP-1).
    ExecWithoutAllow,
    /// Provenance of the same object, method and source already exists with
    /// another kind of the object.
    ProvenanceConflict,
    /// With the package more than 100 Anchors of one revision and one facsimile would meet
    /// a stretch of 10 000 scalars.
    AnchorLimit,
    /// The checkpoint after a cleanup did not go through: what was deleted may still be in
    /// the files of the database.
    Checkpoint,
    /// The schema refused an edit of an append-only record or a backward move
    /// of Cur or the watermark.
    Refused(&'static str),
    /// An earlier step of the transition failed; it can only be rolled back.
    Poisoned,
    /// A connection setting of ADR-0015 did not take effect.
    Pragma(&'static str),
    /// A stored value does not have the shape the schema promises.
    Corrupt(&'static str),
    /// Any other SQLite error.
    Sqlite(rusqlite::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Busy => write!(f, "the core database is open in another process"),
            Error::ForeignDatabase => write!(f, "not an Idris core database"),
            Error::SchemaTooNew { found, known } => {
                write!(f, "database schema {found} is newer than {known}")
            }
            Error::ClockBehindWatermark => write!(f, "clock is behind the watermark"),
            Error::OutOfRange => write!(f, "number out of the stored range"),
            Error::AddressMismatch => write!(f, "content address does not match the bytes"),
            Error::NotAPolicy => write!(f, "the bytes are not a policy revision"),
            Error::InvalidPolicy => write!(f, "policy revision is not well-formed"),
            Error::NoPolicy => write!(f, "no policy revision was published"),
            Error::PolicyNotNewer => write!(f, "policy revision is not newer than Cur"),
            Error::PolicyFromFuture => write!(f, "policy revision is issued after t + ε"),
            Error::RevocationsNotMonotone => write!(f, "revocations of Cur are not kept (S9)"),
            Error::PolicyMismatch => write!(f, "policy revision is not Cur"),
            Error::ReleaseKeyMismatch => write!(f, "release key is not the current one"),
            Error::NotFresh => write!(f, "decision outside the freshness of its policy"),
            Error::ExecWithoutAllow => write!(f, "execution without an Allow decision"),
            Error::ProvenanceConflict => write!(f, "conflicting provenance record"),
            Error::AnchorLimit => write!(f, "too many Anchors in one place of the text"),
            Error::Checkpoint => write!(f, "the checkpoint after a cleanup is not complete"),
            Error::Refused(why) => write!(f, "refused by the schema: {why}"),
            Error::Poisoned => write!(f, "an earlier step of the transition failed"),
            Error::Pragma(p) => write!(f, "PRAGMA {p} did not take effect"),
            Error::Corrupt(what) => write!(f, "stored {what} has a wrong shape"),
            Error::Sqlite(e) => write!(f, "sqlite: {e}"),
        }
    }
}

impl std::error::Error for Error {}

/// Messages of RAISE in the schema (migrations/*.sql) and their errors.
fn raised(msg: &str) -> Option<Error> {
    Some(match msg {
        "idris:S9" => Error::RevocationsNotMonotone,
        "idris:policy-not-newer" => Error::PolicyNotNewer,
        "idris:append-only" => Error::Refused("append-only record"),
        "idris:sealed" => Error::Refused("revocations of an accepted revision"),
        "idris:cur" => Error::Refused("Cur"),
        "idris:closed-list" => Error::Refused("closed list"),
        "idris:watermark" => Error::Refused("watermark"),
        "idris:ppid" => Error::PolicyMismatch,
        "idris:release-key" => Error::ReleaseKeyMismatch,
        "idris:fresh" => Error::NotFresh,
        "idris:exec" => Error::ExecWithoutAllow,
        "idris:audit-time" => Error::Refused("audit record time"),
        "idris:content" => Error::Refused("content of a source"),
        "idris:audit-shape" => Error::Refused("audit record shape"),
        _ => return None,
    })
}

impl From<rusqlite::Error> for Error {
    fn from(e: rusqlite::Error) -> Error {
        if let rusqlite::Error::SqliteFailure(_, Some(msg)) = &e
            && let Some(mapped) = raised(msg)
        {
            return mapped;
        }
        match e.sqlite_error_code() {
            Some(rusqlite::ErrorCode::DatabaseBusy | rusqlite::ErrorCode::DatabaseLocked) => {
                Error::Busy
            }
            _ => Error::Sqlite(e),
        }
    }
}
