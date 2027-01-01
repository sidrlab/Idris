// SPDX-License-Identifier: MPL-2.0
//! The line that names a source (docs/specs/quote-path.md «Цитата»).

use idris_core::RevId;
use idris_package::attribution;
use idris_storage::Transition;

use crate::Unavailable;

/// The line of the last package with which the text `rev` was imported: a corrected line comes
/// in a new package.
pub(crate) fn source_of(tr: &Transition<'_>, rev: RevId) -> Result<String, Unavailable> {
    let manifest = tr.last_manifest(rev)?.ok_or(Unavailable::Failed)?;
    attribution(&manifest).map_err(|_| Unavailable::Failed)
}
