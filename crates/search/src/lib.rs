// SPDX-License-Identifier: MPL-2.0
//! The search for a substring in one text (contract docs/specs/quote-path.md, "Поиск"):
//! the places that match a query, and around each the fragment that the list shows. The
//! text is looked through as a whole at every search, there is no index; BM25 and the
//! choice of an engine come in P2 (DECISION §42).
//!
//! Every function is pure and answers any input without a panic. Texts reach the search
//! only as scalars: it has no access to the database, and tools/check-workspace.py keeps
//! the list of its dependencies (ADR-0015).

// The same lints as in `idris-graphemes`.
#![forbid(
    clippy::indexing_slicing,
    clippy::string_slice,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    clippy::must_use_candidate
)]

mod boundaries;
mod fragment;
mod key;
mod sentence;

use boundaries::Boundaries;
use key::Key;
use std::ops::Range;

/// The most scalars a query may have, as the user typed it.
const QUERY_LIMIT: usize = 200;

/// Why there is nothing to search for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QueryRefusal {
    /// Only spaces, or nothing at all.
    Empty,
    /// More than 200 scalars.
    TooLong,
}

/// What to search for: both keys of the query, without the spaces at their edges.
#[derive(Clone, Debug)]
pub struct Query {
    exact: Vec<char>,
    /// Empty if the query has only scalars that this key removes. It then finds nothing.
    normalised: Vec<char>,
}

impl Query {
    /// The length is counted before any replacement. Only the exact key is asked whether
    /// it is empty: the other one is empty then too.
    pub fn new(query: &str) -> Result<Query, QueryRefusal> {
        if query.chars().count() > QUERY_LIMIT {
            return Err(QueryRefusal::TooLong);
        }
        let exact = Key::exact(query.chars()).trimmed();
        if exact.is_empty() {
            return Err(QueryRefusal::Empty);
        }
        let normalised = Key::normalised(query.chars()).trimmed();
        Ok(Query { exact, normalised })
    }
}

/// A place that matches the query.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Occurrence {
    /// Scalars of the text, whole graphemes.
    pub place: Range<usize>,
    /// Found by the exact key, whether or not by the normalised one too.
    pub exact: bool,
}

/// A row of the list: the sentences around an occurrence, cut if they are long.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fragment {
    /// Scalars of the text, whole graphemes: a place that may be quoted, if it passes the
    /// limits of an Entry.
    pub place: Range<usize>,
    /// At least one, all inside `place`; by their start, of equal ones the shorter first.
    pub occurrences: Vec<Occurrence>,
}

/// All fragments of `text` with an occurrence of `query`: first those with an exact one,
/// then the others, both by their place in the text. Each occurrence, overlapping ones
/// too, is in exactly one fragment; fragments may overlap.
///
/// An occurrence is a place where a key of the query stands in the same key of the text,
/// from the scalar of its first sign to the scalar of its last, widened to the nearest
/// boundaries of graphemes. A place that both keys find is one occurrence.
#[must_use]
pub fn search(text: &[char], query: &Query) -> Vec<Fragment> {
    let boundaries = Boundaries::new(text);
    let mut found = Vec::new();
    let mut look = |key: Key, query: &[char], exact| {
        found.extend(key.places_of(query).map(|place| Occurrence {
            place: boundaries.widen(place),
            exact,
        }));
    };
    look(Key::exact(text.iter().copied()), &query.exact, true);
    look(
        Key::normalised(text.iter().copied()),
        &query.normalised,
        false,
    );
    // Of the same place the exact occurrence is first, and it is the one that stays. Each
    // key gives its places in order, so the stable sort only merges two sorted runs.
    found.sort_by_key(|o| (o.place.start, o.place.end, !o.exact));
    found.dedup_by(|next, kept| next.place == kept.place);

    let sentences = sentence::sentences(text);
    let mut fragments: Vec<Fragment> = Vec::new();
    for occurrence in found {
        match fragments.last_mut() {
            // It does not begin before the fragment: an earlier occurrence is inside.
            Some(last) if occurrence.place.end <= last.place.end => {
                last.occurrences.push(occurrence);
            }
            _ => fragments.push(Fragment {
                place: fragment::around(&occurrence.place, text, &sentences, &boundaries),
                occurrences: vec![occurrence],
            }),
        }
    }
    // Stable: the place in the text decides among equal ones.
    fragments.sort_by_key(|f| !f.occurrences.iter().any(|o| o.exact));
    fragments
}
