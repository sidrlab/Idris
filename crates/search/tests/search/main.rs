// SPDX-License-Identifier: MPL-2.0
//! The search against its contract (docs/specs/quote-path.md, "Поиск"). Expected places
//! are written out by hand, taken from the agreed examples or found by the definition
//! over the whole text; never by the function under test.

mod cut;
mod fragments;
mod graphemes;
mod keys;
mod pair;
mod query;
mod sentences;

use idris_search::{Query, search};

/// A fragment as the examples write it: its start and length, and its occurrences by
/// their start in the fragment, length and exactness.
type Found = (usize, usize, Vec<(usize, usize, bool)>);

#[track_caller]
fn find(text: &str, query: &str) -> Vec<Found> {
    let text: Vec<char> = text.chars().collect();
    let query = Query::new(query).expect("a query that can be searched for");
    search(&text, &query)
        .into_iter()
        .map(|f| {
            let occurrences = f
                .occurrences
                .iter()
                .map(|o| (o.place.start - f.place.start, o.place.len(), o.exact))
                .collect();
            (f.place.start, f.place.len(), occurrences)
        })
        .collect()
}

/// The start and length of each fragment.
#[track_caller]
fn places(text: &str, query: &str) -> Vec<(usize, usize)> {
    find(text, query)
        .into_iter()
        .map(|(start, len, _)| (start, len))
        .collect()
}
