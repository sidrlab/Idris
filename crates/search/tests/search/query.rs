// SPDX-License-Identifier: MPL-2.0
//! Which queries are refused.

use idris_search::{Query, QueryRefusal};

fn refusal(query: &str) -> Option<QueryRefusal> {
    Query::new(query).err()
}

#[test]
fn a_query_without_a_visible_scalar_is_refused() {
    for query in ["", " ", " \t\r\n\u{A0}\u{2003}"] {
        assert_eq!(refusal(query), Some(QueryRefusal::Empty), "{query:?}");
    }
}

/// Its normalised key is empty, the exact one is not.
#[test]
fn a_query_of_marks_alone_is_not_refused() {
    assert_eq!(refusal("\u{064B}"), None);
}

/// Counted as typed, before any replacement.
#[test]
fn a_query_has_at_most_200_scalars() {
    assert_eq!(refusal(&"ا".repeat(200)), None);
    assert_eq!(refusal(&"ا".repeat(201)), Some(QueryRefusal::TooLong));
    let spaces = format!("ا{}ا", " ".repeat(199));
    assert_eq!(refusal(&spaces), Some(QueryRefusal::TooLong));
}
