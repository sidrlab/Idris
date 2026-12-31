// SPDX-License-Identifier: MPL-2.0
//! The sentences of a text.

use std::ops::Range;

/// What the scalars before this one are for the end of a sentence.
#[derive(Clone, Copy)]
enum Tail {
    /// Nothing that ends it.
    Inside,
    /// A row of the signs that end it, unless two dots stand together: that is an ellipsis.
    Row { ellipsis: bool },
    /// Closing signs after a row without an ellipsis.
    Closed,
}

/// The sentences in order, without the spaces around them: every scalar that is not a
/// space is in exactly one.
///
/// A sentence ends with a row of `.`, `؟`, `?`, `!`, `۔` and the closing signs after it, if
/// a space or the end of the text follows. Otherwise the end of the text ends it.
pub(crate) fn sentences(text: &[char]) -> Vec<Range<usize>> {
    let mut found = Vec::new();
    let mut current: Option<Range<usize>> = None;
    let mut tail = Tail::Inside;
    let mut previous = ' ';
    for (place, &c) in text.iter().enumerate() {
        if c.is_whitespace() {
            if matches!(tail, Tail::Row { ellipsis: false } | Tail::Closed) {
                found.extend(current.take());
            }
            tail = Tail::Inside;
        } else {
            current.get_or_insert(place..place).end = place.saturating_add(1);
            tail = match (c, tail) {
                ('.' | '؟' | '?' | '!' | '۔', Tail::Row { ellipsis }) => Tail::Row {
                    ellipsis: ellipsis || (previous, c) == ('.', '.'),
                },
                ('.' | '؟' | '?' | '!' | '۔', _) => Tail::Row { ellipsis: false },
                ('»' | ')' | ']' | '”' | '"', Tail::Row { ellipsis: false } | Tail::Closed) => {
                    Tail::Closed
                }
                _ => Tail::Inside,
            };
        }
        previous = c;
    }
    found.extend(current);
    found
}
