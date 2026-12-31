// SPDX-License-Identifier: MPL-2.0
//! The two keys by which a text and a query are compared.

use std::ops::Range;

/// The scalars of a string after the replacements, and where each one stands in it.
pub(crate) struct Key {
    scalars: Vec<char>,
    places: Vec<usize>,
}

impl Key {
    /// Only a run of White_Space becomes one space. A line of the print ends inside a
    /// sentence, so the end of a line has to be a space.
    pub(crate) fn exact(string: impl Iterator<Item = char>) -> Key {
        Key::new(string, Some)
    }

    /// Also without marks, and with one letter for its spellings.
    pub(crate) fn normalised(string: impl Iterator<Item = char>) -> Key {
        Key::new(string, normalised)
    }

    /// Runs of spaces are joined last: a removed scalar may have stood between two.
    fn new(string: impl Iterator<Item = char>, replace: fn(char) -> Option<char>) -> Key {
        let (mut scalars, mut places) = (Vec::new(), Vec::new());
        for (place, c) in string.enumerate() {
            let c = match replace(c) {
                None => continue,
                Some(c) if !c.is_whitespace() => c,
                Some(_) if scalars.last() == Some(&' ') => continue,
                Some(_) => ' ',
            };
            scalars.push(c);
            places.push(place);
        }
        Key { scalars, places }
    }

    /// The scalars without the space at each edge; a key has no two in a row.
    pub(crate) fn trimmed(self) -> Vec<char> {
        let key = self.scalars.as_slice();
        let key = key.strip_prefix(&[' ']).unwrap_or(key);
        key.strip_suffix(&[' ']).unwrap_or(key).to_vec()
    }

    /// Every place of the string whose key is `query`, overlapping ones too: from the
    /// scalar of the first sign to the scalar of the last. An empty `query` has none.
    pub(crate) fn places_of(&self, query: &[char]) -> impl Iterator<Item = Range<usize>> {
        let last = query.len().checked_sub(1);
        last.into_iter().flat_map(move |last| {
            self.scalars
                .windows(query.len())
                .zip(self.places.iter().zip(self.places.iter().skip(last)))
                .filter(move |(window, _)| *window == query)
                .map(|(_, (&first, &last))| first..last.saturating_add(1))
        })
    }
}

/// `None`: the scalar is not in the key. The marks are all those of category Mn in the
/// Arabic blocks of Unicode 18.0.
fn normalised(c: char) -> Option<char> {
    match c {
        '\u{0610}'..='\u{061A}'
        | '\u{064B}'..='\u{065F}'
        | '\u{0670}'
        | '\u{06D6}'..='\u{06DC}'
        | '\u{06DF}'..='\u{06E4}'
        | '\u{06E7}'
        | '\u{06E8}'
        | '\u{06EA}'..='\u{06ED}'
        | '\u{0897}'..='\u{089F}'
        | '\u{08CA}'..='\u{08E1}'
        | '\u{08E3}'..='\u{08FF}'
        | '\u{10ECB}'..='\u{10ECF}'
        | '\u{10EF0}'..='\u{10EFF}' => None,
        // The tatweel.
        '\u{0640}' => None,
        // Invisible: joiners, marks of direction and other scalars of format.
        '\u{061C}'
        | '\u{200B}'..='\u{200F}'
        | '\u{202A}'..='\u{202E}'
        | '\u{2060}'..='\u{2064}'
        | '\u{2066}'..='\u{2069}'
        | '\u{FEFF}' => None,
        // Alef with madda, with hamza above and below, alef wasla.
        '\u{0622}' | '\u{0623}' | '\u{0625}' | '\u{0671}' => Some('\u{0627}'),
        // Waw with hamza.
        '\u{0624}' => Some('\u{0648}'),
        // Yeh with hamza, alef maksura.
        '\u{0626}' | '\u{0649}' => Some('\u{064A}'),
        // Teh marbuta: heh.
        '\u{0629}' => Some('\u{0647}'),
        _ => Some(c),
    }
}
