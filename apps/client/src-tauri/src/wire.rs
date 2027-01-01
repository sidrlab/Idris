// SPDX-License-Identifier: MPL-2.0
//! What goes between the interface and the core (docs/specs/quote-path.md, «Команды» and
//! «Ответы»): the arguments of the commands and the messages in their channels.
//!
//! A message is an object whose `kind` is the name of the variant of [`Answer`] or [`Notice`],
//! with its fields beside it. Moments are in milliseconds since 1970, pages are counted from 0,
//! and an address is 64 digits in hex. The one message that is not JSON is a drawn page, see
//! [`answer`].

use idris_app::{Answer, Fragment, Notice, Page, Picture};
use idris_core::{Digest, PageIdx, RevId, Time};
use idris_storage::Passage;
use serde::Deserialize;
use serde_json::{Value, json};
use tauri::ipc::InvokeResponseBody;

/// The address of a text: 64 digits in hex.
#[derive(Deserialize, Clone, Copy)]
#[serde(try_from = "String")]
pub struct Rev(pub RevId);

impl TryFrom<String> for Rev {
    type Error = &'static str;

    fn try_from(hex: String) -> Result<Rev, &'static str> {
        bytes(&hex)
            .map(|bytes| Rev(RevId(Digest(bytes))))
            .ok_or("an address is 64 digits in hex")
    }
}

fn bytes(hex: &str) -> Option<[u8; 32]> {
    let digit = |c: char| u8::try_from(c.to_digit(16)?).ok();
    let digits: Vec<u8> = hex.chars().map(digit).collect::<Option<_>>()?;
    let (pairs, []) = digits.as_chunks::<2>() else {
        return None;
    };
    let bytes: Vec<u8> = pairs.iter().map(|[high, low]| high << 4 | low).collect();
    bytes.try_into().ok()
}

fn hex(rev: RevId) -> String {
    rev.0.0.iter().map(|b| format!("{b:02x}")).collect()
}

/// A place to quote. That it is in the text the core checks.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Place {
    rev: Rev,
    aoff: u64,
    len: u64,
}

impl From<Place> for Passage {
    fn from(place: Place) -> Passage {
        Passage {
            rev: place.rev.0,
            aoff: place.aoff,
            len: place.len,
        }
    }
}

/// See [`idris_app::Next`].
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Next {
    rev: Rev,
    seen: usize,
}

impl From<Next> for idris_app::Next {
    fn from(next: Next) -> idris_app::Next {
        idris_app::Next {
            rev: next.rev.0,
            seen: next.seen,
        }
    }
}

/// The message for `answer`. It is JSON, but [`Answer::Page`] is bytes: the length of its JSON
/// in 4 bytes, the lowest first, the JSON, and the pixels, 4 bytes each, row by row.
pub fn answer(answer: Answer) -> InvokeResponseBody {
    let message = match answer {
        Answer::Fragments { portion, until } => json!({
            "kind": "fragments",
            "rev": hex(portion.rev),
            "source": portion.source,
            "fragments": portion.fragments.iter().map(fragment).collect::<Vec<_>>(),
            "total": portion.total,
            "until": moment(until),
        }),
        Answer::SearchEnd { revisions } => json!({ "kind": "search_end", "revisions": revisions }),
        Answer::Page { picture, until } => return drawn(&picture, until),
        Answer::Quote { quote, until } => json!({
            "kind": "quote",
            "rev": hex(quote.place.rev),
            "aoff": quote.place.aoff,
            "len": quote.place.len,
            "text": quote.text,
            "source": quote.source,
            "pages": quote.pages.iter().map(page).collect::<Vec<_>>(),
            "until": moment(until),
        }),
        Answer::Shared(text) => json!({ "kind": "shared", "text": text }),
        Answer::Withheld(reason) => json!({ "kind": "withheld", "reason": reason.name() }),
        Answer::Done => json!({ "kind": "done" }),
        Answer::Unavailable(why) => json!({ "kind": "unavailable", "reason": why.name() }),
    };
    InvokeResponseBody::Json(message.to_string())
}

/// The message for `notice`.
pub fn notice(notice: Notice) -> InvokeResponseBody {
    let message = match notice {
        Notice::Open => json!({ "kind": "open" }),
        Notice::Closed(why) => json!({ "kind": "closed", "reason": why.name() }),
        Notice::Changed => json!({ "kind": "changed" }),
    };
    InvokeResponseBody::Json(message.to_string())
}

fn drawn(picture: &Picture, until: Option<Time>) -> InvokeResponseBody {
    let header = json!({
        "kind": "page",
        "width": picture.raster.width,
        "height": picture.raster.height,
        "page": page(&picture.page),
        "previous": picture.previous.map(number),
        "next": picture.next.map(number),
        "until": moment(until),
    })
    .to_string();
    let length = u32::try_from(header.len()).expect("a page has few labels, and they are short");
    let pixels = picture.raster.rgba.as_slice();
    InvokeResponseBody::Raw([&length.to_le_bytes(), header.as_bytes(), pixels].concat())
}

fn fragment(fragment: &Fragment) -> Value {
    let occurrences = fragment.occurrences.iter();
    json!({
        "aoff": fragment.place.aoff,
        "len": fragment.place.len,
        "text": fragment.text,
        "occurrences": occurrences.map(|at| [at.start, at.end]).collect::<Vec<_>>(),
        "page": fragment.page.as_ref().map(page),
    })
}

fn page(page: &Page) -> Value {
    json!({ "page": number(page.page), "labels": page.labels })
}

fn number(page: PageIdx) -> u64 {
    page.0
}

fn moment(until: Option<Time>) -> Option<u64> {
    until.map(|t| t.0)
}
