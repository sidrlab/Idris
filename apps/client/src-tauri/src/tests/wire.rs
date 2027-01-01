// SPDX-License-Identifier: MPL-2.0

use idris_app::{
    Answer, Closed, Fragment, Notice, Page, Picture, Portion, Quote, Reason, Unavailable,
};
use idris_core::{Digest, PageIdx, RevId, Time};
use idris_pdf::Raster;
use idris_storage::{Passage, Stretch};
use serde_json::{Value, from_value, json};
use tauri::ipc::InvokeResponseBody;

use crate::wire::{self, Place, answer, notice};

const REV: RevId = RevId(Digest([0xa7; 32]));

fn hex() -> String {
    "a7".repeat(32)
}

fn page(page: u64, label: &str) -> Page {
    Page {
        page: PageIdx(page),
        labels: vec![label.to_owned()],
    }
}

fn read(body: InvokeResponseBody) -> Value {
    let InvokeResponseBody::Json(text) = body else {
        panic!("bytes");
    };
    serde_json::from_str(&text).unwrap()
}

#[test]
fn portion_tells_its_source_places_occurrences_and_term() {
    let fragment = |aoff, page| Fragment {
        place: Stretch { aoff, len: 3 },
        text: "<b>".to_owned(),
        occurrences: vec![0..2, 1..3],
        page,
    };
    let portion = Portion {
        rev: REV,
        source: "the source".to_owned(),
        fragments: vec![fragment(83, Some(page(2, "٢"))), fragment(90, None)],
        total: 7,
    };
    let until = Some(Time(1_000));
    assert_eq!(
        read(answer(Answer::Fragments { portion, until })),
        json!({
            "kind": "fragments",
            "rev": hex(),
            "source": "the source",
            "fragments": [
                {
                    "aoff": 83,
                    "len": 3,
                    "text": "<b>",
                    "occurrences": [[0, 2], [1, 3]],
                    "page": { "page": 2, "labels": ["٢"] },
                },
                {
                    "aoff": 90,
                    "len": 3,
                    "text": "<b>",
                    "occurrences": [[0, 2], [1, 3]],
                    "page": null,
                },
            ],
            "total": 7,
            "until": 1000,
        })
    );
}

#[test]
fn quote_tells_its_place_source_pages_and_term() {
    let quote = Quote {
        place: Passage {
            rev: REV,
            aoff: 83,
            len: 30,
        },
        text: "the text".to_owned(),
        source: "the source".to_owned(),
        pages: vec![page(2, "٢"), page(3, "٣")],
    };
    assert_eq!(
        read(answer(Answer::Quote { quote, until: None })),
        json!({
            "kind": "quote",
            "rev": hex(),
            "aoff": 83,
            "len": 30,
            "text": "the text",
            "source": "the source",
            "pages": [{ "page": 2, "labels": ["٢"] }, { "page": 3, "labels": ["٣"] }],
            "until": null,
        })
    );
}

#[test]
fn picture_comes_as_bytes_the_length_of_the_header_the_header_and_the_pixels() {
    let picture = Picture {
        raster: Raster {
            width: 1,
            height: 2,
            rgba: vec![1, 2, 3, 4, 5, 6, 7, 8],
        },
        page: page(2, "٢"),
        previous: None,
        next: Some(PageIdx(3)),
    };
    let until = Some(Time(5));
    let InvokeResponseBody::Raw(bytes) = answer(Answer::Page { picture, until }) else {
        panic!("JSON");
    };
    let (length, rest) = bytes.split_first_chunk::<4>().unwrap();
    let (header, pixels) = rest.split_at(u32::from_le_bytes(*length) as usize);
    assert_eq!(
        serde_json::from_slice::<Value>(header).unwrap(),
        json!({
            "kind": "page",
            "width": 1,
            "height": 2,
            "page": { "page": 2, "labels": ["٢"] },
            "previous": null,
            "next": 3,
            "until": 5,
        })
    );
    assert_eq!(pixels, [1, 2, 3, 4, 5, 6, 7, 8]);
}

#[test]
fn answers_without_a_term_tell_their_kind_and_name() {
    let withheld = Reason::Quote(idris_verifier::QuoteReason::UnverifiedPage);
    for (given, sent) in [
        (
            Answer::SearchEnd { revisions: 2 },
            json!({ "kind": "search_end", "revisions": 2 }),
        ),
        (
            Answer::Shared("text".to_owned()),
            json!({ "kind": "shared", "text": "text" }),
        ),
        (
            Answer::Withheld(withheld),
            json!({ "kind": "withheld", "reason": "unverified_page" }),
        ),
        (Answer::Done, json!({ "kind": "done" })),
        (
            Answer::Unavailable(Unavailable::KeyLost),
            json!({ "kind": "unavailable", "reason": "key_lost" }),
        ),
    ] {
        assert_eq!(read(answer(given)), sent);
    }
}

#[test]
fn notices_tell_whether_the_display_is_open() {
    for (given, sent) in [
        (Notice::Open, json!({ "kind": "open" })),
        (Notice::Changed, json!({ "kind": "changed" })),
        (
            Notice::Closed(Closed::Unchecked),
            json!({ "kind": "closed", "reason": "closed" }),
        ),
    ] {
        assert_eq!(read(notice(given)), sent);
    }
}

#[test]
fn place_is_read_as_it_was_sent() {
    let place: Place = from_value(json!({ "rev": hex(), "aoff": 83, "len": 30 })).unwrap();
    let passage = Passage {
        rev: REV,
        aoff: 83,
        len: 30,
    };
    assert_eq!(Passage::from(place), passage);
    let next: wire::Next = from_value(json!({ "rev": hex(), "seen": 50 })).unwrap();
    assert_eq!(
        idris_app::Next::from(next),
        idris_app::Next { rev: REV, seen: 50 }
    );
}

#[test]
fn each_half_of_a_byte_of_an_address_is_read() {
    let hex = "0123456789abcdef".repeat(4);
    let place: Place = from_value(json!({ "rev": hex, "aoff": 0, "len": 1 })).unwrap();
    let bytes = [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef].repeat(4);
    assert_eq!(Passage::from(place).rev.0.0.to_vec(), bytes);
}

#[test]
fn address_that_is_not_32_bytes_in_hex_is_refused() {
    let long = "a7".repeat(33);
    let odd = "a7".repeat(31) + "a";
    let sign = "a7".repeat(31) + "+7";
    for rev in ["", "a7", &long, &odd, &sign] {
        assert!(from_value::<Place>(json!({ "rev": rev, "aoff": 0, "len": 1 })).is_err());
    }
}

/// Threat У21 of docs/specs/security.md: the interface does not set the context.
#[test]
fn place_with_any_other_field_is_refused() {
    for name in ["subj", "ter", "pur", "loc", "rqid", "t"] {
        let mut place = json!({ "rev": hex(), "aoff": 0, "len": 1 });
        place[name] = 0.into();
        assert!(from_value::<Place>(place).is_err(), "{name}");
        let mut next = json!({ "rev": hex(), "seen": 0 });
        next[name] = 0.into();
        assert!(from_value::<wire::Next>(next).is_err(), "{name}");
    }
}
