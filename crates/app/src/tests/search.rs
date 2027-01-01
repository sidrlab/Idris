// SPDX-License-Identifier: MPL-2.0
//! The command `search` (docs/specs/quote-path.md «Поиск», «Показ»), with the agreed examples
//! over the pair 2832482.

use std::ops::Range;

use idris_codec::write_anchor;
use idris_core::{Op, PageIdx, Time};
use idris_package::{Package, first_policy};
use idris_storage::{Shown, Store, Stretch};
use rusqlite::{Connection, params};

use super::common::{TempDir, package, package_with_pages, pair, rev};
use super::desk::{Desk, END, SHOW, T, close, desk, desk_in, policy};
use crate::{Answer, Closed, Fragment, Next, Page, Portion, Unavailable};

/// The portion of an answer, and until when it may be seen.
#[track_caller]
fn fragments(answer: &Answer) -> (&Portion, u64) {
    match answer {
        Answer::Fragments { portion, until } => (portion, until.unwrap().0),
        other => panic!("{other:?}"),
    }
}

/// The page of the only fragment that `query` finds in the only text, and the end of the answer.
#[track_caller]
fn page_of(desk: &Desk, query: &str) -> (Option<Page>, u64) {
    let answers = desk.search(query, None);
    let (portion, until) = fragments(&answers[0]);
    assert_eq!(portion.fragments.len(), 1);
    (portion.fragments[0].page.clone(), until)
}

fn page(number: u64, labels: &[&str]) -> Option<Page> {
    Some(Page {
        page: PageIdx(number),
        labels: labels.iter().map(|&label| label.to_owned()).collect(),
    })
}

fn one(range: Range<usize>) -> Vec<Range<usize>> {
    std::iter::once(range).collect()
}

fn refused(why: Unavailable) -> Answer {
    Answer::Unavailable(why)
}

const ONE_TEXT: Answer = Answer::SearchEnd { revisions: 1 };

#[test]
fn found_fragment_comes_with_its_source_its_occurrences_and_its_page() {
    let pair = pair();
    let desk = desk(&first_policy(&pair, Time(T)).unwrap(), &[&pair]);
    let before = desk.log().len();
    let answers = desk.search("وحروف الخفض", None);
    let fragment = Fragment {
        place: Stretch {
            aoff: 139,
            len: 100,
        },
        text: pair.text().chars().skip(139).take(100).collect(),
        occurrences: one(0..11),
        page: page(2, &["٢"]),
    };
    let portion = Portion {
        rev: pair.rev(),
        source: pair.attribution().to_owned(),
        fragments: vec![fragment],
        total: 1,
    };
    let until = Some(Time(END));
    assert_eq!(answers, [Answer::Fragments { portion, until }, ONE_TEXT]);
    let range = Shown::Range { off: 139, len: 100 };
    assert_eq!(
        desk.executed(before),
        [
            (Op::Offline, pair.rev(), range),
            (Op::Storage, pair.rev(), Shown::Object),
            (Op::Index, pair.rev(), Shown::Object),
        ]
    );
    // An occurrence is counted from the start of its fragment.
    let answers = desk.search("ومذ ومنذ", None);
    let (portion, _) = fragments(&answers[0]);
    assert_eq!(portion.fragments[0].place.aoff, 139);
    assert_eq!(portion.fragments[0].occurrences, one(63..71));
    // In one sentence the word stands twice.
    let answers = desk.search("الخمسة", None);
    let (portion, _) = fragments(&answers[0]);
    let found = portion.fragments.iter().map(|f| f.occurrences.len());
    assert_eq!((portion.total, found.sum()), (7, 8));
}

#[test]
fn search_that_finds_nothing_is_decided_and_answered_with_no_fragment() {
    let book = package("a", b"pdf", "one two", &[(0, 3)]);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let before = desk.log().len();
    let answers = desk.search("xyz", None);
    let (portion, _) = fragments(&answers[0]);
    assert_eq!((portion.fragments.len(), portion.total), (0, 0));
    assert_eq!(answers[1..], [ONE_TEXT]);
    assert_eq!(desk.log().len() - before, 3 + 2);
}

#[test]
fn search_without_texts_has_only_its_end() {
    let book = package("a", b"pdf", "one two", &[(0, 3)]);
    // Nothing is allowed, so the book is not stored.
    let desk = desk(&policy(T, &[], &[]), &[&book]);
    let end = Answer::SearchEnd { revisions: 0 };
    assert_eq!(desk.search("one", None), [end]);
}

#[test]
fn search_that_does_not_begin_has_one_answer_and_no_end() {
    let book = package("a", b"pdf", "one two", &[(0, 3)]);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let log = desk.log();
    for query in ["  ", &"a".repeat(201)] {
        assert_eq!(desk.search(query, None), [refused(Unavailable::Query)]);
    }
    for why in [Closed::Starting, Closed::Clock, Closed::Unchecked] {
        desk.close(why);
        for query in ["one", "  "] {
            let closed = refused(Unavailable::Closed(why));
            let answers = desk.during_a_pass(|| desk.search(query, None));
            assert_eq!(answers, [closed]);
        }
    }
    assert_eq!(desk.log(), log);
}

#[test]
fn fragments_come_by_fifty_and_the_next_portion_goes_on_after_those_seen() {
    let text = "x one. ".repeat(120);
    let book = package("a", b"pdf", &text, &[(0, 3)]);
    let other = package("b", b"pdf", "one", &[(0, 3)]);
    let desk = desk(&policy(T, &[&book, &other], &SHOW), &[&book, &other]);
    let mut seen = 0;
    for len in [50, 50, 20, 0] {
        let next = Next {
            rev: book.rev(),
            seen,
        };
        let answers = desk.search("one", Some(next));
        let (portion, _) = fragments(&answers[0]);
        assert_eq!((portion.rev, portion.total), (book.rev(), 120));
        let places = portion.fragments.iter().map(|f| f.place);
        let expected = (seen..seen + len).map(|i| Stretch {
            aoff: i as u64 * 7,
            len: 6,
        });
        assert!(places.eq(expected), "{seen}");
        // Only this text is looked through.
        assert_eq!(answers[1..], [ONE_TEXT]);
        seen += len;
    }
    let answers = desk.search("one", None);
    let firsts = answers[..2].iter().map(|answer| fragments(answer).0);
    let mut firsts: Vec<_> = firsts.map(|p| (p.total, p.fragments.len())).collect();
    firsts.sort_unstable();
    assert_eq!(firsts, [(1, 1), (120, 50)]);
}

#[test]
fn each_text_has_its_own_answer_and_a_refusal_of_one_does_not_hide_the_others() {
    let [shown, damaged, denied] =
        ["one a", "one b", "one c"].map(|text| package(text, b"pdf", text, &[(0, 3)]));
    let mut rights = policy(T, &[&shown, &damaged], &SHOW);
    let stored = policy(T, &[&denied], &[Op::Storage, Op::Index]);
    rights.rules.extend(stored.rules.into_iter().map(|mut r| {
        r.rid.0 += 6;
        r
    }));
    let dir = TempDir::new("each");
    drop(desk_in(&dir, &rights, &[&shown, &damaged, &denied]));
    let connection = Connection::open(dir.db()).unwrap();
    let damage = "DROP TRIGGER text_revision_no_update; \
                  UPDATE text_revision SET body = x'61' WHERE body = CAST('one b' AS BLOB)";
    connection.execute_batch(damage).unwrap();
    drop(connection);

    let desk = desk_in(&dir, &rights, &[&shown]);
    let answers = desk.search("one", None);
    assert_eq!(answers[3..], [Answer::SearchEnd { revisions: 3 }]);
    let mut books = [&shown, &damaged, &denied];
    books.sort_by_key(|book| book.rev().0.0);
    for (book, answer) in books.into_iter().zip(&answers) {
        let why = match book.text() {
            "one a" => {
                let portion = fragments(answer).0;
                assert_eq!((portion.rev, &*portion.source), (book.rev(), "one a"));
                continue;
            }
            "one b" => Unavailable::Failed,
            _ => Unavailable::Unknown,
        };
        assert_eq!(answer, &refused(why));
    }
}

#[test]
fn each_text_is_shown_by_the_rights_of_its_own_moment() {
    let [one, two] = ["one a", "one b"].map(|text| package(text, b"pdf", text, &[(0, 3)]));
    let mut rights = policy(T, &[&one, &two], &SHOW);
    for rule in rights.rules.iter_mut().filter(|r| r.op == Op::Offline) {
        rule.until = Time(T + 1);
    }
    let (desk, mut answers) = (desk(&rights, &[&one, &two]), vec![]);
    desk.core.search("one", None, |answer| {
        desk.hand.set(T + 1);
        answers.push(answer);
    });
    assert_eq!(fragments(&answers[0]).1, T + 1);
    let end = Answer::SearchEnd { revisions: 2 };
    assert_eq!(answers[1..], [refused(Unavailable::Unknown), end]);
}

#[test]
fn next_portion_of_a_text_that_is_not_stored_is_missing() {
    let book = package("a", b"pdf", "one two", &[(0, 3)]);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let (rev, seen) = (rev(1), 0);
    let why = refused(Unavailable::Missing);
    assert_eq!(
        desk.search("one", Some(Next { rev, seen })),
        [why, ONE_TEXT]
    );
}

#[test]
fn ended_policy_and_a_clock_behind_refuse_each_text() {
    let [one, two] = ["one a", "one b"].map(|text| package(text, b"pdf", text, &[(0, 3)]));
    let desk = desk(&policy(T, &[&one, &two], &SHOW), &[&one, &two]);
    let log = desk.log();
    for (t, why) in [
        (END, Unavailable::Stale),
        (T - 1, Unavailable::Closed(Closed::Clock)),
    ] {
        desk.hand.set(t);
        let end = Answer::SearchEnd { revisions: 2 };
        assert_eq!(desk.search("one", None), [refused(why), refused(why), end]);
    }
    assert_eq!(desk.log(), log);
}

#[test]
fn display_that_closes_after_the_search_has_begun_shows_nothing() {
    let [one, two] = ["one a", "one b"].map(|text| package(text, b"pdf", text, &[(0, 3)]));
    let desk = desk(&policy(T, &[&one, &two], &SHOW), &[&one, &two]);
    let log = desk.log();
    desk.at_the_next_reading(|core| close(core, Closed::Unchecked));
    let why = refused(Unavailable::Closed(Closed::Unchecked));
    let end = Answer::SearchEnd { revisions: 2 };
    assert_eq!(desk.search("one", None), [why.clone(), why, end]);
    assert_eq!(desk.log(), log);
}

#[test]
fn source_is_that_of_the_last_package_of_the_text() {
    let [first, second] =
        ["first", "second"].map(|name| package(name, b"pdf", "one two", &[(0, 3)]));
    let desk = desk(&policy(T, &[&first], &SHOW), &[&first, &second]);
    let answers = desk.search("one", None);
    assert_eq!(fragments(&answers[0]).0.source, "second");
}

/// The text of the tests of the page, one sentence.
const TEXT: &str = "aa bb cc dd ee";

fn with_pages(name: &str, spans: &[(u64, u64, u64, &str)]) -> Package {
    package_with_pages(name, b"pdf", TEXT, spans)
}

#[test]
fn page_of_a_fragment_is_the_one_where_its_first_occurrence_begins() {
    let spans = [(1, 0, 3, "i"), (2, 3, 7, "ii"), (3, 9, 11, "")];
    let book = with_pages("a", &spans);
    // Of the two pages of `ee` neither is confirmed; those of `bb` are the same one.
    let more = [(2, 1, 5, "2"), (4, 12, 14, "4")];
    let other = with_pages("b", &[(5, 12, 13, "5")]);
    let desk = desk(
        &policy(T, &[&book], &SHOW),
        &[&book, &with_pages("c", &more), &other],
    );
    for (query, expected) in [
        ("aa", page(0, &["i"])),
        ("bb", page(1, &["2", "ii"])),
        ("b cc", page(1, &["2", "ii"])),
        ("cc dd", page(1, &["ii"])),
        ("c dd", None),
        ("dd", page(2, &[])),
        ("ee", None),
        ("e", None),
    ] {
        assert_eq!(page_of(&desk, query).0, expected, "{query}");
    }
}

#[test]
fn revoked_anchor_gives_no_page_and_one_that_will_be_gives_the_end() {
    let book = with_pages("a", &[(1, 0, 3, "1"), (2, 3, 6, "2"), (3, 6, 9, "3")]);
    let [one, two, three] = [0, 1, 2].map(|i| book.anchors()[i].aid);
    let mut rights = policy(T, &[&book], &SHOW);
    // Of two lines about one Anchor the earlier moment counts.
    let lines = [(one, 2), (two, 0), (two, 9), (three, 9), (three, 5)];
    rights.rva = lines.map(|(aid, t)| (aid, Time(T + t))).to_vec();
    let desk = desk(&rights, &[&book]);
    assert_eq!(page_of(&desk, "aa"), (page(0, &["1"]), T + 2));
    assert_eq!(page_of(&desk, "bb"), (None, END));
    assert_eq!(page_of(&desk, "cc"), (page(2, &["3"]), T + 5));
    assert_eq!(page_of(&desk, "dd"), (None, END));
    desk.hand.set(T + 1);
    assert_eq!(page_of(&desk, "aa"), (page(0, &["1"]), T + 2));
    desk.hand.set(T + 2);
    assert_eq!(page_of(&desk, "aa"), (None, END));
}

#[test]
fn portion_is_shown_until_the_first_revocation_of_a_page_in_it() {
    let text = "aa x. aa y. aa z.";
    let spans = [(1, 0, 5, "1"), (2, 6, 11, "2"), (3, 12, 17, "3")];
    let book = package_with_pages("a", b"pdf", text, &spans);
    let mut rights = policy(T, &[&book], &SHOW);
    rights.rva = vec![
        (book.anchors()[0].aid, Time(T + 9)),
        (book.anchors()[1].aid, Time(T + 7)),
    ];
    let desk = desk(&rights, &[&book]);
    let answers = desk.search("aa", None);
    let (portion, until) = fragments(&answers[0]);
    assert_eq!((portion.fragments.len(), until), (3, T + 7));
    // The pages of the other portions do not count.
    let (rev, seen) = (book.rev(), 2);
    let answers = desk.search("aa", Some(Next { rev, seen }));
    let (portion, until) = fragments(&answers[0]);
    assert_eq!((portion.fragments.len(), until), (1, END));
}

#[test]
fn anchor_of_another_pdf_gives_no_page() {
    let book = with_pages("a", &[(1, 0, 3, "1")]);
    let mut anchor = book.anchors()[0].clone();
    anchor.off = 3;
    anchor.fac.0.0 = [1; 32];
    // No package has such an Anchor, so it is written past the store.
    let dir = TempDir::new("another-pdf");
    drop(Store::open(&dir.db()).unwrap());
    let object = write_anchor(&anchor);
    let (aid, rev, fac) = (object.address, anchor.rev.0, anchor.fac.0);
    let connection = Connection::open(dir.db()).unwrap();
    let inserted = connection.execute(
        "INSERT INTO anchor (aid, rev, fac, st, body) VALUES (?1, ?2, ?3, 0, ?4)",
        params![&aid.0[..], &rev.0[..], &fac.0[..], object.bytes],
    );
    assert_eq!(inserted.unwrap(), 1);
    drop(connection);

    let desk = desk_in(&dir, &policy(T, &[&book], &SHOW), &[&book]);
    assert_eq!(
        desk.store(|store| store.anchors(book.rev()).unwrap().len()),
        2
    );
    assert_eq!(page_of(&desk, "aa").0, page(0, &["1"]));
    assert_eq!(page_of(&desk, "bb").0, None);
}
