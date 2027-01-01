// SPDX-License-Identifier: MPL-2.0
//! The command `page` (docs/specs/quote-path.md «Страница»), with the agreed examples over the
//! pair 2832482.

use idris_core::{Op, PageIdx, Time};
use idris_package::{Package, first_policy};
use idris_pdf::PdfError;
use idris_storage::Shown;
use rusqlite::Connection;

use super::Hand;
use super::common::{CTX, TempDir, package_with_pages, pair, rev};
use super::desk::{END, SHOW, T, close, desk, desk_in, picture, policy, publish};
use super::vault::Vault;
use crate::start::Core;
use crate::{Answer, Bundle, Closed, Page, Picture, Unavailable};

const HOUR: u64 = 60 * 60_000;

/// A book with the pages 0, 1, 2 and 4.
fn book() -> Package {
    let spans = [
        (1, 0, 1, "i"),
        (2, 1, 2, ""),
        (3, 2, 3, "3"),
        (5, 3, 4, "5"),
    ];
    package_with_pages("a", b"pdf", "abcd", &spans)
}

fn refused(why: Unavailable) -> Answer {
    Answer::Unavailable(why)
}

/// Its number, its labels, the pages before and after it, and the end.
type Shape = (u64, Vec<String>, Option<u64>, Option<u64>, u64);

#[track_caller]
fn shape(answer: &Answer) -> Shape {
    let Answer::Page { picture, until } = answer else {
        panic!("{answer:?}");
    };
    (
        picture.page.page.0,
        picture.page.labels.clone(),
        picture.previous.map(|page| page.0),
        picture.next.map(|page| page.0),
        until.unwrap().0,
    )
}

fn labels(labels: &[&str]) -> Vec<String> {
    labels.iter().map(|&label| label.to_owned()).collect()
}

#[test]
fn page_comes_with_its_picture_its_label_and_its_neighbours() {
    let pair = pair();
    let desk = desk(&first_policy(&pair, Time(T)).unwrap(), &[&pair]);
    let before = desk.log().len();
    let expected = Answer::Page {
        picture: Picture {
            raster: picture(pair.pdf(), 3, 800),
            page: Page {
                page: PageIdx(2),
                labels: labels(&["٢"]),
            },
            previous: None,
            next: Some(PageIdx(3)),
        },
        until: Some(Time(END)),
    };
    assert_eq!(desk.page(pair.rev(), 2, 800), expected);
    assert_eq!(
        desk.executed(before),
        [
            (Op::Offline, pair.rev(), Shown::Page(2)),
            (Op::Storage, pair.rev(), Shown::Object),
        ]
    );
    let (_, _, previous, next, _) = shape(&desk.page(pair.rev(), 28, 800));
    assert_eq!((previous, next), (Some(27), None));
}

#[test]
fn page_without_an_anchor_in_force_is_refused_before_it_is_drawn() {
    let book = book();
    let mut rights = policy(T, &[&book], &SHOW);
    rights.rva = vec![(book.anchors()[1].aid, Time(T))];
    let desk = desk(&rights, &[&book]);
    let log = desk.log();
    desk.while_drawing(|_| panic!("drawn"));
    for page in [1, 3, 5] {
        assert_eq!(
            desk.page(book.rev(), page, 10),
            refused(Unavailable::NoPage)
        );
    }
    assert_eq!(desk.page(rev(1), 0, 10), refused(Unavailable::Missing));
    assert_eq!(desk.log(), log);
}

#[test]
fn first_of_several_reasons_is_named_before_the_page_is_drawn() {
    let book = book();
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    desk.while_drawing(|_| panic!("drawn"));
    // No text has this page, and the pdf process could not take its number.
    let ask = |rev| desk.page(rev, u64::MAX, 10);
    desk.hand.set(T - 1);
    assert_eq!(ask(rev(1)), refused(Unavailable::Missing));
    let clock = refused(Unavailable::Closed(Closed::Clock));
    assert_eq!(ask(book.rev()), clock);
    // Before Cur decides, which has ended.
    desk.hand.set(END);
    assert_eq!(ask(book.rev()), refused(Unavailable::NoPage));
    desk.hand.set(T - 1);
    desk.close(Closed::Unchecked);
    let closed = refused(Unavailable::Closed(Closed::Unchecked));
    assert_eq!(ask(rev(1)), closed);
}

#[test]
fn neighbours_are_the_nearest_pages_with_an_anchor_in_force() {
    let book = book();
    let mut rights = policy(T, &[&book], &SHOW);
    rights.rva = vec![(book.anchors()[1].aid, Time(T + 1))];
    let desk = desk(&rights, &[&book]);
    let of = |page| {
        let (_, _, previous, next, _) = shape(&desk.page(book.rev(), page, 10));
        (previous, next)
    };
    assert_eq!([0, 2].map(of), [(None, Some(1)), (Some(1), Some(4))]);
    desk.hand.set(T + 1);
    let expected = [(None, Some(2)), (Some(0), Some(4)), (Some(2), None)];
    assert_eq!([0, 2, 4].map(of), expected);
}

#[test]
fn page_is_shown_until_the_first_revocation_of_its_anchors() {
    let spans = [(1, 0, 1, "i"), (1, 1, 2, "i"), (2, 2, 3, "2")];
    let book = package_with_pages("a", b"pdf", "abcd", &spans);
    let mut rights = policy(T, &[&book], &SHOW);
    let [one, two, next] = [0, 1, 2].map(|i| book.anchors()[i].aid);
    rights.rva = vec![
        (one, Time(T + 2 * HOUR)),
        (two, Time(T + HOUR)),
        (next, Time(T + 1)),
    ];
    let desk = desk(&rights, &[&book]);
    let expected = (0, labels(&["i"]), None, Some(1), T + HOUR);
    assert_eq!(shape(&desk.page(book.rev(), 0, 10)), expected);
    // The moment of the display is after the drawing.
    let hand = desk.hand.clone();
    desk.while_drawing(move |_| hand.set(T + 2 * HOUR));
    assert_eq!(desk.page(book.rev(), 0, 10), refused(Unavailable::NoPage));
}

#[test]
fn labels_of_a_page_stand_in_the_order_of_the_text_each_once() {
    let names = ["6", "", "5", "4", "6", "3", "2", "1"];
    let spans: Vec<_> = (0..)
        .zip(names)
        .map(|(i, name)| (1, i, i + 1, name))
        .collect();
    let book = package_with_pages("a", b"pdf", "abcdefgh", &spans);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let shown = shape(&desk.page(book.rev(), 0, 10)).1;
    assert_eq!(shown, labels(&["6", "5", "4", "3", "2", "1"]));
}

/// The database is free while the page is drawn, and the end of the drawing finds what has
/// changed.
#[test]
fn what_has_changed_while_the_page_was_drawn_counts() {
    let book = book();
    let aid = book.anchors()[0].aid;
    let publishing = |revoked: u64, ops: &[Op]| {
        let mut next = policy(T + 1, &[&book], ops);
        next.rva = vec![(aid, Time(revoked))];
        move |core: &Core| {
            let mut store = core.store.get().unwrap().lock().unwrap();
            publish(&mut store, T + 1, &next);
            store.cleanup(|| Time(T + 1), &CTX).unwrap();
        }
    };
    let asked = |event: Box<dyn FnOnce(&Core) + Send>| {
        let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
        desk.hand.set(T + 1);
        desk.while_drawing(event);
        desk.page(book.rev(), 0, 10)
    };
    let no_page = asked(Box::new(publishing(T + 1, &SHOW)));
    assert_eq!(no_page, refused(Unavailable::NoPage));
    let later = asked(Box::new(publishing(T + 2, &SHOW)));
    assert_eq!(shape(&later), (0, labels(&["i"]), None, Some(1), T + 2));
    let denied = asked(Box::new(publishing(T + 2, &[Op::Storage])));
    assert_eq!(denied, refused(Unavailable::Unknown));
    let deleted = asked(Box::new(publishing(T + 2, &[])));
    assert_eq!(deleted, refused(Unavailable::Missing));
    let closed = asked(Box::new(|core| close(core, Closed::Clock)));
    assert_eq!(closed, refused(Unavailable::Closed(Closed::Clock)));
    let deletion = publishing(T + 2, &[]);
    let both = asked(Box::new(move |core| {
        deletion(core);
        close(core, Closed::Unchecked);
    }));
    assert_eq!(both, refused(Unavailable::Closed(Closed::Unchecked)));

    // The display begins with the clock.
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let hand = desk.hand.clone();
    desk.while_drawing(move |core| {
        hand.set(T - 1);
        close(core, Closed::Unchecked);
    });
    let clock = refused(Unavailable::Closed(Closed::Clock));
    assert_eq!(desk.page(book.rev(), 0, 10), clock);
}

#[test]
fn page_that_has_lost_its_anchor_is_named_before_a_policy_that_has_ended() {
    let book = book();
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let (hand, mut next) = (desk.hand.clone(), policy(T + 1, &[&book], &SHOW));
    next.rva = vec![(book.anchors()[0].aid, Time(T + 1))];
    desk.while_drawing(move |core| {
        publish(&mut core.store.get().unwrap().lock().unwrap(), T + 1, &next);
        hand.set(END + 1);
    });
    assert_eq!(desk.page(book.rev(), 0, 10), refused(Unavailable::NoPage));
}

/// The pdf process refuses a width that it does not take.
#[test]
fn width_goes_to_the_pdf_process_as_it_is() {
    let book = book();
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    for width in [0, u32::MAX] {
        let Answer::Page { picture, .. } = desk.page(book.rev(), 0, width) else {
            panic!("{width}");
        };
        assert_eq!(picture.raster.width, width);
    }
}

#[test]
fn labels_and_neighbours_are_those_of_the_moment_after_the_drawing() {
    let spans = [
        (1, 0, 1, "i"),
        (1, 1, 2, "1"),
        (2, 2, 3, "2"),
        (3, 3, 4, "3"),
    ];
    let book = package_with_pages("a", b"pdf", "abcd", &spans);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    desk.hand.set(T + 1);
    let mut next = policy(T + 1, &[&book], &SHOW);
    next.rva = [0, 2]
        .map(|i| (book.anchors()[i].aid, Time(T + 1)))
        .to_vec();
    desk.while_drawing(move |core| {
        publish(&mut core.store.get().unwrap().lock().unwrap(), T + 1, &next);
    });
    let expected = (0, labels(&["1"]), None, Some(2), END + 1);
    assert_eq!(shape(&desk.page(book.rev(), 0, 10)), expected);
}

#[test]
fn closed_display_an_ended_policy_and_a_clock_behind_refuse_the_page() {
    let book = book();
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let log = desk.log();
    desk.hand.set(END);
    assert_eq!(desk.page(book.rev(), 0, 10), refused(Unavailable::Stale));
    desk.while_drawing(|_| panic!("drawn"));
    desk.hand.set(T - 1);
    let clock = refused(Unavailable::Closed(Closed::Clock));
    assert_eq!(desk.page(book.rev(), 0, 10), clock);
    desk.close(Closed::Starting);
    let starting = refused(Unavailable::Closed(Closed::Starting));
    let answer = desk.during_a_pass(|| desk.page(book.rev(), 0, 10));
    assert_eq!(answer, starting);
    assert_eq!(desk.log(), log);
}

#[test]
fn page_that_the_pdf_process_does_not_draw_is_refused_without_a_record() {
    let book = book();
    let (policy, package) = (policy(T, &[&book], &SHOW), book.clone());
    let hand = Hand::at(T);
    let core = Core::new(
        hand.clock(),
        Box::new(|_, _, _| Err(PdfError::Rejected)),
        Box::new(Vault::default()),
        Bundle { policy, package },
    );
    let dir = TempDir::new("page-fails");
    let mut store = core.open(&dir.db()).unwrap();
    core.pass(&mut store);
    let log = store.audit_records().unwrap();
    assert!(core.store.set(store.into()).is_ok());
    hand.set(T + 1);
    let mut answers = vec![];
    core.page(book.rev(), PageIdx(0), 0, |answer| answers.push(answer));
    assert_eq!(answers, [refused(Unavailable::Pdf)]);
    let store = core.store.get().unwrap().lock().unwrap();
    assert_eq!(store.audit_records().unwrap(), log);
    assert_eq!(store.watermark().unwrap(), Some(Time(T)));
}

#[test]
fn page_whose_number_the_pdf_process_cannot_take_is_refused() {
    let last = u64::from(u32::MAX);
    let spans = [
        (last, 0, 1, "1"),
        (last + 1, 1, 2, "2"),
        (last + 2, 2, 3, "3"),
    ];
    let book = package_with_pages("a", b"pdf", "abcd", &spans);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    assert_eq!(shape(&desk.page(book.rev(), last - 1, 10)).0, last - 1);
    for page in [last, last + 1] {
        assert_eq!(desk.page(book.rev(), page, 10), refused(Unavailable::Pdf));
    }
}

#[test]
fn damaged_pdf_is_not_drawn() {
    let book = book();
    let (dir, rights) = (TempDir::new("page-damaged"), policy(T, &[&book], &SHOW));
    drop(desk_in(&dir, &rights, &[&book]));
    let damage = "DROP TRIGGER facsimile_revision_no_update; \
                  UPDATE facsimile_revision SET body = x'00'";
    let connection = Connection::open(dir.db()).unwrap();
    connection.execute_batch(damage).unwrap();
    drop(connection);
    let desk = desk_in(&dir, &rights, &[&book]);
    desk.while_drawing(|_| panic!("drawn"));
    assert_eq!(desk.page(book.rev(), 0, 10), refused(Unavailable::Failed));
    // Of a page without an Anchor the PDF is not read.
    assert_eq!(desk.page(book.rev(), 3, 10), refused(Unavailable::NoPage));
}
