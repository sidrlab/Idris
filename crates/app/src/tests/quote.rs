// SPDX-License-Identifier: MPL-2.0
//! The commands `quote` and `share` (docs/specs/quote-path.md «Цитата»), with the agreed
//! examples over the pair 2832482.

use std::sync::Arc;

use idris_codec::object_address;
use idris_core::{BasisId, Digest, Lang, Op, PageIdx, Time};
use idris_evidence_core::{Effect, Policy};
use idris_package::{Package, first_policy};
use idris_storage::{Passage, Requested, Shown};
use idris_verifier::{QuoteReason, UnitReason};
use rusqlite::Connection;

use super::Hand;
use super::common::{TempDir, package_with_pages, pair, pair_with_a_wrong_page, rev};
use super::desk::{CITE, Desk, END, T, desk, desk_in, policy, publish};
use super::vault::Vault;
use crate::quote::{Asked, Citing, Step};
use crate::start::Core;
use crate::{Answer, Closed, Page, Quote, Reason, Unavailable};

const HOUR: u64 = 60 * 60_000;
/// The basis of citation alone in [`apart`].
const CITING: BasisId = BasisId(2);

/// The pages 0 and 1, with a gap between them that has no Anchor.
fn book() -> Package {
    let spans = [(1, 0, 4, "i"), (2, 5, 9, "ii")];
    package_with_pages("a", b"pdf", "abcd efgh", &spans)
}

fn place(book: &Package, aoff: u64, len: u64) -> Passage {
    let rev = book.rev();
    Passage { rev, aoff, len }
}

fn rights(iss: u64, book: &Package) -> Policy {
    policy(iss, &[book], &CITE)
}

/// Π that allows everything except `op`.
fn without(iss: u64, book: &Package, op: Op) -> Policy {
    let ops: Vec<Op> = CITE.into_iter().filter(|other| *other != op).collect();
    policy(iss, &[book], &ops)
}

/// Π that denies `op`.
fn denying(iss: u64, book: &Package, op: Op) -> Policy {
    let mut rights = rights(iss, book);
    let rule = rights.rules.iter_mut().find(|r| r.op == op);
    rule.unwrap().eff = Effect::Deny;
    rights
}

/// Π whose permission to cite has the basis [`CITING`].
fn apart(iss: u64, book: &Package) -> Policy {
    let mut rights = rights(iss, book);
    let citation = rights.rules.iter_mut().find(|r| r.op == Op::Citation);
    citation.unwrap().basis = CITING;
    rights
}

/// Π that revokes the whole revision now.
fn revoked(iss: u64, book: &Package) -> Policy {
    let rvo = vec![(book.rev(), Time(iss))];
    Policy {
        rvo,
        ..rights(iss, book)
    }
}

fn open(book: &Package) -> Desk {
    desk(&rights(T, book), &[book])
}

fn refused(why: Unavailable) -> Answer {
    Answer::Unavailable(why)
}

fn withheld(why: QuoteReason) -> Answer {
    Answer::Withheld(Reason::Quote(why))
}

const STALE: Answer = Answer::Withheld(Reason::Unit(UnitReason::StalePolicy));

fn page(number: u64, labels: &[&str]) -> Page {
    Page {
        page: PageIdx(number),
        labels: labels.iter().map(|&label| label.to_owned()).collect(),
    }
}

/// The quote `text` of the place `place` of [`book`], shown until `until`.
fn quote(place: Passage, text: &str, pages: &[Page], until: u64) -> Answer {
    Answer::Quote {
        quote: Quote {
            place,
            text: text.to_owned(),
            source: "a".to_owned(),
            pages: pages.to_vec(),
        },
        until: Some(Time(until)),
    }
}

/// The quote of the page 0 of [`book`].
fn abcd(book: &Package, until: u64) -> Answer {
    quote(place(book, 0, 4), "abcd", &[page(0, &["i"])], until)
}

/// The moments in a command at which something else may happen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gap {
    /// Between the request and the snapshot of the release.
    Snapshot,
    /// Between the signature and the saving of the unit.
    Saving,
    /// Between the saving of the unit and its display.
    Display,
}

/// Whether `step` comes right after `gap`. The first display finds no unit.
fn after(gap: Gap, step: &Step, desk: &Desk) -> bool {
    match step {
        Step::Ask => false,
        Step::Release(_) => gap == Gap::Snapshot,
        Step::Save(..) => gap == Gap::Saving,
        Step::Show(..) => gap == Gap::Display && desk.releases() > 0,
    }
}

// The agreed examples.

#[test]
fn first_quote_of_a_new_installation_makes_the_key_the_entry_and_the_unit() {
    let pair = pair();
    let desk = desk(&first_policy(&pair, Time(T)).unwrap(), &[&pair]);
    let (here, before) = (place(&pair, 83, 30), desk.log().len());
    let expected = Answer::Quote {
        quote: Quote {
            place: here,
            text: "فالاسم يعرف: بالخفض، والتنوين.".to_owned(),
            source: pair.attribution().to_owned(),
            pages: vec![page(2, &["٢"])],
        },
        until: Some(Time(END)),
    };
    assert_eq!(desk.quote(&here, false), expected);
    assert!(desk.key().is_some());
    let executed = desk.executed(before);
    let Some((Op::Cache, _, Shown::Unit(unit))) = executed.get(1).copied() else {
        panic!("{executed:?}");
    };
    let taken = Shown::Range { off: 83, len: 30 };
    let expected = [
        (Op::Acquisition, pair.rev(), taken),
        (Op::Cache, pair.rev(), Shown::Unit(unit)),
        (Op::Offline, pair.rev(), Shown::Unit(unit)),
        (Op::Storage, pair.rev(), Shown::Object),
        (Op::Cache, pair.rev(), Shown::Unit(unit)),
    ];
    assert_eq!(executed, expected);
    assert_eq!(desk.releases(), 1);
}

#[test]
fn without_the_key_store_a_new_installation_keeps_nothing_and_the_next_call_begins_anew() {
    let book = book();
    let desk = open(&book);
    desk.vault.set_closed(true);
    let here = place(&book, 0, 4);
    let why = refused(Unavailable::KeyUnavailable);
    assert_eq!(desk.quote(&here, false), why);
    assert_eq!((desk.key(), desk.acquired()), (None, 0));
    desk.vault.set_closed(false);
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
}

#[test]
fn closed_key_store_leaves_the_request_to_the_next_call() {
    let book = book();
    let desk = open(&book);
    desk.quote(&place(&book, 5, 4), false);
    desk.vault.set_closed(true);
    let here = place(&book, 0, 4);
    let why = refused(Unavailable::KeyUnavailable);
    assert_eq!(desk.quote(&here, false), why);
    let asked = desk.request(&here, false);
    assert_ne!(asked.0, Digest([9; 32]), "the request was not stored");
    desk.vault.set_closed(false);
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    assert_eq!(desk.request(&here, false), asked);
    assert_eq!((desk.acquired(), desk.releases()), (2, 2));
}

#[test]
fn saved_quote_is_shown_again_after_a_restart_without_the_key_store() {
    let (dir, book) = (TempDir::new("again"), book());
    let here = place(&book, 0, 4);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    let first = desk.executed(0);
    drop(desk);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    desk.vault.set_closed(true);
    let before = desk.log().len();
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    // The records of the display are repeated, for the same unit.
    assert_eq!(desk.executed(before), first[first.len() - 3..]);
    assert_eq!(desk.releases(), 1);
}

#[test]
fn quote_is_released_again_under_a_new_policy_for_the_same_request_and_entry() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    desk.quote(&here, false);
    let asked = desk.request(&here, false);
    desk.hand.set(T + 1);
    desk.publish(&rights(T + 1, &book));
    assert_eq!(desk.quote(&here, false), abcd(&book, END + 1));
    assert_eq!(desk.request(&here, false), asked);
    assert_eq!((desk.acquired(), desk.releases()), (1, 2));
}

#[test]
fn revoked_revision_is_refused_by_the_pep_for_a_new_place_and_by_the_gate_for_a_cited_one() {
    let book = book();
    let desk = open(&book);
    desk.quote(&place(&book, 0, 4), false);
    desk.hand.set(T + 1);
    desk.publish(&revoked(T + 1, &book));
    let cited = desk.quote(&place(&book, 0, 4), false);
    assert_eq!(cited, withheld(QuoteReason::PermissionRevoked));
    let releases = desk.releases();
    let new = desk.quote(&place(&book, 5, 4), false);
    assert_eq!(new, refused(Unavailable::Revoked));
    assert_eq!((desk.acquired(), desk.releases()), (1, releases));
}

#[test]
fn revoked_citation_is_refused_by_the_gate_for_both() {
    let book = book();
    let desk = desk(&apart(T, &book), &[&book]);
    let cited = desk.quote(&place(&book, 0, 4), false);
    assert_eq!(cited, abcd(&book, END));
    desk.hand.set(T + 1);
    let rvb = vec![(CITING, Time(T + 1))];
    desk.publish(&Policy {
        rvb,
        ..apart(T + 1, &book)
    });
    for aoff in [0, 5] {
        let answer = desk.quote(&place(&book, aoff, 4), false);
        assert_eq!(answer, withheld(QuoteReason::PermissionRevoked), "{aoff}");
    }
    assert_eq!(desk.acquired(), 2);
}

#[test]
fn ended_policy_is_stale_for_a_new_place_and_withholds_a_cited_one() {
    let book = book();
    let desk = open(&book);
    desk.quote(&place(&book, 0, 4), false);
    desk.hand.set(END);
    assert_eq!(desk.quote(&place(&book, 0, 4), false), STALE);
    let new = desk.quote(&place(&book, 5, 4), false);
    assert_eq!(new, refused(Unavailable::Stale));
    assert_eq!(desk.acquired(), 1);
}

#[test]
fn quote_of_a_revoked_page_is_withheld_and_comes_without_the_page_if_asked_so() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    desk.quote(&here, false);
    desk.hand.set(T + 1);
    desk.publish(&Policy {
        rva: vec![(book.anchors()[0].aid, Time(T + 1))],
        ..rights(T + 1, &book)
    });
    let answer = desk.quote(&here, false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
    let unpaged = quote(here, "abcd", &[], END + 1);
    assert_eq!(desk.quote(&here, true), unpaged);
    let (with, without) = (desk.request(&here, false), desk.request(&here, true));
    assert_ne!(with.0, without.0);
    assert_eq!(with.1, without.1);
    assert_eq!(desk.acquired(), 1);
}

#[test]
fn lost_key_shows_the_saved_quote_and_releases_none_until_it_is_replaced() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    desk.quote(&here, false);
    desk.vault.lose();
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    let new = desk.quote(&place(&book, 5, 4), false);
    assert_eq!(new, refused(Unavailable::KeyLost));
    let asked = desk.request(&here, false);
    assert_eq!(desk.replace_key(), Answer::Done);
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    let again = desk.request(&here, false);
    assert_ne!(again.0, asked.0);
    assert_eq!(again.1, asked.1);
    assert_eq!((desk.acquired(), desk.releases()), (2, 2));
}

#[test]
fn cleaned_text_and_one_never_stored_are_missing() {
    let book = book();
    let desk = open(&book);
    desk.quote(&place(&book, 0, 4), false);
    desk.hand.set(T + 1);
    desk.clean_up(&revoked(T + 1, &book));
    let never = Passage {
        rev: rev(7),
        ..place(&book, 0, 4)
    };
    for place in [place(&book, 0, 4), place(&book, 5, 4), never] {
        let answer = desk.quote(&place, false);
        assert_eq!(answer, refused(Unavailable::Missing));
    }
}

#[test]
fn clock_behind_the_watermark_is_named_without_a_reason_of_the_gate() {
    let book = book();
    let desk = open(&book);
    desk.quote(&place(&book, 0, 4), false);
    desk.hand.set(T - 1);
    let why = refused(Unavailable::Closed(Closed::Clock));
    assert_eq!(desk.quote(&place(&book, 0, 4), false), why);
    assert_eq!(desk.quote(&place(&book, 5, 4), false), why);
    desk.close(Closed::Clock);
    let answer = desk.during_a_pass(|| desk.quote(&place(&book, 0, 4), false));
    assert_eq!(answer, why);
}

#[test]
fn first_of_several_reasons_is_named() {
    let book = book();
    let desk = desk(&without(T, &book, Op::Acquisition), &[&book]);
    let [never, bad, good] = [(rev(7), 4), (book.rev(), 0), (book.rev(), 4)]
        .map(|(rev, len)| Passage { rev, aoff: 0, len });
    let ask = |place| match desk.quote(&place, false) {
        Answer::Unavailable(why) => why,
        other => panic!("{other:?}"),
    };
    // Without a key its store comes first, then the clock.
    desk.vault.set_closed(true);
    desk.hand.set(T - 1);
    assert_eq!(ask(never), Unavailable::KeyUnavailable);
    desk.vault.set_closed(false);
    assert_eq!(ask(never), Unavailable::Closed(Closed::Clock));
    desk.hand.set(T);
    assert_eq!(ask(never), Unavailable::Missing);
    // With a key its store is asked only for the signature.
    assert!(desk.key().is_some());
    desk.vault.set_closed(true);
    let reasons = [Unavailable::Missing, Unavailable::Place];
    assert_eq!([never, bad].map(ask), reasons);
    assert_eq!(ask(good), Unavailable::Unknown);
    desk.hand.set(END);
    assert_eq!([never, bad].map(ask), reasons);
    assert_eq!(ask(good), Unavailable::Stale);
    desk.hand.set(T - 1);
    desk.close(Closed::Unchecked);
    assert_eq!(ask(never), Unavailable::Closed(Closed::Unchecked));
}

// The place and its page.

#[test]
fn place_that_cannot_be_quoted_is_refused_without_a_record() {
    let book = package_with_pages("a", b"pdf", "ae\u{301}", &[(1, 0, 3, "")]);
    let desk = open(&book);
    let before = desk.log().len();
    for (aoff, len) in [(0, 0), (0, 2), (2, 1), (0, 4), (u64::MAX, 2)] {
        let answer = desk.quote(&place(&book, aoff, len), false);
        assert_eq!(answer, refused(Unavailable::Place), "{aoff} {len}");
    }
    assert_eq!(desk.log().len(), before);
}

#[test]
fn page_in_a_gap_or_in_dispute_is_not_verified() {
    let book = book();
    let desk = open(&book);
    let gap = place(&book, 3, 3);
    let answer = desk.quote(&gap, false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
    assert_eq!(desk.quote(&gap, true), quote(gap, "d e", &[], END));

    let (pair, wrong) = (pair(), pair_with_a_wrong_page());
    let desk = self::desk(&first_policy(&pair, Time(T)).unwrap(), &[&pair, &wrong]);
    let twelfth = &pair.anchors()[9];
    let answer = desk.quote(&place(&pair, twelfth.off, twelfth.len), false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
}

/// The pages stand in the order of the text, and each has the labels of its Anchors that the
/// quote touches, in this order too.
#[test]
fn quote_has_its_pages_with_their_labels() {
    let spans = [
        (3, 0, 1, "x"),
        (3, 1, 2, "6"),
        (3, 2, 3, "5"),
        (3, 3, 4, ""),
        (3, 4, 5, "4"),
        (3, 5, 6, "6"),
        (1, 6, 7, "2"),
        (2, 7, 8, ""),
        (2, 8, 9, "y"),
    ];
    let book = package_with_pages("a", b"pdf", "abcdefghi", &spans);
    let desk = open(&book);
    let here = place(&book, 1, 7);
    let pages = [page(2, &["6", "5", "4"]), page(0, &["2"]), page(1, &[])];
    let expected = quote(here, "bcdefgh", &pages, END);
    assert_eq!(desk.quote(&here, false), expected);
    // With its page at hand a quote has it also if it may come without.
    assert_eq!(desk.quote(&here, true), expected);
}

#[test]
fn quote_has_the_source_of_its_own_text() {
    let other = package_with_pages("b", b"pdf b", "ijkl", &[(1, 0, 4, "1")]);
    let books = [&book(), &other];
    let (desk, here) = (desk(&policy(T, &books, &CITE), &books), place(&other, 0, 4));
    let Answer::Quote { quote, .. } = desk.quote(&here, false) else {
        panic!();
    };
    assert_eq!((&*quote.text, &*quote.source), ("ijkl", "b"));
    let shared = Answer::Shared("ijkl\n\nb\nص 1".to_owned());
    assert_eq!(desk.share(&here, false), shared);
}

/// A wrong Anchor is revoked, and a corrected package brings another one for the same place.
#[test]
fn quote_has_no_label_of_a_revoked_anchor() {
    let [wrong, book] =
        ["ii", "i"].map(|label| package_with_pages("a", b"pdf", "abcd", &[(1, 0, 4, label)]));
    let desk = desk(&rights(T, &book), &[&wrong, &book]);
    desk.hand.set(T + 1);
    desk.publish(&Policy {
        rva: vec![(wrong.anchors()[0].aid, Time(T + 1))],
        ..rights(T + 1, &book)
    });
    assert_eq!(desk.quote(&place(&book, 0, 4), false), abcd(&book, END + 1));
}

#[test]
fn quote_is_shown_until_the_first_revocation_of_its_anchors() {
    let book = book();
    let [one, two] = [0, 1].map(|i| book.anchors()[i].aid);
    let mut rights = rights(T, &book);
    rights.rva = vec![(one, Time(T + 2 * HOUR)), (two, Time(T + HOUR))];
    let (desk, here) = (desk(&rights, &[&book]), place(&book, 0, 4));
    assert_eq!(desk.quote(&here, false), abcd(&book, T + 2 * HOUR));
    desk.hand.set(T + 2 * HOUR);
    let answer = desk.quote(&here, false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
}

// The rights of the display.

#[test]
fn quote_is_shown_until_the_first_end_of_a_right_to_show_it() {
    let book = book();
    let mut rights = rights(T, &book);
    let offline = rights.rules.iter_mut().find(|r| r.op == Op::Offline);
    offline.unwrap().until = Time(T + HOUR);
    let (desk, here) = (desk(&rights, &[&book]), place(&book, 0, 4));
    assert_eq!(desk.quote(&here, false), abcd(&book, T + HOUR));
    desk.hand.set(T + HOUR);
    assert_eq!(desk.quote(&here, false), refused(Unavailable::Unknown));
}

#[test]
fn pep_refuses_a_new_place_without_acquisition_and_a_quote_without_offline() {
    let book = book();
    let here = place(&book, 0, 4);
    for op in [Op::Acquisition, Op::Offline] {
        let desk = desk(&without(T, &book, op), &[&book]);
        let answer = desk.quote(&here, false);
        assert_eq!(answer, refused(Unavailable::Unknown), "{op:?}");
        desk.hand.set(T + 1);
        desk.publish(&denying(T + 1, &book, op));
        let answer = desk.quote(&here, false);
        assert_eq!(answer, refused(Unavailable::Denied), "{op:?}");
    }
}

#[test]
fn quote_that_may_not_be_saved_is_shown_and_released_again_for_the_next_call() {
    let book = book();
    let here = place(&book, 0, 4);
    for rights in [without, denying].map(|rights| rights(T, &book, Op::Cache)) {
        let desk = desk(&rights, &[&book]);
        for n in 1..=2 {
            let (before, mut unit) = (desk.log().len(), None);
            let answer = desk.quote_while(&here, |step| {
                if let Step::Show(_, Some(signed)) = step {
                    unit = Some(Shown::Unit(object_address(&signed.su)));
                }
            });
            assert_eq!(answer, abcd(&book, END));
            let mut executed = desk.executed(before);
            executed.retain(|(op, ..)| *op != Op::Acquisition);
            let expected = [
                (Op::Offline, book.rev(), unit.unwrap()),
                (Op::Storage, book.rev(), Shown::Object),
            ];
            assert_eq!(executed, expected);
            assert_eq!(desk.releases(), n);
        }
    }
}

#[test]
fn refusal_of_the_gate_is_not_saved_and_has_no_record_of_a_display() {
    let book = book();
    let (desk, gap) = (open(&book), place(&book, 3, 3));
    let answer = desk.quote(&gap, false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
    let executed: Vec<Op> = desk.executed(0).iter().map(|(op, ..)| *op).collect();
    assert!(!executed.contains(&Op::Cache) && !executed.contains(&Op::Offline));
    let (rqid, _) = desk.request(&gap, false);
    let saved = desk.store(|store| store.begin(|| Time(T)).unwrap().stored_unit(rqid).unwrap());
    assert_eq!(saved, None);
}

// What happens in the middle of a command.

#[test]
fn key_replaced_in_any_gap_gives_the_quote_with_a_new_request() {
    let book = book();
    let here = place(&book, 0, 4);
    for gap in [Gap::Snapshot, Gap::Saving, Gap::Display] {
        let desk = open(&book);
        let mut asked = None;
        let answer = desk.quote_while(&here, |step| {
            if asked.is_none() && after(gap, step, &desk) {
                asked = Some(desk.request(&here, false));
                desk.vault.lose();
                assert_eq!(desk.replace_key(), Answer::Done);
            }
        });
        assert_eq!(answer, abcd(&book, END), "{gap:?}");
        let (asked, again) = (asked.unwrap(), desk.request(&here, false));
        assert!(asked.0 != again.0 && asked.1 == again.1, "{gap:?}");
        assert_eq!(desk.acquired(), 1, "{gap:?}");
    }
}

#[test]
fn key_replaced_between_the_snapshot_and_the_signature_gives_the_quote_too() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    desk.quote(&place(&book, 5, 4), false);
    let (core, vault) = (desk.core.clone(), desk.vault.clone());
    desk.vault.at_the_next_look(move || {
        vault.lose();
        core.replace_key(|answer| assert_eq!(answer, Answer::Done));
    });
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    assert_eq!((desk.acquired(), desk.releases()), (2, 2));
}

#[test]
fn command_that_begins_anew_still_may_do_without_the_page() {
    let book = book();
    let (desk, gap) = (open(&book), place(&book, 3, 3));
    let mut replaced = false;
    let answer = desk.go_on(Citing::new(gap, true), |step| {
        if after(Gap::Snapshot, step, &desk) && !replaced {
            desk.vault.lose();
            assert_eq!(desk.replace_key(), Answer::Done);
            replaced = true;
        }
    });
    assert_eq!(answer, quote(gap, "d e", &[], END));
}

/// The key store may wait for the user, and the other commands go on.
#[test]
fn first_key_and_signature_are_of_a_moment_after_the_wait_for_the_key_store() {
    let book = book();
    let desk = open(&book);
    let efgh = quote(place(&book, 5, 4), "efgh", &[page(1, &["ii"])], END);
    for (t, aoff, expected) in [(T + 1, 0, abcd(&book, END)), (T + 2, 5, efgh)] {
        let (core, hand) = (desk.core.clone(), desk.hand.clone());
        desk.vault.at_the_next_look(move || {
            hand.set(t);
            let mut answers = vec![];
            core.search("abcd", None, |answer| answers.push(answer));
            assert!(
                matches!(answers[0], Answer::Fragments { .. }),
                "{answers:?}"
            );
        });
        let answer = desk.quote(&place(&book, aoff, 4), false);
        assert_eq!(answer, expected, "{aoff}");
    }
}

/// Each of their steps comes after the same step of the other one.
#[test]
fn two_commands_for_one_place_at_once_share_its_request_and_its_unit() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let (mut other, mut answers) = (Some(Citing::new(here, false)), vec![]);
    let mut t = T;
    let answer = desk.quote_while(&here, |_| {
        let citing = other.take().unwrap();
        other = citing.go(&desk.core, &mut |answer| answers.push(answer));
        // The units are signed at different moments, so they have different addresses.
        t += 1;
        desk.hand.set(t);
    });
    answers.push(answer);
    assert_eq!(answers, [abcd(&book, END), abcd(&book, END)]);
    assert_eq!((desk.acquired(), desk.releases()), (1, 2));
    let mut shown = desk.executed(0);
    shown.retain(|(op, ..)| *op == Op::Offline);
    assert_eq!(shown.len(), 2);
    assert_eq!(shown[0], shown[1]);
}

#[test]
fn quote_that_another_command_has_saved_meanwhile_is_shown_without_a_release() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let answer = desk.quote_while(&here, |step| {
        if !matches!(step, Step::Ask) && desk.releases() == 0 {
            assert_eq!(desk.quote(&here, false), abcd(&book, END));
            desk.vault.set_closed(true);
        }
    });
    assert_eq!(answer, abcd(&book, END));
    assert_eq!(desk.releases(), 1);
}

#[test]
fn text_cleaned_in_any_gap_is_missing() {
    let book = book();
    let here = place(&book, 0, 4);
    for gap in [Gap::Snapshot, Gap::Saving, Gap::Display] {
        let desk = open(&book);
        let answer = desk.quote_while(&here, |step| {
            if after(gap, step, &desk) {
                desk.hand.set(T + 1);
                desk.clean_up(&revoked(T + 1, &book));
            }
        });
        assert_eq!(answer, refused(Unavailable::Missing), "{gap:?}");
    }
    let desk = open(&book);
    desk.quote(&place(&book, 5, 4), false);
    let (core, hand, next) = (desk.core.clone(), desk.hand.clone(), revoked(T + 1, &book));
    desk.vault.at_the_next_look(move || {
        hand.set(T + 1);
        let mut store = core.store.get().unwrap().lock().unwrap();
        publish(&mut store, T + 1, &next);
        let ctx = store.context().unwrap();
        store.cleanup(|| Time(T + 1), &ctx).unwrap();
    });
    assert_eq!(desk.quote(&here, false), refused(Unavailable::Missing));
    // Also when the command may sign no more.
    let desk = open(&book);
    let answer = desk.quote_while(&here, |step| match (step, desk.releases()) {
        (Step::Show(..), 1) => {
            desk.hand.set(T + 1);
            desk.publish(&rights(T + 1, &book));
        }
        (Step::Show(..), 2) => {
            desk.hand.set(T + 2);
            desk.clean_up(&revoked(T + 2, &book));
        }
        _ => {}
    });
    assert_eq!(answer, refused(Unavailable::Missing));
}

#[test]
fn quote_whose_unit_alone_was_cleaned_is_released_again() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let answer = desk.quote_while(&here, |step| {
        if after(Gap::Display, step, &desk) && desk.hand.now() == Time(T) {
            desk.hand.set(T + 1);
            desk.clean_up(&without(T + 1, &book, Op::Cache));
            // The same rights as before, so that only the unit is missing.
            desk.hand.set(T + 2);
        }
    });
    assert_eq!(answer, abcd(&book, END + 1));
    assert_eq!((desk.acquired(), desk.releases()), (1, 2));

    // The same Cur, in which the right to keep the unit has ended.
    let mut rights = rights(T, &book);
    let cache = rights.rules.iter_mut().find(|r| r.op == Op::Cache);
    cache.unwrap().until = Time(T + 1);
    let desk = self::desk(&rights, &[&book]);
    let answer = desk.quote_while(&here, |step| {
        if after(Gap::Display, step, &desk) && desk.hand.now() == Time(T) {
            desk.hand.set(T + 1);
            desk.cleanup();
        }
    });
    assert_eq!(answer, abcd(&book, END));
    assert_eq!((desk.acquired(), desk.releases()), (1, 2));
}

#[test]
fn policy_ended_before_the_display_of_a_withheld_quote_gives_its_own_reason() {
    let book = book();
    let (desk, gap) = (open(&book), place(&book, 3, 3));
    let answer = desk.quote_while(&gap, |step| {
        if after(Gap::Display, step, &desk) {
            desk.hand.set(END);
        }
    });
    assert_eq!(answer, STALE);
    assert_eq!(desk.releases(), 2);
}

#[test]
fn term_that_ends_before_the_quote_is_saved_or_shown_gives_the_next_answer_of_the_gate() {
    let book = book();
    for gap in [Gap::Saving, Gap::Display] {
        let desk = open(&book);
        let answer = desk.quote_while(&place(&book, 0, 4), |step| {
            if after(gap, step, &desk) {
                desk.hand.set(END);
            }
        });
        assert_eq!(answer, STALE, "{gap:?}");
        assert_eq!(desk.releases(), 2, "{gap:?}");
    }
}

#[test]
fn clock_set_back_before_the_quote_is_saved_or_shown_is_named() {
    let book = book();
    for gap in [Gap::Snapshot, Gap::Saving, Gap::Display] {
        let desk = open(&book);
        let answer = desk.quote_while(&place(&book, 0, 4), |step| {
            if after(gap, step, &desk) {
                desk.hand.set(T - 1);
            }
        });
        let why = refused(Unavailable::Closed(Closed::Clock));
        assert_eq!(answer, why, "{gap:?}");
    }
}

#[test]
fn quote_that_was_not_saved_for_the_clock_is_shown_if_the_clock_is_right_again() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let answer = desk.quote_while(&here, |step| match step {
        Step::Save(..) => desk.hand.set(T - 1),
        Step::Show(_, Some(_)) => desk.hand.set(T),
        _ => {}
    });
    assert_eq!(answer, abcd(&book, END));
    assert_eq!(desk.releases(), 1);
}

#[test]
fn display_that_closes_before_the_end_shows_nothing() {
    let book = book();
    // Of a quote or of a refusal of the gate.
    for (aoff, len) in [(0, 4), (3, 3)] {
        let desk = open(&book);
        let answer = desk.quote_while(&place(&book, aoff, len), |step| {
            if after(Gap::Display, step, &desk) {
                desk.close(Closed::Unchecked);
            }
        });
        let why = refused(Unavailable::Closed(Closed::Unchecked));
        assert_eq!(answer, why, "{aoff}");
    }
}

// The command `share`.

/// What is shared of the quote `text` of [`book`]: `end` stands after the source.
fn shared(text: &str, end: &str) -> Answer {
    Answer::Shared(format!("{text}\n\na{end}"))
}

#[test]
fn shared_quote_of_the_pair_is_the_agreed_text() {
    let pair = pair();
    let desk = desk(&first_policy(&pair, Time(T)).unwrap(), &[&pair]);
    let agreed = "فالاسم يعرف: بالخفض، والتنوين.\n\n\
                  أبو عبد الله محمد بن محمد الصنهاجي (ابن آجروم)، المقدمة الآجرومية، سلسلة متون معهد السنة (٢)، ١٤٤٢، IslamHouse.com، https://islamhouse.com/ar/books/2832482\n\
                  ص ٢";
    let answer = desk.share(&place(&pair, 83, 30), false);
    assert_eq!(answer, Answer::Shared(agreed.to_owned()));
}

#[test]
fn shared_quote_has_the_printed_numbers_of_all_its_pages_in_the_order_of_the_text() {
    let spans = [
        (3, 0, 1, "6"),
        (3, 1, 2, "5"),
        (2, 2, 3, ""),
        (1, 3, 4, "2"),
    ];
    let book = package_with_pages("a", b"pdf", "abcd", &spans);
    let answer = open(&book).share(&place(&book, 0, 4), false);
    assert_eq!(answer, shared("abcd", "\nص 6، 5، 2"));
}

#[test]
fn shared_quote_without_a_confirmed_page_or_a_printed_number_ends_with_the_source() {
    let book = book();
    let answer = open(&book).share(&place(&book, 3, 3), true);
    assert_eq!(answer, shared("d e", ""));

    let unnumbered = package_with_pages("a", b"pdf", "abcd", &[(1, 0, 4, "")]);
    let answer = open(&unnumbered).share(&place(&unnumbered, 0, 4), false);
    assert_eq!(answer, shared("abcd", ""));
}

#[test]
fn refusal_to_share_is_that_of_the_quote() {
    let book = book();
    let desk = open(&book);
    let answer = desk.share(&place(&book, 3, 3), false);
    assert_eq!(answer, withheld(QuoteReason::UnverifiedPage));
    let answer = desk.share(&place(&book, 0, 0), false);
    assert_eq!(answer, refused(Unavailable::Place));
}

/// The quote on the screen gives no right to share it later: the gate and the PEP decide anew
/// (docs/adr/0014-local-pep.md, Д9).
#[test]
fn sharing_is_a_display_of_its_own() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    desk.quote(&here, false);
    let before = desk.log().len();
    desk.quote(&here, false);
    let displayed = desk.executed(before);
    let before = desk.log().len();
    assert_eq!(desk.share(&here, false), shared("abcd", "\nص i"));
    assert_eq!(desk.executed(before), displayed);
    assert_eq!(desk.releases(), 1);
    desk.hand.set(END);
    assert_eq!(desk.share(&here, false), STALE);
    desk.publish(&denying(END, &book, Op::Offline));
    assert_eq!(desk.share(&here, false), refused(Unavailable::Denied));
}

// The ends of the repetitions.

/// Cur changes at each of the next `n` looks for a seed.
fn change_cur(core: Arc<Core>, vault: Vault, hand: Hand, book: Package, n: usize) {
    if n == 0 {
        return;
    }
    vault.clone().at_the_next_look(move || {
        let t = hand.now().0 + 1;
        hand.set(t);
        let next = rights(t, &book);
        publish(&mut core.store.get().unwrap().lock().unwrap(), t, &next);
        change_cur(core, vault, hand, book, n - 1);
    });
}

#[test]
fn release_is_tried_once_more_if_cur_has_changed_since_the_snapshot() {
    let book = book();
    let failed = refused(Unavailable::Failed);
    for (n, expected, released) in [(1, abcd(&book, END + 1), 2), (2, failed, 1)] {
        let desk = open(&book);
        desk.quote(&place(&book, 5, 4), false);
        let (core, vault, hand) = (desk.core.clone(), desk.vault.clone(), desk.hand.clone());
        change_cur(core, vault, hand, book.clone(), n);
        assert_eq!(desk.quote(&place(&book, 0, 4), false), expected, "{n}");
        assert_eq!(desk.releases(), released, "{n}");
    }
}

/// Also if the gate withholds the quote, or if the command has begun anew in between.
#[test]
fn command_signs_two_units_at_most() {
    let book = book();
    let here = place(&book, 0, 4);
    for (place, anew) in [(here, false), (place(&book, 3, 3), false), (here, true)] {
        let desk = open(&book);
        let mut t = T;
        let answer = desk.quote_while(&place, |step| {
            if !after(Gap::Display, step, &desk) {
                return;
            }
            t += 1;
            desk.hand.set(t);
            if anew && t == T + 1 {
                desk.vault.lose();
                assert_eq!(desk.replace_key(), Answer::Done);
            } else {
                desk.publish(&rights(t, &book));
            }
        });
        assert_eq!(answer, refused(Unavailable::Failed), "{place:?} {anew}");
        assert_eq!(desk.releases(), 2, "{place:?} {anew}");
    }
}

#[test]
fn release_that_was_not_signed_does_not_count() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let mut replaced = false;
    let answer = desk.quote_while(&here, |step| {
        if after(Gap::Snapshot, step, &desk) && !replaced {
            desk.vault.lose();
            assert_eq!(desk.replace_key(), Answer::Done);
            replaced = true;
        }
        if after(Gap::Display, step, &desk) && desk.hand.now() == Time(T) {
            desk.hand.set(T + 1);
            desk.publish(&rights(T + 1, &book));
        }
    });
    assert_eq!(answer, abcd(&book, END + 1));
    assert_eq!(desk.releases(), 2);
}

#[test]
fn command_begins_anew_once_at_most() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let mut replaced = 0;
    let answer = desk.quote_while(&here, |step| {
        if after(Gap::Snapshot, step, &desk) {
            desk.vault.lose();
            assert_eq!(desk.replace_key(), Answer::Done);
            replaced += 1;
        }
    });
    assert_eq!(answer, refused(Unavailable::Failed));
    assert_eq!((replaced, desk.releases()), (2, 0));

    // A signature in between gives it no other beginning.
    let desk = open(&book);
    let mut gaps = vec![Gap::Saving, Gap::Snapshot];
    let answer = desk.quote_while(&here, |step| {
        if gaps.last().is_some_and(|gap| after(*gap, step, &desk)) {
            desk.vault.lose();
            assert_eq!(desk.replace_key(), Answer::Done);
            gaps.pop();
        }
    });
    assert_eq!(answer, refused(Unavailable::Failed));
    assert_eq!((gaps, desk.releases()), (vec![], 1));
}

#[test]
fn panic_in_one_command_leaves_the_database_to_the_others() {
    let book = book();
    let (desk, here) = (open(&book), place(&book, 0, 4));
    let core = desk.core.clone();
    let broken = move || core.quote(here, false, |_| panic!("the channel is broken"));
    assert!(std::thread::spawn(broken).join().is_err());
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
}

#[test]
fn unit_is_saved_with_the_manifest_that_it_names() {
    let (dir, book) = (TempDir::new("manifest"), book());
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    desk.quote(&place(&book, 0, 4), false);
    drop(desk);
    let conn = Connection::open(dir.db()).unwrap();
    let sql = "SELECT su, manifest FROM release_unit";
    let saved = conn.query_row(sql, [], |r| Ok((r.get(0)?, r.get(1)?)));
    let (su, manifest): (Vec<u8>, Vec<u8>) = saved.unwrap();
    let address = object_address(&manifest).0;
    assert!(su.windows(32).any(|bytes| bytes == address));
}

// A database that was changed past the core.

#[test]
fn quote_is_not_shown_if_the_database_fails_to_save_it() {
    let (dir, book) = (TempDir::new("unsaved"), book());
    drop(desk_in(&dir, &rights(T, &book), &[&book]));
    let broken = "CREATE TRIGGER broken BEFORE INSERT ON release_unit \
                  BEGIN SELECT RAISE(ABORT, 'broken'); END";
    let conn = Connection::open(dir.db()).unwrap();
    conn.execute_batch(broken).unwrap();
    drop(conn);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    let answer = desk.quote(&place(&book, 0, 4), false);
    assert_eq!(answer, refused(Unavailable::Failed));
    let shown = desk.executed(0).iter().any(|(op, ..)| *op == Op::Offline);
    assert!(!shown, "the display was recorded");
}

const BARE: &str = "PRAGMA foreign_keys = OFF; \
    DROP TRIGGER release_unit_replaced; DROP TRIGGER quote_request_no_update; \
    DROP TRIGGER quote_request_cleaned; DROP TRIGGER watermark_forward;";

/// Another text of the same PDF, with the same place 0 + 4.
fn another() -> Package {
    let spans = [(1, 0, 4, "i"), (2, 5, 9, "ii")];
    package_with_pages("a", b"pdf", "abcd efgh ij", &spans)
}

/// The answer of a second run to the question for `place`, if `sql` was run in the database
/// after the places 0 + 4 and 5 + 4 were quoted in the first. Nothing is released for it.
#[track_caller]
fn altered(alter: impl FnOnce(&Connection), place: &Passage, fb: bool) -> Answer {
    let (dir, book) = (TempDir::new("altered"), book());
    let rights = policy(T, &[&book, &another()], &CITE);
    let desk = desk_in(&dir, &rights, &[&book, &another()]);
    for aoff in [0, 5] {
        desk.quote(&self::place(&book, aoff, 4), false);
    }
    drop(desk);
    let conn = Connection::open(dir.db()).unwrap();
    conn.execute_batch(BARE).unwrap();
    alter(&conn);
    drop(conn);
    let desk = desk_in(&dir, &rights, &[&book]);
    let answer = desk.quote(place, fb);
    assert_eq!(desk.quote(place, fb), answer);
    assert_eq!(desk.releases(), 2);
    answer
}

#[test]
fn damaged_unit_is_neither_shown_nor_replaced() {
    let here = place(&book(), 0, 4);
    let of_it = "WHERE rqid = (SELECT rqid FROM quote_request WHERE aoff = 0)";
    let su = format!("SELECT su FROM release_unit {of_it}");
    let signature = format!("SELECT signature FROM release_unit {of_it}");
    let flipped = |conn: &Connection, sql: &str| -> Vec<u8> {
        let mut bytes: Vec<u8> = conn.query_row(sql, [], |r| r.get(0)).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        bytes
    };
    let failed = refused(Unavailable::Failed);
    let change = |conn: &Connection| {
        let set = format!("UPDATE release_unit SET su = ?1 {of_it}");
        conn.execute(&set, [flipped(conn, &su)]).unwrap();
    };
    assert_eq!(altered(change, &here, false), failed);
    let change_with_address = |conn: &Connection| {
        let bytes = flipped(conn, &su);
        let address = object_address(&bytes).0;
        let set = format!("UPDATE release_unit SET su = ?1, unit = ?2 {of_it}");
        conn.execute(&set, (bytes, &address[..])).unwrap();
    };
    assert_eq!(altered(change_with_address, &here, false), failed);
    let change_signature = |conn: &Connection| {
        let set = format!("UPDATE release_unit SET signature = ?1 {of_it}");
        conn.execute(&set, [flipped(conn, &signature)]).unwrap();
    };
    assert_eq!(altered(change_signature, &here, false), failed);
}

#[test]
fn quote_without_its_source_is_not_shown() {
    let damage = "DROP TRIGGER package_manifest_no_update; \
                  UPDATE package_manifest SET body = x'7b'";
    let change = |conn: &Connection| conn.execute_batch(damage).unwrap();
    let answer = altered(change, &place(&book(), 0, 4), false);
    assert_eq!(answer, refused(Unavailable::Failed));
}

#[test]
fn unit_of_another_request_is_not_shown() {
    let book = book();
    let here = place(&book, 0, 4);
    let run = |sql: &'static str| move |conn: &Connection| conn.execute_batch(sql).unwrap();
    for (sql, place, fb) in [
        ("UPDATE quote_request SET fb = 1 WHERE aoff = 0", here, true),
        (
            "UPDATE release_unit SET rqid = zeroblob(32) \
             WHERE rqid = (SELECT rqid FROM quote_request WHERE aoff = 0); \
             UPDATE quote_request SET rqid = zeroblob(32) WHERE aoff = 0",
            here,
            false,
        ),
        (
            "DELETE FROM quote_request WHERE aoff = 5; \
             UPDATE quote_request SET aoff = 5 WHERE aoff = 0",
            self::place(&book, 5, 4),
            false,
        ),
        (
            "UPDATE quote_request SET len = 3 WHERE aoff = 0",
            self::place(&book, 0, 3),
            false,
        ),
        (
            "UPDATE quote_request SET rev = (SELECT t.rev FROM text_revision t \
             WHERE t.rev <> quote_request.rev) WHERE aoff = 0",
            self::place(&another(), 0, 4),
            false,
        ),
    ] {
        let answer = altered(run(sql), &place, fb);
        assert_eq!(answer, refused(Unavailable::Failed), "{sql}");
    }
}

/// V4 compares the unit with the language of the stored request and not with that of the
/// interface.
#[test]
fn language_is_that_of_the_request() {
    let (dir, book) = (TempDir::new("language"), book());
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    let here = place(&book, 0, 4);
    desk.quote(&place(&book, 5, 4), false);
    let arabic = Lang(u64::from_be_bytes(*b"\0\0\0\0\0arb"));
    let asked = desk.store(|s| s.request(|| Time(T), &here, false, arabic, Digest([3; 32])));
    let Ok(Requested::Stored { rqid, ev, obj }) = asked else {
        panic!("{asked:?}");
    };
    let mut citing = Citing::new(here, false);
    citing.step = Step::Show(Asked { rqid, ev, obj }, None);
    assert_eq!(desk.go_on(citing, |_| ()), abcd(&book, END));
    drop(desk);
    let conn = Connection::open(dir.db()).unwrap();
    let russian = "UPDATE quote_request SET loc = (SELECT loc FROM quote_request \
                   WHERE aoff = 5) WHERE aoff = 0";
    conn.execute_batch(BARE).unwrap();
    conn.execute_batch(russian).unwrap();
    drop(conn);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    let answer = desk.quote(&here, false);
    assert_eq!(answer, refused(Unavailable::Failed));
    assert_eq!(desk.request(&here, false).0, rqid);
}

#[test]
fn unit_from_the_future_is_refused_for_the_clock() {
    let (dir, book) = (TempDir::new("future"), book());
    let here = place(&book, 0, 4);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    desk.hand.set(T + 1);
    assert_eq!(desk.quote(&here, false), abcd(&book, END));
    drop(desk);
    let conn = Connection::open(dir.db()).unwrap();
    conn.execute_batch(BARE).unwrap();
    let back = conn.execute("UPDATE watermark SET t = ?1", [T.cast_signed()]);
    assert_eq!(back, Ok(1));
    drop(conn);
    let desk = desk_in(&dir, &rights(T, &book), &[&book]);
    let why = refused(Unavailable::Closed(Closed::Clock));
    assert_eq!(desk.quote(&here, false), why);
}
