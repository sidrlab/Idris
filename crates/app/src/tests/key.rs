// SPDX-License-Identifier: MPL-2.0
//! The command `replace_key` (docs/specs/quote-path.md «Команды»).

use idris_core::Digest;

use super::common::package;
use super::desk::{Desk, SHOW, T, desk, policy};
use crate::{Answer, Closed, Unavailable};

/// A desk with a key, and the key_id.
fn desk_with_key() -> (Desk, Digest) {
    let book = package("a", b"pdf", "abcd", &[(0, 4)]);
    let desk = desk(&policy(T, &[&book], &SHOW), &[&book]);
    let core = &desk.core;
    idris_signer::ensure_key(core.store.get().unwrap(), &desk.vault, &core.clock).unwrap();
    let key = desk.key().unwrap();
    (desk, key)
}

#[test]
fn key_whose_seed_is_in_its_place_is_not_replaced() {
    let (desk, key) = desk_with_key();
    assert_eq!(desk.replace_key(), Answer::Done);
    assert_eq!(desk.key(), Some(key));
    assert_eq!(desk.vault.kept(), [key]);
}

#[test]
fn lost_key_is_replaced_once_however_often_it_is_asked_for() {
    let (desk, lost) = desk_with_key();
    desk.vault.lose();
    assert_eq!(desk.replace_key(), Answer::Done);
    let key = desk.key().unwrap();
    assert_ne!(key, lost);
    assert_eq!(desk.replace_key(), Answer::Done);
    assert_eq!(desk.key(), Some(key));
    assert_eq!(desk.vault.kept(), [key]);
}

#[test]
fn without_a_key_there_is_nothing_to_replace() {
    let desk = desk(
        &policy(T, &[], &SHOW),
        &[&package("a", b"pdf", "a", &[(0, 1)])],
    );
    assert_eq!(desk.replace_key(), Answer::Done);
    assert_eq!(desk.key(), None);
}

#[test]
fn closed_key_store_replaces_nothing() {
    let (desk, key) = desk_with_key();
    desk.vault.lose();
    desk.vault.set_closed(true);
    let why = Answer::Unavailable(Unavailable::KeyUnavailable);
    assert_eq!(desk.replace_key(), why);
    // This is the reason also if the clock is behind.
    desk.hand.set(T - 1);
    assert_eq!(desk.replace_key(), why);
    assert_eq!(desk.key(), Some(key));
}

/// The key store may wait for the user, and the other commands go on.
#[test]
fn new_key_is_of_a_moment_after_the_wait_for_the_key_store() {
    let (desk, lost) = desk_with_key();
    desk.vault.lose();
    let (core, hand) = (desk.core.clone(), desk.hand.clone());
    desk.vault.at_the_next_look(move || {
        hand.set(T + 1);
        let mut answers = vec![];
        core.search("abcd", None, |answer| answers.push(answer));
        assert!(
            matches!(answers[0], Answer::Fragments { .. }),
            "{answers:?}"
        );
    });
    assert_eq!(desk.replace_key(), Answer::Done);
    assert_ne!(desk.key(), Some(lost));
}

#[test]
fn closed_display_and_a_clock_behind_replace_nothing() {
    let (desk, key) = desk_with_key();
    desk.vault.lose();
    desk.hand.set(T - 1);
    let behind = Answer::Unavailable(Unavailable::Closed(Closed::Clock));
    assert_eq!(desk.replace_key(), behind);
    desk.hand.set(T);
    desk.close(Closed::Unchecked);
    let closed = Answer::Unavailable(Unavailable::Closed(Closed::Unchecked));
    assert_eq!(desk.during_a_pass(|| desk.replace_key()), closed);
    assert_eq!(desk.key(), Some(key));
}
