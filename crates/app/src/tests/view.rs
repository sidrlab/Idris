// SPDX-License-Identifier: MPL-2.0

use std::panic::{AssertUnwindSafe, catch_unwind};

use super::Told;
use crate::view::View;
use crate::{Closed, Notice};

#[test]
fn watcher_is_told_the_state_at_once_and_then_every_change_of_it() {
    let (told, mut view) = (Told::default(), View::new());
    view.watch(told.watcher());
    assert_eq!(told.take(), [Notice::Closed(Closed::Starting)]);
    for (closed, notice) in [
        (Some(Closed::Clock), Notice::Closed(Closed::Clock)),
        (Some(Closed::Unchecked), Notice::Closed(Closed::Unchecked)),
        (None, Notice::Open),
        (Some(Closed::Clock), Notice::Closed(Closed::Clock)),
    ] {
        view.set(closed, false);
        assert_eq!(told.take(), [notice]);
        view.set(closed, false);
        assert_eq!(told.take(), []);
    }
}

#[test]
fn deletion_is_told_only_if_the_display_was_open_and_stays_so() {
    let (told, mut view) = (Told::default(), View::new());
    view.watch(told.watcher());
    told.take();
    view.set(Some(Closed::Starting), true);
    assert_eq!(told.take(), []);
    view.set(None, true);
    assert_eq!(told.take(), [Notice::Open]);
    view.set(None, true);
    assert_eq!(told.take(), [Notice::Changed]);
    view.set(Some(Closed::Unchecked), true);
    assert_eq!(told.take(), [Notice::Closed(Closed::Unchecked)]);
}

#[test]
fn display_is_closed_even_if_the_watcher_panics() {
    let mut view = View::new();
    view.set(None, false);
    view.watch(Box::new(|notice| assert_eq!(notice, Notice::Open)));
    let close = || view.set(Some(Closed::Unchecked), false);
    assert!(catch_unwind(AssertUnwindSafe(close)).is_err());
    assert_eq!(view.closed(), Some(Closed::Unchecked));
}

#[test]
fn state_is_kept_without_a_watcher_and_a_new_watcher_replaces_the_former() {
    let (former, later, mut view) = (Told::default(), Told::default(), View::new());
    view.set(None, false);
    view.watch(former.watcher());
    assert_eq!(former.take(), [Notice::Open]);
    view.watch(later.watcher());
    assert_eq!(later.take(), [Notice::Open]);
    view.set(None, true);
    assert_eq!(later.take(), [Notice::Changed]);
    assert_eq!(former.take(), []);
}
