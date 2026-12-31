// SPDX-License-Identifier: MPL-2.0
//! G2: the conditions K1, K3, K4, K5 and K7 of Def. 3.4 on the manifest. K2,
//! K6 and the widths of K8 hold by type.
//!
//! The entries are cut out of one revision, `R`, so they agree until a test
//! changes one of them.

use std::slice::from_ref;

use idris_core::*;
use idris_evidence_core::*;

use crate::world::{anchor, digest, ev, rev, world};

/// The scalar at the position p is the letter number p.
const R: &str = "abcdefghijklmnopqrstuvwxyz";

/// Entry `id` of revision 10: the text [base, end) with the context up to `lo`
/// and `hi`.
fn cut(id: u64, [lo, base, end, hi]: [usize; 4]) -> Entry {
    let part = |from: usize, to: usize| R[from..to].chars().collect();
    Entry {
        id: ev(id),
        rev: rev(10),
        rlen: None,
        obj: ObjId(digest(20)),
        base: base as u64,
        txt: part(base, end),
        cl: part(lo, base),
        cr: part(end, hi),
        att: vec![],
        orig: OriginId(digest(30)),
    }
}

/// The same entry with the position 10 moved to 2⁶⁴ - 1, the last in u64.
fn high(e: Entry) -> Entry {
    let up = |p: u64| p + (u64::MAX - 10);
    Entry {
        base: up(e.base),
        rlen: e.rlen.map(up),
        att: e.att.into_iter().map(up).collect(),
        ..e
    }
}

fn known(rlen: u64, e: Entry) -> Entry {
    let rlen = Some(rlen);
    Entry { rlen, ..e }
}

fn confirmed(att: &[u64], e: Entry) -> Entry {
    let att = att.to_vec();
    Entry { att, ..e }
}

fn of(revision: u64, e: Entry) -> Entry {
    let rev = rev(revision);
    Entry { rev, ..e }
}

/// The scalar at the position p of `R` replaced in the window of `e`.
fn altered(p: usize, mut e: Entry) -> Entry {
    let i = p - (usize::try_from(e.base).unwrap() - e.cl.len());
    let mut window = e.cl.iter_mut().chain(&mut e.txt).chain(&mut e.cr);
    *window.nth(i).expect("a position of the window") = '#';
    e
}

/// An implementation of the boundaries that knows none.
struct Silent;

impl Graphemes for Silent {
    fn boundary(&self, _: &[char], _: bool, _: bool, _: usize) -> Option<bool> {
        None
    }
}

/// One that answers by the start of the window and the position, both in `R`.
/// It knows nothing about an empty window.
struct By<F>(F);

impl<F: Fn(u64, u64) -> Option<bool>> Graphemes for By<F> {
    fn boundary(&self, win: &[char], _: bool, _: bool, j: usize) -> Option<bool> {
        assert!(j <= win.len(), "asked at {j} of a window of {}", win.len());
        let lo = R.find(*win.first()?).expect("a scalar of R");
        (self.0)(lo as u64, (lo + j) as u64)
    }
}

/// The answer of G2, everything else in the request being in order. It does not
/// depend on the order of the entries and of the Anchors, so both are also
/// tried reversed.
#[track_caller]
fn accepts_by<G: Graphemes>(g: &G, entries: &[Entry], anchors: &[Anchor]) -> bool {
    let mut m = Manifest {
        schema: 1,
        entries: entries.to_vec(),
        anchors: anchors.to_vec(),
    };
    let w = world();
    let sk = Skeleton {
        uid: UnitId(9),
        items: vec![],
    };
    let passes = |m: &Manifest| match gate_a(g, 0, digest(2), m, &w.pi, &w.c, w.t, Some(&sk)) {
        ReleaseUnit::Released { .. } => true,
        ReleaseUnit::Withheld(UnitRefusal::InvalidSnapshot) => false,
        other => panic!("{other:?}"),
    };
    let answer = passes(&m);
    m.entries.reverse();
    assert_eq!(passes(&m), answer, "the entries reversed");
    m.anchors.reverse();
    assert_eq!(passes(&m), answer, "the Anchors reversed too");
    answer
}

#[track_caller]
fn accepts(entries: &[Entry], anchors: &[Anchor]) -> bool {
    accepts_by(&Silent, entries, anchors)
}

#[test]
fn pieces_of_one_revision_agree_however_they_lie() {
    let whole = known(26, cut(1, [0, 0, 26, 26]));
    let entries = [
        whole,
        // Overlapping, nested, touching, apart, empty.
        cut(2, [2, 4, 8, 9]),
        cut(3, [6, 7, 12, 14]),
        cut(4, [7, 7, 8, 8]),
        cut(5, [14, 15, 16, 16]),
        cut(6, [20, 20, 26, 26]),
        cut(7, [5, 5, 5, 5]),
    ];
    let anchors = [anchor(1, 0, 26, 1), anchor(2, 3, 1, 1)];
    assert!(accepts(&entries, &anchors));
    assert!(accepts_by(&By(|_, p| Some(p % 2 == 0)), &entries, &anchors));
    assert!(accepts(&[], &[]));
}

// K1

/// The number `n` moved to the first bytes: equal to no `digest`.
fn first_bytes(n: u8) -> Digest {
    let mut bytes = [0; 32];
    bytes[0] = n;
    Digest(bytes)
}

#[test]
fn the_address_of_an_entry_may_not_be_repeated() {
    let at = |id, lo| cut(id, [lo, lo, lo + 1, lo + 1]);
    assert!(accepts(&[at(1, 0), at(2, 1), at(3, 2)], &[]));
    for ids in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
        let entries = [at(ids[0], 0), at(ids[1], 1), at(ids[2], 2)];
        assert!(!accepts(&entries, &[]), "{ids:?}");
        // Other entries under one address, even of other revisions.
        let entries = [at(ids[0], 0), of(11, at(ids[1], 1)), of(12, at(ids[2], 2))];
        assert!(!accepts(&entries, &[]), "{ids:?}, three revisions");
    }
}

#[test]
fn the_address_of_an_anchor_may_not_be_repeated() {
    let entries = [cut(1, [0, 0, 9, 9])];
    let at = |id, off| anchor(id, off, 1, 1);
    assert!(accepts(&entries, &[at(1, 0), at(2, 1), at(3, 2)]));
    for ids in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
        let anchors = [at(ids[0], 0), at(ids[1], 1), at(ids[2], 2)];
        assert!(!accepts(&entries, &anchors), "{ids:?}");
        // Whatever their status.
        for st in [AnchorStatus::Candidate, AnchorStatus::Unavailable] {
            let anchors = anchors.clone().map(|a| Anchor { st, ..a });
            assert!(!accepts(&entries, &anchors), "{ids:?}, {st:?}");
        }
    }
    // Under one address on two revisions, both of the manifest.
    let entries = [cut(1, [0, 0, 9, 9]), of(11, cut(2, [0, 0, 9, 9]))];
    let far = |id| Anchor {
        rev: rev(11),
        ..at(id, 1)
    };
    assert!(accepts(&entries, &[at(1, 0), far(2)]));
    assert!(!accepts(&entries, &[at(1, 0), far(1)]));
}

#[test]
fn addresses_are_compared_in_all_their_bytes() {
    let e = cut(1, [0, 0, 9, 9]);
    let far = |id| Entry {
        id: EvId(id),
        ..cut(2, [10, 10, 12, 12])
    };
    assert!(accepts(&[e.clone(), far(first_bytes(1))], &[]));
    let mut ends = digest(1);
    ends.0[0] = 1;
    assert!(accepts(&[e.clone(), far(ends)], &[]));
    let other = Anchor {
        aid: AnchorId(ends),
        ..anchor(2, 0, 1, 1)
    };
    assert!(accepts(from_ref(&e), &[anchor(1, 0, 1, 1), other]));

    // The same of the numbers of a revision and of an object.
    let mut ten = digest(10);
    ten.0[0] = 1;
    let stranger = Entry {
        rev: RevId(ten),
        ..altered(3, cut(2, [0, 0, 9, 9]))
    };
    assert!(accepts(&[e.clone(), stranger], &[]));
    let mut twenty = digest(20);
    twenty.0[0] = 1;
    let of_another_object = Entry {
        obj: ObjId(twenty),
        ..cut(2, [0, 0, 9, 9])
    };
    assert!(!accepts(&[e, of_another_object], &[]));
}

// K3

#[test]
fn the_left_context_starts_within_the_revision() {
    let two = cut(1, [3, 5, 6, 7]);
    for (base, answer) in [(3, true), (2, true), (1, false), (0, false)] {
        let e = Entry {
            base,
            ..two.clone()
        };
        assert_eq!(accepts(&[e], &[]), answer, "2 scalars before {base}");
    }
}

#[test]
fn the_window_ends_within_the_known_length_of_its_revision() {
    // The right context counts too.
    for [lo, base, end, hi] in [[3, 5, 6, 8], [3, 5, 8, 8], [8, 8, 8, 8]] {
        let e = cut(1, [lo, base, end, hi]);
        for (rlen, answer) in [(9, true), (8, true), (7, false), (0, false)] {
            assert_eq!(accepts(&[known(rlen, e.clone())], &[]), answer, "{rlen}");
        }
    }
}

#[test]
fn the_window_ends_at_most_at_the_last_number_of_u64() {
    // hi = 2⁶⁴ - 1; then 2⁶⁴ by the right context, by the text and by both.
    assert!(accepts(&[high(cut(1, [6, 7, 9, 10]))], &[]));
    assert!(accepts(&[high(cut(1, [6, 7, 10, 10]))], &[]));
    for places in [
        [6, 7, 10, 11],
        [6, 7, 11, 11],
        [6, 7, 9, 11],
        [6, 7, 12, 14],
    ] {
        let e = high(cut(1, places));
        assert!(!accepts(from_ref(&e), &[]), "{places:?}");
        assert!(!accepts(&[known(u64::MAX, e)], &[]), "{places:?}, known");
    }
}

// K4

#[test]
fn entries_of_one_revision_name_one_object() {
    let other = |e| Entry {
        obj: ObjId(digest(21)),
        ..e
    };
    let (e, apart) = (cut(1, [0, 1, 4, 5]), cut(2, [10, 10, 12, 12]));
    assert!(accepts(&[e.clone(), apart.clone()], &[]));
    assert!(!accepts(&[e.clone(), other(apart.clone())], &[]));
    assert!(accepts(&[e, other(of(11, apart))], &[]));
}

#[test]
fn known_lengths_of_one_revision_are_equal() {
    let (e, apart) = (cut(1, [0, 1, 4, 5]), cut(2, [10, 10, 12, 12]));
    let long = known(26, e);
    assert!(accepts(&[long.clone(), known(26, apart.clone())], &[]));
    assert!(accepts(&[long.clone(), apart.clone()], &[]));
    for rlen in [25, 27] {
        let apart = known(rlen, apart.clone());
        assert!(!accepts(&[long.clone(), apart.clone()], &[]), "{rlen}");
        assert!(accepts(&[long.clone(), of(11, apart)], &[]), "{rlen}");
    }
}

#[test]
fn a_length_known_from_one_entry_bounds_the_windows_of_the_others() {
    // `accepts` puts the entry with the known length first and last.
    let short = cut(1, [0, 1, 4, 5]);
    for (rlen, answer) in [(13, true), (12, true), (11, false), (5, false)] {
        let short = known(rlen, short.clone());
        // Apart from the first window, then containing it; the end lies in the
        // right context.
        for places in [[9, 10, 11, 12], [0, 1, 2, 12]] {
            let e = cut(2, places);
            let entries = [short.clone(), e.clone()];
            assert_eq!(accepts(&entries, &[]), answer, "{rlen}, {places:?}");
            assert!(accepts(&[short.clone(), of(11, e)], &[]), "{rlen}");
        }
    }
}

#[test]
fn entries_of_one_revision_agree_at_every_shared_position() {
    // The windows share [4, 9): the left context of the second, its text and
    // its right context, against the text and the right context of the first.
    let (x, y) = (cut(1, [0, 2, 7, 9]), cut(2, [4, 5, 8, 12]));
    for p in 4..12 {
        let y = altered(p, y.clone());
        assert_eq!(accepts(&[x.clone(), y.clone()], &[]), p >= 9, "{p}");
        assert!(accepts(&[x.clone(), of(11, y)], &[]), "{p}, revision 11");
    }
    for p in 0..9 {
        let x = altered(p, x.clone());
        assert_eq!(accepts(&[x, y.clone()], &[]), p < 4, "{p}");
    }
    // One window inside the other, sharing its start, its end or neither.
    for (lo, hi) in [(0, 3), (3, 6), (6, 9)] {
        let inner = cut(2, [lo, lo + 1, hi, hi]);
        for p in lo..hi {
            let entries = [x.clone(), altered(p, inner.clone())];
            assert!(!accepts(&entries, &[]), "{p} of [{lo}, {hi})");
        }
    }
}

#[test]
fn entries_that_are_not_neighbours_in_the_manifest_are_compared_too() {
    let (x, y) = (cut(1, [0, 0, 5, 5]), altered(3, cut(3, [2, 2, 6, 6])));
    for between in [cut(2, [8, 8, 9, 9]), of(11, cut(2, [0, 0, 5, 5]))] {
        assert!(!accepts(&[x.clone(), between, y.clone()], &[]));
    }
}

#[test]
fn the_last_positions_of_u64_are_compared_as_any_other() {
    // 9 is the last position that has a scalar, 2⁶⁴ - 2.
    let (x, y) = (cut(1, [3, 4, 8, 10]), cut(2, [6, 7, 10, 10]));
    assert!(accepts(&[high(x.clone()), high(y.clone())], &[]));
    for p in 6..10 {
        let y = high(altered(p, y.clone()));
        assert!(!accepts(&[high(x.clone()), y], &[]), "{p}");
    }
}

// K5

#[test]
fn an_anchor_is_not_empty() {
    let entries = [cut(1, [0, 0, 9, 9])];
    assert!(accepts(&entries, &[anchor(1, 3, 1, 1)]));
    assert!(!accepts(&entries, &[anchor(1, 3, 0, 1)]));
    assert!(!accepts(
        &entries,
        &[anchor(1, 3, 1, 1), anchor(2, 3, 0, 1)]
    ));
}

#[test]
fn an_anchor_ends_at_most_at_the_last_number_of_u64() {
    const MAX: u64 = u64::MAX;
    let entries = [cut(1, [0, 0, 9, 9])];
    for (off, len, answer) in [
        (0, MAX, true),
        (MAX - 1, 1, true),
        (MAX, 1, false),
        (MAX - 1, 2, false),
        (1, MAX, false),
        (MAX, MAX, false),
    ] {
        let a = anchor(1, off, len, 1);
        assert_eq!(accepts(&entries, &[a]), answer, "{off} + {len}");
    }
    // Known to be the longest, a revision still does not contain 2⁶⁴.
    let entries = [known(MAX, cut(1, [0, 0, 9, 9]))];
    assert!(accepts(&entries, &[anchor(1, MAX - 1, 1, 1)]));
    assert!(!accepts(&entries, &[anchor(1, MAX, 1, 1)]));
}

#[test]
fn an_anchor_belongs_to_a_revision_of_some_entry() {
    let on = |revision, a| Anchor {
        rev: rev(revision),
        ..a
    };
    let a = anchor(1, 3, 1, 1);
    let entries = [cut(1, [0, 0, 9, 9]), of(11, cut(2, [0, 0, 9, 9]))];
    assert!(accepts(&entries, &[a.clone(), on(11, anchor(2, 3, 1, 1))]));
    assert!(!accepts(&entries, &[on(12, a.clone())]));
    assert!(!accepts(&[], &[a]));
}

#[test]
fn an_anchor_ends_within_every_known_length_of_its_revision() {
    // Where the length is known from one entry only, `accepts` puts it first
    // and last. The Anchor itself may lie outside all windows.
    let e = cut(1, [0, 0, 5, 5]);
    for (off, len, answer) in [(5, 14, true), (5, 15, true), (5, 16, false), (20, 1, false)] {
        let a = [anchor(1, off, len, 1)];
        let long = known(20, e.clone());
        let unknown = cut(2, [6, 6, 7, 7]);
        assert_eq!(accepts(from_ref(&long), &a), answer, "{off} + {len}");
        assert_eq!(
            accepts(&[long.clone(), unknown], &a),
            answer,
            "{off} + {len}"
        );
        // The length of another revision bounds nothing here.
        let entries = [e.clone(), of(11, known(20, cut(2, [6, 6, 7, 7])))];
        assert!(accepts(&entries, &a), "{off} + {len}");
    }
}

#[test]
fn neither_the_status_nor_the_pages_of_anchors_matter() {
    let entries = [cut(1, [0, 0, 9, 9])];
    // Two verified Anchors name different pages: K6 is always true.
    assert!(accepts(&entries, &[anchor(1, 0, 5, 1), anchor(2, 4, 5, 2)]));
    for st in [AnchorStatus::Candidate, AnchorStatus::Unavailable] {
        let a = |len| Anchor {
            st,
            ..anchor(1, 3, len, 1)
        };
        assert!(accepts(&entries, &[a(1)]));
        assert!(!accepts(&entries, &[a(0)]));
    }
}

// K7

#[test]
fn a_confirmed_boundary_lies_in_the_text_its_ends_included() {
    // Positions 4 and 9 are in the window, but not in the text [5, 8].
    let e = cut(1, [3, 5, 8, 10]);
    for (att, answer) in [
        (vec![5, 6, 8], true),
        (vec![4], false),
        (vec![9], false),
        (vec![0], false),
        (vec![6, 9], false),
        (vec![4, 6], false),
        (vec![u64::MAX], false),
    ] {
        let entries = [confirmed(&att, e.clone())];
        assert_eq!(accepts(&entries, &[]), answer, "{att:?}");
    }
    // An empty text has one position. The last one is 2⁶⁴ - 1.
    assert!(accepts(&[confirmed(&[5], cut(1, [3, 5, 5, 8]))], &[]));
    assert!(accepts(
        &[high(confirmed(&[7, 10], cut(1, [6, 7, 10, 10])))],
        &[]
    ));
}

#[test]
fn a_confirmed_boundary_is_not_denied_by_its_own_window() {
    let e = |p| [confirmed(&[p], cut(1, [3, 5, 8, 10]))];
    for p in 5..=8 {
        assert!(!accepts_by(&By(|_, q| Some(q != p)), &e(p), &[]), "{p}");
        assert!(!accepts_by(
            &By(|_, q| (q == p).then_some(false)),
            &e(p),
            &[]
        ));
        // Confirmed by the window too, or denied somewhere else only.
        assert!(accepts_by(&By(|_, q| Some(q == p)), &e(p), &[]), "{p}");
    }
    // Any of several, not only the first.
    let two = [confirmed(&[5, 7], cut(1, [3, 5, 8, 10]))];
    assert!(!accepts_by(&By(|_, q| Some(q != 7)), &two, &[]));
}

#[test]
fn a_confirmed_boundary_is_not_denied_by_another_window_of_the_revision() {
    // Only the window that starts at 6 answers, and it denies the position p.
    let denies = |p| By(move |lo, q| (lo == 6 && q == p).then_some(false));
    let other = cut(2, [6, 7, 8, 9]);
    // Its own ends, 6 and 9, included.
    for p in 5..=10 {
        let e = confirmed(&[p], cut(1, [3, 5, 10, 12]));
        let entries = [e.clone(), other.clone()];
        let inside = (6..=9).contains(&p);
        assert_eq!(accepts_by(&denies(p), &entries, &[]), !inside, "{p}");
        // Not a window of this revision.
        let entries = [e, of(11, other.clone())];
        assert!(accepts_by(&denies(p), &entries, &[]), "{p}, revision 11");
    }
    // The window that denies and the entry that confirms are not neighbours.
    let e = confirmed(&[8], cut(1, [3, 5, 10, 12]));
    let entries = [e, cut(3, [20, 20, 21, 21]), other];
    assert!(!accepts_by(&denies(8), &entries, &[]));
}

#[test]
fn a_boundary_that_nobody_confirms_may_be_absent() {
    let entries = [cut(1, [3, 5, 8, 10]), cut(2, [6, 7, 8, 9])];
    assert!(accepts_by(&By(|_, _| Some(false)), &entries, &[]));
}

#[test]
fn windows_of_one_revision_agree_about_every_shared_boundary() {
    // The first window answers "yes" everywhere, the one that starts at `from`
    // denies the position p.
    let split = |from, p| By(move |lo, q| Some(!(lo == from && q == p)));
    let x = cut(1, [2, 3, 7, 9]);
    // Overlapping, nested, and touching with one end, where they share no scalar.
    for (places, shared) in [
        ([6, 7, 12, 13], &[6, 7, 8, 9][..]),
        ([4, 5, 6, 7], &[4, 5, 6, 7]),
        ([9, 10, 12, 13], &[9]),
        ([0, 0, 1, 2], &[2]),
        ([10, 11, 12, 13], &[]),
    ] {
        let y = cut(2, places);
        for p in places[0]..=places[3] {
            let g = split(places[0] as u64, p as u64);
            let entries = [x.clone(), y.clone()];
            let answer = !shared.contains(&p);
            assert_eq!(accepts_by(&g, &entries, &[]), answer, "{p} of {places:?}");
            assert!(accepts_by(&g, &[x.clone(), of(11, y.clone())], &[]), "{p}");
        }
    }
}

#[test]
fn a_window_that_does_not_know_contradicts_none() {
    for known in [true, false] {
        let g = By(|lo, _| (lo == 2).then_some(known));
        let entries = [cut(1, [2, 3, 7, 9]), cut(2, [4, 5, 8, 12])];
        assert!(accepts_by(&g, &entries, &[]));
    }
}

#[test]
fn windows_that_end_at_the_last_number_of_u64_agree_there_too() {
    // Both end at 2⁶⁴ - 1, the position 10 of R.
    let entries = [high(cut(1, [3, 4, 8, 10])), high(cut(2, [6, 7, 10, 10]))];
    assert!(accepts_by(&By(|_, _| Some(true)), &entries, &[]));
    for p in 3..=10 {
        let g = By(move |lo, q| Some(!(lo == 6 && q == p)));
        assert_eq!(accepts_by(&g, &entries, &[]), p < 6, "{p}");
    }
}

#[test]
fn the_implementation_is_told_where_the_window_ends_the_revision() {
    /// Denies every boundary of a window with these two flags.
    struct Flags(bool, bool);
    impl Graphemes for Flags {
        fn boundary(&self, _: &[char], sot: bool, eot: bool, _: usize) -> Option<bool> {
            ((sot, eot) == (self.0, self.1)).then_some(false)
        }
    }
    let flags = [(false, false), (false, true), (true, false), (true, true)];
    for (places, rlen, sot, eot) in [
        ([1, 2, 4, 6], 7, false, false),
        ([1, 2, 4, 6], 6, false, true),
        ([0, 2, 4, 6], 7, true, false),
        ([0, 2, 4, 6], 6, true, true),
    ] {
        let entries = [known(rlen, confirmed(&[3], cut(1, places)))];
        for (x, y) in flags {
            let answer = accepts_by(&Flags(x, y), &entries, &[]);
            assert_eq!(answer, (x, y) != (sot, eot), "{places:?}, {rlen}");
        }
    }
}
