// SPDX-License-Identifier: MPL-2.0
//! The limits of a skeleton, of its bytes and of its items, for reading and writing.
//! The strings are put together here from the frames of CODEC, "Элемент skeleton".

use idris_codec::*;
use idris_core::UnitId;
use idris_evidence_core::{Skeleton, SkeletonItem};

use crate::values::{quote_item, unknown_item};

pub fn frame(tag: u64, pid: u64, body: &[u8]) -> Vec<u8> {
    let length = body.len() as u64;
    let numbers = [tag, pid, length].map(u64::to_be_bytes).concat();
    [&numbers[..], body].concat()
}

/// The body of the quote ev = 1, off = 0, len = 1 without a page, 49 bytes.
pub fn quote_body() -> Vec<u8> {
    let mut body = vec![0; 49];
    body[31] = 1;
    body[47] = 1;
    body
}

/// uid = 1, the number of the frames, the frames.
pub fn skeleton_bytes(frames: &[Vec<u8>]) -> Vec<u8> {
    let numbers = [1, frames.len() as u64].map(u64::to_be_bytes).concat();
    [numbers, frames.concat()].concat()
}

fn quotes(n: u64) -> Vec<Vec<u8>> {
    (1..=n).map(|pid| frame(0, pid, &quote_body())).collect()
}

fn translation() -> Vec<u8> {
    frame(1, 200, &1u64.to_be_bytes())
}

fn decoded(sb: &[u8]) -> Option<Skeleton> {
    match read_skeleton(sb) {
        SkeletonRead::Decoded(sk) => Some(sk),
        SkeletonRead::Malformed => None,
        SkeletonRead::Translation => panic!("a translation"),
    }
}

#[test]
fn the_limits_are_those_of_the_scheme() {
    assert_eq!((SCHEMA, N_MAX, SKELETON_BYTES_MAX), (1, 100, 65_536));
}

#[test]
fn a_skeleton_has_at_most_100_items() {
    let items = |n: u64| (1..=n).map(|pid| quote_item(pid, 1, 0, 1, None));
    let skeleton = |items| Skeleton {
        uid: UnitId(1),
        items,
    };
    let most = skeleton(items(100).collect());
    let sb = skeleton_bytes(&quotes(100));
    assert_eq!(decoded(&sb).as_ref(), Some(&most));
    assert_eq!(write_skeleton(&most), Some(sb));

    assert_eq!(decoded(&skeleton_bytes(&quotes(101))), None);
    assert_eq!(write_skeleton(&skeleton(items(101).collect())), None);

    // An unknown item counts too, at either end.
    let unknown = frame(7, 200, &[]);
    let sk = skeleton(items(99).chain([unknown_item(200, 7, &[])]).collect());
    let sb = skeleton_bytes(&[quotes(99), vec![unknown.clone()]].concat());
    assert_eq!(decoded(&sb).as_ref(), Some(&sk));
    assert_eq!(write_skeleton(&sk), Some(sb));
    for frames in [
        [quotes(100), vec![unknown.clone()]].concat(),
        [vec![unknown], quotes(100)].concat(),
    ] {
        assert_eq!(decoded(&skeleton_bytes(&frames)), None);
    }
    let sk = skeleton(items(100).chain([unknown_item(200, 7, &[])]).collect());
    assert_eq!(write_skeleton(&sk), None);
}

#[test]
fn a_skeleton_has_at_most_65_536_bytes() {
    let of_length = |body: usize| Skeleton {
        uid: UnitId(1),
        items: vec![unknown_item(3, 2, &vec![7; body])],
    };
    let bytes = |body: usize| skeleton_bytes(&[frame(2, 3, &vec![7; body])]);
    assert_eq!(bytes(65_496).len(), 65_536);
    assert_eq!(decoded(&bytes(65_496)), Some(of_length(65_496)));
    assert_eq!(write_skeleton(&of_length(65_496)), Some(bytes(65_496)));
    assert_eq!(decoded(&bytes(65_497)), None);
    assert_eq!(write_skeleton(&of_length(65_497)), None);
}

/// The limits come before the kinds of the items: a skeleton beyond them is malformed
/// even with a translation.
#[test]
fn a_translation_beyond_the_limits_is_malformed() {
    let with = |frames: Vec<Vec<u8>>| {
        let last = read_skeleton(&skeleton_bytes(&[&frames[..], &[translation()]].concat()));
        let first = read_skeleton(&skeleton_bytes(&[&[translation()], &frames[..]].concat()));
        assert_eq!(first, last);
        last
    };
    assert_eq!(with(quotes(99)), SkeletonRead::Translation);
    assert_eq!(with(quotes(100)), SkeletonRead::Malformed);
    // The frame of the translation has 32 bytes.
    let filler = |body: usize| vec![frame(2, 3, &vec![7; body])];
    assert_eq!(with(filler(65_464)), SkeletonRead::Translation);
    assert_eq!(with(filler(65_465)), SkeletonRead::Malformed);
}

/// A translation does not end the reading: what is wrong before or after it is
/// malformed. Several translations, or a translation of no quote, are still one answer.
#[test]
fn a_translation_among_other_items() {
    let quote = || frame(0, 1, &quote_body());
    let broken = || frame(0, 1, &quote_body()[..48]);
    let answer = |frames: &[Vec<u8>]| read_skeleton(&skeleton_bytes(frames));
    for frames in [
        vec![translation()],
        vec![translation(), quote()],
        vec![translation(), translation()],
        vec![frame(9, 1, &[1]), translation(), quote()],
    ] {
        assert_eq!(answer(&frames), SkeletonRead::Translation);
    }
    for frames in [
        vec![translation(), broken()],
        vec![broken(), translation()],
        vec![translation(), frame(1, 3, &[0; 7])],
    ] {
        assert_eq!(answer(&frames), SkeletonRead::Malformed);
    }
    let after = [skeleton_bytes(&[translation()]), vec![0]].concat();
    assert_eq!(read_skeleton(&after), SkeletonRead::Malformed);
}

/// An item with the tag of a known kind and a wrong body is not an unknown item.
#[test]
fn a_known_item_with_a_wrong_body_is_malformed() {
    let page = |flag: u8| [&quote_body()[..48], &[1], &[5; 32], &[flag]].concat();
    for body in [quote_body(), page(0), page(1)] {
        assert!(decoded(&skeleton_bytes(&[frame(0, 1, &body)])).is_some());
        let longer = [&body[..], &[0]].concat();
        for body in [&longer[..], &body[..body.len() - 1], &[]] {
            assert_eq!(decoded(&skeleton_bytes(&[frame(0, 1, body)])), None);
        }
    }
    assert_eq!(decoded(&skeleton_bytes(&[frame(0, 1, &page(2))])), None);
    for length in [0, 1, 7, 9, 16] {
        let sb = skeleton_bytes(&[frame(1, 1, &vec![0; length])]);
        assert_eq!(read_skeleton(&sb), SkeletonRead::Malformed, "{length}");
    }
}

/// An unknown item with the tag of SQ or ST would be read back as that kind, or not
/// at all.
#[test]
fn an_unknown_item_has_an_unknown_tag() {
    let written = |tag: u64, body: &[u8]| {
        write_skeleton(&Skeleton {
            uid: UnitId(1),
            items: vec![quote_item(1, 1, 0, 1, None), unknown_item(2, tag, body)],
        })
    };
    for tag in [0, 1] {
        for body in [&[][..], &quote_body(), &[0; 8]] {
            assert_eq!(written(tag, body), None, "{tag}");
        }
    }
    for tag in [2, 3, 256, 1 << 32, u64::MAX] {
        assert!(written(tag, &[]).is_some(), "{tag}");
    }
}

/// G6 refuses a repeated number of an item, not the codec.
#[test]
fn a_repeated_number_is_read_and_written() {
    let sb = skeleton_bytes(&[
        frame(0, 5, &quote_body()),
        frame(9, 5, &[]),
        frame(0, 5, &quote_body()),
    ]);
    let sk = decoded(&sb).unwrap();
    let pids = sk.items.iter().map(|item| match item {
        SkeletonItem::Quote(q) => q.pid.0,
        SkeletonItem::Unknown { pid, .. } => pid.0,
    });
    assert_eq!(pids.collect::<Vec<_>>(), [5, 5, 5]);
    assert_eq!(write_skeleton(&sk), Some(sb));
}
