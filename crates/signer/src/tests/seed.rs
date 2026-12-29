// SPDX-License-Identifier: MPL-2.0
//! The type of the seed.

use super::{SEEDS, hex};
use crate::seed::Seed;

/// The public keys of the same vectors.
const PUBLIC: [&str; 2] = [
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
];

#[test]
fn a_seed_gives_the_public_key_of_the_vector() {
    for (seed, public) in SEEDS.into_iter().zip(PUBLIC) {
        let s = Seed::from_slice(&hex(seed)).unwrap();
        assert_eq!(s.as_bytes()[..], hex(seed));
        assert_eq!(s.public()[..], hex(public));
    }
}

#[test]
fn only_32_bytes_are_a_seed() {
    for n in [0, 31, 33, 64] {
        assert!(Seed::from_slice(&vec![1; n]).is_none(), "{n} bytes");
    }
}

#[test]
fn a_new_seed_is_random() {
    let [x, y] = [(); 2].map(|()| Seed::random().unwrap());
    assert_ne!(x.as_bytes(), &[0; 32]);
    assert_ne!(x.as_bytes(), y.as_bytes());
}

/// Neither in a form nor in another: all of the output is known.
#[test]
fn a_seed_is_not_printed() {
    let seed = Seed::from_slice(&[0xab; 32]).unwrap();
    assert_eq!(format!("{seed:?}"), "Seed(..)");
    assert_eq!(format!("{seed:#?}"), "Seed(..)");
}
