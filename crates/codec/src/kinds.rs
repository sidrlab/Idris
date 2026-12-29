// SPDX-License-Identifier: MPL-2.0
//! The kinds of CODEC ("Байты и область Enc") that are not a record or a sum of
//! A1-r5: numbers, digests, texts, strings of bytes, lists, pairs, `Option`, `Bool`.

use idris_core::Digest;

use crate::{read_text, write_text};

/// `enc` of CODEC.
pub(crate) trait Encode {
    /// Append `enc(self)` to `out`.
    fn put(&self, out: &mut Vec<u8>);
}

/// `dec` of CODEC for a value that others may follow.
pub(crate) trait Decode: Sized {
    /// Take a value from the front of `r`: `Some(v)` exactly when what `r` holds
    /// begins with `enc(v)`. After `None` it is not defined what `r` still holds.
    fn get(r: &mut Reader<'_>) -> Option<Self>;
}

/// The bytes not read yet.
pub(crate) struct Reader<'a>(pub(crate) &'a [u8]);

impl<'a> Reader<'a> {
    pub(crate) fn byte(&mut self) -> Option<u8> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }

    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (first, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*first)
    }

    /// `Bytes`: the length, then as many bytes. They are borrowed, so a length that
    /// the input does not have costs no memory.
    pub(crate) fn bytes(&mut self) -> Option<&'a [u8]> {
        let length = usize::try_from(u64::get(self)?).ok()?;
        let (first, rest) = self.0.split_at_checked(length)?;
        self.0 = rest;
        Some(first)
    }

    /// `Some` when everything has been read.
    pub(crate) fn end(&self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}

/// `Bytes` of CODEC.
pub(crate) fn put_bytes(b: &[u8], out: &mut Vec<u8>) {
    (b.len() as u64).put(out);
    out.extend_from_slice(b);
}

/// `set T` of CODEC: the list `l` if the encodings of its elements ascend strictly,
/// otherwise `None`. They are compared whole, not only by the address at their front:
/// two entries with one address and different contents do ascend, and G2 refuses them.
pub(crate) fn put_set<T: Encode>(l: &[T], out: &mut Vec<u8>) -> Option<()> {
    let mut encodings = Vec::new();
    for x in l {
        let mut b = Vec::new();
        x.put(&mut b);
        encodings.push(b);
    }
    if !encodings.is_sorted_by(|x, y| x < y) {
        return None;
    }
    (l.len() as u64).put(out);
    out.extend(encodings.into_iter().flatten());
    Some(())
}

impl Encode for u64 {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_be_bytes());
    }
}

impl Decode for u64 {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(u64::from_be_bytes(r.array()?))
    }
}

impl Encode for Digest {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0);
    }
}

impl Decode for Digest {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(Digest(r.array()?))
    }
}

impl Encode for bool {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(u8::from(*self));
    }
}

impl Decode for bool {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match r.byte()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

/// `Text`: the length is that of the UTF-8 in bytes, not the number of scalars.
impl Encode for Vec<char> {
    fn put(&self, out: &mut Vec<u8>) {
        put_bytes(&write_text(self), out);
    }
}

impl Decode for Vec<char> {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        read_text(r.bytes()?)
    }
}

/// `list T`. `char` has no encoding of its own, so a text is never such a list.
impl<T: Encode> Encode for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (self.len() as u64).put(out);
        for x in self {
            x.put(out);
        }
    }
}

impl<T: Decode> Decode for Vec<T> {
    /// The number of elements is only declared, so no memory is reserved for it.
    /// Every element takes at least a byte: the loop ends when the input does.
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let mut out = Vec::new();
        for _ in 0..u64::get(r)? {
            out.push(T::get(r)?);
        }
        Some(out)
    }
}

impl<T: Encode> Encode for Option<T> {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            None => out.push(0),
            Some(x) => {
                out.push(1);
                x.put(out);
            }
        }
    }
}

impl<T: Decode> Decode for Option<T> {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match r.byte()? {
            0 => Some(None),
            1 => Some(Some(T::get(r)?)),
            _ => None,
        }
    }
}

impl<A: Encode, B: Encode> Encode for (A, B) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }
}

impl<A: Decode, B: Decode> Decode for (A, B) {
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?))
    }
}
