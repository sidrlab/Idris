// SPDX-License-Identifier: MPL-2.0
//! The skeleton: its limits and the frames of its items ("Элемент skeleton" of CODEC).

use idris_evidence_core::{QuoteItem, Skeleton, SkeletonItem};

use crate::kinds::{Decode, Encode, Reader, put_bytes};

/// N_max of the scheme: the most items a skeleton has. For `gate_a`, whose time the
/// limits of the store (docs/specs/evidence-core.md) keep in bounds for this number.
///
/// Reading checks it already, so that no manifest is assembled and compared for more
/// items. In the product 101 items are therefore `malformed_unit`, and `gate_a` never
/// comes to answer `invalid_unit` for their number.
pub const N_MAX: u64 = 100;

/// The most bytes a skeleton has: six times what 100 quotes with a page take. Only the
/// bodies of unknown items, which the gate does not read, can need the rest.
pub const SKELETON_BYTES_MAX: usize = 65_536;

/// The tags of the kinds that A1-r5 knows, KnownTags.
const SQ: u64 = 0;
const ST: u64 = 1;

/// The answer of [`read_skeleton`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SkeletonRead {
    /// Not a skeleton: the gate is asked with `None` and answers `malformed_unit` before
    /// it looks at the manifest, for which the empty one will do.
    Malformed,
    /// A skeleton with a request for a translation. This version of the product has
    /// none: the caller refuses without asking the gate and without a signed unit.
    Translation,
    Decoded(Skeleton),
}

/// `enc(sk)`, the bytes that [`read_skeleton`] answers with `Decoded(sk)`; without a
/// label and an address, for these see [`skeleton_object`](crate::skeleton_object).
///
/// `None` when no bytes are read as `sk`: an unknown item has the tag of a known kind,
/// there are more than [`N_MAX`] items or more than [`SKELETON_BYTES_MAX`] bytes. A
/// repeated number of an item is no obstacle, that is for G6.
#[must_use]
pub fn write_skeleton(sk: &Skeleton) -> Option<Vec<u8>> {
    let count = sk.items.len() as u64;
    if count > N_MAX {
        return None;
    }
    let mut out = Vec::new();
    sk.uid.put(&mut out);
    count.put(&mut out);
    for item in &sk.items {
        put_item(item, &mut out)?;
    }
    (out.len() <= SKELETON_BYTES_MAX).then_some(out)
}

/// The frame of an item: the tag, the number, the body with its length.
fn put_item(item: &SkeletonItem, out: &mut Vec<u8>) -> Option<()> {
    match item {
        SkeletonItem::Quote(QuoteItem {
            pid,
            ev,
            off,
            len,
            preq,
        }) => {
            SQ.put(out);
            pid.put(out);
            let mut body = Vec::new();
            ev.put(&mut body);
            off.put(&mut body);
            len.put(&mut body);
            preq.put(&mut body);
            put_bytes(&body, out);
        }
        SkeletonItem::Unknown { tag: SQ | ST, .. } => return None,
        SkeletonItem::Unknown { pid, tag, body } => {
            tag.put(out);
            pid.put(out);
            put_bytes(body, out);
        }
    }
    Some(())
}

/// The skeleton whose encoding is `sb`: the parameter dec_sk of the model, except that
/// a skeleton with ST, which [`Skeleton`] cannot hold, is told apart.
///
/// `Malformed` when `sb` is longer than [`SKELETON_BYTES_MAX`], has more than [`N_MAX`]
/// items or is not the encoding of a skeleton: also when only the body of one SQ or ST
/// is wrong, for such an item is not an unknown one. `Translation` when none of this
/// holds and some item is ST. Otherwise `Decoded`.
#[must_use]
pub fn read_skeleton(sb: &[u8]) -> SkeletonRead {
    decode(sb).unwrap_or(SkeletonRead::Malformed)
}

/// `None` stands for `Malformed`.
fn decode(sb: &[u8]) -> Option<SkeletonRead> {
    if sb.len() > SKELETON_BYTES_MAX {
        return None;
    }
    let mut r = Reader(sb);
    let uid = Decode::get(&mut r)?;
    let count = u64::get(&mut r)?;
    if count > N_MAX {
        return None;
    }
    let mut items = Vec::new();
    let mut translation = false;
    for _ in 0..count {
        // After ST the reading goes on: what follows may be malformed.
        match get_item(&mut r)? {
            Item::Of(item) => items.push(item),
            Item::Translation => translation = true,
        }
    }
    r.end()?;
    Some(if translation {
        SkeletonRead::Translation
    } else {
        SkeletonRead::Decoded(Skeleton { uid, items })
    })
}

/// SItem of A1-r5 as it is read.
enum Item {
    Of(SkeletonItem),
    /// ST; nothing of it is kept.
    Translation,
}

/// The next item; `None` if its frame, or the body of SQ or ST, is wrong.
fn get_item(r: &mut Reader<'_>) -> Option<Item> {
    let tag = u64::get(r)?;
    let pid = Decode::get(r)?;
    let body = r.bytes()?;
    let mut fields = Reader(body);
    match tag {
        SQ => {
            let ev = Decode::get(&mut fields)?;
            let off = Decode::get(&mut fields)?;
            let len = Decode::get(&mut fields)?;
            let preq = Decode::get(&mut fields)?;
            fields.end()?;
            let quote = QuoteItem {
                pid,
                ev,
                off,
                len,
                preq,
            };
            Some(Item::Of(SkeletonItem::Quote(quote)))
        }
        ST => {
            // qref, the number of the quote to translate.
            u64::get(&mut fields)?;
            fields.end()?;
            Some(Item::Translation)
        }
        _ => {
            let body = body.to_vec();
            Some(Item::Of(SkeletonItem::Unknown { pid, tag, body }))
        }
    }
}
