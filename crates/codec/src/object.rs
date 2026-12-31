// SPDX-License-Identifier: MPL-2.0
//! The objects: a label, the number of the scheme, a value; and their addresses.

use idris_core::{Digest, ObjId, OriginId, RevId};
use idris_evidence_core::{
    Anchor, Entry, Manifest, PageState, Policy, QuoteOut, ReleaseItem, ReleaseUnit,
};
use sha2::{Digest as _, Sha256};

use crate::SCHEMA;
use crate::kinds::{Decode, Encode, Reader, put_bytes, put_set};
use crate::origin::Origin;
use crate::release::{Inputs, QuoteRequest, SignedUnit};
use crate::types::Addressed;

const MANIFEST: &str = "idris:e0:manifest";
const SKELETON: &str = "idris:e0:skeleton";
const UNIT: &str = "idris:e0:unit";
// The three labels that docs/specs/codec.md adds to those of CODEC.
const ORIGIN: &str = "idris:e0:origin";
const CONTENT: &str = "idris:e0:content";
const TEXT_REVISION: &str = "idris:e0:text-revision";
// The label that docs/specs/signer.md adds, and the three of CODEC whose types it gives.
const RELEASE_KEY: &str = "idris:e0:release-key";
const REQUEST: &str = "idris:e0:request";
const SIGNED_UNIT: &str = "idris:e0:signed-unit";
const INPUT_X: &str = "idris:e0:input-X";
// The inputs of the gate that CODEC describes itself.
const PAYLOAD: &str = "idris:e0:tpayload";
const INPUT_O: &str = "idris:e0:input-O";
const INPUT_H: &str = "idris:e0:input-H";
const INPUT_RV: &str = "idris:e0:input-Rv";

/// The bytes `obj(m, v)` and their address `digest(m, v)`, which is their SHA-256.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Object {
    pub bytes: Vec<u8>,
    pub address: Digest,
}

/// The address of the object whose bytes are `b`: their SHA-256. That they are an object is not
/// checked.
#[must_use]
pub fn object_address(b: &[u8]) -> Digest {
    Digest(Sha256::digest(b).into())
}

/// The bytes of an object before its value.
fn head(label: &str) -> Vec<u8> {
    let mut out = Vec::new();
    put_bytes(label.as_bytes(), &mut out);
    SCHEMA.put(&mut out);
    out
}

/// The object whose bytes are complete.
fn seal(bytes: Vec<u8>) -> Object {
    let address = object_address(&bytes);
    Object { bytes, address }
}

fn write(label: &str, x: &impl Encode) -> Object {
    let mut out = head(label);
    x.put(&mut out);
    seal(out)
}

/// What `get` takes from the object `b` with this label and this scheme; `None` too
/// when `get` leaves a part of `b`.
fn read<'a, T>(
    label: &str,
    b: &'a [u8],
    get: impl FnOnce(&mut Reader<'a>) -> Option<T>,
) -> Option<T> {
    let mut r = Reader(b);
    if r.bytes()? != label.as_bytes() || u64::get(&mut r)? != SCHEMA {
        return None;
    }
    let x = get(&mut r)?;
    r.end()?;
    Some(x)
}

fn write_addressed<T: Addressed>(x: &T) -> Object {
    let mut out = head(T::LABEL);
    x.put_rest(&mut out);
    seal(out)
}

fn read_addressed<T: Addressed>(b: &[u8]) -> Option<T> {
    read(T::LABEL, b, |r| T::get_rest(object_address(b), r))
}

/// The object of `pi` without its `pid`, which is not read; the address is the `pid`
/// that `pi` should have.
#[must_use]
pub fn write_policy(pi: &Policy) -> Object {
    write_addressed(pi)
}

/// The object of `e` without its `id`, which is not read; the address is the `id`
/// that `e` should have.
#[must_use]
pub fn write_entry(e: &Entry) -> Object {
    write_addressed(e)
}

/// The object of `a` without its `aid`, which is not read; the address is the `aid`
/// that `a` should have.
#[must_use]
pub fn write_anchor(a: &Anchor) -> Object {
    write_addressed(a)
}

/// The policy whose object is `b`, with the address of `b` as its `pid`; `None` if `b`
/// is not the object of a policy. Whether it is the address looked for, the caller
/// checks.
#[must_use]
pub fn read_policy(b: &[u8]) -> Option<Policy> {
    read_addressed(b)
}

/// The entry whose object is `b`, with the address of `b` as its `id`; otherwise as
/// [`read_policy`].
#[must_use]
pub fn read_entry(b: &[u8]) -> Option<Entry> {
    read_addressed(b)
}

/// The Anchor whose object is `b`, with the address of `b` as its `aid`; otherwise as
/// [`read_policy`].
#[must_use]
pub fn read_anchor(b: &[u8]) -> Option<Anchor> {
    read_addressed(b)
}

/// The object of `x`; the address is its [`OriginId`].
#[must_use]
pub fn write_origin(x: &Origin) -> Object {
    write(ORIGIN, x)
}

/// The origin whose object is `b`, and its address; `None` if `b` is not the object of
/// an origin.
#[must_use]
pub fn read_origin(b: &[u8]) -> Option<(Origin, OriginId)> {
    Some((read(ORIGIN, b, Origin::get)?, OriginId(object_address(b))))
}

/// The object of the manifest `m`; the address is `kid(M)`. `None` when `m.schema` is
/// not [`SCHEMA`], or the entries or the Anchors do not ascend strictly by their
/// encodings, that is by address, and with one address by the fields after it.
///
/// The number of the scheme is checked here because the gate does not look at it, and
/// `kid` goes under the signature.
///
/// The addresses inside `m` are written as they stand. That each is the address of its
/// entry or Anchor is for the caller: what [`read_entry`] and [`read_anchor`] give has
/// the right one.
#[must_use]
pub fn write_manifest(m: &Manifest) -> Option<Object> {
    if m.schema != SCHEMA {
        return None;
    }
    let mut out = head(MANIFEST);
    m.schema.put(&mut out);
    put_set(&m.entries, &mut out)?;
    put_set(&m.anchors, &mut out)?;
    Some(seal(out))
}

/// The object of any bytes `sb` in the place of a skeleton, readable or not; the
/// address is `dsk`.
#[must_use]
pub fn skeleton_object(sb: &[u8]) -> Object {
    let mut out = head(SKELETON);
    put_bytes(sb, &mut out);
    seal(out)
}

/// The bytes `sb` whose [`skeleton_object`] is `b`, and `dsk`, the address of `b`;
/// `None` if there are none. `sb` itself is for [`read_skeleton`](crate::read_skeleton).
#[must_use]
pub fn read_skeleton_object(b: &[u8]) -> Option<(&[u8], Digest)> {
    Some((read(SKELETON, b, Reader::bytes)?, object_address(b)))
}

/// The object of the unit `u`; the address is the digest of the unit. `None` when the
/// Anchors of a verified page do not ascend strictly; the gate gives no such unit.
/// Nothing else in `u` is checked.
#[must_use]
pub fn write_unit(u: &ReleaseUnit) -> Option<Object> {
    all_anchors_ascend(u).then(|| write(UNIT, u))
}

/// The object of `x`, the bytes that the release key signs. `None` as in [`write_unit`].
///
/// The fields of `x` are not compared with each other: that `rqid`, `c`, the moment, the
/// policy and the manifest are the same in the request, in `meta` and in the unit is for
/// the caller.
#[must_use]
pub fn write_signed_unit(x: &SignedUnit) -> Option<Object> {
    all_anchors_ascend(&x.unit).then(|| write(SIGNED_UNIT, x))
}

/// The object of `x`; the address is `dreq`.
#[must_use]
pub fn write_request(x: &QuoteRequest) -> Object {
    write(REQUEST, x)
}

/// The key_id of the public key `key`, the 32 bytes of RFC 8032. That they are a point of
/// the curve is not checked.
#[must_use]
pub fn release_key_id(key: &[u8; 32]) -> Digest {
    let mut out = head(RELEASE_KEY);
    put_bytes(key, &mut out);
    object_address(&out)
}

impl Inputs {
    /// Those of a unit without translations: every list is empty, and there are no
    /// reports.
    #[must_use]
    pub fn none() -> Self {
        // An empty list is only its length, and an absent value only its number: the type
        // inside does not matter.
        const EMPTY: u64 = 0;
        const ABSENT: Option<u64> = None;
        Inputs {
            dpay: write(PAYLOAD, &EMPTY).address,
            d_o: write(INPUT_O, &(SCHEMA, EMPTY)).address,
            d_h: write(INPUT_H, &(SCHEMA, EMPTY)).address,
            d_rv: write(INPUT_RV, &(SCHEMA, ABSENT)).address,
            d_x: write(INPUT_X, &(SCHEMA, EMPTY)).address,
        }
    }
}

fn all_anchors_ascend(u: &ReleaseUnit) -> bool {
    match u {
        ReleaseUnit::Released { items, .. } => items.iter().all(anchors_ascend),
        ReleaseUnit::Withheld(_) => true,
    }
}

/// The order of addresses is that of their encodings (law C5 of CODEC).
fn anchors_ascend(item: &ReleaseItem) -> bool {
    match item {
        ReleaseItem::Quote {
            decision:
                Ok(QuoteOut {
                    page: PageState::Verified { anchors, .. },
                    ..
                }),
            ..
        } => anchors.is_sorted_by(|x, y| x < y),
        _ => true,
    }
}

/// The address of the file `b`: the FacId and the ObjId of a facsimile, the digest of a
/// book package from the bytes of its manifest. It is not the SHA-256 of `b`: the label
/// and the number of the scheme stand before it. Without them a file with the bytes of
/// the object of an external identifier, the label `idris:e0:ext-id` of CODEC, would have
/// the address of that identifier, which can be an ObjId too.
#[must_use]
pub fn content_address(b: &[u8]) -> Digest {
    address_ending_with(b, head(CONTENT))
}

/// The RevId of the text `text` taken from the file whose [`content_address`] is `obj`.
/// The same text from two files is two revisions, each with its own rights, and one
/// revision never has two `obj`. That the text was taken from this file is not checked.
#[must_use]
pub fn text_revision_address(obj: ObjId, text: &str) -> RevId {
    let mut start = head(TEXT_REVISION);
    obj.put(&mut start);
    RevId(address_ending_with(text.as_bytes(), start))
}

/// The address of the object that is `start` and then `b` as `Bytes`, or as `Text` when
/// `b` is UTF-8. The object itself is not made: `b` may be a whole facsimile.
fn address_ending_with(b: &[u8], mut start: Vec<u8>) -> Digest {
    (b.len() as u64).put(&mut start);
    Digest(
        Sha256::new_with_prefix(start)
            .chain_update(b)
            .finalize()
            .into(),
    )
}
