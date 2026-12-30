// SPDX-License-Identifier: Apache-2.0
//! The reading of a signed unit, check 2 of V4: the tables of CODEC, "Реестр типов" and
//! "Номера конструкторов", and SU of docs/specs/signer.md.
//!
//! Every function takes a value from the front of what is left; `None` if what is left
//! does not begin with one.

use crate::{Content, Context, Digest, Item, Page, Quote, QuoteReason, SCHEMA, Unit, UnitReason};

const LABEL: &str = "idris:e0:signed-unit";

/// The fields of SU that the later checks need.
#[derive(PartialEq, Debug)]
pub(crate) struct SignedUnit<'a> {
    pub meta: Meta,
    /// Its terms are not looked at: no item is `Expired`.
    pub unit: Unit<'a>,
    pub dreq: Digest,
    pub key_id: Digest,
}

#[derive(PartialEq, Debug)]
pub(crate) struct Meta {
    pub ns: u64,
    pub schema: u64,
    pub rqid: Digest,
    pub c: Context,
    pub t_s: u64,
    pub ppid: Digest,
    pub kid: Digest,
}

/// The signed unit whose object is the whole of `su`. `None` if there is none, and also if
/// it has a translation, if the header does not repeat `meta`, if a quote does not repeat
/// its item and the header, or if a decision is not one of its kind.
///
/// The other digests of SU are read over: V4 does not have the inputs of the gate that they
/// are of, and only a new computation of the decision can compare them (V2 of A1-r5).
pub(crate) fn signed_unit(su: &[u8]) -> Option<SignedUnit<'_>> {
    let mut r = Reader(su);
    if r.bytes()? != LABEL.as_bytes() || r.u64()? != SCHEMA {
        return None;
    }
    let meta = r.meta()?;
    let unit = r.unit(&meta)?;
    let _dsk = r.digest()?;
    let _dpay = r.digest()?;
    let dreq = r.digest()?;
    let _d_o = r.digest()?;
    let _d_h = r.digest()?;
    let _d_rv = r.digest()?;
    let _d_x = r.digest()?;
    let key_id = r.digest()?;
    r.0.is_empty().then_some(SignedUnit {
        meta,
        unit,
        dreq,
        key_id,
    })
}

/// The bytes not read yet.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    // ---------- The kinds ----------

    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (first, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*first)
    }

    fn byte(&mut self) -> Option<u8> {
        self.array().map(|[b]| b)
    }

    fn u64(&mut self) -> Option<u64> {
        self.array().map(u64::from_be_bytes)
    }

    fn digest(&mut self) -> Option<Digest> {
        self.array()
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let length = usize::try_from(self.u64()?).ok()?;
        let (first, rest) = self.0.split_at_checked(length)?;
        self.0 = rest;
        Some(first)
    }

    /// The number of elements is only declared, so no memory is reserved for it. Every
    /// element takes at least a byte: the loop ends when the input does.
    fn list<T>(&mut self, mut element: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let mut out = Vec::new();
        for _ in 0..self.u64()? {
            out.push(element(self)?);
        }
        Some(out)
    }

    // ---------- The records ----------

    fn meta(&mut self) -> Option<Meta> {
        Some(Meta {
            ns: self.u64()?,
            schema: self.u64()?,
            rqid: self.digest()?,
            c: self.context()?,
            t_s: self.u64()?,
            ppid: self.digest()?,
            kid: self.digest()?,
        })
    }

    fn context(&mut self) -> Option<Context> {
        Some(Context {
            subj: self.u64()?,
            ter: self.u64()?,
            pur: self.u64()?,
            loc: self.u64()?,
            sel: match self.byte()? {
                0 => None,
                1 => Some(self.digest()?),
                _ => return None,
            },
        })
    }

    fn unit(&mut self, meta: &Meta) -> Option<Unit<'a>> {
        match self.byte()? {
            0 => {
                self.header(meta)?;
                Some(Unit::Released(self.list(|r| r.item(meta))?))
            }
            1 => Some(Unit::Withheld(unit_reason(self.byte()?)?)),
            _ => None,
        }
    }

    /// Only one that repeats `meta`.
    fn header(&mut self, meta: &Meta) -> Option<()> {
        let _uid = self.u64()?;
        let repeats = self.digest()? == meta.kid
            && self.digest()? == meta.ppid
            && self.context()? == meta.c
            && self.u64()? == meta.t_s;
        repeats.then_some(())
    }

    fn item(&mut self, meta: &Meta) -> Option<Item<'a>> {
        let pid = self.u64()?;
        let content = match self.byte()? {
            // KQ: DQ or DW
            0 => match self.byte()? {
                0 => Content::Quote(self.quote(pid, meta)?),
                2 => Content::Withheld(quote_reason(self.byte()?)?),
                _ => return None,
            },
            // KX: DW(unsupported_type). The tags 0 and 1 are those of a quote and of a
            // translation.
            2 => {
                let tag = self.u64()?;
                if tag <= 1 || self.array()? != [2, 15] {
                    return None;
                }
                Content::Unsupported { tag }
            }
            // KT, a translation, or no kind at all
            _ => return None,
        };
        Some(Item { pid, content })
    }

    /// Only one that repeats the `pid` of its item, and `kid` and `ppid` of `meta`.
    fn quote(&mut self, pid: u64, meta: &Meta) -> Option<Quote<'a>> {
        if self.u64()? != pid {
            return None;
        }
        let text = str::from_utf8(self.bytes()?).ok()?;
        let ev = self.digest()?;
        let off = self.u64()?;
        let len = self.u64()?;
        let rev = self.digest()?;
        let obj = self.digest()?;
        let orig = self.digest()?;
        let aoff = self.u64()?;
        if self.digest()? != meta.kid || self.digest()? != meta.ppid {
            return None;
        }
        Some(Quote {
            text,
            ev,
            off,
            len,
            rev,
            obj,
            orig,
            aoff,
            page: self.page()?,
            vu: self.u64()?,
        })
    }

    fn page(&mut self) -> Option<Page> {
        match self.byte()? {
            0 => Some(Page::NoClaim),
            1 => {
                let fac = self.digest()?;
                let pages = self.list(Self::u64)?;
                // A set: its elements ascend strictly.
                let anchors = self.list(Self::digest)?;
                anchors
                    .is_sorted_by(|x, y| x < y)
                    .then_some(Page::Verified {
                        fac,
                        pages,
                        anchors,
                    })
            }
            2 => Some(Page::TextOnly {
                fac: self.digest()?,
            }),
            _ => None,
        }
    }
}

// ---------- The numbers of Reason, each in its own place ----------

fn unit_reason(number: u8) -> Option<UnitReason> {
    Some(match number {
        0 => UnitReason::MalformedUnit,
        1 => UnitReason::InvalidSnapshot,
        2 => UnitReason::InvalidPolicy,
        3 => UnitReason::StalePolicy,
        4 => UnitReason::InvalidContext,
        5 => UnitReason::InvalidUnit,
        _ => return None,
    })
}

fn quote_reason(number: u8) -> Option<QuoteReason> {
    Some(match number {
        6 => QuoteReason::MissingEntry,
        7 => QuoteReason::EvidenceRevoked,
        8 => QuoteReason::BadSpan,
        9 => QuoteReason::UnverifiedBoundary,
        10 => QuoteReason::ContextMismatch,
        11 => QuoteReason::PermissionDenied,
        12 => QuoteReason::PermissionUnknown,
        13 => QuoteReason::PermissionRevoked,
        14 => QuoteReason::UnverifiedPage,
        _ => return None,
    })
}
