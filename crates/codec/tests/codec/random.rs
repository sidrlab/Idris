// SPDX-License-Identifier: MPL-2.0
//! Values of every type that is read, drawn from a fixed seed: numbers near both ends
//! of u64, scalars of every width of UTF-8, short lists, every constructor.

use idris_codec::{Origin, OriginKind, OriginMethod};
use idris_core::*;
use idris_evidence_core::*;

/// SplitMix64.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn one<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())]
    }

    fn number(&mut self) -> u64 {
        match self.below(4) {
            0 => self.next() % 4,
            1 => u64::MAX - self.next() % 4,
            2 => self.next() % 0x1_0000,
            _ => self.next(),
        }
    }

    fn digest(&mut self) -> Digest {
        Digest(std::array::from_fn(|_| self.next() as u8))
    }

    fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.below(4)).map(|_| one(self)).collect()
    }

    fn option<T>(&mut self, one: impl FnOnce(&mut Self) -> T) -> Option<T> {
        (self.below(2) == 1).then(|| one(self))
    }

    fn pattern<T>(&mut self, one: impl FnMut(&mut Self) -> T) -> Pat<T> {
        match self.below(3) {
            0 => Pat::Any,
            _ => Pat::OneOf(self.list(one)),
        }
    }

    fn text(&mut self) -> Vec<char> {
        let widths = [0x80, 0x800, 0x1_0000, 0x11_0000];
        let mut text = Vec::new();
        for _ in 0..self.below(6) {
            let limit = self.one(&widths);
            // A surrogate is no scalar.
            text.extend(char::from_u32(self.below(limit) as u32));
        }
        text
    }

    pub fn entry(&mut self) -> Entry {
        Entry {
            id: EvId(self.digest()),
            rev: RevId(self.digest()),
            rlen: self.option(Self::number),
            obj: ObjId(self.digest()),
            base: self.number(),
            txt: self.text(),
            cl: self.text(),
            cr: self.text(),
            att: self.list(Self::number),
            orig: OriginId(self.digest()),
        }
    }

    pub fn anchor(&mut self) -> Anchor {
        use AnchorStatus::*;
        Anchor {
            aid: AnchorId(self.digest()),
            rev: RevId(self.digest()),
            off: self.number(),
            len: self.number(),
            fac: FacId(self.digest()),
            page: PageIdx(self.number()),
            label: self.text(),
            st: self.one(&[Verified, Candidate, Unavailable]),
            basis: AnchorBasis {
                method: self.number(),
                reviewer: self.option(|r| ReviewerId(r.number())),
                prov: OriginId(self.digest()),
            },
        }
    }

    fn rule(&mut self) -> Rule {
        Rule {
            rid: RuleId(self.number()),
            eff: self.one(&[Effect::Allow, Effect::Deny]),
            subj: self.pattern(|r| SubjId(r.number())),
            obj: self.pattern(|r| RevId(r.digest())),
            ter: self.pattern(|r| TerrId(r.number())),
            pur: self.pattern(|r| PurpId(r.number())),
            op: Op::from_code(self.below(16) as u8).unwrap(),
            prv: self.pattern(|r| ProvId(r.number())),
            basis: BasisId(self.number()),
            from: Time(self.number()),
            until: Time(self.number()),
        }
    }

    fn auth(&mut self) -> AuthEntry {
        AuthEntry {
            reviewer: ReviewerId(self.number()),
            key: KeyId(self.digest()),
            proto: ProtoId(self.digest()),
            tl: self.pattern(|r| Lang(r.number())),
            from: Time(self.number()),
            until: Time(self.number()),
            revoked: self.option(|r| Time(r.number())),
        }
    }

    pub fn policy(&mut self) -> Policy {
        Policy {
            pid: PolicyId(self.digest()),
            iss: Time(self.number()),
            delta: self.number(),
            rules: self.list(Self::rule),
            rvb: self.list(|r| (BasisId(r.number()), Time(r.number()))),
            rvo: self.list(|r| (RevId(r.digest()), Time(r.number()))),
            rve: self.list(|r| (EvId(r.digest()), Time(r.number()))),
            rva: self.list(|r| (AnchorId(r.digest()), Time(r.number()))),
            auth: self.list(Self::auth),
        }
    }

    pub fn origin(&mut self) -> Origin {
        use OriginKind::*;
        Origin {
            kind: self.one(&[TextRevision, FacsimileRevision, Anchor, Entry]),
            method: match self.option(Self::number) {
                None => OriginMethod::PackageImport,
                Some(run) => OriginMethod::Acquisition {
                    run,
                    core: self.text(),
                    t: Time(self.number()),
                },
            },
            source: self.digest(),
        }
    }

    fn item(&mut self) -> SkeletonItem {
        let pid = PropId(self.number());
        if self.below(3) == 0 {
            return SkeletonItem::Unknown {
                pid,
                // 0 and 1 are the tags of known kinds.
                tag: self.number().max(2),
                body: self.list(|r| r.next() as u8),
            };
        }
        SkeletonItem::Quote(QuoteItem {
            pid,
            ev: EvId(self.digest()),
            off: self.number(),
            len: self.number(),
            preq: self.option(|r| PageRequest {
                fac: FacId(r.digest()),
                fallback: r.below(2) == 1,
            }),
        })
    }

    pub fn skeleton(&mut self) -> Skeleton {
        Skeleton {
            uid: UnitId(self.number()),
            items: self.list(Self::item),
        }
    }
}
