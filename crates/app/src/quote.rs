// SPDX-License-Identifier: MPL-2.0
//! The commands `quote` and `share` (docs/specs/quote-path.md «Цитата»).

use idris_codec::{write_request, write_skeleton};
use idris_core::{Digest, EvId, FacId, Lang, ObjId, PropId, Time, UnitId};
use idris_evidence_core::{Anchor, PageRequest, PolicyDecision, QuoteItem, Skeleton, SkeletonItem};
use idris_signer::{Refusal, Signed, ensure_key, prepare, sign};
use idris_storage::{
    Display, Error, NewUnit, Part, Passage, RequestRecords, Requested, StoredUnit, Transition,
};
use idris_verifier::{Content, Context, Expected, ReleaseKey, Unit, verify};

use crate::anchors::labels;
use crate::source::source_of;
use crate::start::Core;
use crate::{Answer, Closed, Page, Quote, Reason, Unavailable};

/// `loc` of the requests, the language of the interface: `rus` (docs/specs/codec.md).
const RUSSIAN: Lang = Lang(0x72_75_73);

/// How many units one command signs at most.
const RELEASES: u8 = 2;

/// One command of the user for a quote, and where it has come to. Between its steps the
/// database is free, and other threads may change Cur, the key or the texts.
pub(crate) struct Citing {
    place: Passage,
    /// Whether the quote may come without its page.
    fb: bool,
    /// How many units it has signed.
    releases: u8,
    /// Whether it has begun anew.
    anew: bool,
    pub(crate) step: Step,
}

/// What is to be done next.
pub(crate) enum Step {
    /// Make sure that there are the key and the request.
    Ask,
    /// Have the gate answer the request, and sign its answer.
    Release(Asked),
    /// Save the unit, which has a quote.
    Save(Asked, Signed),
    /// Display the saved unit, or this one, which is not saved.
    Show(Asked, Option<Signed>),
}

/// A stored request, the Entry of its place and the ObjId of its revision.
#[derive(Clone, Copy)]
pub(crate) struct Asked {
    pub(crate) rqid: Digest,
    pub(crate) ev: EvId,
    pub(crate) obj: ObjId,
}

/// Why a step has not come to its end.
enum Stop {
    /// There is no unit that may be shown now, but another release may give one.
    Release,
    /// The request is not stored any more: the cleanup or a new key has deleted it. Its number
    /// is not used again: with another key it would stand for another ReqAPI.
    Anew,
    Unavailable(Unavailable),
}

impl From<Unavailable> for Stop {
    fn from(why: Unavailable) -> Stop {
        Stop::Unavailable(why)
    }
}

/// In a display: if Cur has ended, the gate is asked again, and that is then its answer.
impl From<Error> for Stop {
    fn from(e: Error) -> Stop {
        match e {
            Error::NotFresh => Stop::Release,
            e => Stop::Unavailable(e.into()),
        }
    }
}

impl From<Refusal> for Stop {
    fn from(refusal: Refusal) -> Stop {
        match refusal {
            Refusal::NoRequest | Refusal::KeyChanged => Stop::Anew,
            refusal => Stop::Unavailable(refusal.into()),
        }
    }
}

impl From<idris_verifier::Refusal> for Stop {
    fn from(refusal: idris_verifier::Refusal) -> Stop {
        use idris_verifier::Refusal::{Context, Format, Key, Policy, Request, Signature, Time};
        match refusal {
            Policy => Stop::Release,
            Time => Stop::Unavailable(Unavailable::Closed(Closed::Clock)),
            // The database is damaged. To release the unit anew would hide that.
            Signature | Format | Key | Context | Request => Stop::Unavailable(Unavailable::Failed),
        }
    }
}

impl Citing {
    pub(crate) fn new(place: Passage, fb: bool) -> Citing {
        Citing {
            place,
            fb,
            releases: 0,
            anew: false,
            step: Step::Ask,
        }
    }

    /// Do the next step. `None` after the answer, which is the only one.
    pub(crate) fn go(mut self, core: &Core, send: &mut impl FnMut(Answer)) -> Option<Citing> {
        let next = match self.step {
            // A new place too is displayed first: that it has no unit asks for the release.
            Step::Ask => core
                .ask(self.place, self.fb)
                .map(|asked| Step::Show(asked, None))
                .map_err(Stop::from),
            Step::Release(asked) => core.release(&asked, self.place.len, self.fb).map(|signed| {
                self.releases = self.releases.saturating_add(1);
                if signed.has_quote {
                    Step::Save(asked, signed)
                } else {
                    // M has the text, and there is nothing to show of it.
                    Step::Show(asked, Some(signed))
                }
            }),
            Step::Save(asked, signed) => core
                .save(asked.rqid, signed)
                .map(|unsaved| Step::Show(asked, unsaved)),
            Step::Show(asked, unsaved) => match core.show(asked.rqid, unsaved, send) {
                Ok(()) => return None,
                Err(Stop::Release) if self.releases < RELEASES => Ok(Step::Release(asked)),
                Err(stop) => Err(stop),
            },
        };
        self.step = match next {
            Ok(step) => step,
            Err(Stop::Anew) if !self.anew => {
                self.anew = true;
                Step::Ask
            }
            Err(stop) => {
                send(Answer::Unavailable(match stop {
                    Stop::Unavailable(why) => why,
                    Stop::Release | Stop::Anew => Unavailable::Failed,
                }));
                return None;
            }
        };
        Some(self)
    }
}

impl Core {
    /// See [`crate::App::quote`].
    pub(crate) fn quote(&self, place: Passage, fb: bool, mut send: impl FnMut(Answer)) {
        let mut next = Some(Citing::new(place, fb));
        while let Some(citing) = next {
            next = citing.go(self, &mut send);
        }
    }

    /// See [`crate::App::share`].
    pub(crate) fn share(&self, place: Passage, fb: bool, mut send: impl FnMut(Answer)) {
        self.quote(place, fb, |answer| {
            send(match answer {
                Answer::Quote { quote, .. } => Answer::Shared(with_source(&quote)),
                refusal => refusal,
            });
        });
    }

    fn ask(&self, place: Passage, fb: bool) -> Result<Asked, Unavailable> {
        self.opened()?;
        ensure_key(self.database()?, &*self.keys, &self.clock)?;
        let mut rqid = Digest([0; 32]);
        getrandom::fill(&mut rqid.0).map_err(|_| Unavailable::Failed)?;
        let asked = self
            .store()?
            .request(&self.clock, &place, fb, RUSSIAN, rqid)?;
        match asked {
            Requested::Stored { rqid, ev, obj } => Ok(Asked { rqid, ev, obj }),
            Requested::Missing => Err(Unavailable::Missing),
            Requested::BadPlace => Err(Unavailable::Place),
            Requested::Refused(outcome) => Err(outcome.into()),
        }
    }

    /// The signed answer of the gate about the whole place, `len` scalars, with its page.
    fn release(&self, asked: &Asked, len: u64, fb: bool) -> Result<Signed, Stop> {
        let quote = SkeletonItem::Quote(QuoteItem {
            pid: PropId(0),
            ev: asked.ev,
            off: 0,
            len,
            preq: Some(PageRequest {
                // The FacId of the PDF is the same number as the ObjId of the revision.
                fac: FacId(asked.obj.0),
                fallback: fb,
            }),
        });
        let (uid, items) = (UnitId(0), vec![quote]);
        let skeleton = write_skeleton(&Skeleton { uid, items }).ok_or(Unavailable::Failed)?;
        let store = self.database()?;
        let release = || {
            let prepared = prepare(store, &self.clock, asked.rqid, &skeleton)?;
            sign(store, &*self.keys, &self.clock, prepared)
        };
        match release() {
            Err(Refusal::Changed) => Ok(release()?),
            released => Ok(released?),
        }
    }

    /// Save `signed` for the request `rqid`. It comes back if it could not be saved: then the
    /// display checks it as it is.
    fn save(&self, rqid: Digest, signed: Signed) -> Result<Option<Signed>, Stop> {
        let unit = NewUnit {
            su: &signed.su,
            signature: &signed.signature,
            manifest: &signed.manifest.bytes,
        };
        let saved = self.store()?.save_unit(&self.clock, rqid, &unit);
        match saved {
            Ok(Some(PolicyDecision::Allow)) => Ok(None),
            Ok(Some(_)) | Err(Error::NotFresh | Error::ClockBehindWatermark) => Ok(Some(signed)),
            Ok(None) => Err(Stop::Anew),
            Err(e) => Err(e.into()),
        }
    }

    /// Display what V4 gives of the unit of the request `rqid`: the saved one, unless there is
    /// an `unsaved` one.
    fn show(
        &self,
        rqid: Digest,
        unsaved: Option<Signed>,
        send: &mut impl FnMut(Answer),
    ) -> Result<(), Stop> {
        self.display(
            |tr| {
                let records = tr.request_records(rqid)?.ok_or(Stop::Anew)?;
                let unit = match unsaved {
                    Some(signed) => StoredUnit {
                        address: idris_codec::object_address(&signed.su),
                        su: signed.su,
                        signature: signed.signature,
                    },
                    None => tr.stored_unit(rqid)?.ok_or(Stop::Release)?,
                };
                checked(tr, rqid, &records, &unit)
            },
            |answer, until| {
                send(match answer {
                    Ok(quote) => Answer::Quote { quote, until },
                    Err(reason) => Answer::Withheld(reason),
                });
            },
        )
    }
}

/// What may be displayed of `unit` at the moment of `tr`, by V4 and the request `rqid`.
fn checked(
    tr: &Transition<'_>,
    rqid: Digest,
    records: &RequestRecords,
    unit: &StoredUnit,
) -> Result<Display<Result<Quote, Reason>>, Stop> {
    // A request is not stored without a key and Cur.
    let key = tr.current_release_key()?.ok_or(Unavailable::Failed)?;
    let cur = tr.policy()?.ok_or(Unavailable::Failed)?;
    let request = records.quote_request(rqid, &key);
    let expected = Expected {
        context: Context {
            subj: request.c.subj.0,
            ter: request.c.ter.0,
            pur: request.c.pur.0,
            loc: request.c.loc.0,
            sel: request.c.sel.map(|rev| rev.0.0),
        },
        rqid: rqid.0,
        dreq: write_request(&request).address.0,
        ppid: cur.pid.0.0,
    };
    let trusted = ReleaseKey::from_bytes(&key.public).ok_or(Unavailable::Failed)?;
    let items = match verify(&unit.su, &unit.signature, &trusted, &expected, tr.time().0)? {
        Unit::Released(items) => items,
        Unit::Withheld(reason) => {
            let content = Err(Reason::Unit(reason));
            return Ok(Display::Refusal {
                content,
                whole: true,
            });
        }
    };
    match items.first().map(|item| &item.content) {
        Some(Content::Quote(quote)) => {
            let place = records.request.place;
            Ok(Display::Source {
                rev: place.rev,
                part: Part::Quote {
                    rqid,
                    unit: unit.address,
                },
                // The gate has counted in it the revocations of the Entry and of the Anchors.
                limit: Some(Time(quote.vu)),
                content: Ok(Quote {
                    place,
                    text: quote.text.to_owned(),
                    source: source_of(tr, place.rev)?,
                    pages: pages_of(&quote.page, &records.anchors),
                }),
            })
        }
        Some(Content::Expired) => Err(Stop::Release),
        Some(Content::Withheld(reason)) => Ok(Display::Refusal {
            content: Err(Reason::Quote(*reason)),
            whole: false,
        }),
        // The core asks for one quote in each unit.
        Some(Content::Unsupported { .. }) | None => Err(Unavailable::Failed.into()),
    }
}

/// The text of `quote`, an empty line, the source and, if its pages have printed numbers, a line
/// with these in the order of the text.
fn with_source(quote: &Quote) -> String {
    let labels = quote.pages.iter().flat_map(|page| &page.labels);
    let labels: Vec<&str> = labels.map(String::as_str).collect();
    let mut shared = format!("{}\n\n{}", quote.text, quote.source);
    if !labels.is_empty() {
        shared.push_str("\nص ");
        shared.push_str(&labels.join("، "));
    }
    shared
}

/// The pages that the gate has confirmed, with the labels of those of `anchors` that it used.
fn pages_of(page: &idris_verifier::Page, anchors: &[Anchor]) -> Vec<Page> {
    let idris_verifier::Page::Verified {
        pages,
        anchors: used,
        ..
    } = page
    else {
        return Vec::new();
    };
    let mut anchors: Vec<&Anchor> = anchors.iter().collect();
    anchors.retain(|anchor| used.contains(&anchor.aid.0.0));
    anchors.sort_by_key(|anchor| anchor.off);
    let named = |page| labels(anchors.iter().copied().filter(move |a| a.page == page));
    let pages = pages.iter().map(|page| idris_core::PageIdx(*page));
    pages
        .map(|page| Page {
            page,
            labels: named(page),
        })
        .collect()
}
