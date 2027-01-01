// SPDX-License-Identifier: MPL-2.0
//! The command `search` (docs/specs/quote-path.md «Поиск», «Показ»).

use idris_core::{FacId, RevId};
use idris_package::attribution;
use idris_search::{Query, search};
use idris_storage::{Display, Part, Stretch};

use crate::anchors::{in_force, page_of};
use crate::start::Core;
use crate::{Answer, Fragment, Page, Portion, Unavailable};

/// How many fragments an answer has at most.
const PORTION: usize = 50;

/// Where a search goes on: in this text, after the fragments that the interface has seen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Next {
    pub rev: RevId,
    pub seen: usize,
}

impl Core {
    /// See [`crate::App::search`].
    pub(crate) fn search(&self, query: &str, next: Option<Next>, mut send: impl FnMut(Answer)) {
        let end = match self.begin_search(query, next) {
            Ok((query, revisions, seen)) => {
                for &rev in &revisions {
                    if let Err(why) = self.portion(&query, rev, seen, &mut send) {
                        send(Answer::Unavailable(why));
                    }
                }
                let revisions = revisions.len();
                Answer::SearchEnd { revisions }
            }
            Err(why) => Answer::Unavailable(why),
        };
        send(end);
    }

    /// What to search for, in which texts, and how many fragments of each to leave out.
    fn begin_search(
        &self,
        query: &str,
        next: Option<Next>,
    ) -> Result<(Query, Vec<RevId>, usize), Unavailable> {
        self.opened()?;
        let query = Query::new(query).map_err(|_| Unavailable::Query)?;
        Ok(match next {
            Some(Next { rev, seen }) => (query, vec![rev], seen),
            None => (query, self.store()?.text_revisions()?, 0),
        })
    }

    /// Display the fragments of `rev` that follow the first `seen`.
    fn portion(
        &self,
        query: &Query,
        rev: RevId,
        seen: usize,
        send: &mut impl FnMut(Answer),
    ) -> Result<(), Unavailable> {
        // The database is free while the text is looked through.
        let revision = self.store()?.text_revision(rev)?;
        let revision = revision.ok_or(Unavailable::Missing)?;
        let text: Vec<char> = revision.text.chars().collect();
        let found = search(&text, query);
        let total = found.len();
        let found: Vec<_> = found.iter().skip(seen).take(PORTION).collect();

        self.display(
            |tr| {
                let anchors = in_force(tr, rev, FacId(revision.obj.0))?;
                let manifest = tr.last_manifest(rev)?.ok_or(Unavailable::Failed)?;
                let source = attribution(&manifest).map_err(|_| Unavailable::Failed)?;
                let (mut fragments, mut limits) = (Vec::new(), Vec::new());
                for found in &found {
                    let first = found.occurrences.first();
                    let covering = |at| anchors.iter().filter(move |held| held.covers(at));
                    let page = first.and_then(|o| page_of(covering(o.place.start as u64)));
                    let (page, until) = page.unzip();
                    limits.extend(until.flatten());
                    fragments.push(fragment(&text, found, page));
                }
                let places = fragments.iter().map(|fragment| fragment.place).collect();
                Ok(Display::Source {
                    rev,
                    part: Part::Fragments(places),
                    limit: limits.into_iter().min(),
                    content: Portion {
                        rev,
                        source,
                        fragments,
                        total,
                    },
                })
            },
            |portion, until| send(Answer::Fragments { portion, until }),
        )
    }
}

fn fragment(text: &[char], found: &idris_search::Fragment, page: Option<Page>) -> Fragment {
    let (start, len) = (found.place.start, found.place.len());
    let within = |at: usize| at.saturating_sub(start);
    let occurrences = found.occurrences.iter().map(|o| &o.place);
    Fragment {
        place: Stretch {
            aoff: start as u64,
            len: len as u64,
        },
        text: text.iter().skip(start).take(len).collect(),
        occurrences: occurrences
            .map(|place| within(place.start)..within(place.end))
            .collect(),
        page,
    }
}
