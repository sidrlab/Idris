// SPDX-License-Identifier: MPL-2.0
//! The command `page` (docs/specs/quote-path.md «Страница»).

use idris_core::{FacId, PageIdx, RevId, Time};
use idris_storage::{Display, Part, Transition};

use crate::anchors::{in_force, page_of};
use crate::start::Core;
use crate::{Answer, Page, Picture, Unavailable};

impl Core {
    /// See [`crate::App::page`].
    pub(crate) fn page(&self, rev: RevId, page: PageIdx, width: u32, mut send: impl FnMut(Answer)) {
        if let Err(why) = self.draw(rev, page, width, &mut send) {
            send(Answer::Unavailable(why));
        }
    }

    fn draw(
        &self,
        rev: RevId,
        page: PageIdx,
        width: u32,
        send: &mut impl FnMut(Answer),
    ) -> Result<(), Unavailable> {
        self.opened()?;
        let (fac, pdf) = self.pdf_with(rev, page)?;
        // The pdf process counts the pages from 1.
        let number = u32::try_from(page.0).ok().and_then(|n| n.checked_add(1));
        let number = number.ok_or(Unavailable::Pdf)?;
        // The database is free meanwhile.
        let raster = (self.render)(&pdf, number, width).map_err(|_| Unavailable::Pdf)?;
        self.display(
            |tr| {
                let found = find(tr, rev, fac, page)?;
                Ok(Display::Source {
                    rev,
                    part: Part::Page(page.0),
                    limit: found.limit,
                    content: Picture {
                        raster,
                        page: found.page,
                        previous: found.previous,
                        next: found.next,
                    },
                })
            },
            |picture, until| send(Answer::Page { picture, until }),
        )
    }

    /// The PDF of the text `rev`, if its page `page` can be shown.
    fn pdf_with(&self, rev: RevId, page: PageIdx) -> Result<(FacId, Vec<u8>), Unavailable> {
        let mut store = self.store()?;
        let revision = store.text_revision(rev)?.ok_or(Unavailable::Missing)?;
        let fac = FacId(revision.obj.0);
        find(&store.begin(&self.clock)?, rev, fac, page)?;
        // A text is never stored without its PDF.
        let pdf = store.facsimile_revision(fac)?.ok_or(Unavailable::Failed)?;
        Ok((fac, pdf))
    }
}

/// A page by its Anchors in force.
struct Found {
    page: Page,
    /// The nearest pages with Anchors in force too.
    previous: Option<PageIdx>,
    next: Option<PageIdx>,
    /// When the first Anchor of `page` is revoked.
    limit: Option<Time>,
}

fn find(tr: &Transition<'_>, rev: RevId, fac: FacId, page: PageIdx) -> Result<Found, Unavailable> {
    let anchors = in_force(tr, rev, fac)?;
    let of_it = anchors.iter().filter(|held| held.anchor.page == page);
    let (named, limit) = page_of(of_it).ok_or(Unavailable::NoPage)?;
    let pages = || anchors.iter().map(|held| held.anchor.page);
    Ok(Found {
        page: named,
        previous: pages().filter(|other| *other < page).max(),
        next: pages().filter(|other| *other > page).min(),
        limit,
    })
}
