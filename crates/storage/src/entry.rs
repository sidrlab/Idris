// SPDX-License-Identifier: MPL-2.0
//! An Entry: a place cut out of the text of its revision, with its context
//! (docs/specs/quote-path.md «Запрос и Entry»). Only [`cut`] makes one, and a revision has
//! one text, so two Entries of it cannot disagree (K4, S5).

use idris_codec::{Object, read_entry, write_entry};
use idris_core::{Digest, EvId, ObjId, OriginId};
use idris_evidence_core::{Entry, Graphemes};
use idris_graphemes::Unicode18;
use rusqlite::{Connection, OptionalExtension, params};

use crate::audit::int;
use crate::{Error, Passage, digest_from_sql};

/// The scalars of context on each side.
const CONTEXT: usize = 16;

// The limits of an Entry (docs/specs/evidence-core.md «Пределы записей»).
/// The scalars of its window.
const WINDOW_MAX: usize = 10_000;
/// The scalars of flags in a row in its window.
const FLAGS_MAX: usize = 8;

/// The Entry of `place` in `text`, the whole text of its revision, still without its origin
/// and so without its address. `None` if the place is empty, ends after the text, cuts a
/// grapheme or is beyond the limits even without a context.
///
/// The context is up to 16 scalars on each side, or nothing if the window would then be
/// beyond the limits. `att` has the boundaries of graphemes of the text in the place, its
/// ends included, where the window alone does not decide.
pub(crate) fn cut(text: &[char], obj: ObjId, place: &Passage) -> Option<Entry> {
    let start = usize::try_from(place.aoff).ok()?;
    let end = start.checked_add(usize::try_from(place.len).ok()?)?;
    let whole = |p| Unicode18.boundary(text, true, true, p) == Some(true);
    if start == end || end > text.len() || !whole(start) || !whole(end) {
        return None;
    }
    let wide = start.saturating_sub(CONTEXT)..text.len().min(end + CONTEXT);
    let window = [wide, start..end]
        .into_iter()
        .find(|window| within_limits(&text[window.clone()]))?;
    let (win, sot, eot) = (
        &text[window.clone()],
        window.start == 0,
        window.end == text.len(),
    );
    let undecided = |p| {
        Unicode18
            .boundary(win, sot, eot, p - window.start)
            .is_none()
    };
    Some(Entry {
        id: EvId(Digest([0; 32])),
        rev: place.rev,
        rlen: Some(text.len() as u64),
        obj,
        base: place.aoff,
        txt: text[start..end].to_vec(),
        cl: text[window.start..start].to_vec(),
        cr: text[end..window.end].to_vec(),
        att: (start..=end)
            .filter(|p| undecided(*p) && whole(*p))
            .map(|p| p as u64)
            .collect(),
        orig: OriginId(Digest([0; 32])),
    })
}

fn within_limits(window: &[char]) -> bool {
    let flag = |c: &char| matches!(c, '\u{1F1E6}'..='\u{1F1FF}');
    let mut runs = window.chunk_by(|a, b| flag(a) && flag(b));
    window.len() <= WINDOW_MAX && runs.all(|run| run.len() <= FLAGS_MAX)
}

/// Store `entry` with this origin, and return its address. The schema demands the execution
/// of its acquisition before that.
pub(crate) fn insert_entry(conn: &Connection, entry: Entry, orig: OriginId) -> Result<EvId, Error> {
    let entry = Entry { orig, ..entry };
    let Object { bytes, address } = write_entry(&entry);
    conn.execute(
        "INSERT INTO entry (ev, rev, aoff, len, body) VALUES (?1, ?2, ?3, ?4, ?5)",
        params![
            &address.0[..],
            &entry.rev.0.0[..],
            int(entry.base)?,
            int(entry.txt.len() as u64)?,
            bytes
        ],
    )?;
    Ok(EvId(address))
}

/// The stored Entry of `place`. [`Error::Corrupt`] if the bytes are not an Entry of their
/// address and of this very place: a request names the place and not the Entry, so V4 would
/// not notice another one.
pub(crate) fn read_entry_of(conn: &Connection, place: &Passage) -> Result<Option<Entry>, Error> {
    // No stored place has a number that the schema cannot hold.
    let (Ok(aoff), Ok(len)) = (int(place.aoff), int(place.len)) else {
        return Ok(None);
    };
    let row: Option<(Vec<u8>, Vec<u8>)> = conn
        .query_row(
            "SELECT ev, body FROM entry WHERE rev = ?1 AND aoff = ?2 AND len = ?3",
            params![&place.rev.0.0[..], aoff, len],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    row.map(|(ev, body)| {
        let ev = EvId(digest_from_sql(&ev)?);
        read_entry(&body)
            .filter(|e| {
                e.id == ev
                    && e.rev == place.rev
                    && e.base == place.aoff
                    && e.txt.len() as u64 == place.len
            })
            .ok_or(Error::Corrupt("entry"))
    })
    .transpose()
}
