// SPDX-License-Identifier: MPL-2.0
//! The fields of the manifest that are read, each there once and of its type. What their
//! values mean is checked in `package`.

use std::collections::{BTreeMap, BTreeSet};

use crate::Refusal;
use crate::json::Json;

/// The number of the format in `package.format`.
const FORMAT: u64 = 1;
/// The longest `package.attribution`, in scalars.
const ATTRIBUTION_MAX: usize = 500;

pub(crate) struct Form<'a> {
    pub(crate) attribution: &'a str,
    pub(crate) pdf: Pdf<'a>,
    /// `None` when there is no field `rights`: this and `anchors` have refusals of their
    /// own.
    pub(crate) rights: Option<Vec<Line<'a>>>,
    /// The names of the bases with their numbers.
    pub(crate) bases: BTreeMap<&'a str, u64>,
    pub(crate) text: Text<'a>,
}

pub(crate) struct Pdf<'a> {
    pub(crate) path: &'a str,
    pub(crate) bytes: u64,
    pub(crate) sha256: &'a str,
    pub(crate) pages: u64,
}

/// A line of `rights`.
pub(crate) struct Line<'a> {
    pub(crate) operation: &'a str,
    pub(crate) decision: &'a str,
    pub(crate) basis: Option<&'a str>,
    pub(crate) conditions: Vec<&'a str>,
}

/// The text revision that `package.text_revision` names.
pub(crate) struct Text<'a> {
    pub(crate) path: &'a str,
    pub(crate) sha256: &'a str,
    pub(crate) scalars: u64,
    /// `None` when there is no field `page_anchors`.
    pub(crate) anchors: Option<PageAnchors<'a>>,
}

pub(crate) struct PageAnchors<'a> {
    pub(crate) status: &'a str,
    pub(crate) method: u64,
    pub(crate) reviewer: u64,
    pub(crate) spans: Vec<Span<'a>>,
}

/// The scalars [start, end) of the text stand on the page `page` of the PDF, counted from 1,
/// with `label` printed on it.
pub(crate) struct Span<'a> {
    pub(crate) page: u64,
    pub(crate) start: u64,
    pub(crate) end: u64,
    pub(crate) label: &'a str,
}

impl<'a> Form<'a> {
    /// The only error is [`Refusal::Manifest`].
    pub(crate) fn read(m: &'a Json) -> Result<Self, Refusal> {
        let package = m.field("package")?;
        let attribution = package.field("attribution")?.string()?;
        if package.field("format")?.number()? != FORMAT
            || attribution.is_empty()
            || attribution.chars().count() > ATTRIBUTION_MAX
        {
            return Err(Refusal::Manifest);
        }
        let pdf = m.field("facsimile_revision")?;
        Ok(Form {
            attribution,
            pdf: Pdf {
                path: pdf.field("path")?.string()?,
                bytes: pdf.field("bytes")?.number()?,
                sha256: pdf.field("sha256")?.string()?,
                pages: pdf.field("pages")?.number()?,
            },
            rights: m.find("rights")?.map(|x| each(x, line)).transpose()?,
            bases: bases(m.field("bases")?)?,
            text: text(
                m.field("text_revisions")?.array()?,
                package.field("text_revision")?.string()?,
            )?,
        })
    }
}

fn each<'a, T>(
    x: &'a Json,
    read: impl Fn(&'a Json) -> Result<T, Refusal>,
) -> Result<Vec<T>, Refusal> {
    x.array()?.iter().map(read).collect()
}

fn line(x: &Json) -> Result<Line<'_>, Refusal> {
    Ok(Line {
        operation: x.field("operation")?.string()?,
        decision: x.field("decision")?.string()?,
        basis: x.find("basis")?.map(Json::string).transpose()?,
        conditions: each(x.field("conditions")?, Json::string)?,
    })
}

fn bases(x: &Json) -> Result<BTreeMap<&str, u64>, Refusal> {
    let mut bases = BTreeMap::new();
    for (name, number) in x.object()? {
        if bases.insert(name.as_str(), number.number()?).is_some() {
            return Err(Refusal::Manifest);
        }
    }
    Ok(bases)
}

/// The revision `named` of `revisions`. Of the others only `id` is read: no two are equal.
fn text<'a>(revisions: &'a [Json], named: &str) -> Result<Text<'a>, Refusal> {
    let mut ids = BTreeSet::new();
    let mut found = None;
    for x in revisions {
        let id = x.field("id")?.string()?;
        if !ids.insert(id) {
            return Err(Refusal::Manifest);
        }
        if id == named {
            found = Some(x);
        }
    }
    let x = found.ok_or(Refusal::Manifest)?;
    Ok(Text {
        path: x.field("path")?.string()?,
        sha256: x.field("sha256")?.string()?,
        scalars: x.field("scalars")?.number()?,
        anchors: x.find("page_anchors")?.map(page_anchors).transpose()?,
    })
}

fn page_anchors(x: &Json) -> Result<PageAnchors<'_>, Refusal> {
    Ok(PageAnchors {
        status: x.field("status")?.string()?,
        method: x.field("method")?.number()?,
        reviewer: x.field("reviewer")?.number()?,
        spans: each(x.field("spans")?, span)?,
    })
}

fn span(x: &Json) -> Result<Span<'_>, Refusal> {
    Ok(Span {
        page: x.field("page")?.number()?,
        start: x.field("start")?.number()?,
        end: x.field("end")?.number()?,
        label: x.field("label")?.string()?,
    })
}
