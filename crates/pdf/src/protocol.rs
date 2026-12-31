// SPDX-License-Identifier: MPL-2.0
//! The exchange between the core and the pdf process (ADR-0016).
//!
//! The core starts one process per request. The PDF comes on the process's
//! stdin (a read-only file or a pipe); the operation and the limits come as
//! arguments; the reply goes to stdout. Nothing else is open in the process.
//!
//! The reply is untrusted: a PDF may have taken the process over, so
//! [`decode_reply`] checks every length and value against the request.
//!
//! Reply = `MAGIC` | status u8 | body length u64 LE | body.

use std::ffi::{OsStr, OsString};

/// First bytes of every reply.
pub const MAGIC: [u8; 8] = *b"IDPDFRP1";
/// Magic, status, body length.
pub const HEADER: usize = 8 + 1 + 8;

/// The largest number of pages a reply may describe.
pub const MAX_PAGES: u32 = 100_000;
/// The largest side of a page in PDF points (14400 is the PDF 1.7 limit of a
/// page side; UserUnit can scale it, so a margin is kept).
pub const MAX_PAGE_SIDE_PT: f32 = 1_000_000.0;

/// What the pdf process does with the document. Pages are numbered from 1,
/// as in the book package; `Anchor.page` is one less.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    /// Number of pages and the size of each.
    Info,
    /// RGBA raster of `page`, at most `width` × `max_height` pixels, page
    /// aspect kept.
    Render {
        page: u32,
        width: u32,
        max_height: u32,
    },
    /// The text layer of `page` as PDFium extracts it.
    Text { page: u32 },
}

/// Limits the pdf process applies to itself before it reads the PDF
/// (Linux: rlimits, ADR-0016). The core enforces the wall-clock time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProcessLimits {
    /// Address space of the process (RLIMIT_AS), bytes.
    pub memory: u64,
    /// CPU time (RLIMIT_CPU), seconds.
    pub cpu_seconds: u64,
    /// Bytes read from stdin when it is a pipe.
    pub input: u64,
}

/// A request: the arguments after the program name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub pdfium: OsString,
    pub op: Op,
    pub limits: ProcessLimits,
}

impl Request {
    /// `<pdfium> <memory> <cpu> <input> info`
    /// `<pdfium> <memory> <cpu> <input> render <page> <width> <max_height>`
    /// `<pdfium> <memory> <cpu> <input> text <page>`
    pub fn to_args(&self) -> Vec<OsString> {
        let mut args = vec![
            self.pdfium.clone(),
            self.limits.memory.to_string().into(),
            self.limits.cpu_seconds.to_string().into(),
            self.limits.input.to_string().into(),
        ];
        match self.op {
            Op::Info => args.push("info".into()),
            Op::Render {
                page,
                width,
                max_height,
            } => {
                args.push("render".into());
                args.extend([page, width, max_height].map(|n| n.to_string().into()));
            }
            Op::Text { page } => {
                args.push("text".into());
                args.push(page.to_string().into());
            }
        }
        args
    }

    /// The request of the arguments that [`to_args`](Request::to_args) writes;
    /// `None` if their count or the operation is another, or a number does not
    /// parse. The values are not checked: page 0 is read too.
    pub fn from_args(args: &[OsString]) -> Option<Request> {
        fn num<T: std::str::FromStr>(s: &OsStr) -> Option<T> {
            s.to_str()?.parse().ok()
        }
        let [pdfium, memory, cpu, input, rest @ ..] = args else {
            return None;
        };
        let op = match rest {
            [op] if op == "info" => Op::Info,
            [op, page, width, max_height] if op == "render" => Op::Render {
                page: num(page)?,
                width: num(width)?,
                max_height: num(max_height)?,
            },
            [op, page] if op == "text" => Op::Text { page: num(page)? },
            _ => return None,
        };
        Some(Request {
            pdfium: pdfium.clone(),
            op,
            limits: ProcessLimits {
                memory: num(memory)?,
                cpu_seconds: num(cpu)?,
                input: num(input)?,
            },
        })
    }
}

/// Why PDFium could not do the operation. Codes 1–6 are FPDF_ERR_*.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PdfFailure {
    File,
    Format,
    Password,
    Security,
    Page,
    Unknown,
    /// The page number is not in 1..=page count.
    NoSuchPage,
    /// The PDF on a pipe is longer than [`ProcessLimits::input`].
    InputTooLarge,
}

impl PdfFailure {
    fn code(self) -> u8 {
        match self {
            PdfFailure::File => 2,
            PdfFailure::Format => 3,
            PdfFailure::Password => 4,
            PdfFailure::Security => 5,
            PdfFailure::Page => 6,
            PdfFailure::Unknown => 1,
            PdfFailure::NoSuchPage => 100,
            PdfFailure::InputTooLarge => 101,
        }
    }

    fn from_code(code: u8) -> Option<PdfFailure> {
        Some(match code {
            1 => PdfFailure::Unknown,
            2 => PdfFailure::File,
            3 => PdfFailure::Format,
            4 => PdfFailure::Password,
            5 => PdfFailure::Security,
            6 => PdfFailure::Page,
            100 => PdfFailure::NoSuchPage,
            101 => PdfFailure::InputTooLarge,
            _ => return None,
        })
    }
}

/// Why the pdf process did not start work on the document.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unavailable {
    /// The arguments are not a request.
    BadRequest,
    /// A file descriptor other than 0, 1, 2 was open at start.
    ExtraDescriptor,
    /// The PDFium library did not load.
    Library,
    /// The sandbox could not be applied in full (Linux: Landlock, seccomp,
    /// rlimits).
    Sandbox,
    /// Stdin could not be read.
    Input,
}

impl Unavailable {
    fn code(self) -> u8 {
        match self {
            Unavailable::BadRequest => 1,
            Unavailable::ExtraDescriptor => 2,
            Unavailable::Library => 3,
            Unavailable::Sandbox => 4,
            Unavailable::Input => 5,
        }
    }

    fn from_code(code: u8) -> Option<Unavailable> {
        Some(match code {
            1 => Unavailable::BadRequest,
            2 => Unavailable::ExtraDescriptor,
            3 => Unavailable::Library,
            4 => Unavailable::Sandbox,
            5 => Unavailable::Input,
            _ => return None,
        })
    }
}

/// Size of one page in PDF points.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PageSize {
    pub width_pt: f32,
    pub height_pt: f32,
}

/// A page raster: `width` × `height` pixels, RGBA, rows top to bottom.
#[derive(Clone, PartialEq, Eq)]
pub struct Raster {
    pub width: u32,
    pub height: u32,
    pub rgba: Vec<u8>,
}

impl std::fmt::Debug for Raster {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Raster({}×{})", self.width, self.height)
    }
}

/// What the pdf process answered.
#[derive(Debug, Clone, PartialEq)]
pub enum Reply {
    Info(Vec<PageSize>),
    Render(Raster),
    Text(String),
    Failed(PdfFailure),
    Unavailable(Unavailable),
}

const OK: u8 = 0;
const FAILED: u8 = 1;
const UNAVAILABLE: u8 = 2;

/// Bytes of a reply; the pdf process writes them to stdout.
pub fn encode_reply(reply: &Reply) -> Vec<u8> {
    let (status, body) = match reply {
        Reply::Info(pages) => {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "decode_reply refuses a count that does not agree with the length"
            )]
            let count = pages.len() as u32;
            let mut b = Vec::with_capacity(4 + 8 * pages.len());
            b.extend(count.to_le_bytes());
            for p in pages {
                b.extend(p.width_pt.to_le_bytes());
                b.extend(p.height_pt.to_le_bytes());
            }
            (OK, b)
        }
        Reply::Render(r) => {
            let mut b = Vec::with_capacity(8 + r.rgba.len());
            b.extend(r.width.to_le_bytes());
            b.extend(r.height.to_le_bytes());
            b.extend(&r.rgba);
            (OK, b)
        }
        Reply::Text(t) => (OK, t.as_bytes().to_vec()),
        Reply::Failed(f) => (FAILED, vec![f.code()]),
        Reply::Unavailable(u) => (UNAVAILABLE, vec![u.code()]),
    };
    let mut out = Vec::with_capacity(HEADER + body.len());
    out.extend(MAGIC);
    out.push(status);
    out.extend((body.len() as u64).to_le_bytes());
    out.extend(body);
    out
}

/// The most bytes a well-formed reply to `op` can have; the core stops
/// reading beyond it.
pub fn max_reply_len(op: Op, max_text: u64) -> u64 {
    let body = match op {
        Op::Info => 4 + 8 * u64::from(MAX_PAGES),
        Op::Render {
            width, max_height, ..
        } => 8 + 4 * u64::from(width) * u64::from(max_height),
        Op::Text { .. } => max_text,
    };
    HEADER as u64 + body.max(1)
}

/// Why a reply was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Malformed {
    Header,
    Length,
    Status,
    Body,
}

/// Checks and decodes the bytes the pdf process wrote. Only answers that fit
/// `op` pass: an Info for Info, a raster no larger than asked, UTF-8 text no
/// longer than `max_text`.
pub fn decode_reply(op: Op, max_text: u64, bytes: &[u8]) -> Result<Reply, Malformed> {
    if bytes.len() < HEADER || bytes[..8] != MAGIC {
        return Err(Malformed::Header);
    }
    let status = bytes[8];
    let len = u64::from_le_bytes(bytes[9..HEADER].try_into().expect("8 bytes"));
    let body = &bytes[HEADER..];
    if body.len() as u64 != len {
        return Err(Malformed::Length);
    }
    match status {
        FAILED => match body {
            [code] => PdfFailure::from_code(*code)
                .map(Reply::Failed)
                .ok_or(Malformed::Body),
            _ => Err(Malformed::Body),
        },
        UNAVAILABLE => match body {
            [code] => Unavailable::from_code(*code)
                .map(Reply::Unavailable)
                .ok_or(Malformed::Body),
            _ => Err(Malformed::Body),
        },
        OK => decode_ok(op, max_text, body),
        _ => Err(Malformed::Status),
    }
}

/// Fewer bytes than a reply needs: no whole header, or a header of ours
/// with a longer body than came. The process ended mid-answer (Android,
/// where the core does not see its exit status). A whole header with a wrong
/// magic or a longer body is malformed instead.
pub fn is_cut_short(bytes: &[u8]) -> bool {
    if bytes.len() < HEADER {
        return true;
    }
    let len = u64::from_le_bytes(bytes[9..HEADER].try_into().expect("8 bytes"));
    bytes[..8] == MAGIC && ((bytes.len() - HEADER) as u64) < len
}

fn u32_at(b: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?))
}

fn decode_ok(op: Op, max_text: u64, body: &[u8]) -> Result<Reply, Malformed> {
    match op {
        Op::Info => {
            let n = u32_at(body, 0).ok_or(Malformed::Body)?;
            // A document without pages is an answer too (a broken page tree).
            if n > MAX_PAGES || body.len() as u64 != 4 + 8 * u64::from(n) {
                return Err(Malformed::Body);
            }
            let side = |at| {
                let v = f32::from_bits(u32_at(body, at)?);
                (v.is_finite() && v > 0.0 && v <= MAX_PAGE_SIDE_PT).then_some(v)
            };
            (0..n as usize)
                .map(|i| {
                    Some(PageSize {
                        width_pt: side(4 + 8 * i)?,
                        height_pt: side(8 + 8 * i)?,
                    })
                })
                .collect::<Option<Vec<_>>>()
                .map(Reply::Info)
                .ok_or(Malformed::Body)
        }
        Op::Render {
            width: max_w,
            max_height: max_h,
            ..
        } => {
            let (w, h) = (
                u32_at(body, 0).ok_or(Malformed::Body)?,
                u32_at(body, 4).ok_or(Malformed::Body)?,
            );
            if w == 0 || h == 0 || w > max_w || h > max_h {
                return Err(Malformed::Body);
            }
            if body.len() as u64 != 8 + 4 * u64::from(w) * u64::from(h) {
                return Err(Malformed::Body);
            }
            Ok(Reply::Render(Raster {
                width: w,
                height: h,
                rgba: body[8..].to_vec(),
            }))
        }
        Op::Text { .. } => {
            if body.len() as u64 > max_text {
                return Err(Malformed::Body);
            }
            String::from_utf8(body.to_vec())
                .map(Reply::Text)
                .map_err(|_| Malformed::Body)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RENDER: Op = Op::Render {
        page: 1,
        width: 4,
        max_height: 8,
    };

    #[test]
    fn requests_round_trip_through_args() {
        let limits = ProcessLimits {
            memory: 1 << 30,
            cpu_seconds: 7,
            input: 99,
        };
        for op in [Op::Info, RENDER, Op::Text { page: 30 }] {
            let r = Request {
                pdfium: "/x/libpdfium.so".into(),
                op,
                limits,
            };
            assert_eq!(Request::from_args(&r.to_args()), Some(r));
        }
    }

    #[test]
    fn bad_arguments_are_no_request() {
        let ok = ["/l", "1", "2", "3"];
        for tail in [
            &[][..],
            &["inf"],
            &["info", "x"],
            &["render", "1", "2"],
            &["render", "1", "2", "-3"],
            &["text"],
            &["text", "1.5"],
        ] {
            let args: Vec<OsString> = ok.iter().chain(tail).map(OsString::from).collect();
            assert_eq!(Request::from_args(&args), None, "{tail:?}");
        }
        let short: Vec<OsString> = ["/l", "1", "info"].map(OsString::from).to_vec();
        assert_eq!(Request::from_args(&short), None);
    }

    #[test]
    fn replies_round_trip() {
        let replies = [
            (
                Op::Info,
                Reply::Info(vec![PageSize {
                    width_pt: 595.32,
                    height_pt: 841.92,
                }]),
            ),
            (
                RENDER,
                Reply::Render(Raster {
                    width: 4,
                    height: 8,
                    rgba: vec![7; 128],
                }),
            ),
            (Op::Text { page: 1 }, Reply::Text("الكلام".into())),
            (Op::Info, Reply::Info(vec![])),
            (Op::Info, Reply::Failed(PdfFailure::Format)),
            (RENDER, Reply::Failed(PdfFailure::NoSuchPage)),
            (Op::Info, Reply::Unavailable(Unavailable::Sandbox)),
        ];
        for (op, reply) in replies {
            let bytes = encode_reply(&reply);
            assert!(bytes.len() as u64 <= max_reply_len(op, 64));
            assert_eq!(decode_reply(op, 64, &bytes), Ok(reply));
        }
    }

    #[test]
    fn a_reply_cut_short_is_told_from_a_malformed_one() {
        let full = encode_reply(&Reply::Text("نص".into()));
        assert!(!is_cut_short(&full));
        for n in 0..full.len() {
            assert!(is_cut_short(&full[..n]), "{n}");
        }
        let mut other = full.clone();
        other[0] ^= 1;
        assert!(!is_cut_short(&other[..HEADER]), "not our magic");
        let mut longer = full.clone();
        longer.push(0);
        assert!(!is_cut_short(&longer), "longer than it says");
    }

    fn reply(status: u8, body: &[u8]) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.push(status);
        out.extend((body.len() as u64).to_le_bytes());
        out.extend(body);
        out
    }

    #[test]
    fn replies_that_do_not_fit_the_request_are_rejected() {
        let page = |w: f32, h: f32| {
            let mut b = 1u32.to_le_bytes().to_vec();
            b.extend(w.to_le_bytes());
            b.extend(h.to_le_bytes());
            b
        };
        let raster = |w: u32, h: u32, n: usize| {
            let mut b = w.to_le_bytes().to_vec();
            b.extend(h.to_le_bytes());
            b.extend(vec![0; n]);
            b
        };
        let cases: Vec<(Op, Vec<u8>, Malformed)> = vec![
            (Op::Info, b"short".to_vec(), Malformed::Header),
            (
                Op::Info,
                b"IDPDFRP0\0\0\0\0\0\0\0\0\0".to_vec(),
                Malformed::Header,
            ),
            (
                Op::Info,
                {
                    let mut r = reply(OK, &page(1.0, 1.0));
                    r.push(0);
                    r
                },
                Malformed::Length,
            ),
            (Op::Info, reply(9, &[]), Malformed::Status),
            (Op::Info, reply(FAILED, &[]), Malformed::Body),
            (Op::Info, reply(FAILED, &[7]), Malformed::Body),
            (Op::Info, reply(UNAVAILABLE, &[1, 1]), Malformed::Body),
            (Op::Info, reply(OK, &[0, 0, 0]), Malformed::Body),
            (
                Op::Info,
                reply(OK, &(MAX_PAGES + 1).to_le_bytes()),
                Malformed::Body,
            ),
            (Op::Info, reply(OK, &page(f32::NAN, 1.0)), Malformed::Body),
            (Op::Info, reply(OK, &page(1.0, -1.0)), Malformed::Body),
            (
                Op::Info,
                reply(OK, &page(1.0, f32::INFINITY)),
                Malformed::Body,
            ),
            (Op::Info, reply(OK, &page(0.0, 1.0)), Malformed::Body),
            (RENDER, reply(OK, &raster(5, 8, 160)), Malformed::Body),
            (RENDER, reply(OK, &raster(4, 9, 144)), Malformed::Body),
            (RENDER, reply(OK, &raster(0, 8, 0)), Malformed::Body),
            (RENDER, reply(OK, &raster(4, 8, 127)), Malformed::Body),
            (RENDER, reply(OK, &raster(4, 8, 129)), Malformed::Body),
            (Op::Text { page: 1 }, reply(OK, &[0xff]), Malformed::Body),
            (
                Op::Text { page: 1 },
                reply(OK, &[b'a'; 65]),
                Malformed::Body,
            ),
        ];
        for (op, bytes, want) in cases {
            assert_eq!(decode_reply(op, 64, &bytes), Err(want), "{op:?} {bytes:?}");
        }
    }
}
