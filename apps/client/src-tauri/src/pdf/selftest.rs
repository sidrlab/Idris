// SPDX-License-Identifier: MPL-2.0
//! The device check of the pdf process (ADR-0016), debug builds only. Run by
//! `tools/android-pdf-check.sh`: `am start --es pdf-selftest F` sets
//! `IDRIS_PDF_SELFTEST` (PdfDebug.kt); the pair's PDF is `pair.pdf` in the
//! same directory. Each case goes through the core's own path —
//! `PdfService`, the bridge, a new isolated process, the reply checked by
//! `decode_reply` — and the result, with every case, is written to F as JSON.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use idris_pdf::android::PdfService;
use idris_pdf::protocol::Malformed;
use idris_pdf::{Input, Limits, PdfError, PdfFailure, ProcessLimits, Unavailable};
use serde_json::{Value, json};
use tauri::Runtime;

use super::Pdf;

/// What a stub must give: info on the pair through the stub.
type Want = fn(&Result<Vec<idris_pdf::PageSize>, PdfError>) -> bool;

/// Starts the check if the app was launched for it.
pub fn start<R: Runtime>(pdf: Pdf<R>) {
    let Some(out) = std::env::var_os("IDRIS_PDF_SELFTEST").map(PathBuf::from) else {
        return;
    };
    std::thread::spawn(move || {
        let report = run(&pdf, &out);
        let tmp = out.with_extension("part");
        let text = serde_json::to_string_pretty(&report).expect("json");
        if std::fs::write(&tmp, text).is_ok() {
            let _ = std::fs::rename(&tmp, &out);
        }
    });
}

/// Wall time of a stub that hangs: the core must answer by then plus a
/// margin (the criterion of #75: not later than the time limit).
const STUB_TIMEOUT: Duration = Duration::from_secs(3);
const MARGIN: Duration = Duration::from_secs(2);

struct Check<'a, R: Runtime> {
    pdf: &'a Pdf<R>,
    pair: PathBuf,
    cases: Vec<Value>,
}

impl<R: Runtime> Check<'_, R> {
    fn service(&self, stub: Option<&str>, limits: Limits) -> PdfService {
        match stub {
            None => self.pdf.service(limits),
            Some(_) => self.pdf.with_stub(stub, limits),
        }
        .expect("the bridge answers libraryDir")
    }

    fn pair(&self) -> Input<'static> {
        Input::File(File::open(&self.pair).expect("pair.pdf pushed by the script"))
    }

    /// Runs `f`, records its result, time and whether `want` holds.
    fn case<T: std::fmt::Debug>(
        &mut self,
        name: &str,
        limit: Duration,
        f: impl FnOnce(&Self) -> Result<T, PdfError>,
        want: impl FnOnce(&Result<T, PdfError>) -> bool,
    ) -> Option<T> {
        let t = Instant::now();
        let r = f(self);
        let took = t.elapsed();
        let ok = want(&r) && took <= limit + MARGIN;
        self.cases.push(json!({
            "name": name,
            "ok": ok,
            "ms": took.as_millis() as u64,
            "limit_ms": limit.as_millis() as u64,
            "result": format!("{r:?}"),
        }));
        r.ok()
    }
}

fn stub_limits() -> Limits {
    Limits {
        timeout: STUB_TIMEOUT,
        ..Limits::default()
    }
}

fn run<R: Runtime>(pdf: &Pdf<R>, out: &Path) -> Value {
    let dir = out.parent().unwrap_or(Path::new("/"));
    let mut c = Check {
        pdf,
        pair: dir.join("pair.pdf"),
        cases: Vec::new(),
    };
    let normal = Limits::default();
    let t = normal.timeout;

    // The pair (P0-source): as on Linux (crates/pdf-worker/tests/pair.rs).
    c.case(
        "pair info",
        t,
        |c| c.service(None, normal).info(c.pair()),
        |r| r.as_ref().is_ok_and(|p| p.len() == 30),
    );
    let raster = c.case(
        "pair render page 3 at 800",
        t,
        |c| c.service(None, normal).render(c.pair(), 3, 800, 4096),
        |r| {
            r.as_ref()
                .is_ok_and(|r| (r.width, r.height) == (800, 1132) && r.rgba.len() == 800 * 1132 * 4)
        },
    );
    let bytes = std::fs::read(&c.pair).unwrap_or_default();
    c.case(
        "pair render page 3 from bytes",
        t,
        |c| {
            c.service(None, normal)
                .render(Input::Bytes(&bytes), 3, 800, 4096)
        },
        |r| r.as_ref().is_ok_and(|r| (r.width, r.height) == (800, 1132)),
    );
    c.case(
        "pair render page 3 within height 500",
        t,
        |c| c.service(None, normal).render(c.pair(), 3, 800, 500),
        |r| r.as_ref().is_ok_and(|r| r.height <= 500 && r.width < 800),
    );
    c.case(
        "pair text page 3",
        t,
        |c| c.service(None, normal).text(c.pair(), 3),
        |r| r.as_ref().is_ok_and(|s| !s.is_empty()),
    );
    c.case(
        "page 0 refused by the core",
        t,
        |c| c.service(None, normal).render(c.pair(), 0, 800, 800),
        |r| matches!(r, Err(PdfError::Rejected)),
    );
    c.case(
        "page 31 of 30",
        t,
        |c| c.service(None, normal).render(c.pair(), 31, 800, 800),
        |r| matches!(r, Err(PdfError::Pdf(PdfFailure::NoSuchPage))),
    );
    c.case(
        "input over the limit",
        t,
        |c| {
            let limits = Limits {
                process: ProcessLimits {
                    input: 1000,
                    ..normal.process
                },
                ..normal
            };
            c.service(None, limits).info(Input::Bytes(&bytes))
        },
        |r| matches!(r, Err(PdfError::Pdf(PdfFailure::InputTooLarge))),
    );
    // ADR-0016: through a writable descriptor the process would change the
    // file, so the service refuses it. A copy the app made, so it can open
    // it for writing.
    let rw = dir.join("pair-rw.pdf");
    c.case(
        "file open for writing refused",
        t,
        |c| {
            std::fs::write(&rw, &bytes).map_err(PdfError::Spawn)?;
            let f = std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .open(&rw)
                .map_err(PdfError::Spawn)?;
            c.service(None, normal).info(Input::File(f))
        },
        |r| matches!(r, Err(PdfError::Unavailable(Unavailable::Input))),
    );
    let _ = std::fs::remove_file(&rw);
    let cut = &bytes[..bytes.len().min(4096)];
    c.case(
        "pair cut to 4 KiB",
        t,
        |c| c.service(None, normal).info(Input::Bytes(cut)),
        |r| matches!(r, Err(PdfError::Pdf(_))),
    );

    // Crashes, hangs, garbage (PdfDebug stubs): each a typed error by the
    // time limit, the app alive. Three crashes in a row, then real work.
    let s = STUB_TIMEOUT;
    let stubs: [(&str, Want); 9] = [
        ("abort", |r| matches!(r, Err(PdfError::Ended))),
        ("segv", |r| matches!(r, Err(PdfError::Ended))),
        ("abort", |r| matches!(r, Err(PdfError::Ended))),
        ("exit", |r| matches!(r, Err(PdfError::Ended))),
        ("cut", |r| matches!(r, Err(PdfError::Ended))),
        ("garbage", |r| {
            matches!(r, Err(PdfError::Malformed(Malformed::Header)))
        }),
        ("endless", |r| matches!(r, Err(PdfError::TooLong))),
        ("hang", |r| matches!(r, Err(PdfError::Timeout))),
        ("segv", |r| matches!(r, Err(PdfError::Ended))),
    ];
    for (stub, want) in stubs {
        c.case(
            &format!("stub {stub}"),
            s,
            |c| c.service(Some(stub), stub_limits()).info(c.pair()),
            want,
        );
    }
    // A hang that reads none of 64 MiB: the core's writes must not block it
    // past the limit nor raise SIGPIPE.
    let big = vec![b'%'; 64 << 20];
    c.case(
        "stub hang, 64 MiB unread",
        s,
        |c| {
            c.service(Some("hang"), stub_limits())
                .info(Input::Bytes(&big))
        },
        |r| matches!(r, Err(PdfError::Timeout)),
    );
    drop(big);
    c.case(
        "pair render after the stubs",
        t,
        |c| c.service(None, normal).render(c.pair(), 3, 800, 4096),
        |r| r.as_ref().is_ok_and(|r| (r.width, r.height) == (800, 1132)),
    );

    // Parallel requests: each its own process (instanceName).
    let parallel: Vec<_> = std::thread::scope(|scope| {
        let pair = &c.pair;
        let handles: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(move || {
                    let svc = pdf.service(normal).expect("bridge");
                    svc.render(Input::File(File::open(pair).expect("pair")), 3, 800, 4096)
                        .map(|r| (r.width, r.height))
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("thread"))
            .collect()
    });
    c.cases.push(json!({
        "name": "4 renders in parallel",
        "ok": parallel.iter().all(|r| matches!(r, Ok((800, 1132)))),
        "result": format!("{parallel:?}"),
    }));

    // У11: what the process reaches of the app.
    let probes = |c: &mut Check<R>, stub: &str, want: &str| {
        let r = c.case(
            &format!("probes {stub}"),
            t,
            |c| c.service(Some(stub), normal).text(Input::Bytes(b""), 1),
            |r| {
                r.as_ref().is_ok_and(|s| {
                    s.lines().count() == 5 && s.lines().all(|l| l.split(' ').nth(1) == Some(want))
                })
            },
        );
        r.unwrap_or_default()
    };
    let isolated = probes(&mut c, "probe", "denied");
    let open = probes(&mut c, "probe-open", "ok");

    let ok = c.cases.iter().all(|x| x["ok"] == true);
    json!({
        "ok": ok,
        "raster": raster.map(|r| [r.width, r.height]),
        "probes": { "isolated": isolated, "open": open },
        "cases": c.cases,
    })
}
