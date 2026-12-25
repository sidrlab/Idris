// SPDX-License-Identifier: MPL-2.0
//! A pdf process that hangs, crashes or answers garbage (#75). Real PDFium
//! did none of these on the generated inputs of `broken.rs`, so stand-ins
//! take the place of the program: small shell scripts the core starts as if
//! they were `idris-pdf-worker`. The core must give a typed error within its
//! time limit and keep working (ADR-0016).
//!
//! One test, so no other thread of this binary forks while a script is open
//! for writing (ETXTBSY).
#![cfg(target_os = "linux")]

mod common;

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use common::{limits, pdfium, process, valid};
use idris_pdf::{Input, PdfError, PdfProcess, protocol::Malformed};

fn script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

#[test]
fn hangs_crashes_and_garbage_are_errors_of_the_request() {
    let dir = std::env::temp_dir().join(format!("idris-pdf-stubs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut l = limits();
    l.timeout = Duration::from_secs(1);
    let small = valid(1);
    let big = vec![b'%'; 64 << 20];
    type Check = fn(&Result<Vec<idris_pdf::PageSize>, PdfError>) -> bool;
    let cases: Vec<(&str, &str, &[u8], Check)> = vec![
        ("hang", "exec /bin/sleep 60", &small, |r| {
            matches!(r, Err(PdfError::Timeout))
        }),
        (
            "hang after part of an answer",
            "printf IDPDFRP1; exec /bin/sleep 60",
            &small,
            |r| matches!(r, Err(PdfError::Timeout)),
        ),
        (
            "stdout closed, then hang",
            "exec >&-; exec /bin/sleep 60",
            &small,
            |r| matches!(r, Err(PdfError::Timeout)),
        ),
        (
            "hang without reading 64 MiB of input",
            "exec /bin/sleep 60",
            &big,
            |r| matches!(r, Err(PdfError::Timeout)),
        ),
        // Exits at once but leaves a child holding stdout: the core kills
        // the process group, not just the process (75-R-07).
        (
            "a child keeps stdout open",
            "/bin/sleep 8 & exit 0",
            &small,
            |r| matches!(r, Err(PdfError::Timeout)),
        ),
        ("SIGSEGV", "kill -SEGV $$", &small, |r| {
            matches!(r, Err(PdfError::Crashed(_)))
        }),
        ("SIGABRT", "kill -ABRT $$", &small, |r| {
            matches!(r, Err(PdfError::Crashed(_)))
        }),
        ("exit 3", "exit 3", &small, |r| {
            matches!(r, Err(PdfError::Crashed(_)))
        }),
        (
            "answer, then exit 1",
            "printf IDPDFRP1; exit 1",
            &small,
            |r| matches!(r, Err(PdfError::Crashed(_))),
        ),
        ("garbage", "printf garbage", &small, |r| {
            matches!(r, Err(PdfError::Malformed(Malformed::Header)))
        }),
        ("nothing", "exit 0", &small, |r| {
            matches!(r, Err(PdfError::Malformed(Malformed::Header)))
        }),
        ("endless answer", "exec /bin/cat /dev/zero", &small, |r| {
            matches!(r, Err(PdfError::TooLong))
        }),
    ];
    for (name, body, input, check) in cases {
        let stub = script(&dir, &name.replace([' ', ','], "-"), body);
        let p = PdfProcess::new(stub, pdfium(), l);
        let t = Instant::now();
        let r = p.info(Input::Bytes(input));
        let took = t.elapsed();
        assert!(check(&r), "{name}: {r:?}");
        // The time limit is kept: 1 s plus the kill and the wait.
        assert!(took < Duration::from_secs(3), "{name}: {took:?}");
    }
    // The real worker started with a descriptor open without CLOEXEC (the
    // CI runner leaked one): it closes it and answers.
    let db = dir.join("core.sqlite");
    std::fs::write(&db, b"stand-in for the core database").unwrap();
    let leak = script(
        &dir,
        "leaked-descriptor",
        &format!(
            r#"exec 7<"{}"; exec "{}" "$@""#,
            db.display(),
            common::worker().display()
        ),
    );
    let p = PdfProcess::new(leak, pdfium(), common::limits());
    assert_eq!(p.info(Input::Bytes(&small)).unwrap().len(), 1);
    let missing = PdfProcess::new(dir.join("missing"), pdfium(), l);
    assert!(matches!(
        missing.info(Input::Bytes(&small)),
        Err(PdfError::Spawn(_))
    ));
    std::fs::remove_dir_all(&dir).unwrap();
    // The core goes on: the real process answers.
    assert_eq!(process().info(Input::Bytes(&small)).unwrap().len(), 1);
}
