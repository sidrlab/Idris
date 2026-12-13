// SPDX-License-Identifier: MPL-2.0
//! The sandbox of the pdf process on Linux (ADR-0016, threat model У11): it
//! cannot open the core's database, reach the Secret Service (a UNIX socket
//! of D-Bus) or the network, start a program, read another process, or write
//! a file.
//!
//! The test runs this test binary again as a child, which calls the same
//! `sandbox::enter` as `idris-pdf-worker` and then tries each access. The
//! same child without the sandbox must succeed in every one of them, or the
//! test proves nothing.
#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::Command;

use idris_pdf::ProcessLimits;
use idris_pdf_worker::sandbox;

const DIR: &str = "IDRIS_SANDBOX_PROBE_DIR";
const TCP: &str = "IDRIS_SANDBOX_PROBE_TCP";
const ENTER: &str = "IDRIS_SANDBOX_PROBE_ENTER";

/// Each access and its outcome: "ok" or the errno.
fn probes(dir: &Path, tcp: &str) -> BTreeMap<&'static str, String> {
    fn outcome<T>(r: std::io::Result<T>) -> String {
        match r {
            Ok(_) => "ok".into(),
            Err(e) => format!("errno {}", e.raw_os_error().unwrap_or(-1)),
        }
    }
    let parent = std::os::unix::process::parent_id();
    BTreeMap::from([
        (
            "read the core database",
            outcome(std::fs::read(dir.join("core.sqlite"))),
        ),
        ("list /", outcome(std::fs::read_dir("/"))),
        (
            "create a file",
            outcome(std::fs::write(dir.join("new"), b"x")),
        ),
        (
            "connect to a UNIX socket",
            outcome(UnixStream::connect(dir.join("bus"))),
        ),
        ("connect over TCP", outcome(TcpStream::connect(tcp))),
        (
            "start a program",
            outcome(Command::new("/bin/true").status()),
        ),
        (
            "read the parent's environment",
            outcome(std::fs::read(format!("/proc/{parent}/environ"))),
        ),
    ])
}

/// Not a test of its own: the body of the child. Without the variables it
/// does nothing.
#[test]
fn probe_child() {
    let (Some(dir), Some(tcp)) = (std::env::var_os(DIR), std::env::var(TCP).ok()) else {
        return;
    };
    if std::env::var_os(ENTER).is_some() {
        let limits = ProcessLimits {
            memory: 1 << 30,
            cpu_seconds: 10,
            input: 0,
        };
        sandbox::enter(&limits).expect("sandbox");
    }
    for (what, result) in probes(Path::new(&dir), &tcp) {
        println!("PROBE {what}: {result}");
    }
}

fn run_child(dir: &Path, tcp: &str, enter: bool) -> BTreeMap<String, String> {
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", "probe_child", "--nocapture", "--test-threads=1"])
        .env(DIR, dir)
        .env(TCP, tcp);
    if enter {
        cmd.env(ENTER, "1");
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let probes: BTreeMap<_, _> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        // libtest prints "test probe_child ... " without a line end first.
        .filter_map(|l| l.split_once("PROBE ").map(|(_, p)| p))
        .filter_map(|l| l.split_once(": "))
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    assert_eq!(probes.len(), 7, "{probes:?}");
    probes
}

#[test]
fn the_sandbox_denies_what_the_pdf_process_must_not_reach() {
    let dir: PathBuf =
        std::env::temp_dir().join(format!("idris-sandbox-probe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("core.sqlite"), b"stand-in for the core database").unwrap();
    let unix = UnixListener::bind(dir.join("bus")).unwrap();
    let tcp = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = tcp.local_addr().unwrap().to_string();
    // Accept whatever connects, so a connect that gets through is seen as ok.
    unix.set_nonblocking(true).unwrap();
    tcp.set_nonblocking(true).unwrap();

    let open = run_child(&dir, &addr, false);
    for (what, result) in &open {
        assert_eq!(result, "ok", "without the sandbox: {what}");
    }
    let _ = std::fs::remove_file(dir.join("new"));

    let closed = run_child(&dir, &addr, true);
    println!("{closed:#?}");
    for (what, result) in &closed {
        assert_ne!(result, "ok", "in the sandbox: {what}");
    }
    // Which layer stopped what: Landlock answers EACCES (13), seccomp EPERM
    // (1), RLIMIT_NPROC EAGAIN (11) before execve is reached.
    assert_eq!(closed["read the core database"], "errno 13");
    assert_eq!(closed["connect to a UNIX socket"], "errno 1");
    assert_eq!(closed["connect over TCP"], "errno 1");
    assert!(!dir.join("new").exists());

    drop((unix, tcp));
    let mut leftover = String::new();
    let _ =
        std::fs::File::open(dir.join("core.sqlite")).map(|mut f| f.read_to_string(&mut leftover));
    assert_eq!(leftover, "stand-in for the core database");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_seccomp_program_starts_by_refusing_x32() {
    let program = sandbox::program().unwrap();
    if cfg!(target_arch = "x86_64") {
        // A = nr; if A >= 0x4000_0000: return ERRNO | EPERM.
        assert_eq!((program[0].code, program[0].k), (0x20, 0));
        assert_eq!((program[1].code, program[1].k), (0x35, 0x4000_0000));
        assert_eq!((program[2].code, program[2].k), (0x06, 0x0005_0001));
    }
    let _ = std::io::stdout().flush();
}
