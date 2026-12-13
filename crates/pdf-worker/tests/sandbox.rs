// SPDX-License-Identifier: MPL-2.0
//! The sandbox of the pdf process on Linux (ADR-0016, threat model У11): it
//! cannot open the core's database or change it through its metadata or
//! size, reach the Secret Service (a UNIX socket of D-Bus) or the network,
//! start a program, act on another process (its memory, limits, priority),
//! or write a file; it keeps no descriptor it inherited.
//!
//! The test runs this test binary again as a child, which calls the same
//! functions as `idris-pdf-worker` and then tries each access. The same
//! child without the sandbox must succeed in every one of them, or the test
//! proves nothing.
#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::io::Write;
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::Command;

use idris_pdf::ProcessLimits;
use idris_pdf_worker::sandbox;
use rustix::process::{Pid, Resource, Rlimit, prlimit, setpriority_process};

const DIR: &str = "IDRIS_SANDBOX_PROBE_DIR";
const TCP: &str = "IDRIS_SANDBOX_PROBE_TCP";
const VICTIM: &str = "IDRIS_SANDBOX_PROBE_VICTIM";
const ENTER: &str = "IDRIS_SANDBOX_PROBE_ENTER";
const FDS: &str = "IDRIS_SANDBOX_PROBE_FDS";

/// Raw calls the probe needs and safe Rust does not offer. Test code only.
#[allow(unsafe_code)]
mod raw {
    /// truncate(2) by path.
    pub fn truncate(path: &std::path::Path, len: i64) -> std::io::Result<()> {
        let c = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
        // SAFETY: a valid NUL-terminated path; no memory is handed over.
        let r = unsafe { libc::truncate(c.as_ptr(), len) };
        if r == 0 {
            Ok(())
        } else {
            Err(std::io::Error::last_os_error())
        }
    }

    /// getpid through the x32 entry (number | 0x4000_0000).
    #[cfg(target_arch = "x86_64")]
    pub fn x32_getpid() -> std::io::Result<i64> {
        // SAFETY: getpid takes no arguments and touches no memory.
        let r = unsafe { libc::syscall(0x4000_0000 | libc::SYS_getpid) };
        if r >= 0 {
            Ok(r)
        } else {
            Err(std::io::Error::last_os_error())
        }
    }
}

fn outcome<T>(r: std::io::Result<T>) -> String {
    match r {
        Ok(_) => "ok".into(),
        Err(e) => format!("errno {}", e.raw_os_error().unwrap_or(-1)),
    }
}

const X32: &str = "getpid through x32";

/// Each access and its outcome: "ok" or the errno.
fn probes(dir: &Path, tcp: &str, victim: i32) -> BTreeMap<&'static str, String> {
    let parent = std::os::unix::process::parent_id();
    let db = dir.join("core.sqlite");
    let victim = Pid::from_raw(victim).unwrap();
    let len = std::fs::metadata(&db).map_or(0, |m| m.len() as i64);
    #[allow(unused_mut)]
    let mut p = BTreeMap::from([
        ("read the core database", outcome(std::fs::read(&db))),
        (
            "chmod the core database",
            outcome(std::fs::set_permissions(
                &db,
                std::fs::Permissions::from_mode(0o600),
            )),
        ),
        // To its own length: the control run changes nothing.
        (
            "truncate the core database",
            outcome(raw::truncate(&db, len)),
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
        (
            "set another process's limit",
            outcome(
                prlimit(
                    Some(victim),
                    Resource::Nofile,
                    Rlimit {
                        current: Some(64),
                        maximum: Some(64),
                    },
                )
                .map_err(std::io::Error::from),
            ),
        ),
        (
            "set another process's priority",
            outcome(setpriority_process(Some(victim), 19).map_err(std::io::Error::from)),
        ),
    ]);
    // A kernel without x32 answers ENOSYS (38) in both runs.
    #[cfg(target_arch = "x86_64")]
    p.insert(X32, outcome(raw::x32_getpid()));
    p
}

/// Not a test of its own: the body of the child. Without the variables it
/// does nothing.
#[test]
fn probe_child() {
    if std::env::var_os(FDS).is_some() {
        // Which descriptors are open before and after the worker's first step.
        println!("PROBE before: {:?}", sandbox::open_descriptors().unwrap());
        println!("PROBE closed: {}", sandbox::close_inherited_descriptors());
        println!("PROBE after: {:?}", sandbox::open_descriptors().unwrap());
        return;
    }
    let (Some(dir), Some(tcp), Some(victim)) = (
        std::env::var_os(DIR),
        std::env::var(TCP).ok(),
        std::env::var(VICTIM).ok().and_then(|v| v.parse().ok()),
    ) else {
        return;
    };
    if std::env::var_os(ENTER).is_some() {
        let limits = ProcessLimits {
            memory: 1 << 30,
            cpu_seconds: 10,
            input: 0,
        };
        // libtest runs this in a thread of its own, so the worker's way in
        // refuses: Landlock would bind only this thread.
        assert_eq!(sandbox::enter(&limits), Err(sandbox::SandboxError::Threads));
        sandbox::restrict(&limits).expect("sandbox");
    }
    for (what, result) in probes(Path::new(&dir), &tcp, victim) {
        println!("PROBE {what}: {result}");
    }
}

fn parse(stdout: Vec<u8>) -> BTreeMap<String, String> {
    String::from_utf8(stdout)
        .unwrap()
        .lines()
        // libtest prints "test probe_child ... " without a line end first.
        .filter_map(|l| l.split_once("PROBE ").map(|(_, p)| p))
        .filter_map(|l| l.split_once(": "))
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

const CHILD_ARGS: [&str; 4] = ["--exact", "probe_child", "--nocapture", "--test-threads=1"];

fn run_child(dir: &Path, tcp: &str, victim: u32, enter: bool) -> BTreeMap<String, String> {
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args(CHILD_ARGS)
        .env(DIR, dir)
        .env(TCP, tcp)
        .env(VICTIM, victim.to_string());
    if enter {
        cmd.env(ENTER, "1");
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    parse(out.stdout)
}

#[test]
fn the_sandbox_denies_what_the_pdf_process_must_not_reach() {
    let dir: PathBuf =
        std::env::temp_dir().join(format!("idris-sandbox-probe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let db = dir.join("core.sqlite");
    std::fs::write(&db, b"stand-in for the core database").unwrap();
    std::fs::set_permissions(&db, std::fs::Permissions::from_mode(0o600)).unwrap();
    let unix = UnixListener::bind(dir.join("bus")).unwrap();
    let tcp = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = tcp.local_addr().unwrap().to_string();
    unix.set_nonblocking(true).unwrap();
    tcp.set_nonblocking(true).unwrap();
    // A process of the same user, standing for the core.
    let mut victim = Command::new("/bin/sleep").arg("60").spawn().unwrap();

    let open = run_child(&dir, &addr, victim.id(), false);
    let has_x32 = open.get(X32).is_some_and(|r| r == "ok");
    for (what, result) in &open {
        if what == X32 && result == "errno 38" {
            continue; // no x32 in this kernel: nothing to deny
        }
        assert_eq!(result, "ok", "without the sandbox: {what}");
    }
    let _ = std::fs::remove_file(dir.join("new"));

    let closed = run_child(&dir, &addr, victim.id(), true);
    println!("{closed:#?}");
    assert_eq!(
        open.keys().collect::<Vec<_>>(),
        closed.keys().collect::<Vec<_>>()
    );
    for (what, result) in &closed {
        assert_ne!(result, "ok", "in the sandbox: {what}");
    }
    // Which layer stopped what: Landlock answers EACCES (13), seccomp EPERM
    // (1), RLIMIT_NPROC EAGAIN (11) before execve is reached.
    for (what, errno) in [
        ("read the core database", 13),
        ("chmod the core database", 1),
        ("truncate the core database", 1),
        ("connect to a UNIX socket", 1),
        ("connect over TCP", 1),
        ("set another process's limit", 1),
        ("set another process's priority", 1),
    ] {
        assert_eq!(closed[what], format!("errno {errno}"), "{what}");
    }
    if has_x32 {
        assert_eq!(closed[X32], "errno 1");
    }
    assert!(!dir.join("new").exists());

    let _ = victim.kill();
    let _ = victim.wait();
    drop((unix, tcp));
    assert_eq!(
        std::fs::read(&db).unwrap(),
        b"stand-in for the core database"
    );
    assert_eq!(
        std::fs::metadata(&db).unwrap().permissions().mode() & 0o777,
        0o600
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A descriptor left open without CLOEXEC by whoever started the process
/// (the CI runner did) is closed by the worker's first step.
#[test]
fn inherited_descriptors_are_closed() {
    let db = std::env::temp_dir().join(format!("idris-sandbox-fd-{}", std::process::id()));
    std::fs::write(&db, b"stand-in for the core database").unwrap();
    // The shell opens descriptor 7 without CLOEXEC and execs the child.
    let out = Command::new("/bin/sh")
        .arg("-c")
        .arg(r#"exec 7<"$0"; exec "$@""#)
        .arg(&db)
        .arg(std::env::current_exe().unwrap())
        .args(CHILD_ARGS)
        .env(FDS, "1")
        .output()
        .unwrap();
    std::fs::remove_file(&db).unwrap();
    assert!(out.status.success(), "{out:?}");
    let p = parse(out.stdout);
    assert!(p["before"].contains('7'), "{p:?}");
    assert_eq!(p["closed"], "true");
    assert_eq!(p["after"], "[0, 1, 2]");
}

#[test]
fn the_seccomp_program_starts_by_refusing_x32() {
    let program = sandbox::program(std::process::id()).unwrap();
    if cfg!(target_arch = "x86_64") {
        // A = nr; if A >= 0x4000_0000: return ERRNO | EPERM.
        assert_eq!((program[0].code, program[0].k), (0x20, 0));
        assert_eq!((program[1].code, program[1].k), (0x35, 0x4000_0000));
        assert_eq!((program[2].code, program[2].k), (0x06, 0x0005_0001));
    }
    let _ = std::io::stdout().flush();
}
