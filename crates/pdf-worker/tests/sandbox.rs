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
const SECCOMP: &str = "IDRIS_SANDBOX_PROBE_SECCOMP_ONLY";
const CLASSES: &str = "IDRIS_SANDBOX_PROBE_CLASSES";

/// Raw calls the probe needs.
#[expect(
    unsafe_code,
    reason = "safe Rust does not offer these calls; test code only"
)]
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

    fn result(r: i64) -> std::io::Result<i64> {
        if r >= 0 {
            Ok(r)
        } else {
            Err(std::io::Error::last_os_error())
        }
    }

    /// tgkill(pid, pid, 0): only the permission check, no signal.
    pub fn tgkill0(pid: i32) -> std::io::Result<i64> {
        // SAFETY: integer arguments only.
        result(unsafe { libc::syscall(libc::SYS_tgkill, pid, pid, 0) })
    }

    /// sched_setaffinity of `pid` to its own current mask.
    pub fn set_affinity(pid: i32) -> std::io::Result<i64> {
        // SAFETY: a zeroed cpu_set_t is valid; the pointers are to it and
        // live for the calls.
        unsafe {
            let mut set: libc::cpu_set_t = std::mem::zeroed();
            let size = std::mem::size_of::<libc::cpu_set_t>();
            if libc::sched_getaffinity(pid, size, &mut set) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            result(libc::sched_setaffinity(pid, size, &set) as i64)
        }
    }

    /// shmget of a private segment, removed again at once.
    pub fn shmget() -> std::io::Result<i64> {
        // SAFETY: integer arguments; IPC_RMID takes no buffer.
        unsafe {
            let id = libc::shmget(libc::IPC_PRIVATE, 4096, 0o600);
            let made = result(id.into())?;
            libc::shmctl(id, libc::IPC_RMID, std::ptr::null_mut());
            Ok(made)
        }
    }

    /// fcntl(fd, cmd, arg) with an integer argument.
    pub fn fcntl(fd: i32, cmd: i32, arg: i64) -> std::io::Result<i64> {
        // SAFETY: the commands used take an integer argument.
        result(unsafe { libc::fcntl(fd, cmd, arg) } as i64)
    }

    /// FS_IOC_SETFLAGS of the file to its own current flags. ENOTTY or
    /// EOPNOTSUPP when the file system has no such flags.
    pub fn set_inode_flags(fd: i32) -> std::io::Result<i64> {
        let mut flags: libc::c_long = 0;
        // SAFETY: the pointer is to a c_long that lives for both calls.
        unsafe {
            result(libc::ioctl(fd, libc::FS_IOC_GETFLAGS, &mut flags) as i64)?;
            result(libc::ioctl(fd, libc::FS_IOC_SETFLAGS, &flags) as i64)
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
    let len = std::fs::metadata(&db).map_or(0, |m| i64::try_from(m.len()).unwrap());
    #[cfg_attr(
        not(target_arch = "x86_64"),
        expect(unused_mut, reason = "a probe is added on x86_64 alone")
    )]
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

/// Calls that only seccomp stops: on a kernel with Landlock ABI 6 or more
/// the full sandbox would stop some of them twice and hide a gap.
fn seccomp_probes(dir: &Path, victim: i32) -> BTreeMap<&'static str, String> {
    let pid = Pid::from_raw(victim).unwrap();
    let (pipe, _w) = std::io::pipe().unwrap();
    let fd = std::os::fd::AsRawFd::as_raw_fd(&pipe);
    let input = std::fs::File::open(dir.join("core.sqlite")).unwrap();
    let ifd = std::os::fd::AsRawFd::as_raw_fd(&input);
    BTreeMap::from([
        (
            "signal another process (tgkill)",
            outcome(raw::tgkill0(victim)),
        ),
        (
            "set another process's CPUs",
            outcome(raw::set_affinity(victim)),
        ),
        (
            "set another process's limit",
            outcome(
                prlimit(
                    Some(pid),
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
            outcome(setpriority_process(Some(pid), 19).map_err(std::io::Error::from)),
        ),
        ("SysV shared memory", outcome(raw::shmget())),
        (
            "F_SETOWN to another process",
            outcome(raw::fcntl(fd, 8, i64::from(victim))),
        ),
        ("F_SETSIG", outcome(raw::fcntl(fd, 10, 9))),
        ("F_SETLEASE", outcome(raw::fcntl(ifd, libc::F_SETLEASE, 0))),
        (
            "inode flags of the input",
            outcome(raw::set_inode_flags(ifd)),
        ),
        (
            "chmod the core database",
            outcome(std::fs::set_permissions(
                dir.join("core.sqlite"),
                std::fs::Permissions::from_mode(0o600),
            )),
        ),
        (
            "connect to a UNIX socket",
            outcome(UnixStream::connect(dir.join("bus"))),
        ),
    ])
}

/// Not a test of its own: the body of the child. Without the variables it
/// does nothing.
#[test]
fn probe_child() {
    if std::env::var_os(FDS).is_some() {
        // Which descriptors are open before and after the worker's first step.
        println!("PROBE before: {:?}", sandbox::open_descriptors().unwrap());
        println!("PROBE closed: {:?}", sandbox::close_inherited_descriptors());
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
    if std::env::var_os(SECCOMP).is_some() {
        // Only the seccomp layer, as on a kernel without Landlock ABI 6.
        let program = sandbox::program(std::process::id()).unwrap();
        seccompiler::apply_filter_all_threads(&program).unwrap();
    }
    if std::env::var_os(CLASSES).is_some() {
        for (what, result) in seccomp_probes(Path::new(&dir), victim) {
            println!("PROBE {what}: {result}");
        }
        return;
    }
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
    assert_eq!(p["closed"], "Ok(())");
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

/// Each class of calls that seccomp alone must stop: with only the seccomp
/// program, as on a Linux kernel before 6.12 (75-R2-01, 75-R2-02).
#[test]
fn seccomp_alone_denies_each_class() {
    let dir: PathBuf =
        std::env::temp_dir().join(format!("idris-sandbox-seccomp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let db = dir.join("core.sqlite");
    std::fs::write(&db, b"stand-in for the core database").unwrap();
    std::fs::set_permissions(&db, std::fs::Permissions::from_mode(0o600)).unwrap();
    let unix = UnixListener::bind(dir.join("bus")).unwrap();
    unix.set_nonblocking(true).unwrap();
    let mut victim = Command::new("/bin/sleep").arg("60").spawn().unwrap();
    let run = |seccomp: bool| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.args(CHILD_ARGS)
            .env(DIR, &dir)
            .env(TCP, "127.0.0.1:9")
            .env(VICTIM, victim.id().to_string())
            .env(CLASSES, "1");
        if seccomp {
            cmd.env(SECCOMP, "1");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{out:?}");
        parse(out.stdout)
    };
    let open = run(false);
    let closed = run(true);
    println!("{closed:#?}");
    let _ = victim.kill();
    let _ = victim.wait();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(open.len(), 11, "{open:?}");
    assert_eq!(
        open.keys().collect::<Vec<_>>(),
        closed.keys().collect::<Vec<_>>()
    );
    for (what, result) in &open {
        // A file system without inode flags (ENOTTY 25, EOPNOTSUPP 95) has
        // nothing to deny.
        if what == "inode flags of the input" && (result == "errno 25" || result == "errno 95") {
            continue;
        }
        assert_eq!(result, "ok", "without seccomp: {what}");
        assert_eq!(closed[what], "errno 1", "with seccomp: {what}");
    }
}
