// SPDX-License-Identifier: MPL-2.0
//! The Linux sandbox of the pdf process (ADR-0016). Applied by the process to
//! itself after PDFium is loaded and before the document is read; it cannot
//! be lifted afterwards. All parts are required: if one cannot be applied,
//! the process does not touch the document.
//!
//! - the process has one thread and dies with its parent;
//! - rlimits: address space, CPU time, no files written, no new processes,
//!   few descriptors, no core dump; the process is not dumpable, so neither
//!   a core file nor a same-user ptrace sees the document;
//! - Landlock: every file system and network access it knows is denied, with
//!   no exceptions (the process has its stdin and stdout and needs nothing
//!   else); abstract UNIX sockets and signals outside the sandbox are scoped
//!   where the kernel has them. Landlock ABI 1 (Linux 5.13) is the minimum;
//! - seccomp: a deny list of system calls that reach other processes (their
//!   memory, signals, limits, priority, SysV IPC), the network, the kernel
//!   keyring, file metadata and size that Landlock does not cover (mode,
//!   owner, times, extended attributes, inode flags; truncate below Landlock
//!   ABI 3), signals through descriptor ownership (fcntl F_SETOWN, F_SETSIG),
//!   and the riskiest kernel interfaces. Calls that name a process are allowed
//!   only for the process itself.
//!
//! Why a deny list, not an allow list: the process runs on the user's glibc,
//! whose system calls differ between distributions and versions; an allow
//! list would break on some of them. A deny list can miss a call; ADR-0016
//! names this residual risk. Each class found so far is in the list and in
//! the seccomp-only probe of `tests/sandbox.rs`.

use std::collections::BTreeMap;

use idris_pdf::protocol::ProcessLimits;
use landlock::{ABI, Access, AccessFs, AccessNet, Ruleset, RulesetAttr, RulesetStatus, Scope};
use rustix::process::{
    DumpableBehavior, Resource, Rlimit, Signal, set_dumpable_behavior,
    set_parent_process_death_signal, setrlimit,
};
use seccompiler::{
    BpfProgram, SeccompAction, SeccompCmpArgLen, SeccompCmpOp, SeccompCondition, SeccompFilter,
    SeccompRule, TargetArch, sock_filter,
};

/// Closes every descriptor above 2, then checks that only 0, 1 and 2 are
/// open. Call it first in `main`, before anything opens a descriptor.
///
/// A launcher can leave a descriptor open without CLOEXEC — the CI runner
/// did (2026-12-13) — and the core's own process may leak one (its
/// database, a D-Bus connection). Such a descriptor would pass every rule of
/// the sandbox, which only stops new opens. Safe Rust cannot close a
/// descriptor it does not own, so this is the one `unsafe` call of the
/// product (ADR-0016).
pub fn close_inherited_descriptors() -> Result<(), SandboxError> {
    if !close_above_stderr() {
        // No close_range (Linux before 5.9) or a seccomp profile around us
        // that denies it.
        return Err(SandboxError::CloseRange);
    }
    if !only_standard_descriptors() {
        return Err(SandboxError::ExtraDescriptor);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "std has no close_range; the owner's ok in #75 (ADR-0016)"
)]
fn close_above_stderr() -> bool {
    // SAFETY: called at the start of `main`, when nothing in this process
    // owns a descriptor above 2: std opens none before `main` (it may only
    // reopen 0–2 on /dev/null), and no File, OwnedFd or library handle
    // exists yet. So no owner is left with a closed or reused descriptor.
    // close_range(2) is in Linux 5.9; the sandbox needs 5.13 for Landlock.
    let r = unsafe { libc::syscall(libc::SYS_close_range, 3u32, u32::MAX, 0u32) };
    r == 0
}

/// Only 0, 1 and 2 are open (besides the directory being listed).
pub fn only_standard_descriptors() -> bool {
    open_descriptors().is_some_and(|fds| fds == [0, 1, 2])
}

/// The open descriptors of this process, without the one that lists them.
pub fn open_descriptors() -> Option<Vec<u32>> {
    let own = format!("/proc/{}/fd", std::process::id());
    let mut fds = Vec::new();
    for e in std::fs::read_dir("/proc/self/fd").ok()? {
        let e = e.ok()?;
        if std::fs::read_link(e.path()).is_ok_and(|t| t.as_os_str() == own.as_str()) {
            continue;
        }
        fds.push(e.file_name().to_str()?.parse().ok()?);
    }
    fds.sort_unstable();
    Some(fds)
}

/// Which part of the sandbox failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SandboxError {
    Rlimit(&'static str),
    Dumpable,
    /// Landlock is missing, disabled, or enforced nothing.
    Landlock,
    Seccomp,
    /// More than one thread before the sandbox.
    Threads,
    /// close_range failed.
    CloseRange,
    /// A descriptor above 2 is still open after close_range.
    ExtraDescriptor,
    /// The death signal of the parent could not be set.
    Parent,
}

/// Applies the whole sandbox to the calling process. The process must have
/// one thread: Landlock and seccomp bind the calling thread and the threads
/// it creates later, so this is checked first.
pub fn enter(limits: &ProcessLimits) -> Result<(), SandboxError> {
    if !single_thread() {
        return Err(SandboxError::Threads);
    }
    restrict(limits)
}

/// The sandbox without the check for one thread: Landlock binds only the
/// calling thread. [`enter`] is the worker's way in; the tests call this one
/// from a thread of the test harness.
pub fn restrict(limits: &ProcessLimits) -> Result<(), SandboxError> {
    // The process dies with the core and never outlives it.
    set_parent_process_death_signal(Some(Signal::KILL)).map_err(|_| SandboxError::Parent)?;
    rlimits(limits)?;
    set_dumpable_behavior(DumpableBehavior::NotDumpable).map_err(|_| SandboxError::Dumpable)?;
    landlock()?;
    seccomp(std::process::id())
}

fn single_thread() -> bool {
    std::fs::read_dir("/proc/self/task").is_ok_and(|d| d.count() == 1)
}

fn rlimits(limits: &ProcessLimits) -> Result<(), SandboxError> {
    let set = |resource, soft: u64, hard: u64, name| {
        setrlimit(
            resource,
            Rlimit {
                current: Some(soft),
                maximum: Some(hard),
            },
        )
        .map_err(|_| SandboxError::Rlimit(name))
    };
    set(Resource::As, limits.memory, limits.memory, "AS")?;
    // SIGXCPU at the soft limit, SIGKILL a second later.
    let cpu = limits.cpu_seconds.max(1);
    set(Resource::Cpu, cpu, cpu + 1, "CPU")?;
    set(Resource::Fsize, 0, 0, "FSIZE")?;
    set(Resource::Core, 0, 0, "CORE")?;
    set(Resource::Nproc, 0, 0, "NPROC")?;
    set(Resource::Nofile, 16, 16, "NOFILE")
}

fn landlock() -> Result<(), SandboxError> {
    let abi = ABI::V10;
    let status = Ruleset::default()
        .handle_access(AccessFs::from_all(abi))
        .and_then(|r| r.handle_access(AccessNet::from_all(abi)))
        .and_then(|r| r.scope(Scope::from_all(abi)))
        .and_then(|r| r.create())
        .and_then(|r| r.restrict_self())
        .map_err(|_| SandboxError::Landlock)?;
    // Best effort over the ABI versions, but at least ABI 1 (reading and
    // writing files) enforced, and no_new_privs set.
    if status.ruleset == RulesetStatus::NotEnforced || !status.no_new_privs {
        return Err(SandboxError::Landlock);
    }
    Ok(())
}

// Numbers from 424 on are the same on every architecture; libc 0.2.191 has
// them only for some.
const SYS_FCHMODAT2: i64 = 452;
const SYS_SETXATTRAT: i64 = 463;
const SYS_REMOVEXATTRAT: i64 = 466;
// The same on x86_64 and aarch64 (asm-generic fcntl.h, linux/fs.h); libc
// 0.2.191 does not have them for these targets.
const F_SETOWN_: u64 = 8;
const F_SETSIG_: u64 = 10;
const F_SETOWN_EX_: u64 = 15;
/// _IOW('X', 32, struct fsxattr), 28 bytes.
const FS_IOC_FSSETXATTR_: u64 = 0x401c_5820;

/// The system calls denied whatever their arguments.
fn denied() -> Vec<i64> {
    use libc::*;
    #[cfg_attr(
        not(target_arch = "x86_64"),
        expect(unused_mut, reason = "calls are added on x86_64 alone")
    )]
    let mut calls = vec![
        // Network and IPC: the Secret Service is reached over D-Bus, a UNIX
        // socket; the process has no socket and cannot make one.
        SYS_socket,
        SYS_socketpair,
        SYS_connect,
        SYS_bind,
        SYS_listen,
        SYS_accept,
        SYS_accept4,
        // SysV IPC: segments, queues and semaphores of other processes of the
        // user (X11 MIT-SHM holds window pixels).
        SYS_shmget,
        SYS_shmat,
        SYS_shmctl,
        SYS_shmdt,
        SYS_msgget,
        SYS_msgsnd,
        SYS_msgrcv,
        SYS_msgctl,
        SYS_semget,
        SYS_semop,
        SYS_semtimedop,
        SYS_semctl,
        // Other processes: their memory, descriptors, signals, priority and
        // placement. prlimit64, sched_set* and tgkill are in `rules`.
        SYS_ptrace,
        SYS_process_vm_readv,
        SYS_process_vm_writev,
        SYS_process_madvise,
        SYS_pidfd_open,
        SYS_pidfd_getfd,
        SYS_pidfd_send_signal,
        SYS_kill,
        SYS_tkill,
        SYS_rt_sigqueueinfo,
        SYS_rt_tgsigqueueinfo,
        SYS_setpriority,
        SYS_ioprio_set,
        SYS_migrate_pages,
        SYS_move_pages,
        SYS_kcmp,
        // File metadata and size, which Landlock does not cover (mode, owner,
        // times, extended attributes in every ABI; truncate below ABI 3) —
        // the core's database must not change through them. Also watching
        // files.
        SYS_fchmod,
        SYS_fchmodat,
        SYS_FCHMODAT2,
        SYS_fchown,
        SYS_fchownat,
        SYS_utimensat,
        SYS_setxattr,
        SYS_lsetxattr,
        SYS_fsetxattr,
        SYS_removexattr,
        SYS_lremovexattr,
        SYS_fremovexattr,
        SYS_SETXATTRAT,
        SYS_REMOVEXATTRAT,
        SYS_truncate,
        SYS_ftruncate,
        SYS_fallocate,
        SYS_inotify_add_watch,
        SYS_fanotify_init,
        SYS_fanotify_mark,
        // New programs and namespaces.
        SYS_execve,
        SYS_execveat,
        SYS_unshare,
        SYS_setns,
        SYS_mount,
        SYS_umount2,
        SYS_pivot_root,
        SYS_chroot,
        // The kernel keyring.
        SYS_keyctl,
        SYS_add_key,
        SYS_request_key,
        // Kernel interfaces with a history of escapes.
        SYS_bpf,
        SYS_perf_event_open,
        SYS_userfaultfd,
        SYS_io_uring_setup,
        SYS_io_uring_enter,
        SYS_io_uring_register,
        SYS_open_by_handle_at,
        SYS_name_to_handle_at,
        SYS_personality,
        SYS_init_module,
        SYS_finit_module,
        SYS_delete_module,
        SYS_kexec_load,
        SYS_reboot,
        SYS_swapon,
        SYS_swapoff,
    ];
    #[cfg(target_arch = "x86_64")]
    calls.extend([
        SYS_fork,
        SYS_vfork,
        SYS_chmod,
        SYS_chown,
        SYS_lchown,
        SYS_utime,
        SYS_utimes,
        SYS_futimesat,
    ]);
    calls
}

/// All seccomp rules for a process whose PID is `own`: the calls of
/// [`denied`] always, and calls that name a process only when it is another
/// one. glibc calls `prlimit64(0, …)` and `abort` calls `tgkill(own, …)`;
/// another PID reaches a process of the same user — `prlimit` with a CPU
/// limit of 0 kills the core (75-R-01).
fn rules(own: u32) -> Result<BTreeMap<i64, Vec<SeccompRule>>, SandboxError> {
    use libc::*;
    let ne = |v: u32| {
        SeccompCondition::new(0, SeccompCmpArgLen::Dword, SeccompCmpOp::Ne, u64::from(v))
            .map_err(|_| SandboxError::Seccomp)
    };
    let rule = |c| SeccompRule::new(c).map_err(|_| SandboxError::Seccomp);
    let mut map: BTreeMap<i64, Vec<SeccompRule>> =
        denied().into_iter().map(|nr| (nr, vec![])).collect();
    for nr in [
        SYS_prlimit64,
        SYS_sched_setaffinity,
        SYS_sched_setscheduler,
        SYS_sched_setparam,
        SYS_sched_setattr,
    ] {
        // Denied when pid != 0 and pid != own.
        map.insert(nr, vec![rule(vec![ne(0)?, ne(own)?])?]);
    }
    map.insert(SYS_tgkill, vec![rule(vec![ne(own)?])?]);
    // fcntl and ioctl by command (arg 1); each rule one command, any of them
    // denies. F_SETOWN with F_SETSIG makes the kernel signal another
    // process when the descriptor is ready: on stdout, read by the core,
    // that is SIGKILL to the core (75-R2-01); Landlock scopes signals only
    // from ABI 6. A lease would hold up the core opening the input file.
    // The ioctls change the inode flags of the input file (75-R2-03).
    let cmd = |v: u64| {
        SeccompCondition::new(1, SeccompCmpArgLen::Dword, SeccompCmpOp::Eq, v)
            .map_err(|_| SandboxError::Seccomp)
            .and_then(|c| rule(vec![c]))
    };
    map.insert(
        SYS_fcntl,
        [F_SETOWN_, F_SETSIG_, F_SETOWN_EX_, F_SETLEASE as u64]
            .into_iter()
            .map(cmd)
            .collect::<Result<_, _>>()?,
    );
    #[expect(
        clippy::unnecessary_cast,
        reason = "Ioctl is c_ulong on glibc, but c_int on musl"
    )]
    let setflags = FS_IOC_SETFLAGS as u64;
    map.insert(
        SYS_ioctl,
        [setflags, FS_IOC_FSSETXATTR_]
            .into_iter()
            .map(cmd)
            .collect::<Result<_, _>>()?,
    );
    Ok(map)
}

#[cfg(target_arch = "x86_64")]
const ARCH: TargetArch = TargetArch::x86_64;
#[cfg(target_arch = "aarch64")]
const ARCH: TargetArch = TargetArch::aarch64;

/// EPERM for a denied call: PDFium and glibc see an ordinary error.
const DENY: SeccompAction = SeccompAction::Errno(libc::EPERM as u32);

/// The seccomp program for a process whose PID is `own`: the rules compiled
/// by seccompiler, on x86_64 preceded by a refusal of every x32 call. x32
/// calls carry the x86_64 audit architecture and the numbers with bit 30
/// set, so rules by number alone would let `socket` through as
/// `socket | 0x4000_0000` on a kernel with x32 enabled. Other architectures
/// (i386 on x86_64, AArch32 on aarch64) fail the architecture check of
/// seccompiler and kill the process.
pub fn program(own: u32) -> Result<BpfProgram, SandboxError> {
    let filter = SeccompFilter::new(rules(own)?, SeccompAction::Allow, DENY, ARCH)
        .map_err(|_| SandboxError::Seccomp)?;
    let program: BpfProgram = filter.try_into().map_err(|_| SandboxError::Seccomp)?;
    if cfg!(target_arch = "x86_64") {
        // BPF: A = seccomp_data.nr; if A >= 0x4000_0000 return ERRNO|EPERM.
        // BPF_LD|BPF_W|BPF_ABS, BPF_JMP|BPF_JGE|BPF_K, BPF_RET|BPF_K.
        const LD_W_ABS: u16 = 0x20;
        const JGE_K: u16 = 0x35;
        const RET_K: u16 = 0x06;
        const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
        let ins = |code, jt, jf, k| sock_filter { code, jt, jf, k };
        let mut x32 = vec![
            ins(LD_W_ABS, 0, 0, 0),
            ins(JGE_K, 0, 1, 0x4000_0000),
            ins(RET_K, 0, 0, SECCOMP_RET_ERRNO | libc::EPERM as u32),
        ];
        x32.extend(program);
        return Ok(x32);
    }
    Ok(program)
}

fn seccomp(own: u32) -> Result<(), SandboxError> {
    // TSYNC as well, although there is one thread (checked in `enter`).
    seccompiler::apply_filter_all_threads(&program(own)?).map_err(|_| SandboxError::Seccomp)
}
