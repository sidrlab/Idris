// SPDX-License-Identifier: MPL-2.0
//! The Linux sandbox of the pdf process (ADR-0016). Applied by the process to
//! itself after PDFium is loaded and before the document is read; it cannot
//! be lifted afterwards. All parts are required: if one cannot be applied,
//! the process does not touch the document.
//!
//! - rlimits: address space, CPU time, no files written, no new processes,
//!   few descriptors, no core dump; the process is not dumpable, so neither
//!   a core file nor a same-user ptrace sees the document;
//! - Landlock: every file system and network access it knows is denied, with
//!   no exceptions (the process has its stdin and stdout and needs nothing
//!   else); abstract UNIX sockets and signals outside the sandbox are scoped
//!   where the kernel has them. Landlock ABI 1 (Linux 5.13) is the minimum;
//! - seccomp: a deny list of system calls that reach other processes, the
//!   network, the kernel keyring and the riskiest kernel interfaces.
//!
//! Why a deny list, not an allow list: the process runs on the user's glibc,
//! whose system calls differ between distributions and versions; an allow
//! list would break on some of them. What a deny list misses, Landlock and
//! the rlimits still bound (ADR-0016, residual risks).

use std::collections::BTreeMap;

use idris_pdf::protocol::ProcessLimits;
use landlock::{ABI, Access, AccessFs, AccessNet, Ruleset, RulesetAttr, RulesetStatus, Scope};
use rustix::process::{DumpableBehavior, Resource, Rlimit, set_dumpable_behavior, setrlimit};
use seccompiler::{BpfProgram, SeccompAction, SeccompFilter, TargetArch, sock_filter};

/// Which part of the sandbox failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SandboxError {
    Rlimit(&'static str),
    Dumpable,
    /// Landlock is missing, disabled, or enforced nothing.
    Landlock,
    Seccomp,
}

/// Applies the whole sandbox to the calling process. Call it while the
/// process has one thread: seccomp and Landlock bind the calling thread and
/// the threads it creates later.
pub fn enter(limits: &ProcessLimits) -> Result<(), SandboxError> {
    rlimits(limits)?;
    set_dumpable_behavior(DumpableBehavior::NotDumpable).map_err(|_| SandboxError::Dumpable)?;
    landlock()?;
    seccomp()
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

/// The denied system calls of this architecture.
fn denied() -> Vec<i64> {
    use libc::*;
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
        // Other processes: their memory, descriptors and signals.
        SYS_ptrace,
        SYS_process_vm_readv,
        SYS_process_vm_writev,
        SYS_pidfd_open,
        SYS_pidfd_getfd,
        SYS_pidfd_send_signal,
        SYS_kill,
        SYS_tkill,
        SYS_rt_sigqueueinfo,
        SYS_rt_tgsigqueueinfo,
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
    calls.extend([SYS_fork, SYS_vfork]);
    calls
}

#[cfg(target_arch = "x86_64")]
const ARCH: TargetArch = TargetArch::x86_64;
#[cfg(target_arch = "aarch64")]
const ARCH: TargetArch = TargetArch::aarch64;

/// EPERM for a denied call: PDFium and glibc see an ordinary error.
const DENY: SeccompAction = SeccompAction::Errno(libc::EPERM as u32);

/// The seccomp program: the deny list compiled by seccompiler, on x86_64
/// preceded by a refusal of every x32 call. x32 calls carry the x86_64
/// audit architecture and the numbers with bit 30 set, so a deny list by
/// number alone would let `socket` through as `socket | 0x4000_0000` on a
/// kernel with x32 enabled. Other architectures (i386 on x86_64, AArch32 on
/// aarch64) fail the architecture check of seccompiler and kill the process.
pub fn program() -> Result<BpfProgram, SandboxError> {
    let rules: BTreeMap<i64, Vec<seccompiler::SeccompRule>> =
        denied().into_iter().map(|nr| (nr, vec![])).collect();
    let filter = SeccompFilter::new(rules, SeccompAction::Allow, DENY, ARCH)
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

fn seccomp() -> Result<(), SandboxError> {
    seccompiler::apply_filter(&program()?).map_err(|_| SandboxError::Seccomp)
}
