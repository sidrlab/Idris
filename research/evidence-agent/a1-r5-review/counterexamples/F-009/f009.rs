// SPDX-License-Identifier: MPL-2.0
//! Linux integration test for the P1 storage snapshot. Only the caller and
//! transport are synthetic. A successful test reproduces the gap.
mod common;

use common::{TempDir, policy, sha256};
use idris_core::{Context, Op, PolicyId, PurpId, RevId, SubjId, TerrId, Time};
use idris_storage::{AuditEvent, AuditRecord, Decision, Execution, Outcome, Shown, Store};
use std::{env, io::ErrorKind, os::unix::net::UnixDatagram, path::Path, process, sync::Mutex};

const TEXT: &[u8] = b"Q";

// One matching Allow per operation, no revocations or Deny. Clock ticks
// advance only at explicit scheduling points, including across send_to.
fn display(dir: &Path, offline: u64, vu: u64, send_at: Option<u64>) {
    let mut p = policy(10, &[], &[]);
    p.delta = 20;
    p.body
        .extend(format!(" delta=20 storage=30 offline={offline} citation={vu}").bytes());
    p.pid = PolicyId(sha256(&p.body));
    let core = Mutex::new(Store::open(&dir.join("core.sqlite")).unwrap());
    let socket = UnixDatagram::unbound().unwrap();
    let mut store = core.lock().unwrap();
    let mut publish = store.begin(|| Time(10)).unwrap();
    publish.publish_policy(&p, 0).unwrap();
    publish.commit().unwrap();
    drop(store);

    let mut store = core.lock().unwrap();
    let mut clock = 19;
    let mut tr = store.begin(|| Time(clock)).unwrap();
    let t = tr.time().0;
    assert!(18 <= t && t < vu && (p.iss.0..p.iss.0 + p.delta).contains(&t));
    let ctx = Context {
        subj: SubjId(1),
        ter: TerrId(0),
        pur: PurpId(1),
    };
    let obj = RevId(sha256(b"synthetic revision"));
    for (op, until, shown) in [
        (Op::Storage, 30, Shown::Object),
        (Op::Offline, offline, Shown::Unit(sha256(TEXT))),
    ] {
        assert!(t < until);
        let decision = tr
            .decide(&Decision {
                op,
                ctx,
                obj,
                ppid: p.pid,
                outcome: Outcome::Allow,
                lease: Time(until),
            })
            .unwrap();
        tr.execute(&Execution {
            decision,
            ctx,
            op,
            obj,
            ppid: p.pid,
            shown,
        })
        .unwrap();
    }
    tr.commit().unwrap();
    let Some(next) = send_at else {
        process::exit(77)
    };
    clock = next; // Pause after COMMIT, still holding the mutex.
    assert!(clock >= t);
    assert_eq!(socket.send_to(TEXT, dir.join("ipc")).unwrap(), TEXT.len());
    println!(
        "offline={offline} vu={vu} send={clock} permitted={} valid_q={}",
        clock < offline,
        clock < vu
    );
    drop(store);
}

fn observe(offline: u64, vu: u64, send_at: Option<u64>) -> Vec<AuditRecord> {
    let dir = TempDir::new("f009");
    let receiver = UnixDatagram::bind(dir.path().join("ipc")).unwrap();
    receiver.set_nonblocking(true).unwrap();
    if send_at.is_some() {
        display(dir.path(), offline, vu, send_at);
    } else {
        assert_eq!((offline, vu), (20, 28));
        let status = process::Command::new(env::current_exe().unwrap())
            .args(["--exact", "boundary"])
            .env("F009_EXIT_DIR", dir.path())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(77));
    }
    let mut buf = [0; 16];
    if send_at.is_some() {
        let n = receiver.recv(&mut buf).unwrap();
        assert_eq!(&buf[..n], TEXT);
    }
    assert_eq!(
        receiver.recv(&mut buf).unwrap_err().kind(),
        ErrorKind::WouldBlock
    );
    let store = Store::open(&dir.db()).unwrap();
    assert_eq!(store.watermark().unwrap(), Some(Time(19)));
    let log = store.audit_records().unwrap();
    assert_eq!(log.len(), 5);
    assert!(log[1..].iter().all(|r| r.t == Time(19)));
    assert!(
        matches!(log[4].event, AuditEvent::Exec(e) if e.op == Op::Offline && e.shown == Shown::Unit(sha256(TEXT)))
    );
    log
}

#[test]
fn boundary() {
    if let Some(dir) = env::var_os("F009_EXIT_DIR") {
        display(Path::new(&dir), 20, 28, None);
        unreachable!();
    }
    for (offline, vu) in [(20, 28), (28, 20), (20, 20)] {
        let early = observe(offline, vu, Some(19));
        assert_eq!(early, observe(offline, vu, Some(20)));
        if (offline, vu) == (20, 28) {
            assert_eq!(early, observe(offline, vu, None));
        }
    }
}
