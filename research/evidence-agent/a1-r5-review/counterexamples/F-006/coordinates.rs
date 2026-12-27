// SPDX-License-Identifier: MPL-2.0
// Append to crates/storage/tests/audit.rs in a temporary P1 checkout.
#[test]
fn f006_coordinates() {
    const H: u64 = 1 << 63;
    for n in [H - 1, H] {
        for shown in [
            Shown::Page(n),
            Shown::Range { off: n, len: 1 },
            Shown::Range { off: 0, len: n },
        ] {
            let dir = TempDir::new("f006");
            let (mut store, p) = published(&dir);
            let d = decision(Op::Offline, rev(7), p.pid, Outcome::Allow);
            let mut tr = store.begin(|| Time(150)).unwrap();
            let e = Execution {
                decision: tr.decide(&d).unwrap(),
                ctx: d.ctx,
                op: d.op,
                obj: d.obj,
                ppid: p.pid,
                shown,
            };
            let result = tr.execute(&e);
            println!("{shown:?} => {result:?}");
            if n < H {
                result.unwrap();
                tr.commit().unwrap();
                let log = store.audit_records().unwrap();
                assert_eq!(log.len(), 3);
                assert_eq!(log[2].event, AuditEvent::Exec(e));
            } else {
                assert!(matches!(result, Err(Error::OutOfRange)));
                assert!(tr.commit().is_err());
                let log = store.audit_records().unwrap();
                assert_eq!(log.len(), 1);
                assert_eq!(log[0].event, AuditEvent::PolicyPublished { ppid: p.pid });
            }
        }
    }
}
