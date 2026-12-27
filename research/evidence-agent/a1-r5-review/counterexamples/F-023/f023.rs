// SPDX-License-Identifier: MPL-2.0
// Integration test for the P1 storage boundary. No gate or signer is involved.
mod common;

use common::{SCHEMA, TempDir, obj_prefix, sha256};
use idris_core::{PolicyId, Time};
use idris_storage::{Error, PolicyRevision, Store};

#[test]
fn delta_at_signed_boundary() {
    for delta in [(1_u64 << 63) - 1, 1_u64 << 63] {
        let dir = TempDir::new("f023");
        let mut store = Store::open(&dir.db()).unwrap();
        let iss = 1_u64;
        assert!(iss.checked_add(delta).is_some());

        // Synthetic field order from §5.1, omitting pid (§16.1 S2).
        let mut body = obj_prefix("idris:e0:policy", SCHEMA);
        for field in [iss, delta, 0, 0, 0, 0, 0, 0] {
            body.extend_from_slice(&field.to_be_bytes());
        }
        let rev = PolicyRevision {
            pid: PolicyId(sha256(&body)),
            schema: SCHEMA,
            iss: Time(iss),
            delta,
            body,
            rve: vec![],
            rva: vec![],
        };

        let mut tr = store.begin(|| Time(iss)).unwrap();
        let result = tr.publish_policy(&rev, 0);
        if delta < 1_u64 << 63 {
            result.unwrap();
            tr.commit().unwrap();
            let head = store.current_policy().unwrap().unwrap();
            assert_eq!((head.pid, head.iss, head.delta), (rev.pid, rev.iss, delta));
            assert_eq!(store.watermark().unwrap(), Some(Time(iss)));
        } else {
            assert!(matches!(result, Err(Error::OutOfRange)));
            assert!(matches!(tr.commit(), Err(Error::Poisoned)));
            assert_eq!(store.current_policy().unwrap(), None);
            assert_eq!(store.watermark().unwrap(), None);
        }
    }
}
