// SPDX-License-Identifier: MPL-2.0
mod common;

use common::{TempDir, ev, policy, sha256};
use idris_core::{PolicyId, Time};
use idris_storage::{Error, PolicyHead, PolicyRevision, Store};

fn publish(store: &mut Store, rev: &PolicyRevision) -> Result<(), Error> {
    let mut tx = store.begin(|| rev.iss)?;
    tx.publish_policy(rev, 0)?;
    tx.commit()
}

#[test]
fn same_body_different_projection() {
    let old = policy(100, &[(ev(1), 50)], &[]);
    let mut next = policy(200, &[(ev(1), 51)], &[]);
    // Synthetic payload, not the E0 codec.
    next.body.extend_from_slice(b" delta=10");
    next.pid = PolicyId(sha256(&next.body));
    next.delta = 10;

    for (theta, delta) in [(51, 10), (50, 10), (50, 20)] {
        let dir = TempDir::new("f024");
        let mut store = Store::open(&dir.db()).unwrap();
        publish(&mut store, &old).unwrap();
        let mut input = next.clone();
        input.rve[0].1 = Time(theta);
        input.delta = delta;
        assert_eq!(input.body, next.body);
        assert_eq!(input.pid, next.pid);
        let result = publish(&mut store, &input);
        let expected = if theta == 51 {
            assert!(matches!(result, Err(Error::RevocationsNotMonotone)));
            &old
        } else {
            result.unwrap();
            &input
        };
        drop(store);
        let store = Store::open(&dir.db()).unwrap();
        assert_eq!(store.watermark().unwrap(), Some(expected.iss));
        assert_eq!(
            store.current_policy().unwrap(),
            Some(PolicyHead {
                pid: expected.pid,
                iss: expected.iss,
                delta: expected.delta,
            })
        );
    }
}
