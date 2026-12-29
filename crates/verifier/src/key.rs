// SPDX-License-Identifier: Apache-2.0
//! The public key of a release and the rule of its signature.

use ed25519_dalek::{Signature, VerifyingKey};
use sha2::{Digest as _, Sha256};

use crate::{Digest, SCHEMA};

/// A public key of Ed25519 that may be trusted.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ReleaseKey {
    key: VerifyingKey,
    id: Digest,
}

impl ReleaseKey {
    /// The key with the encoding `b` of RFC 8032, section 5.1.2. `None` if `b` is not the
    /// canonical encoding of a point of the curve, or if the point is of small order: a
    /// signature under such a key holds for almost any message.
    #[must_use]
    pub fn from_bytes(b: &[u8; 32]) -> Option<Self> {
        let key = VerifyingKey::from_bytes(b).ok()?;
        // The library reads y modulo p, and x = 0 with either sign. Two encodings of one
        // key would have two key_id.
        if key.to_edwards().compress().as_bytes() != b || key.is_weak() {
            return None;
        }
        let object = Sha256::new()
            .chain_update((LABEL.len() as u64).to_be_bytes())
            .chain_update(LABEL)
            .chain_update(SCHEMA.to_be_bytes())
            .chain_update((b.len() as u64).to_be_bytes())
            .chain_update(b);
        let id = object.finalize().into();
        Some(ReleaseKey { key, id })
    }

    /// The key_id: the address of the object `idris:e0:release-key` with the 32 bytes.
    #[must_use]
    pub fn id(&self) -> Digest {
        self.id
    }

    /// Whether `signature` is one of `message` under this key by the only rule of the
    /// product: S is below the order of the group, R is not of small order, and the bytes
    /// of R are exactly those computed, without the cofactor.
    pub(crate) fn signed(&self, message: &[u8], signature: &[u8; 64]) -> bool {
        let signature = Signature::from_bytes(signature);
        self.key.verify_strict(message, &signature).is_ok()
    }
}

const LABEL: &str = "idris:e0:release-key";
