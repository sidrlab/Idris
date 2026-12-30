// SPDX-License-Identifier: MPL-2.0
//! The secret half of the release key.

use std::fmt;

use ed25519_dalek::{Signer, SigningKey};
use zeroize::Zeroizing;

/// The seed of the release key, the 32 bytes of the secret key of RFC 8032. It is wiped
/// when dropped, is neither printed nor cloned, and lies on the heap, so that a move leaves
/// no copy behind.
pub struct Seed(Box<Zeroizing<[u8; 32]>>);

impl Seed {
    /// 32 random bytes of the OS; `None` if it gives none.
    pub(crate) fn random() -> Option<Seed> {
        let mut seed = Seed::zero();
        getrandom::fill(&mut seed.0[..]).ok()?;
        Some(seed)
    }

    /// The seed of these bytes, for a [`KeyStore`](crate::KeyStore) that reads it back;
    /// `None` if they are not 32. Wiping `b` is for the caller.
    #[must_use]
    pub fn from_slice(b: &[u8]) -> Option<Seed> {
        let b: &[u8; 32] = b.try_into().ok()?;
        let mut seed = Seed::zero();
        seed.0.copy_from_slice(b);
        Some(seed)
    }

    /// Another seed of the same bytes, for the thread that keeps it.
    #[cfg(target_os = "linux")]
    pub(crate) fn copy(&self) -> Seed {
        let mut seed = Seed::zero();
        seed.0.copy_from_slice(self.as_bytes());
        seed
    }

    fn zero() -> Seed {
        Seed(Box::new(Zeroizing::new([0; 32])))
    }

    /// The bytes, for a [`KeyStore`](crate::KeyStore) that keeps them.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// The public key, in the encoding of RFC 8032.
    pub(crate) fn public(&self) -> [u8; 32] {
        self.key().verifying_key().to_bytes()
    }

    /// The signature of `message` by RFC 8032.
    pub(crate) fn sign(&self, message: &[u8]) -> [u8; 64] {
        self.key().sign(message).to_bytes()
    }

    /// It is wiped when dropped too.
    fn key(&self) -> SigningKey {
        SigningKey::from_bytes(self.as_bytes())
    }
}

impl fmt::Debug for Seed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Seed(..)")
    }
}
