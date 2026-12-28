//! Minimal examples of the gaps found in step 12.1a. Not a part of the slice.

/// `slice::Iter::find`: the signature itself is rejected, also when `find` is opaque.
pub fn gap_find(x: &[u8], k: u8) -> Option<&u8> {
    x.iter().find(|e| **e == k)
}

/// `Result::ok`: only the body from std is rejected.
pub fn gap_ok(r: Result<u8, u8>) -> Option<u8> {
    r.ok()
}
