// SPDX-License-Identifier: MPL-2.0
//! The package that the app brings along: the pair 2832482 (fixtures/source). build.rs has this
//! file too, so the policy of the app is made from the same bytes.

use idris_package::{Package, Refusal, read_package};

macro_rules! file {
    ($path:literal) => {
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../fixtures/source/islamhouse-2832482/",
            $path
        ))
    };
}

/// The package, read and checked.
pub fn package() -> Result<Package, Refusal> {
    read_package(file!("manifest.json").to_vec(), |path| match path {
        "transcription/text.txt" => Some(file!("transcription/text.txt").to_vec()),
        "facsimile/ar-almuqadimat-alajrumia.pdf" => {
            Some(file!("facsimile/ar-almuqadimat-alajrumia.pdf").to_vec())
        }
        _ => None,
    })
}
