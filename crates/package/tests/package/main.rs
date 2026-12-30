// SPDX-License-Identifier: MPL-2.0
//! The reading of a book package against docs/specs/book-package.md and its examples.
//! Broken packages are made here from the pair 2832482. The addresses come from the
//! examples, where a program in Python counted them, not from this crate.

mod addresses;
mod form;
mod policy;
mod refusals;

use std::collections::BTreeMap;
use std::path::Path;

use idris_core::Digest;
use idris_package::{Package, Refusal, read_package};
use serde_json::Value;
use sha2::{Digest as _, Sha256};

const PDF: &str = "/facsimile_revision";
/// The text revision `letters`, the one that the pair names.
const TEXT: &str = "/text_revisions/1";
const ANCHORS: &str = "/text_revisions/1/page_anchors";
/// The line of `storage`.
const STORAGE: &str = "/rights/3";

/// A package that a test can break: the manifest as a value, and the files by path.
#[derive(Clone)]
struct Book {
    manifest: Value,
    files: BTreeMap<String, Vec<u8>>,
}

/// The pair 2832482 as it is in git.
fn pair() -> Book {
    let dir =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/source/islamhouse-2832482");
    let file = |path: &str| std::fs::read(dir.join(path)).unwrap();
    let manifest: Value = serde_json::from_slice(&file("manifest.json")).unwrap();
    let files = [PDF, TEXT].map(|at| {
        let path = manifest.pointer(at).unwrap()["path"]
            .as_str()
            .unwrap()
            .to_owned();
        let bytes = file(&path);
        (path, bytes)
    });
    Book {
        manifest,
        files: files.into(),
    }
}

impl Book {
    /// The object of the manifest at the JSON pointer `at`, or any other value there.
    fn at(&mut self, at: &str) -> &mut Value {
        self.manifest
            .pointer_mut(at)
            .unwrap_or_else(|| panic!("no {at}"))
    }

    fn path(&mut self, at: &str) -> String {
        self.at(at)["path"].as_str().unwrap().to_owned()
    }

    fn file(&mut self, at: &str) -> &mut Vec<u8> {
        let path = self.path(at);
        self.files.get_mut(&path).unwrap()
    }

    /// Put `bytes` in the place of the file and make its checksum and its length right,
    /// so that only what is in it can be refused.
    fn replace(&mut self, at: &str, bytes: Vec<u8>) {
        self.at(at)["sha256"] = hex(&Sha256::digest(&bytes)).into();
        if at == PDF {
            self.at(at)["bytes"] = bytes.len().into();
        } else {
            self.at(at)["scalars"] = String::from_utf8_lossy(&bytes).chars().count().into();
        }
        *self.file(at) = bytes;
    }

    fn json(&self) -> String {
        self.manifest.to_string()
    }

    fn read_as(&self, manifest: impl Into<Vec<u8>>) -> Result<Package, Refusal> {
        read_package(manifest.into(), |path| self.files.get(path).cloned())
    }

    fn read(&self) -> Result<Package, Refusal> {
        self.read_as(self.json())
    }
}

/// A change of the pair with a name, or with the refusal that it leads to.
type Break<T> = (T, fn(&mut Book));

/// The pair after `edit`.
fn edited(edit: impl FnOnce(&mut Book)) -> Book {
    let mut book = pair();
    edit(&mut book);
    book
}

fn refusal(book: &Book) -> Option<Refusal> {
    book.read().err()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// The address starts with these four bytes, as the examples give it.
#[track_caller]
fn assert_starts(address: Digest, start: &str) {
    assert_eq!(hex(&address.0[..4]), start);
}
