// SPDX-License-Identifier: MPL-2.0

use std::os::unix::fs::PermissionsExt;
use std::time::{SystemTime, UNIX_EPOCH};

use idris_app::{Closed, Notice};
use idris_core::Time;
use idris_package::first_policy;

use super::{Folder, Vault, started};
use crate::start::bundle;
use crate::start::linux::{core_in, render};
use crate::{clock, pair};

#[test]
fn first_start_makes_the_folder_for_the_user_alone_and_opens_the_display() {
    let folder = Folder::new();
    let data = folder.path().join("share/org.sidrlab.idris");
    let core = core_in(&data, folder.path(), Box::new(Vault::default())).unwrap();
    assert_eq!(started(&core), Notice::Open);
    let mode = std::fs::metadata(&data).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o700);
}

#[test]
fn without_a_folder_the_core_runs_and_tells_why_the_display_is_closed() {
    let folder = Folder::new();
    let file = folder.path().join("file");
    std::fs::write(&file, "").unwrap();
    let core = core_in(
        &file.join("data"),
        folder.path(),
        Box::new(Vault::default()),
    )
    .unwrap();
    assert_eq!(started(&core), Notice::Closed(Closed::Database));
}

/// The commands cannot ask for it, for the program of the pdf process is not built with the
/// tests of this crate.
#[test]
fn page_is_not_drawn_without_the_pdf_process() {
    let folder = Folder::new();
    let render = render(folder.path());
    assert!(matches!(
        render(b"%PDF-1.7", 1, 100),
        Err(idris_pdf::PdfError::Spawn(_))
    ));
}

#[test]
fn policy_of_the_app_is_the_first_policy_of_its_package_from_the_build_on() {
    let bundle = bundle();
    assert_eq!(bundle.package, pair::package().unwrap());
    let iss = bundle.policy.iss;
    assert_eq!(bundle.policy, first_policy(&bundle.package, iss).unwrap());
    let year_2026 = 1_767_225_600_000;
    assert!(Time(year_2026) < iss && iss <= clock::at(SystemTime::now()));
}

#[test]
fn clock_counts_milliseconds_since_1970() {
    let second = std::time::Duration::from_millis(1_001);
    assert_eq!(clock::at(UNIX_EPOCH + second), Time(1_001));
    assert_eq!(clock::at(UNIX_EPOCH - second), Time(0));
}
