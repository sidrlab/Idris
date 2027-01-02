// SPDX-License-Identifier: MPL-2.0
//! The start of the core (docs/specs/quote-path.md, «Запуск»): what the client gives to
//! [`App::start`]. The place of the database, the pdf process and the key store are those of the
//! platform.

#[cfg(target_os = "android")]
mod android;
#[cfg(target_os = "linux")]
pub mod linux;

use std::io;
use std::path::Path;
use std::time::SystemTime;

use idris_app::{App, Bundle, Keys, Render};

#[cfg(target_os = "android")]
pub use android::core;
#[cfg(target_os = "linux")]
pub use linux::core;

use crate::{clock, pair};

/// Start the core with its database in the folder `data`.
fn start(data: &Path, render: Render, keys: Keys) -> io::Result<App> {
    App::start(
        data.join("idris.sqlite3"),
        Box::new(|| clock::at(SystemTime::now())),
        render,
        keys,
        bundle(),
    )
}

/// What the app brings along. build.rs has read the same bytes of the package and written the
/// policy.
pub fn bundle() -> Bundle {
    let policy = include_bytes!(concat!(env!("OUT_DIR"), "/policy"));
    Bundle {
        policy: idris_codec::read_policy(policy).expect("build.rs has written a policy"),
        package: pair::package().expect("build.rs has read this package"),
    }
}
