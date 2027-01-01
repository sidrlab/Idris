// SPDX-License-Identifier: MPL-2.0
//! The start of the core on Linux (docs/specs/quote-path.md, «Запуск»): what the client gives
//! to [`App::start`].

use std::error::Error;
use std::fs::DirBuilder;
use std::io;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use idris_app::{App, Bundle, Keys, Render};
use idris_pdf::{Input, Limits, PdfProcess};
use idris_signer::SecretServiceKeys;
use tauri::{AppHandle, Manager, Runtime};

use crate::{clock, pair};

/// Start the core of `app`. Called once: the core has the one [`SecretServiceKeys`] of the
/// process.
pub fn core<R: Runtime>(app: &AppHandle<R>) -> Result<App, Box<dyn Error>> {
    let path = app.path();
    let keys = Box::new(SecretServiceKeys::default());
    Ok(core_in(&path.app_data_dir()?, &path.resource_dir()?, keys)?)
}

/// Start the core with its database in the folder `data` and the program of the pdf process in
/// `installed`.
pub fn core_in(data: &Path, installed: &Path, keys: Keys) -> io::Result<App> {
    // For the user alone, as the XDG specification asks of a folder that is made there. Without
    // the folder the database does not open, and the core says so to the interface.
    let _ = DirBuilder::new().recursive(true).mode(0o700).create(data);
    App::start(
        data.join("idris.sqlite3"),
        Box::new(|| clock::at(SystemTime::now())),
        render(installed),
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

/// The pdf process (ADR-0016) with its program in `installed`.
pub fn render(installed: &Path) -> Render {
    let limits = Limits::default();
    let worker = installed.join("idris-pdf-worker");
    let process = PdfProcess::new(worker, pdfium(installed), limits);
    Box::new(move |pdf, page, width| {
        process.render(Input::Bytes(pdf), page, width, limits.max_raster_side)
    })
}

/// PDFium beside the program of the pdf process. Cargo builds the program into the folder of the
/// client, but not PDFium, so a debug build takes that of tools/fetch-pdfium.sh.
fn pdfium(installed: &Path) -> PathBuf {
    if cfg!(debug_assertions) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        root.join("target/pdfium/linux-x64/lib/libpdfium.so")
    } else {
        installed.join("libpdfium.so")
    }
}
