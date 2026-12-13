// SPDX-License-Identifier: MPL-2.0
//! The pdf process on Android (ADR-0016): the Tauri plugin `idris-pdf`
//! registers the Kotlin bridge `PdfPlugin`, through which
//! `idris_pdf::android::PdfService` binds the isolated `PdfService`, a new
//! process per request.
//!
//! The bridge is called from Rust only (`run_mobile_plugin`). The WebView
//! reaches plugin commands only through Tauri's ACL, and no capability of
//! the app grants them, so `start` — which takes the core's descriptors by
//! number — is not reachable from the interface (ADR-0016).

#[cfg(debug_assertions)]
mod selftest;

use std::io;
use std::os::fd::{AsRawFd, BorrowedFd, RawFd};
use std::path::PathBuf;
use std::sync::Arc;

use idris_pdf::Limits;
use idris_pdf::android::{Launcher, PdfService};
use serde::{Deserialize, Serialize};
use tauri::plugin::{Builder, PluginHandle, TauriPlugin};
use tauri::{Manager, Runtime};

/// The plugin of the pdf process; the app state gets a [`Pdf`].
pub fn plugin<R: Runtime>() -> TauriPlugin<R> {
    Builder::new("idris-pdf")
        .setup(|app, api| {
            let pdf = Pdf(api.register_android_plugin("org.sidrlab.idris.pdf", "PdfPlugin")?);
            #[cfg(debug_assertions)]
            selftest::start(pdf.clone());
            app.manage(pdf);
            Ok(())
        })
        .build()
}

/// The pdf process of the app, in its state.
pub struct Pdf<R: Runtime>(PluginHandle<R>);

impl<R: Runtime> Clone for Pdf<R> {
    fn clone(&self) -> Self {
        Pdf(self.0.clone())
    }
}

impl<R: Runtime> Pdf<R> {
    /// The service with `limits`. Not on the Android main thread: the bridge
    /// runs there and this waits for it.
    #[cfg_attr(
        not(debug_assertions),
        expect(dead_code, reason = "the reading path of the core (#79) calls it")
    )]
    pub fn service(&self, limits: Limits) -> Result<PdfService, String> {
        self.with_stub(None, limits)
    }

    /// `stub`: debug builds only, a stub of the device check (PdfDebug.kt).
    fn with_stub(&self, stub: Option<&str>, limits: Limits) -> Result<PdfService, String> {
        let dir: LibraryDir = self
            .0
            .run_mobile_plugin("libraryDir", ())
            .map_err(|e| e.to_string())?;
        let bridge = Bridge {
            handle: self.0.clone(),
            stub: stub.map(str::to_owned),
        };
        Ok(PdfService::new(
            Arc::new(bridge),
            dir.path.join("libpdfium.so"),
            limits,
        ))
    }
}

#[derive(Deserialize)]
struct LibraryDir {
    path: PathBuf,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Start<'a> {
    pdf: RawFd,
    reply: RawFd,
    args: Vec<String>,
    input_limit: u64,
    /// Debug builds: a stub of the device check (PdfDebug.kt).
    stub: Option<&'a str>,
}

#[derive(Deserialize)]
struct Started {
    id: u64,
}

#[derive(Serialize)]
struct Finish {
    id: u64,
}

/// [`Launcher`] over the Kotlin bridge.
struct Bridge<R: Runtime> {
    handle: PluginHandle<R>,
    stub: Option<String>,
}

impl<R: Runtime> Launcher for Bridge<R> {
    fn start(
        &self,
        pdf: BorrowedFd<'_>,
        reply: BorrowedFd<'_>,
        args: Vec<String>,
        input_limit: u64,
    ) -> io::Result<u64> {
        // By number: the bridge duplicates them before `start` returns.
        let start = Start {
            pdf: pdf.as_raw_fd(),
            reply: reply.as_raw_fd(),
            args,
            input_limit,
            stub: self.stub.as_deref(),
        };
        self.handle
            .run_mobile_plugin::<Started>("start", start)
            .map(|s| s.id)
            .map_err(io::Error::other)
    }

    fn finish(&self, id: u64) {
        let _ = self.handle.run_mobile_plugin::<()>("finish", Finish { id });
    }
}
