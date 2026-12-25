// SPDX-License-Identifier: MPL-2.0
//! apps/client: the Tauri 2 shell of the Idris interface (ARCHITECTURE §3,
//! docs/design/README.md). P1 #71: the empty Search screen only; the window
//! has no IPC commands and no capabilities yet. On Android the app carries
//! the pdf process (#75, ADR-0016), not yet used by a screen.

#[cfg(target_os = "android")]
mod pdf;

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    let builder = tauri::Builder::default();
    #[cfg(target_os = "android")]
    let builder = builder.plugin(pdf::plugin());
    builder
        .run(tauri::generate_context!())
        .expect("the Idris client failed to start");
}
