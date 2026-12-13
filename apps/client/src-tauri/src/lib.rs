// SPDX-License-Identifier: MPL-2.0
//! apps/client: the Tauri 2 shell of the Idris interface (ARCHITECTURE §3,
//! docs/design/README.md). P1 #71: the empty Search screen only; the window
//! has no IPC commands and no capabilities yet.

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    tauri::Builder::default()
        .run(tauri::generate_context!())
        .expect("the Idris client failed to start");
}
