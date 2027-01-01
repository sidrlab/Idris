// SPDX-License-Identifier: MPL-2.0
//! apps/client: the Tauri 2 shell of the Idris interface (ARCHITECTURE §3,
//! docs/design/README.md). It starts the core and passes the commands of the interface to it
//! (docs/specs/quote-path.md, «Команды»); what may be shown the core decides.
//!
//! On Android the core is not started yet (#104): the app carries the pdf process (#75,
//! ADR-0016), not yet used by a screen, and debug builds carry the device check of the key
//! store (#76).

#[cfg(target_os = "linux")]
mod clock;
#[cfg(target_os = "linux")]
mod commands;
#[cfg(target_os = "linux")]
mod pair;
#[cfg(target_os = "android")]
mod pdf;
#[cfg(all(target_os = "android", debug_assertions))]
mod signer_selftest;
#[cfg(target_os = "linux")]
mod start;
#[cfg(test)]
#[cfg(target_os = "linux")]
mod tests;
#[cfg(target_os = "linux")]
mod wire;
// Until the release path on Android (#104) only the device check calls it.
#[cfg(all(target_os = "android", not(debug_assertions)))]
use idris_signer as _;

use tauri::{Builder, Context, Runtime};

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    let builder = Builder::default();
    #[cfg(target_os = "linux")]
    let builder = with_commands(builder);
    #[cfg(target_os = "android")]
    let builder = builder.plugin(pdf::plugin());
    #[cfg(all(target_os = "android", debug_assertions))]
    let builder = builder.setup(|app| Ok(signer_selftest::start(app)?));
    let app = builder
        .build(context())
        .expect("the Idris client failed to start");
    // Before `run`, which makes the window: its first command finds the core.
    #[cfg(target_os = "linux")]
    tauri::Manager::manage(
        &app,
        start::core(app.handle()).expect("the core of Idris failed to start"),
    );
    app.run(|_, _| {});
}

#[cfg(target_os = "linux")]
fn with_commands<R: Runtime>(builder: Builder<R>) -> Builder<R> {
    builder.invoke_handler(tauri::generate_handler![
        commands::search,
        commands::quote,
        commands::share,
        commands::page,
        commands::replace_key,
        commands::watch,
    ])
}

/// The configuration, the permissions of the window and the files of the interface.
fn context<R: Runtime>() -> Context<R> {
    tauri::generate_context!()
}
