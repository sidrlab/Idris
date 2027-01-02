// SPDX-License-Identifier: MPL-2.0
//! apps/client: the Tauri 2 shell of the Idris interface (ARCHITECTURE §3,
//! docs/design/README.md). It starts the core and passes the commands of the interface to it
//! (docs/specs/quote-path.md, «Команды»); what may be shown the core decides.
//!
//! On Android debug builds also carry the device checks of the pdf process (#75) and of the key
//! store (#76).

mod clock;
mod commands;
mod pair;
#[cfg(target_os = "android")]
mod pdf;
#[cfg(all(target_os = "android", debug_assertions))]
mod signer_selftest;
mod start;
#[cfg(test)]
#[cfg(target_os = "linux")]
mod tests;
mod wire;

use tauri::{Builder, Context, Manager, Runtime};

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    let builder = with_commands(Builder::default());
    #[cfg(target_os = "android")]
    let builder = builder.plugin(pdf::plugin());
    #[cfg(all(target_os = "android", debug_assertions))]
    let builder = builder.setup(|app| Ok(signer_selftest::start(app)?));
    let app = builder
        .build(context())
        .expect("the Idris client failed to start");
    // Before `run`, which makes the window: its first command finds the core.
    app.manage(start::core(app.handle()).expect("the core of Idris failed to start"));
    app.run(|_, _| {});
}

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
