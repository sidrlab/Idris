// SPDX-License-Identifier: MPL-2.0
//! The commands of the interface (docs/specs/quote-path.md, «Команды»). Each calls the function
//! of [`App`] of the same name and sends what that answers into the channel `answers`; the
//! promise of the command ends after the last answer and carries nothing. It fails if the
//! arguments are not those of the command, or the core has panicked.
//!
//! build.rs declares them and capabilities/main.json allows them to the window.

use idris_app::App;
use idris_core::PageIdx;
use tauri::ipc::Channel;
use tauri::{AppHandle, Manager, Runtime};

use crate::wire::{self, Next, Place, Rev};

/// Run `command` on a thread that may wait: for the database, the pdf process, and up to some
/// minutes for the user to open the key store.
async fn run<R: Runtime>(
    app: AppHandle<R>,
    command: impl FnOnce(&App) + Send + 'static,
) -> Result<(), &'static str> {
    tauri::async_runtime::spawn_blocking(move || command(&app.state::<App>()))
        .await
        .map_err(|_| "the command has failed")
}

/// A message that cannot be sent is for a window that is gone.
fn into(answers: Channel) -> impl Fn(idris_app::Answer) {
    move |answer| {
        let _ = answers.send(wire::answer(answer));
    }
}

#[tauri::command]
pub async fn search<R: Runtime>(
    app: AppHandle<R>,
    query: String,
    next: Option<Next>,
    answers: Channel,
) -> Result<(), &'static str> {
    run(app, move |app| {
        app.search(&query, next.map(Into::into), into(answers));
    })
    .await
}

#[tauri::command]
pub async fn quote<R: Runtime>(
    app: AppHandle<R>,
    place: Place,
    fb: bool,
    answers: Channel,
) -> Result<(), &'static str> {
    run(app, move |app| app.quote(place.into(), fb, into(answers))).await
}

#[tauri::command]
pub async fn share<R: Runtime>(
    app: AppHandle<R>,
    place: Place,
    fb: bool,
    answers: Channel,
) -> Result<(), &'static str> {
    run(app, move |app| app.share(place.into(), fb, into(answers))).await
}

#[tauri::command]
pub async fn page<R: Runtime>(
    app: AppHandle<R>,
    rev: Rev,
    page: u64,
    width: u32,
    answers: Channel,
) -> Result<(), &'static str> {
    run(app, move |app| {
        app.page(rev.0, PageIdx(page), width, into(answers));
    })
    .await
}

#[tauri::command]
pub async fn replace_key<R: Runtime>(
    app: AppHandle<R>,
    answers: Channel,
) -> Result<(), &'static str> {
    run(app, move |app| app.replace_key(into(answers))).await
}

#[tauri::command]
pub async fn watch<R: Runtime>(app: AppHandle<R>, answers: Channel) -> Result<(), &'static str> {
    run(app, move |app| {
        app.watch(move |notice| {
            let _ = answers.send(wire::notice(notice));
        });
    })
    .await
}
