// SPDX-License-Identifier: MPL-2.0
//! The commands of the interface (docs/specs/quote-path.md, «Команды»). Each calls the function
//! of [`App`] of the same name and sends what that answers into the channel `answers`. The promise
//! of the command ends after the last answer and carries only the number of the answers, for on
//! Android Tauri does not tell the interface the end of a channel; that of `watch` ends at once and
//! carries nothing. It fails if the arguments are not those of the command, or the core has panicked.
//!
//! build.rs declares them and capabilities/main.json allows them to the window.

use idris_app::{Answer, App};
use idris_core::PageIdx;
use tauri::ipc::Channel;
use tauri::{AppHandle, Manager, Runtime};

use crate::wire::{self, Next, Place, Rev};

/// Run `command` on a thread that may wait: for the database, the pdf process, and up to some
/// minutes for the user to open the key store.
async fn run<R: Runtime, T: Send + 'static>(
    app: AppHandle<R>,
    command: impl FnOnce(&App) -> T + Send + 'static,
) -> Result<T, &'static str> {
    tauri::async_runtime::spawn_blocking(move || command(&app.state::<App>()))
        .await
        .map_err(|_| "the command has failed")
}

/// Run `command`, which sends its answers into `answers`, and count them. An answer that cannot be
/// sent is for a window that is gone.
async fn answer<R: Runtime>(
    app: AppHandle<R>,
    answers: Channel,
    command: impl FnOnce(&App, &mut dyn FnMut(Answer)) + Send + 'static,
) -> Result<u32, &'static str> {
    run(app, move |app| {
        let mut count = 0;
        command(app, &mut |answer| {
            let _ = answers.send(wire::answer(answer));
            count += 1;
        });
        count
    })
    .await
}

#[tauri::command]
pub async fn search<R: Runtime>(
    app: AppHandle<R>,
    query: String,
    next: Option<Next>,
    answers: Channel,
) -> Result<u32, &'static str> {
    answer(app, answers, move |app, send| {
        app.search(&query, next.map(Into::into), send);
    })
    .await
}

#[tauri::command]
pub async fn quote<R: Runtime>(
    app: AppHandle<R>,
    place: Place,
    fb: bool,
    answers: Channel,
) -> Result<u32, &'static str> {
    answer(app, answers, move |app, send| {
        app.quote(place.into(), fb, send)
    })
    .await
}

#[tauri::command]
pub async fn share<R: Runtime>(
    app: AppHandle<R>,
    place: Place,
    fb: bool,
    answers: Channel,
) -> Result<u32, &'static str> {
    answer(app, answers, move |app, send| {
        app.share(place.into(), fb, send)
    })
    .await
}

#[tauri::command]
pub async fn page<R: Runtime>(
    app: AppHandle<R>,
    rev: Rev,
    page: u64,
    width: u32,
    answers: Channel,
) -> Result<u32, &'static str> {
    answer(app, answers, move |app, send| {
        app.page(rev.0, PageIdx(page), width, send);
    })
    .await
}

#[tauri::command]
pub async fn replace_key<R: Runtime>(
    app: AppHandle<R>,
    answers: Channel,
) -> Result<u32, &'static str> {
    answer(app, answers, |app, send| app.replace_key(send)).await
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
