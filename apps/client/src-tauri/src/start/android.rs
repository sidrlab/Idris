// SPDX-License-Identifier: MPL-2.0

use std::error::Error;
use std::path::PathBuf;
use std::sync::mpsc;

use idris_app::{App, Render};
use idris_pdf::{Input, Limits};
use idris_signer::AndroidKeys;
use tauri::wry::prelude::dispatch;
use tauri::{AppHandle, Manager, Runtime};

use crate::pdf::Pdf;

type Failure = Box<dyn Error + Send + Sync>;

/// Start the core of `app`. Called once, and not on the Android main thread, which answers it.
pub fn core<R: Runtime>(app: &AppHandle<R>) -> Result<App, Failure> {
    let (data, keys) = from_activity()?;
    Ok(super::start(&data, render(app)?, Box::new(keys))?)
}

/// `noBackupFilesDir` (ADR-0015) and the key store. There is no window yet, and only a window or
/// a plugin gives the activity in the API of Tauri; its plugins get theirs by this `dispatch`.
fn from_activity() -> Result<(PathBuf, AndroidKeys), Failure> {
    let (tell, told) = mpsc::channel();
    dispatch(move |env, activity, _| {
        let mut get = || {
            let dir = env.call_method(activity, "getNoBackupFilesDir", "()Ljava/io/File;", &[]);
            let path = env.call_method(dir?.l()?, "getPath", "()Ljava/lang/String;", &[]);
            let path: String = env.get_string(&path?.l()?.into())?.into();
            let keys = AndroidKeys::new(env, activity).map_err(|_| "no key store")?;
            Ok::<_, Failure>((PathBuf::from(path), keys))
        };
        let _ = tell.send(get());
    });
    told.recv()?
}

/// The pdf process (ADR-0016).
fn render<R: Runtime>(app: &AppHandle<R>) -> Result<Render, String> {
    let limits = Limits::default();
    let service = app.state::<Pdf<R>>().service(limits)?;
    Ok(Box::new(move |pdf, page, width| {
        service.render(Input::Bytes(pdf), page, width, limits.max_raster_side)
    }))
}
