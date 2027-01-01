// SPDX-License-Identifier: MPL-2.0
//! The commands as the interface asks for them: through the permissions of the app, and what
//! they answer on the pair.

use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

use idris_app::{App, Notice};
use idris_core::{PageIdx, Time};
use idris_pdf::Raster;
use serde_json::{Value, json};
use tauri::ipc::{CallbackFn, Channel, InvokeBody, InvokeResponseBody};
use tauri::test::{INVOKE_KEY, MockRuntime, get_ipc_response, mock_builder};
use tauri::webview::InvokeRequest;
use tauri::{Manager, WebviewWindowBuilder};

use super::{Folder, Vault, started};
use crate::commands::{page, quote, replace_key, search, share, watch};
use crate::start::bundle;
use crate::{context, pair, with_commands};

/// The app on the pair a moment after its policy was issued; a page is one pixel for its number.
fn app(folder: &Folder) -> tauri::App<MockRuntime> {
    let bundle = bundle();
    let now = Time(bundle.policy.iss.0 + 1);
    let core = App::start(
        folder.path().join("db"),
        Box::new(move || now),
        Box::new(|_, page, width| {
            let side = |n: u32| u8::try_from(n).unwrap();
            let rgba = vec![side(page), side(width), 0, 255];
            let (width, height) = (1, 1);
            Ok(Raster {
                width,
                height,
                rgba,
            })
        }),
        Box::new(Vault::default()),
        bundle,
    )
    .unwrap();
    assert_eq!(started(&core), Notice::Open);
    let app = with_commands(mock_builder()).build(context()).unwrap();
    app.manage(core);
    app
}

fn rev() -> String {
    let rev = pair::package().unwrap().rev();
    rev.0.0.iter().map(|b| format!("{b:02x}")).collect()
}

/// Every command with its arguments.
fn all() -> Vec<(&'static str, Value)> {
    let place = json!({ "rev": rev(), "aoff": 83, "len": 30 });
    vec![
        ("search", json!({ "query": "الاسم", "next": null })),
        ("quote", json!({ "place": place, "fb": false })),
        ("share", json!({ "place": place, "fb": false })),
        ("page", json!({ "rev": rev(), "page": 2, "width": 100 })),
        ("replace_key", json!({})),
        ("watch", json!({})),
    ]
}

/// Ask for a command as the script of the window `label` does.
fn invoke(
    app: &tauri::App<MockRuntime>,
    label: &str,
    command: &str,
    arguments: Value,
) -> Result<(), String> {
    let window = app.get_webview_window(label).unwrap_or_else(|| {
        WebviewWindowBuilder::new(app, label, Default::default())
            .build()
            .unwrap()
    });
    let request = InvokeRequest {
        cmd: command.to_owned(),
        callback: CallbackFn(0),
        error: CallbackFn(1),
        url: "tauri://localhost".parse().unwrap(),
        body: InvokeBody::Json(arguments),
        headers: Default::default(),
        invoke_key: INVOKE_KEY.to_owned(),
    };
    match get_ipc_response(&window, request) {
        Ok(body) => {
            // The command itself returns no content.
            assert_eq!(body.deserialize::<Value>().unwrap(), Value::Null);
            Ok(())
        }
        Err(why) => Err(why.as_str().unwrap().to_owned()),
    }
}

fn with_channel(mut arguments: Value) -> Value {
    arguments["answers"] = "__CHANNEL__:7".into();
    arguments
}

#[test]
fn window_has_the_six_commands_and_each_needs_all_of_its_arguments() {
    let folder = Folder::new();
    let app = app(&folder);
    for (command, arguments) in all() {
        let arguments = with_channel(arguments);
        assert_eq!(
            invoke(&app, "main", command, arguments.clone()),
            Ok(()),
            "{command}"
        );
        for name in arguments.as_object().unwrap().keys() {
            // A search from the beginning may leave it out.
            if name == "next" {
                continue;
            }
            let mut less = arguments.clone();
            less.as_object_mut().unwrap().remove(name);
            let refused = invoke(&app, "main", command, less).unwrap_err();
            assert!(
                refused.contains(name),
                "{command} without {name}: {refused}"
            );
        }
    }
}

/// Threat У2 of docs/specs/security.md.
#[test]
fn window_has_no_command_of_tauri() {
    let folder = Folder::new();
    let app = app(&folder);
    for command in [
        "plugin:event|listen",
        "plugin:event|emit",
        "plugin:window|create",
        "plugin:webview|create_webview_window",
        "plugin:path|resolve_directory",
        "plugin:app|version",
        "plugin:resources|close",
        "other",
    ] {
        let refused = invoke(&app, "main", command, json!({})).unwrap_err();
        assert!(refused.contains("not allowed"), "{command}: {refused}");
    }
}

#[test]
fn another_window_has_no_command() {
    let folder = Folder::new();
    let app = app(&folder);
    for (command, arguments) in all() {
        let refused = invoke(&app, "other", command, with_channel(arguments)).unwrap_err();
        assert!(refused.contains("not allowed"), "{command}: {refused}");
    }
}

/// A channel, and what was sent to it.
fn channel() -> (Channel, Receiver<InvokeResponseBody>) {
    let (send, sent) = mpsc::channel();
    let channel = Channel::new(move |body| {
        let _ = send.send(body);
        Ok(())
    });
    (channel, sent)
}

/// The next answer: its JSON, and the pixels of a page.
fn next(sent: &Receiver<InvokeResponseBody>) -> (Value, Vec<u8>) {
    match sent.recv_timeout(Duration::from_secs(60)).unwrap() {
        InvokeResponseBody::Json(text) => (serde_json::from_str(&text).unwrap(), Vec::new()),
        InvokeResponseBody::Raw(bytes) => {
            let (length, rest) = bytes.split_first_chunk::<4>().unwrap();
            let (header, pixels) = rest.split_at(u32::from_le_bytes(*length) as usize);
            (serde_json::from_slice(header).unwrap(), pixels.to_vec())
        }
    }
}

#[test]
fn from_a_search_to_a_quote_its_copy_and_its_page() {
    let folder = Folder::new();
    let app = app(&folder);
    let handle = || app.handle().clone();
    let wait = tauri::async_runtime::block_on::<std::pin::Pin<Box<dyn Future<Output = _>>>>;
    let place = || serde_json::from_value(json!({ "rev": rev(), "aoff": 83, "len": 30 })).unwrap();
    let text = "فالاسم يعرف: بالخفض، والتنوين.";

    let (answers, sent) = channel();
    let query = text.to_owned();
    wait(Box::pin(search(handle(), query, None, answers))).unwrap();
    let (found, _) = next(&sent);
    assert_eq!(found["kind"], "fragments");
    assert_eq!(found["total"], 1);
    let fragment = &found["fragments"][0];
    assert_eq!(
        (&fragment["aoff"], &fragment["len"]),
        (&83.into(), &30.into())
    );
    assert_eq!(
        next(&sent).0,
        json!({ "kind": "search_end", "revisions": 1 })
    );

    // The next portion leaves out what was seen.
    let (answers, sent) = channel();
    let onward = serde_json::from_value(json!({ "rev": rev(), "seen": 1 })).unwrap();
    wait(Box::pin(search(
        handle(),
        text.to_owned(),
        Some(onward),
        answers,
    )))
    .unwrap();
    assert_eq!(next(&sent).0["fragments"], json!([]));

    let (answers, sent) = channel();
    wait(Box::pin(quote(handle(), place(), false, answers))).unwrap();
    let (quoted, _) = next(&sent);
    assert_eq!(quoted["kind"], "quote");
    assert_eq!(quoted["text"], text);
    assert_eq!(quoted["pages"], json!([{ "page": 2, "labels": ["٢"] }]));

    let (answers, sent) = channel();
    wait(Box::pin(share(handle(), place(), false, answers))).unwrap();
    let (shared, _) = next(&sent);
    assert_eq!(shared["kind"], "shared");
    let source = quoted["source"].as_str().unwrap();
    assert_eq!(shared["text"], format!("{text}\n\n{source}\nص ٢"));

    let (answers, sent) = channel();
    let (rev, second) = (serde_json::from_value(rev().into()).unwrap(), PageIdx(2).0);
    wait(Box::pin(page(handle(), rev, second, 100, answers))).unwrap();
    let (drawn, pixels) = next(&sent);
    assert_eq!(drawn["kind"], "page");
    assert_eq!(drawn["next"], 3);
    assert_eq!(pixels, [3, 100, 0, 255]);

    let (answers, sent) = channel();
    wait(Box::pin(replace_key(handle(), answers))).unwrap();
    assert_eq!(next(&sent).0, json!({ "kind": "done" }));

    let (answers, sent) = channel();
    wait(Box::pin(watch(handle(), answers))).unwrap();
    assert_eq!(next(&sent).0, json!({ "kind": "open" }));
}
