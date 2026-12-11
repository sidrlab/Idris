//! Spike P0 app: the Rust side of the Tauri IPC boundary (ADR-0001, proposed).
//!
//! Mode and output come from the environment, so desktop runs and Android runs
//! (where MainActivity copies `am start` extras into the environment) take the
//! same path: IDRIS_SPIKE_MODE = interactive | selftest | bench | input,
//! IDRIS_SPIKE_OUT = file for the results the interface reports; in the input
//! mode its folder also holds the files of the driver protocol (input_put).

use serde::Serialize;
use spike_core::codec::Entry;
use spike_core::codec::{decode_entry, decode_quote, digest, encode_entry, encode_quote};
use spike_core::{graphemes, passage, qblocks, revisions, vectors};
use std::borrow::Cow;
use tauri::ipc::{InvokeBody, Request, Response};

mod pdf;

#[derive(Serialize)]
struct ModeInfo {
    mode: String,
    os: &'static str,
    unicode: &'static str,
    webview: String,
    /// IDRIS_SPIKE_PDFIUM: the PDFium library criterion 2 binds on its first
    /// PDF call; none for the self-test of criteria 1, 3, 4.
    pdfium: Option<String>,
}

#[tauri::command]
fn mode() -> ModeInfo {
    ModeInfo {
        mode: std::env::var("IDRIS_SPIKE_MODE").unwrap_or_else(|_| "interactive".into()),
        os: std::env::consts::OS,
        unicode: graphemes::UNICODE_VERSION,
        webview: tauri::webview_version().unwrap_or_else(|e| format!("unknown: {e}")),
        pdfium: std::env::var("IDRIS_SPIKE_PDFIUM").ok(),
    }
}

#[tauri::command]
fn vector_counts() -> (usize, usize) {
    (vectors::entries().len(), vectors::quotes().len())
}

const KIND_ENTRY: u8 = 0;
const KIND_QUOTE: u8 = 1;

fn original(kind: u8, i: usize) -> Result<Vec<u8>, String> {
    match kind {
        KIND_ENTRY => vectors::entries().get(i).map(encode_entry),
        KIND_QUOTE => vectors::quotes().get(i).map(encode_quote),
        _ => None,
    }
    .ok_or_else(|| format!("no vector {kind}/{i}"))
}

/// Canonical bytes of vector `i` of `kind`, as a binary IPC response.
#[tauri::command]
fn vector(kind: u8, i: usize) -> Result<Response, String> {
    original(kind, i).map(Response::new)
}

/// The bytes of a request body. On the desktop a Uint8Array arrives as is
/// (`Raw`, over the custom IPC protocol); on Android Tauri sends requests by
/// postMessage, so it arrives as a JSON array of its bytes (tauri 2.13.0,
/// `ipc/mod.rs`, the doc of `InvokeBody`).
fn body_bytes(body: &InvokeBody) -> Result<Cow<'_, [u8]>, String> {
    match body {
        InvokeBody::Raw(b) => Ok(Cow::Borrowed(b)),
        InvokeBody::Json(serde_json::Value::Array(a)) => a
            .iter()
            .map(|v| v.as_u64().and_then(|n| u8::try_from(n).ok()))
            .collect::<Option<Vec<u8>>>()
            .map(Cow::Owned)
            .ok_or_else(|| "expected an array of bytes".into()),
        InvokeBody::Json(_) => Err("expected raw bytes or an array of bytes".into()),
    }
}

#[derive(Serialize)]
struct Check {
    bytes_equal: bool,
    digest_equal: bool,
    rust_decodes: bool,
    len: usize,
    /// "raw" or "json": how the body came over IPC (body_bytes).
    transport: &'static str,
}

/// Criterion 1: the interface sends back kind ‖ index (u64 BE) ‖ the bytes it
/// re-encoded; they must equal the original bytes and digest.
#[tauri::command]
fn check_vector(request: Request<'_>) -> Result<Check, String> {
    let body = body_bytes(request.body())?;
    if body.len() < 9 {
        return Err("short body".into());
    }
    let kind = body[0];
    let i = u64::from_be_bytes(body[1..9].try_into().unwrap()) as usize;
    let back = &body[9..];
    let orig = original(kind, i)?;
    let rust_decodes = match kind {
        KIND_ENTRY => decode_entry(back).ok() == vectors::entries().get(i).cloned(),
        _ => decode_quote(back).ok() == vectors::quotes().get(i).cloned(),
    };
    Ok(Check {
        bytes_equal: back == orig.as_slice(),
        digest_equal: digest(back) == digest(&orig),
        rust_decodes,
        len: back.len(),
        transport: match request.body() {
            InvokeBody::Raw(_) => "raw",
            InvokeBody::Json(_) => "json",
        },
    })
}

#[tauri::command]
fn revision_count() -> usize {
    revisions::revisions().len()
}

/// TextRevision `i` as a whole-revision Entry (base 0, no context), in the
/// canonical encoding: the interface shows exactly the decoded text.
#[tauri::command]
fn revision(i: usize) -> Result<Response, String> {
    let txt = revisions::revisions()
        .get(i)
        .cloned()
        .ok_or("no revision")?;
    let e = Entry {
        rev: [0; 32],
        rlen: Some(txt.chars().count() as u64),
        obj: [0; 32],
        base: 0,
        txt,
        cl: String::new(),
        cr: String::new(),
        att: vec![],
        orig: [0; 32],
    };
    Ok(Response::new(encode_entry(&e)))
}

/// Grapheme boundaries of revision `i` in UTF-16 offsets (the oracle).
#[tauri::command]
fn boundaries16(i: usize) -> Result<Vec<usize>, String> {
    let r = revisions::revisions();
    Ok(graphemes::boundaries_utf16(r.get(i).ok_or("no revision")?))
}

/// Criterion 4: UTF-16 selection in revision `i` → (offset, length) in scalars.
#[tauri::command]
fn passage(i: usize, start16: usize, end16: usize) -> Result<Option<(u64, u64)>, String> {
    let r = revisions::revisions();
    Ok(passage::passage_from_utf16(
        r.get(i).ok_or("no revision")?,
        start16,
        end16,
    ))
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct QSample {
    what: &'static str,
    expect_dirs: &'static [&'static str],
    inline_safe: bool,
}

/// Interactive mode: what each Q-block sample checks (spike_core::qblocks).
#[tauri::command]
fn qblock_samples() -> Vec<QSample> {
    qblocks::samples()
        .into_iter()
        .map(|s| QSample {
            what: s.what,
            expect_dirs: s.expect_dirs,
            inline_safe: s.inline_safe,
        })
        .collect()
}

/// Interactive mode: Q-block sample `i` as a Quote in the canonical encoding.
#[tauri::command]
fn qblock(i: usize) -> Result<Response, String> {
    qblocks::qblocks()
        .get(i)
        .map(|q| Response::new(encode_quote(q)))
        .ok_or_else(|| format!("no Q-block {i}"))
}

/// A progress line from the interface on stdout: a stalled run shows where.
#[tauri::command]
fn progress(msg: String) {
    println!("idris-spike: {msg}");
}

/// Input mode (#46): a file of the driver protocol, input-plan-<k>.json or
/// input-done-<k>.json (input-driver.mjs), in the folder of IDRIS_SPIKE_OUT.
fn input_name(name: &str) -> Result<&str, String> {
    let k = name
        .strip_prefix("input-plan-")
        .or_else(|| name.strip_prefix("input-done-"))
        .and_then(|r| r.strip_suffix(".json"));
    match k {
        Some(k) if !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()) => Ok(name),
        _ => Err(format!("not a file of the input protocol: {name}")),
    }
}

fn input_path(name: &str) -> Result<std::path::PathBuf, String> {
    let out = std::env::var("IDRIS_SPIKE_OUT").map_err(|_| "no IDRIS_SPIKE_OUT")?;
    let dir = std::path::Path::new(&out)
        .parent()
        .ok_or("IDRIS_SPIKE_OUT has no folder")?;
    Ok(dir.join(input_name(name)?))
}

/// Input mode: a plan for the driver, whole or absent (.part, then rename).
#[tauri::command]
fn input_put(name: String, body: String) -> Result<(), String> {
    let path = input_path(&name)?;
    let part = path.with_extension("json.part");
    std::fs::write(&part, body).map_err(|e| format!("{}: {e}", part.display()))?;
    std::fs::rename(&part, &path).map_err(|e| format!("{}: {e}", path.display()))
}

/// Input mode: the driver's answer, if it is there yet.
#[tauri::command]
fn input_get(name: String) -> Result<Option<String>, String> {
    let path = input_path(&name)?;
    match std::fs::read_to_string(&path) {
        Ok(s) => Ok(Some(s)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// The interface reports its results as JSON with a top-level `ok`; the app
/// writes them to IDRIS_SPIKE_OUT and, in selftest and bench modes, exits 0
/// or 1 on the desktop. On Android it stays open and run.sh stops it: after
/// `exit` the activity finishes and tao ends its event loop with
/// std::process::exit, whose C++ static destructors run while ART and WebView
/// threads still do (SIGSEGV in "Jit thread pool", FORTIFY on a destroyed
/// mutex; A32, 2026-12-07).
#[tauri::command]
fn report(app: tauri::AppHandle, request: Request<'_>) -> Result<(), String> {
    let body = body_bytes(request.body())?;
    let v: serde_json::Value = serde_json::from_slice(&body).map_err(|e| e.to_string())?;
    let ok = v.get("ok") == Some(&serde_json::Value::Bool(true));
    if let Ok(out) = std::env::var("IDRIS_SPIKE_OUT") {
        // Whole or absent: run.sh android takes the file as soon as it exists.
        let part = format!("{out}.part");
        std::fs::write(&part, &body).map_err(|e| format!("{part}: {e}"))?;
        std::fs::rename(&part, &out).map_err(|e| format!("{out}: {e}"))?;
    }
    println!("idris-spike: report ok={ok}");
    if cfg!(not(target_os = "android"))
        && matches!(
            std::env::var("IDRIS_SPIKE_MODE").as_deref(),
            Ok("selftest" | "bench" | "input")
        )
    {
        app.exit(if ok { 0 } else { 1 });
    }
    Ok(())
}

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    tauri::Builder::default()
        .invoke_handler(tauri::generate_handler![
            mode,
            vector_counts,
            vector,
            check_vector,
            revision_count,
            revision,
            boundaries16,
            passage,
            qblock_samples,
            qblock,
            progress,
            report,
            input_put,
            input_get,
            pdf::pdf_init,
            pdf::pdf_open,
            pdf::pdf_close,
            pdf::pdf_render,
            pdf::pdf_decode,
            pdf::pdf_text_layer,
            pdf::bench_data
        ])
        .run(tauri::generate_context!())
        .expect("error while running the spike app");
}

#[cfg(test)]
mod tests {
    use super::{body_bytes, input_name};
    use serde_json::json;
    use tauri::ipc::InvokeBody;

    #[test]
    fn raw_body_is_taken_as_is() {
        let b = InvokeBody::Raw(vec![0, 7, 255]);
        assert_eq!(body_bytes(&b).unwrap().as_ref(), [0u8, 7, 255]);
    }

    /// Android: Tauri sends requests by postMessage, so a Uint8Array body
    /// arrives as a JSON array of its bytes.
    #[test]
    fn json_array_of_bytes_is_the_same_bytes() {
        let b = InvokeBody::Json(json!([0, 7, 255]));
        assert_eq!(body_bytes(&b).unwrap().as_ref(), [0u8, 7, 255]);
        assert!(body_bytes(&InvokeBody::Json(json!([]))).unwrap().is_empty());
    }

    #[test]
    fn anything_else_is_rejected() {
        for v in [
            json!([256]),
            json!([-1]),
            json!([1.5]),
            json!(["7"]),
            json!({"0": 7}),
            json!(null),
            json!(7),
        ] {
            assert!(body_bytes(&InvokeBody::Json(v.clone())).is_err(), "{v}");
        }
    }

    /// Input mode: only the plan and answer files of the driver protocol.
    #[test]
    fn input_files_are_plans_and_answers_only() {
        for ok in ["input-plan-0.json", "input-done-17.json"] {
            assert!(input_name(ok).is_ok(), "{ok}");
        }
        for bad in [
            "input-plan-.json",
            "input-plan-1.json.part",
            "input-plan-x.json",
            "../input-plan-1.json",
            "input-plan-1/x.json",
            "input-result-1.json",
            "selftest.json",
        ] {
            assert!(input_name(bad).is_err(), "{bad}");
        }
    }
}
