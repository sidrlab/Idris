//! Spike P0 app: the Rust side of the Tauri IPC boundary (ADR-0001, proposed).
//!
//! Mode and output come from the environment, so desktop runs and Android runs
//! (where MainActivity copies `am start` extras into the environment) take the
//! same path: IDRIS_SPIKE_MODE = interactive | selftest | bench,
//! IDRIS_SPIKE_OUT = file for the results the interface reports.

use serde::Serialize;
use spike_core::codec::Entry;
use spike_core::codec::{decode_entry, decode_quote, digest, encode_entry, encode_quote};
use spike_core::{graphemes, passage, revisions, vectors};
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

#[derive(Serialize)]
struct Check {
    bytes_equal: bool,
    digest_equal: bool,
    rust_decodes: bool,
    len: usize,
}

/// Criterion 1: the interface sends back kind ‖ index (u64 BE) ‖ the bytes it
/// re-encoded; they must equal the original bytes and digest.
#[tauri::command]
fn check_vector(request: Request<'_>) -> Result<Check, String> {
    let InvokeBody::Raw(body) = request.body() else {
        return Err("expected a raw body".into());
    };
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

/// A progress line from the interface on stdout: a stalled run shows where.
#[tauri::command]
fn progress(msg: String) {
    println!("idris-spike: {msg}");
}

/// The interface reports its results as JSON with a top-level `ok`; the app
/// writes them to IDRIS_SPIKE_OUT and, in selftest and bench modes, exits 0
/// or 1.
#[tauri::command]
fn report(app: tauri::AppHandle, request: Request<'_>) -> Result<(), String> {
    let InvokeBody::Raw(body) = request.body() else {
        return Err("expected a raw body".into());
    };
    let v: serde_json::Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
    let ok = v.get("ok") == Some(&serde_json::Value::Bool(true));
    if let Ok(out) = std::env::var("IDRIS_SPIKE_OUT") {
        std::fs::write(&out, body).map_err(|e| format!("{out}: {e}"))?;
    }
    println!("idris-spike: report ok={ok}");
    if matches!(
        std::env::var("IDRIS_SPIKE_MODE").as_deref(),
        Ok("selftest" | "bench")
    ) {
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
            progress,
            report,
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
