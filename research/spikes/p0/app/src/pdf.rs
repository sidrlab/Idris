//! Criterion 2: PDFium from Rust (pdfium-render). The library is bound at run
//! time, on the first PDF call, from the path in IDRIS_SPIKE_PDFIUM; nothing
//! else in the app needs it, so the self-test of criteria 1, 3, 4 runs
//! without it. The commands run off the main thread (`command(async)`).

use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use pdfium_render::prelude::*;
use serde::Serialize;
use serde_json::json;
use spike_core::frame::{FrameHeader, with_pixels};
use spike_core::textlayer;
use tauri::ipc::Response;

static PDFIUM: OnceLock<Result<Pdfium, String>> = OnceLock::new();
/// The document `pdf_render` draws from.
static DOC: Mutex<Option<PdfDocument<'static>>> = Mutex::new(None);

fn pdfium() -> Result<&'static Pdfium, String> {
    PDFIUM
        .get_or_init(|| {
            let lib = std::env::var("IDRIS_SPIKE_PDFIUM")
                .map_err(|_| "IDRIS_SPIKE_PDFIUM (path of the PDFium library) is not set")?;
            let bindings = Pdfium::bind_to_library(&lib).map_err(|e| format!("{lib}: {e}"))?;
            Ok(Pdfium::new(bindings))
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn us(t: Instant) -> u32 {
    t.elapsed().as_micros().min(u32::MAX as u128) as u32
}

fn err(what: &str) -> impl Fn(PdfiumError) -> String + '_ {
    move |e| format!("{what}: {e}")
}

#[derive(Serialize)]
pub struct OpenInfo {
    pages: i32,
    width_pt: f32,
    height_pt: f32,
    /// Document load, page count and size of page 1.
    parse_us: u32,
}

/// Opens `path` as the document to draw from; the previous one is closed
/// first, outside the timed part.
#[tauri::command(async)]
pub fn pdf_open(path: String) -> Result<OpenInfo, String> {
    let p = pdfium()?;
    let mut slot = DOC.lock().unwrap();
    *slot = None;
    let t = Instant::now();
    let doc = p.load_pdf_from_file(&path, None).map_err(err(&path))?;
    let pages = doc.pages().len();
    let size = doc.pages().page_size(0).map_err(err("page 1"))?;
    let parse_us = us(t);
    *slot = Some(doc);
    Ok(OpenInfo {
        pages,
        width_pt: size.width().value,
        height_pt: size.height().value,
        parse_us,
    })
}

#[tauri::command(async)]
pub fn pdf_close() {
    *DOC.lock().unwrap() = None;
}

/// Page `page` (from 0) of the open document, `width` px wide, as a binary
/// frame (spike_core::frame): header with the Rust times, then RGBA.
#[tauri::command(async)]
pub fn pdf_render(page: i32, width: u32) -> Result<Response, String> {
    let slot = DOC.lock().unwrap();
    let doc = slot.as_ref().ok_or("no open document")?;
    let t = Instant::now();
    let pg = doc.pages().get(page).map_err(err("page"))?;
    let page_us = us(t);
    let t = Instant::now();
    let cfg = PdfRenderConfig::new()
        .set_target_width(width as Pixels)
        .set_reverse_byte_order(true); // BGRA → RGBA
    let bmp = pg.render_with_config(&cfg).map_err(err("render"))?;
    let render_us = us(t);
    let t = Instant::now();
    let mut frame = with_pixels(&bmp.as_raw_bytes());
    let copy_us = us(t);
    FrameHeader {
        width: bmp.width() as u32,
        height: bmp.height() as u32,
        page_us,
        render_us,
        copy_us,
    }
    .write(&mut frame)?;
    Ok(Response::new(frame))
}

#[derive(Serialize)]
pub struct Decoded {
    images: u32,
    pixels: u64,
    decode_us: u32,
}

/// Decodes the images of page `page` of `path` in a document of its own,
/// opened for this call: no render and no cache of earlier calls in the time.
#[tauri::command(async)]
pub fn pdf_decode(path: String, page: i32) -> Result<Decoded, String> {
    let p = pdfium()?;
    let doc = p.load_pdf_from_file(&path, None).map_err(err(&path))?;
    let pg = doc.pages().get(page).map_err(err("page"))?;
    let mut d = Decoded {
        images: 0,
        pixels: 0,
        decode_us: 0,
    };
    for obj in pg.objects().iter() {
        if let Some(img) = obj.as_image_object() {
            let t = Instant::now();
            let bmp = img.get_raw_bitmap().map_err(err("decode"))?;
            d.decode_us += us(t);
            d.images += 1;
            d.pixels += bmp.width() as u64 * bmp.height() as u64;
        }
    }
    Ok(d)
}

/// For information: the text layer PDFium extracts from the text PDF against
/// the source text (pages separated by U+000C), spike_core::textlayer.
#[tauri::command(async)]
pub fn pdf_text_layer(pdf: String, source: String) -> Result<serde_json::Value, String> {
    let p = pdfium()?;
    let src = std::fs::read_to_string(&source).map_err(|e| format!("{source}: {e}"))?;
    let src: Vec<&str> = src.split('\u{000C}').collect();
    let doc = p.load_pdf_from_file(&pdf, None).map_err(err(&pdf))?;
    let t = Instant::now();
    let mut ext = Vec::new();
    for pg in doc.pages().iter() {
        ext.push(pg.text().map_err(err("text"))?.all());
    }
    let extract_us = us(t);
    let ext: Vec<&str> = ext.iter().map(String::as_str).collect();
    let r = textlayer::compare(&src, &ext, 5);
    let chars = |v: &[(char, usize)]| -> Vec<serde_json::Value> {
        v.iter()
            .take(20)
            .map(|&(c, n)| json!({ "char": format!("U+{:04X}", c as u32), "text": c.to_string(), "count": n }))
            .collect()
    };
    Ok(json!({
        "pages": r.pages,
        "equalPages": r.equal,
        "sourceChars": r.source_chars,
        "extractedChars": r.extracted_chars,
        "missing": chars(&r.missing),
        "extra": chars(&r.extra),
        "firstDiffs": r.diffs.iter().map(|d| json!({
            "page": d.page + 1, "at": d.at, "source": d.source, "extracted": d.extracted,
        })).collect::<Vec<_>>(),
        "extractMs": extract_us as f64 / 1000.0,
    }))
}

/// The bench files in IDRIS_SPIKE_DATA (run.sh: the data cache).
const FILES: [&str; 4] = ["text.pdf", "scan-jpeg.pdf", "scan-jpx.pdf", "scan-jbig2.pdf"];

#[derive(Serialize)]
pub struct BenchData {
    files: Vec<(String, String)>,
    source: String,
}

#[tauri::command]
pub fn bench_data() -> Result<BenchData, String> {
    let dir = std::env::var("IDRIS_SPIKE_DATA").map_err(|_| "IDRIS_SPIKE_DATA is not set")?;
    let at = |f: &str| -> Result<String, String> {
        let p = std::path::Path::new(&dir).join(f);
        if p.is_file() {
            Ok(p.to_string_lossy().into_owned())
        } else {
            Err(format!("no {}", p.display()))
        }
    };
    Ok(BenchData {
        files: FILES
            .iter()
            .map(|f| Ok((f.to_string(), at(f)?)))
            .collect::<Result<_, String>>()?,
        source: at("text.txt")?,
    })
}
