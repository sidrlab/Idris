// SPDX-License-Identifier: MPL-2.0
//! The pdf process on Android (ADR-0016): the native side of `PdfService`, an
//! isolated service (`android:isolatedProcess`), one process per request.
//! The service reads the PDF from its descriptor, calls [`run`] through JNI
//! and writes the returned reply to the core's pipe. The arguments are those
//! of the Linux program (`idris_pdf::protocol::Request`).
//!
//! The isolation is the system's: a random UID without permissions, outside
//! the application's data, its Android Keystore keys and the network, under
//! the SELinux domain `isolated_app`. Here the process adds the rlimits that
//! fit a process of ART: CPU time, no file written, no core file. Not the
//! address space (ART already maps more than 2 GiB) and not the number of
//! processes (its Binder pool starts threads).

use idris_pdf::protocol::{PdfFailure, ProcessLimits, Reply, Request, Unavailable, encode_reply};
use jni::JNIEnv;
use jni::objects::{JByteArray, JClass, JObject, JObjectArray, JString};
use jni::sys::jbyteArray;
use pdfium_render::prelude::Pdfium;
use rustix::process::{Resource, Rlimit, setrlimit};

use crate::engine;

/// The one request of this process: `args` as on Linux, `pdf` the document
/// the service read (at most `limits.input + 1` bytes).
pub fn serve(args: &[std::ffi::OsString], pdf: &[u8]) -> Reply {
    let Some(req) = Request::from_args(args) else {
        return Reply::Unavailable(Unavailable::BadRequest);
    };
    if rlimits(&req.limits).is_err() {
        return Reply::Unavailable(Unavailable::Sandbox);
    }
    if pdf.len() as u64 > req.limits.input {
        return Reply::Failed(PdfFailure::InputTooLarge);
    }
    // The pinned library in the application's native library directory,
    // which the application cannot write.
    let Ok(bindings) = Pdfium::bind_to_library(&req.pdfium) else {
        return Reply::Unavailable(Unavailable::Library);
    };
    let pdfium = Pdfium::new(bindings);
    engine::run_loaded(pdfium.load_pdf_from_byte_slice(pdf, None), req.op)
}

fn rlimits(limits: &ProcessLimits) -> rustix::io::Result<()> {
    let set = |resource, soft: u64, hard: u64| {
        setrlimit(
            resource,
            Rlimit {
                current: Some(soft),
                maximum: Some(hard),
            },
        )
    };
    // SIGXCPU at the soft limit, SIGKILL a second later; the time counts
    // from the start of the process, ART's start included.
    let cpu = limits.cpu_seconds.max(1);
    set(Resource::Cpu, cpu, cpu + 1)?;
    set(Resource::Fsize, 0, 0)?;
    set(Resource::Core, 0, 0)
}

/// `org.sidrlab.idris.pdf.PdfWorker.run(String[] args, byte[] pdf): byte[]`
/// — the encoded reply, or null if Java could not take it (the service then
/// closes the pipe and the core gets `PdfError::Ended`).
///
/// The only symbol this library exports: JNI finds a native method by its
/// name, so the function cannot be mangled, and `no_mangle` is unsafe code.
/// The second exception to the workspace's ban, after `close_range`
/// (owner's ok in #75, 2026-12-13; ADR-0016). Everything else here is safe
/// code of the `jni` crate.
#[expect(
    unsafe_code,
    reason = "JNI finds the function by its name; the owner's ok in #75 (ADR-0016)"
)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_sidrlab_idris_pdf_PdfWorker_run<'l>(
    mut env: JNIEnv<'l>,
    _class: JClass<'l>,
    args: JObjectArray<'l>,
    pdf: JByteArray<'l>,
) -> jbyteArray {
    // A null PDF: the service refused the descriptor (a file open for
    // writing, ADR-0016).
    let reply = match strings(&mut env, &args) {
        None => Reply::Unavailable(Unavailable::BadRequest),
        Some(_) if pdf.is_null() => Reply::Unavailable(Unavailable::Input),
        Some(args) => match env.convert_byte_array(&pdf) {
            Ok(pdf) => serve(&args, &pdf),
            Err(_) => Reply::Unavailable(Unavailable::Input),
        },
    };
    match env.byte_array_from_slice(&encode_reply(&reply)) {
        Ok(bytes) => bytes.into_raw(),
        Err(_) => JObject::null().into_raw(),
    }
}

fn strings(env: &mut JNIEnv, array: &JObjectArray) -> Option<Vec<std::ffi::OsString>> {
    let n = env.get_array_length(array).ok()?;
    (0..n)
        .map(|i| {
            let s = JString::from(env.get_object_array_element(array, i).ok()?);
            let s: String = env.get_string(&s).ok()?.into();
            Some(s.into())
        })
        .collect()
}
