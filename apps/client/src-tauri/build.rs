// SPDX-License-Identifier: MPL-2.0
//! Declares the commands of the interface, so that a window has only those that its capability
//! allows, and makes the first policy of the app (docs/specs/quote-path.md, «Команды» and
//! «Запуск»).

#[path = "src/clock.rs"]
mod clock;
#[path = "src/pair.rs"]
mod pair;

use std::env;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::time::SystemTime;

use idris_core::Time;
use tauri_build::{AppManifest, Attributes};

const COMMANDS: &[&str] = &["search", "quote", "share", "page", "replace_key", "watch"];

fn main() -> Result<(), Box<dyn Error>> {
    tauri_build::try_build(Attributes::new().app_manifest(AppManifest::new().commands(COMMANDS)))?;
    write_first_policy()
}

/// Write the policy to `policy` in OUT_DIR.
fn write_first_policy() -> Result<(), Box<dyn Error>> {
    let out = env::var("OUT_DIR")?;
    let package = pair::package().map_err(|e| format!("the package of the app: {e:?}"))?;
    let policy = idris_package::first_policy(&package, issued()?)
        .map_err(|e| format!("the first policy of the app: {e:?}"))?;
    let policy = idris_codec::write_policy(&policy);
    fs::write(Path::new(&out).join("policy"), policy.bytes)?;
    if env::var("PROFILE")? == "release" {
        // The term of the policy begins with the build, so a release build makes a new one each
        // time: a file that never exists always counts as changed. A debug build keeps the
        // policy until this script or the package changes; otherwise every build would compile
        // the client anew.
        println!("cargo:rerun-if-changed={out}/never");
    }
    Ok(())
}

/// The moment of the build, or SOURCE_DATE_EPOCH, which is in seconds.
fn issued() -> Result<Time, Box<dyn Error>> {
    const EPOCH: &str = "SOURCE_DATE_EPOCH";
    println!("cargo:rerun-if-env-changed={EPOCH}");
    let Some(seconds) = env::var_os(EPOCH) else {
        return Ok(clock::at(SystemTime::now()));
    };
    let seconds = seconds.to_str().and_then(|s| s.parse::<u64>().ok());
    let ticks = seconds.and_then(|s| s.checked_mul(1000));
    ticks
        .map(Time)
        .ok_or_else(|| format!("{EPOCH} is not a number of seconds").into())
}
