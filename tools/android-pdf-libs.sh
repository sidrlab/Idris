#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The native libraries of PdfService on Android (ADR-0016), arm64-v8a only:
# libidris_pdf_worker.so (the cdylib of crates/pdf-worker) and the pinned
# libpdfium.so of tools/fetch-pdfium.sh. The Gradle build of the app calls
# this before it merges native libraries.
#
# Usage: tools/android-pdf-libs.sh <debug|release> <jniLibs dir>
#   writes <jniLibs dir>/arm64-v8a/{libidris_pdf_worker.so,libpdfium.so}.
# Needs NDK_HOME (the NDK of README) and the Rust target aarch64-linux-android.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
profile=${1:?debug or release}
out=${2:?jniLibs dir}
case $profile in
  debug) flags=(); dir=debug ;;
  release) flags=(--release); dir=release ;;
  *) echo "android-pdf-libs: profile $profile is not debug or release" >&2; exit 2 ;;
esac
: "${NDK_HOME:?NDK_HOME is not set}"

# The linker of the NDK for the app's minSdk (29, ADR-0016).
linker=$NDK_HOME/toolchains/llvm/prebuilt/linux-x86_64/bin/aarch64-linux-android29-clang
[ -x "$linker" ] || { echo "android-pdf-libs: no $linker" >&2; exit 1; }

cd "$root"
CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=$linker \
  cargo build --locked -p idris-pdf-worker --lib --target aarch64-linux-android "${flags[@]}"
tools/fetch-pdfium.sh android-arm64

abi=$out/arm64-v8a
mkdir -p "$abi"
# Copies, not links: the APK must hold the files built now.
cp -f "${CARGO_TARGET_DIR:-target}/aarch64-linux-android/$dir/libidris_pdf_worker.so" "$abi/"
cp -f target/pdfium/android-arm64/lib/libpdfium.so "$abi/"
echo "android-pdf-libs: $abi"
