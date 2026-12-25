#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# PDFium for the pdf process (ADR-0016): the build chromium/8179 of
# bblanchon/pdfium-binaries, the API of pdfium-render 0.9.7, pinned by sha256
# as in spike P0 (research/spikes/p0/DEPENDENCIES.md, "Доверие к сборщику
# PDFium"; attestation and licences/ next to the library — #84).
#
# Usage (from anywhere): tools/fetch-pdfium.sh [linux-x64|android-arm64]...
#   default: linux-x64. Unpacks into target/pdfium/<platform>/ (not in git);
#   the library is target/pdfium/<platform>/lib/libpdfium.so.
# With IDRIS_DOWNLOADS set, the archive is kept there and reused.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
base=https://github.com/bblanchon/pdfium-binaries/releases/download/chromium%2F8179

sha() { sha256sum "$1" | cut -d' ' -f1; }

fetch() {
  local plat=$1 sum=$2
  local dest=$root/target/pdfium/$plat
  local cache=${IDRIS_DOWNLOADS:-$root/target/pdfium}
  local tgz=$cache/pdfium-$plat-8179.tgz
  if [ -f "$dest/lib/libpdfium.so" ] && [ -f "$dest/.sha256" ] \
     && [ "$(cat "$dest/.sha256")" = "$sum" ]; then
    return
  fi
  mkdir -p "$cache"
  if ! { [ -f "$tgz" ] && [ "$(sha "$tgz")" = "$sum" ]; }; then
    echo "fetch-pdfium: download $plat"
    curl -sSfL --retry 3 -o "$tgz.part" "$base/pdfium-$plat.tgz"
    if [ "$(sha "$tgz.part")" != "$sum" ]; then
      echo "fetch-pdfium: sha256 mismatch for pdfium-$plat.tgz" >&2
      rm -f "$tgz.part"; exit 1
    fi
    mv "$tgz.part" "$tgz"
  fi
  rm -rf "$dest" "$dest.part"
  mkdir -p "$dest.part"
  tar -xzf "$tgz" -C "$dest.part"
  echo "$sum" > "$dest.part/.sha256"
  mv "$dest.part" "$dest"
  echo "fetch-pdfium: $dest/lib/libpdfium.so"
}

[ $# -gt 0 ] || set -- linux-x64
for plat in "$@"; do
  case $plat in
    linux-x64) fetch linux-x64 b4766a6bf2856efbcc6c3cc7d6ae9022bdc6bb36ddc1acdd92d1f1873f773f4b ;;
    android-arm64) fetch android-arm64 e74f8d3deb968dcf7e09a15152f19393df932ffc4e519149e61e8e0ee15c9753 ;;
    *) echo "fetch-pdfium: unknown platform $plat" >&2; exit 2 ;;
  esac
done
