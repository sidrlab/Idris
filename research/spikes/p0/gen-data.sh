#!/usr/bin/env bash
# Synthetic PDFs of criterion 2 into data/ (not in git): a text PDF with
# Arabic text, harakat and embedded Amiri, and ≈500-page 300 dpi scans in JPEG,
# JPEG 2000 and JBIG2. Needs typst, cjpeg, opj_compress, jbig2 on PATH.
# Usage: ./gen-data.sh [PAGES]   (default 500)
set -euo pipefail
cd "$(dirname "$0")"
PAGES=${1:-500}
./fetch.sh
case "$(uname -s)" in
  Linux) LIB=vendor/pdfium-linux-x64/lib/libpdfium.so ;;
  Darwin) LIB=vendor/pdfium-mac-arm64/lib/libpdfium.dylib ;;
  *) echo "gen-data.sh runs on Linux and macOS" >&2; exit 1 ;;
esac
mkdir -p data
for t in typst cjpeg opj_compress jbig2; do command -v $t >/dev/null || { echo "missing $t" >&2; exit 1; }; done
# Tool versions (some print them with a non-zero exit status).
{
  { typst --version || true; } | head -1
  { cjpeg -version 2>&1 || true; } | head -1
  { opj_compress -h 2>&1 || true; } | grep -m1 'compiled against openjp2'
  { jbig2 --version 2>&1 || true; } | head -1
} > data/tools.txt
cargo run -q --release -p datagen -- text data/text.typ "$PAGES"
SOURCE_DATE_EPOCH=0 typst compile --ignore-system-fonts --font-path vendor/amiri data/text.typ data/text.pdf
cargo run -q --release -p datagen -- scans data/text.pdf data "$(pwd)/$LIB"
ls -l data/*.pdf
