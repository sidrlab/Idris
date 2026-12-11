#!/usr/bin/env bash
# Synthetic PDFs of criterion 2 (not in git): a text PDF with Arabic text,
# harakat and embedded Amiri, the text it typesets (text.txt), and ≈500-page
# 300 dpi scans in JPEG, JPEG 2000 and JBIG2. Needs typst, cjpeg,
# opj_compress, jbig2 on PATH.
# Usage: ./gen-data.sh [PAGES [OUTDIR]]   (default 500 pages into data/;
#        a relative OUTDIR is taken from this folder, not from the caller)
#        ./gen-data.sh --tools            versions of those tools
set -euo pipefail
cd "$(dirname "$0")"

# Tool versions (some print them with a non-zero exit status).
tools() {
  { typst --version || true; } | head -1
  { cjpeg -version 2>&1 || true; } | head -1
  { opj_compress -h 2>&1 || true; } | grep -m1 'compiled against openjp2' || true
  { jbig2 --version 2>&1 || true; } | head -1
}
if [ "${1:-}" = --tools ]; then
  tools
  exit
fi

PAGES=${1:-500}
OUT=${2:-data}
./fetch.sh
case "$(uname -s)" in
  Linux) LIB=vendor/pdfium-linux-x64/lib/libpdfium.so ;;
  Darwin) LIB=vendor/pdfium-mac-arm64/lib/libpdfium.dylib ;;
  *) echo "gen-data.sh runs on Linux and macOS" >&2; exit 1 ;;
esac
mkdir -p "$OUT"
for t in typst cjpeg opj_compress jbig2; do command -v $t >/dev/null || { echo "missing $t" >&2; exit 1; }; done
tools > "$OUT/tools.txt"
cargo run -q --release -p datagen -- text "$OUT/text.typ" "$PAGES"
SOURCE_DATE_EPOCH=0 typst compile --ignore-system-fonts --font-path vendor/amiri "$OUT/text.typ" "$OUT/text.pdf"
cargo run -q --release -p datagen -- scans "$OUT/text.pdf" "$OUT" "$(pwd)/$LIB"
ls -l "$OUT"/*.pdf
