#!/usr/bin/env bash
# Pinned downloads of the spike (rule 10; DEPENDENCIES.md): each file is
# checked against its sha256 and kept under vendor/ (not in git).
# Usage: ./fetch.sh [linux-x64|android-arm64|win-x64|mac-arm64]...
#        (PDFium for the given platforms; default: the host)
#        ./fetch.sh --no-pdfium   (no PDFium: the self-test of criteria 1, 3, 4)
# With IDRIS_SPIKE_DOWNLOADS set (run.sh: a cache shared by clean copies),
# a file is downloaded there once and copied into vendor/; the copy is
# checked against the same sha256.
set -euo pipefail
cd "$(dirname "$0")"

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# put FILE.part DEST SHA256: move FILE.part to DEST if its sha256 is SHA256
put() {
  local part=$1 dest=$2 sum=$3 got
  got=$(sha256 "$part")
  if [ "$got" != "$sum" ]; then
    echo "sha256 mismatch for $dest: got $got, want $sum" >&2
    rm -f "$part"; exit 1
  fi
  mv "$part" "$dest"
}

# fetch URL OUT SHA256   (OUT under vendor/)
fetch() {
  local url=$1 out=$2 sum=$3
  if [ -f "$out" ] && [ "$(sha256 "$out")" = "$sum" ]; then return; fi
  local src=${IDRIS_SPIKE_DOWNLOADS:+$IDRIS_SPIKE_DOWNLOADS/${out#vendor/}}
  src=${src:-$out}
  if ! { [ -f "$src" ] && [ "$(sha256 "$src")" = "$sum" ]; }; then
    echo "fetch.sh: download $url"
    mkdir -p "$(dirname "$src")"
    curl -sSfL --retry 3 -o "$src.part" "$url"
    put "$src.part" "$src" "$sum"
  fi
  if [ "$src" != "$out" ]; then
    echo "fetch.sh: $out from $src"
    mkdir -p "$(dirname "$out")"
    cp "$src" "$out.part"
    put "$out.part" "$out" "$sum"
  fi
}

# Unicode 18.0.0 = U of the oracle (ICU4X 2.4.0 data). Trust on first use:
# unicode.org publishes no checksums; these are the sums of 2026-12-07.
UCD=https://www.unicode.org/Public/18.0.0/ucd/auxiliary
fetch $UCD/GraphemeBreakProperty.txt vendor/ucd-18.0.0/GraphemeBreakProperty.txt \
  0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a
fetch $UCD/GraphemeBreakTest.txt vendor/ucd-18.0.0/GraphemeBreakTest.txt \
  b0cf047ee94485bbdc846de2b902f5f8a815f6b674f9d04223cddadd91c9df31

# Amiri 1.003 (OFL-1.1): the text font of the interface and of the synthetic PDFs.
fetch https://github.com/aliftype/amiri/releases/download/1.003/Amiri-1.003.zip \
  vendor/Amiri-1.003.zip 81af0aff7d2086d8af24cea7202f7546130997982534691373485cd96744d05e
if [ ! -f ui/www/fonts/Amiri-Regular.ttf ]; then
  mkdir -p ui/www/fonts vendor/amiri
  unzip -q -o -j vendor/Amiri-1.003.zip '*/Amiri-Regular.ttf' '*/OFL.txt' -d vendor/amiri
  cp vendor/amiri/Amiri-Regular.ttf vendor/amiri/OFL.txt ui/www/fonts/
fi

# PDFium chromium/8179 from bblanchon/pdfium-binaries (the API pdfium-render
# 0.9.7 targets). Provenance: gh attestation verify (DEPENDENCIES.md).
PDFIUM=https://github.com/bblanchon/pdfium-binaries/releases/download/chromium%2F8179
pdfium() {
  local plat=$1 sum=$2
  fetch "$PDFIUM/pdfium-$plat.tgz" "vendor/pdfium-$plat.tgz" "$sum"
  if [ ! -d "vendor/pdfium-$plat" ]; then
    mkdir -p "vendor/pdfium-$plat.part"
    tar -xzf "vendor/pdfium-$plat.tgz" -C "vendor/pdfium-$plat.part"
    mv "vendor/pdfium-$plat.part" "vendor/pdfium-$plat"
  fi
}
host_platform() {
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) echo linux-x64 ;;
    Darwin-arm64) echo mac-arm64 ;;
    MINGW*-x86_64|MSYS*-x86_64) echo win-x64 ;;
    *) echo "unsupported host $(uname -s)-$(uname -m)" >&2; exit 1 ;;
  esac
}
if [ "${1:-}" = --no-pdfium ]; then
  echo "fetch.sh: no PDFium"
  exit
fi
for plat in "${@:-$(host_platform)}"; do
  case $plat in
    linux-x64) pdfium linux-x64 b4766a6bf2856efbcc6c3cc7d6ae9022bdc6bb36ddc1acdd92d1f1873f773f4b ;;
    android-arm64) pdfium android-arm64 e74f8d3deb968dcf7e09a15152f19393df932ffc4e519149e61e8e0ee15c9753 ;;
    win-x64) pdfium win-x64 836a77c9053f624839c66010cddea7b675628a36b8831d2330178bb169d241b6 ;;
    mac-arm64) pdfium mac-arm64 44b7c6f55dd33454d0909728bd0adf6c86a8e141b36f07a6b6f50e228e1dfb46 ;;
    *) echo "unknown platform $plat" >&2; exit 1 ;;
  esac
done
