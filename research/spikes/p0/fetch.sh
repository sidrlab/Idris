#!/usr/bin/env bash
# Pinned downloads of the spike (rule 10; DEPENDENCIES.md): each file is
# checked against its sha256 and kept under vendor/ (not in git).
# Usage: ./fetch.sh            — data and fonts
set -euo pipefail
cd "$(dirname "$0")"

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# fetch URL OUT SHA256
fetch() {
  local url=$1 out=$2 sum=$3
  if [ -f "$out" ] && [ "$(sha256 "$out")" = "$sum" ]; then return; fi
  mkdir -p "$(dirname "$out")"
  curl -sSfL --retry 3 -o "$out.part" "$url"
  local got; got=$(sha256 "$out.part")
  if [ "$got" != "$sum" ]; then
    echo "sha256 mismatch for $out: got $got, want $sum" >&2
    rm -f "$out.part"; exit 1
  fi
  mv "$out.part" "$out"
}

# Unicode 18.0.0 = U of the oracle (ICU4X 2.4.0 data). Trust on first use:
# unicode.org publishes no checksums; these are the sums of 2026-12-07.
UCD=https://www.unicode.org/Public/18.0.0/ucd/auxiliary
fetch $UCD/GraphemeBreakProperty.txt vendor/ucd-18.0.0/GraphemeBreakProperty.txt \
  0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a
fetch $UCD/GraphemeBreakTest.txt vendor/ucd-18.0.0/GraphemeBreakTest.txt \
  b0cf047ee94485bbdc846de2b902f5f8a815f6b674f9d04223cddadd91c9df31
