#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The device check of the pdf process on Android (ADR-0016, #75), on a phone
# over adb (arm64; ANDROID_SERIAL if more than one). Uses the debug APK:
# the self-test (apps/client/src-tauri/src/pdf/selftest.rs) and the stubs and
# probes (PdfDebug.kt) exist only there.
#
# Usage: tools/android-pdf-check.sh [APK]
#   APK: a debug APK built from this tree (default: build one with
#   `npx tauri android build --debug --apk --target aarch64`).
#
# Checks:
#   1. the APK: libpdfium.so is the pinned build; libidris_pdf_worker.so is
#      there and exports one symbol, the JNI entry point; the core's library
#      libidris_client_lib.so names no PDFium function (pdfium-render binds
#      them by name with dlsym, so they are strings, not symbols; the
#      worker's library must name FPDF_InitLibrary, or the check sees
#      nothing); PdfService is isolated, in its own process, not exported;
#   2. the self-test on the phone (pair, stubs, probes) — every case ok;
#   3. the app: the same main process before and after, no crash of it in
#      logcat; each pdf process took exactly one request; no pdf process
#      left once the self-test is done.
# Output: target/android-pdf-check/ (result JSON, logcat); exit 0 only if
# all hold.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pkg=org.sidrlab.idris
out=$root/target/android-pdf-check
phone=/sdcard/Android/data/$pkg/files
die() { echo "android-pdf-check: $*" >&2; exit 1; }
step() { echo; echo "== $*"; }
: "${ANDROID_HOME:?ANDROID_HOME is not set}"
: "${NDK_HOME:?NDK_HOME is not set}"
adb() { "$ANDROID_HOME/platform-tools/adb" "$@"; }
nm() { "$NDK_HOME/toolchains/llvm/prebuilt/linux-x86_64/bin/llvm-nm" "$@"; }
aapt2=$(ls -d "$ANDROID_HOME"/build-tools/*/aapt2 | sort -V | tail -1)
rm -rf "$out"; mkdir -p "$out"

apk=${1:-}
if [ -z "$apk" ]; then
  step "debug APK"
  (cd "$root/apps/client" && npx tauri android build --debug --apk --target aarch64) > "$out/build.log" 2>&1 ||
    { tail -30 "$out/build.log"; die "the build failed ($out/build.log)"; }
  apk=$(ls "$root"/apps/client/src-tauri/gen/android/app/build/outputs/apk/*/debug/*.apk | head -1)
fi
[ -f "$apk" ] || die "no APK $apk"
echo "$apk"

step "APK: libraries and manifest"
"$root/tools/fetch-pdfium.sh" android-arm64 > /dev/null
unzip -o -q "$apk" 'lib/*' -d "$out/apk"
want=$(sha256sum "$root/target/pdfium/android-arm64/lib/libpdfium.so" | cut -d' ' -f1)
got=$(sha256sum "$out/apk/lib/arm64-v8a/libpdfium.so" | cut -d' ' -f1)
[ "$got" = "$want" ] || die "libpdfium.so: sha256 $got, want $want (the pinned build)"
echo "libpdfium.so: the pinned build, sha256 $got"
exports=$(nm -D --defined-only "$out/apk/lib/arm64-v8a/libidris_pdf_worker.so" | awk '$2 == "T" {print $3}' | grep '^Java_' || true)
[ "$exports" = Java_org_sidrlab_idris_pdf_PdfWorker_run ] || die "libidris_pdf_worker.so exports JNI: $exports"
echo "libidris_pdf_worker.so: JNI entry $exports"
# PDFium functions are bound by name (dlsym): look for the names as strings.
names() { { LC_ALL=C grep -a -o 'FPDF_[A-Za-z_]*' "$1" || true; } | sort -u | wc -l; }
worker=$(names "$out/apk/lib/arm64-v8a/libidris_pdf_worker.so")
LC_ALL=C grep -a -q FPDF_InitLibrary "$out/apk/lib/arm64-v8a/libidris_pdf_worker.so" ||
  die "non-vacuity: libidris_pdf_worker.so does not name FPDF_InitLibrary"
core=$(names "$out/apk/lib/arm64-v8a/libidris_client_lib.so")
[ "$core" = 0 ] || die "libidris_client_lib.so (the core) names $core PDFium functions"
echo "libidris_client_lib.so: no PDFium function name (the worker names $worker)"
"$aapt2" dump xmltree --file AndroidManifest.xml "$apk" > "$out/manifest.txt"
python3 -I - "$out/manifest.txt" <<'EOF'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
blocks = re.split(r"\n\s*E: ", text)
svc = [b for b in blocks if b.startswith("service") and '"org.sidrlab.idris.pdf.PdfService"' in b]
if len(svc) != 1:
    sys.exit(f"PdfService: {len(svc)} declarations")
b = svc[0]
need = {
    "isolatedProcess": r'isolatedProcess\(0x[0-9a-f]+\)=true\b',
    "process :pdf": r'process\(0x[0-9a-f]+\)=":pdf"',
    "exported false": r'exported\(0x[0-9a-f]+\)=false\b',
}
bad = [k for k, rx in need.items() if not re.search(rx, b)]
if bad:
    sys.exit(f"PdfService lacks {bad}:\n{b}")
print("PdfService: isolatedProcess, process :pdf, not exported")
EOF

step "install and run the self-test"
[ "$(adb get-state 2>/dev/null)" = device ] || { adb devices -l; die "no phone in adb"; }
echo "phone: $(adb shell getprop ro.product.model | tr -d '\r'), Android $(adb shell getprop ro.build.version.release | tr -d '\r') (API $(adb shell getprop ro.build.version.sdk | tr -d '\r'))"
adb install -r "$apk" > /dev/null
adb shell am force-stop "$pkg"
adb shell mkdir -p "$phone"
adb push "$root/fixtures/source/islamhouse-2832482/facsimile/ar-almuqadimat-alajrumia.pdf" "$phone/pair.pdf" > /dev/null
adb shell rm -f "$phone/pdf-selftest.json"
adb logcat -b all -c
adb shell input keyevent KEYCODE_WAKEUP
adb shell am start -W -n "$pkg/.MainActivity" --es pdf-selftest pdf-selftest.json > /dev/null
main=$(adb shell pidof "$pkg" | tr -d '\r')
[ -n "$main" ] || die "the app did not start"
echo "main process $main"
for _ in $(seq 1 240); do
  adb shell test -f "$phone/pdf-selftest.json" && break
  adb shell pidof "$pkg" > /dev/null || break
  sleep 1
done
adb shell test -f "$phone/pdf-selftest.json" || { adb logcat -d > "$out/logcat.txt"; die "no result (logcat: $out/logcat.txt)"; }
adb pull "$phone/pdf-selftest.json" "$out/" > /dev/null
# Unbound processes end; give the system a moment before looking.
sleep 5
adb logcat -d -b all > "$out/logcat.txt"
adb logcat -d -b crash --pid="$main" > "$out/crash-main.txt"
adb shell ps -A -o PID,USER,NAME > "$out/ps.txt"
after=$(adb shell pidof "$pkg" | tr -d '\r')

step "result"
python3 -I - "$out" "$main" "$after" <<'EOF'
import json, re, sys
out, main, after = sys.argv[1:]
r = json.load(open(f"{out}/pdf-selftest.json", encoding="utf-8"))
fail = []
for c in r["cases"]:
    ms = f'{c["ms"]} ms' if "ms" in c else ""
    print(f'{"ok  " if c["ok"] else "FAIL"} {c["name"]:<40} {ms:>9}  {c["result"][:90]}')
    if not c["ok"]:
        fail.append(c["name"])
print(f'raster of page 3: {r["raster"]}')
for k, v in r["probes"].items():
    print(f"probes {k}:")
    for line in (v or "").splitlines():
        print(f"  {line}")
log = open(f"{out}/logcat.txt", encoding="utf-8", errors="replace").read().splitlines()
# Each pdf process: one "request" line, no refused second one.
per_pid = {}
for line in log:
    m = re.match(r"\S+ \S+\s+(\d+)\s+\d+ I IdrisPdf: (.*)", line)
    if m:
        per_pid.setdefault(m.group(1), []).append(m.group(2))
multi = {p: v for p, v in per_pid.items() if v != ["request"]}
print(f"pdf processes with a request: {len(per_pid)}; not exactly one request: {multi or 'none'}")
if not per_pid or multi:
    fail.append("one request per process")
starts = [l for l in log if re.search(r"Start proc \d+:org\.sidrlab\.idris:pdf", l)]
print(f"pdf processes started (ActivityManager): {len(starts)}")
crash = [l for l in open(f"{out}/crash-main.txt", encoding="utf-8", errors="replace").read().splitlines()
         if l.strip() and not l.startswith("---------")]
print(f"crash log of the main process: {len(crash)} lines")
if crash:
    fail.append("crash of the main process")
    print("\n".join(crash[:10]))
if main != after:
    fail.append(f"main process {main} -> {after!r}")
print(f"main process {main} before, {after!r} after")
left = [l for l in open(f"{out}/ps.txt").read().splitlines() if ":pdf" in l]
print(f"pdf processes left: {left or 'none'}")
if left:
    fail.append("pdf processes left")
if not r["ok"]:
    fail.append("self-test")
if fail:
    sys.exit("FAIL: " + ", ".join(fail))
print("OK")
EOF
