#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The device check of the key store on Android (docs/specs/signer.md, #76), on a phone or an
# emulator over adb (arm64; ANDROID_SERIAL if more than one). Uses the debug APK: only there
# are the self-test (apps/client/src-tauri/src/signer_selftest.rs) and its Kotlin side
# (PdfDebug.kt).
#
# Usage: tools/android-signer-check.sh [APK]
#   APK: a debug APK built from this tree (default: build one with
#   `npx tauri android build --debug --apk --target aarch64`).
#
# Runs the self-test twice, with a new process each time: every case must pass, and the
# second run must find the seed that the first one has left, under a key of AES-256-GCM that
# the Keystore does not give out. After a restart of the phone the first run must find it too.
# Output: target/android-signer-check/; exit 0 only if all hold.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pkg=org.sidrlab.idris
out=$root/target/android-signer-check
phone=/sdcard/Android/data/$pkg/files
die() { echo "android-signer-check: $*" >&2; exit 1; }
: "${ANDROID_HOME:?ANDROID_HOME is not set}"
adb() { "$ANDROID_HOME/platform-tools/adb" "$@"; }
prop() { adb shell getprop "$1" | tr -d '\r'; }
rm -rf "$out"; mkdir -p "$out"
[ "$(adb get-state 2>/dev/null)" = device ] || { adb devices -l; die "no phone in adb"; }

apk=${1:-}
if [ -z "$apk" ]; then
  (cd "$root/apps/client" && npx tauri android build --debug --apk --target aarch64) > "$out/build.log" 2>&1 ||
    { tail -30 "$out/build.log"; die "the build failed ($out/build.log)"; }
  apk=$(ls "$root"/apps/client/src-tauri/gen/android/app/build/outputs/apk/*/debug/*.apk | head -1)
fi
echo "$apk"
echo "phone: $(prop ro.product.model), Android $(prop ro.build.version.release) (API $(prop ro.build.version.sdk))"
adb install -r "$apk" > /dev/null
adb logcat -b all -c

for run in 1 2; do
  report=signer-$run.json
  adb shell am force-stop "$pkg"
  adb shell rm -f "$phone/$report"
  adb shell input keyevent KEYCODE_WAKEUP
  adb shell am start -W -n "$pkg/.MainActivity" --es signer-selftest "$report" > /dev/null
  # On the phone, without a call of adb for each look; the end of the app ends it too.
  adb shell "for i in \$(seq 1 200); do [ -f $phone/$report ] && break; pidof $pkg > /dev/null || break; sleep 0.2; done"
  adb logcat -d -b all > "$out/logcat.txt"
  adb shell test -f "$phone/$report" || die "no result of the run $run (logcat: $out/logcat.txt)"
  adb pull "$phone/$report" "$out/" > /dev/null
done
adb shell am force-stop "$pkg"

python3 -I - "$out" <<'PY'
import json, sys
runs = [json.load(open(f"{sys.argv[1]}/signer-{n}.json", encoding="utf-8")) for n in (1, 2)]
fail = []
for n, run in enumerate(runs, 1):
    print(f"== run {n}: the seed of the last run is there: {run['stayed']}; its key: {run['key']}")
    print(f"put {run['put_ms']:.1f} ms, get {run['get_ms']:.1f} ms, delete {run['delete_ms']:.1f} ms (medians of 21)")
    for c in run["cases"]:
        print(f"{'ok  ' if c['ok'] else 'FAIL'} {c['name']:<44} {c['ms']:>6} ms  {(c['result'] or '')[:200]}")
        if not c["ok"]:
            fail.append(f"run {n}: {c['name']}")
if not runs[1]["stayed"]:
    fail.append("the seed is not there after a restart of the app")
if not (runs[1]["key"] or "").startswith("AES 256 GCM, not exported"):
    fail.append("the key is not AES-256-GCM kept in the Keystore")
print("FAIL: " + "; ".join(fail) if fail else "OK")
sys.exit(bool(fail))
PY
