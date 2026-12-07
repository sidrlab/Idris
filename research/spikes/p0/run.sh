#!/usr/bin/env bash
# Runs a committed revision of the spike on a clean copy of its exact SHA
# (git worktree, as tools/reproduce-at.sh of the mechanization does).
# Uncommitted edits are never run.
#
# Usage: ./run.sh <platform> [<rev> [selftest|bench]]
#   platform: linux | macos | windows | android; rev: default HEAD
#   selftest (default): pinned downloads without PDFium, Rust tests, interface
#     tests, the app build and its self-test of criteria 1, 3 and 4 (README);
#     the app runs without the PDFium library and does not link it. Its
#     result carries host: the system and, on GitHub Actions, the runner
#     image. macos and windows run in CI (.github/workflows/spike-p0.yml),
#     windows in Git Bash.
#   android (selftest only; Linux host, the phone over adb): the APK, arm64-v8a
#     only, is built, installed and runs the same self-test in Android System
#     WebView; the result comes back by adb pull. Rust and interface tests run
#     on the host and belong to the linux run. Needs ANDROID_HOME (default
#     ~/Android/Sdk) with NDK $NDK_VERSION, JDK 17 (IDRIS_SPIKE_JDK17, default
#     /usr/lib/jvm/java-17-openjdk), the Rust target aarch64-linux-android of the
#     pinned toolchain and one phone in adb devices (or ANDROID_SERIAL).
#   bench (Linux only so far): criterion 2 in the release app on the synthetic
#     PDFs of gen-data.sh, taken from the data cache (below).
# Result: out/<platform>-<sha>[-bench].json and .log (the whole run) in this
# folder; android adds out/android-<sha>-gradle-deps.txt. Exit status 0 only if every step passed; bench times over 1 s do not
# fail a Linux run (criterion 2 is measured on the phone).
#
# Heavy state lives outside the copy, in $IDRIS_SPIKE_CACHE (default
# ~/.cache/idris-spike-p0): the Cargo target directory (Cargo rebuilds what
# changed by its fingerprints of the sources), the pinned downloads (each
# checked by sha256 on every use, fetch.sh) and the bench data: data/<key>,
# where <key> is a hash of the generator inputs (data_key), generated on a
# miss and checked against its SHA256SUMS on a hit. npm packages come from
# the npm cache: npm ci --prefer-offline.
set -euo pipefail

SELFTEST_TIMEOUT=900 # seconds; the self-test takes a few seconds on Linux
ANDROID_PKG=org.sidrlab.idris.spikep0 # identifier in app/tauri.conf.json
NDK_VERSION=30.0.16248370             # DEPENDENCIES.md
BENCH_TIMEOUT=1800   # seconds
DATA_PAGES=500       # pages of the bench PDFs

die() { echo "run.sh: $*" >&2; exit 2; }

host_os() {
  case "$(uname -s)" in
    Linux) echo linux ;;
    Darwin) echo macos ;;
    MINGW* | MSYS* | CYGWIN*) echo windows ;;
    *) echo "unknown: $(uname -s)" ;;
  esac
}

# run_with_timeout SECONDS CMD...: the exit status of CMD, or that of its kill.
# Portable (macOS has no timeout(1)); the watchdog ends within 1 s of CMD.
run_with_timeout() {
  local secs=$1
  shift
  "$@" &
  local pid=$! st=0
  (
    for ((i = 0; i < secs; i++)); do
      sleep 1
      kill -0 "$pid" 2>/dev/null || exit 0
    done
    echo "run.sh: timeout after ${secs}s" >&2
    kill "$pid"
  ) &
  local dog=$!
  wait "$pid" || st=$?
  wait "$dog" || true
  return "$st"
}

sha256() { sha256sum "$@" | cut -d' ' -f1; }

# Sets KEY_TEXT to the inputs the bench data depend on, one per line; its
# sha256 names the cache entry. Generator and script sources by git object id.
# Each value is an assignment of its own, so a failure stops the run (set -e)
# instead of leaving a field empty.
data_key() {
  local f id amiri pdfium rustc tools
  KEY_TEXT=
  for f in datagen gen-data.sh Cargo.lock rust-toolchain.toml; do
    id=$(git rev-parse "HEAD:./$f")
    KEY_TEXT+="$f $id"$'\n'
  done
  amiri=$(sha256 vendor/Amiri-1.003.zip)
  pdfium=$(sha256 vendor/pdfium-linux-x64.tgz)
  rustc=$(rustc --version)
  tools=$(./gen-data.sh --tools)
  KEY_TEXT+="pages $DATA_PAGES"$'\n'"amiri $amiri"$'\n'"pdfium $pdfium"$'\n'"tool $rustc"$'\n'
  KEY_TEXT+=$(sed 's/^/tool /' <<<"$tools")
}

# Sets DATA_DIR to the cache entry of the bench data, generated on a miss
# (into .part, then renamed) or its sums checked on a hit (DATA_CACHE = hit,
# miss).
data() {
  local keytext key dir
  data_key
  keytext=$KEY_TEXT
  printf '%s\n' "$keytext"
  key=$(printf '%s\n' "$keytext" | sha256 -)
  dir=$IDRIS_SPIKE_DATA_CACHE/${key:0:16}
  if [ -d "$dir" ]; then
    echo "cache hit: $dir"
    [ "$(cat "$dir/key.txt")" = "$keytext" ] || die "data cache $dir: key.txt differs from the key"
    (cd "$dir" && sha256sum --quiet --strict -c SHA256SUMS) ||
      die "data cache $dir: a sum does not match; remove the directory to generate the data again"
    DATA_CACHE=hit
  else
    echo "cache miss: $DATA_PAGES pages into $dir"
    rm -rf "$dir.part"
    ./gen-data.sh "$DATA_PAGES" "$dir.part"
    printf '%s\n' "$keytext" >"$dir.part/key.txt"
    (cd "$dir.part" && sha256sum -- * >SHA256SUMS)
    mv "$dir.part" "$dir"
    DATA_CACHE=miss
  fi
  cat "$dir/SHA256SUMS"
  DATA_DIR=$dir
}

# Criterion 2 on the synthetic PDFs, release build (Linux only so far).
bench_steps() {
  local json=$1
  step "pinned downloads (fetch.sh)"
  ./fetch.sh

  step "bench data (cache by the generator inputs, gen-data.sh)"
  data

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "app build, release (Tauri CLI from the lockfile)"
  local bin=$CARGO_TARGET_DIR/release/spike-app
  rm -f "$bin"
  node_modules/.bin/tauri build --ci --no-bundle -- --locked

  step "bench of criterion 2"
  local st=0
  IDRIS_SPIKE_MODE=bench IDRIS_SPIKE_OUT=$json \
    IDRIS_SPIKE_PDFIUM=$PWD/vendor/pdfium-linux-x64/lib/libpdfium.so \
    IDRIS_SPIKE_DATA=$DATA_DIR run_with_timeout "$BENCH_TIMEOUT" "$bin" || st=$?
  echo "app exit status $st"
  [ -f "$json" ] || die "no bench result $json"
  # The data the bench ran on, into the result; then a summary.
  node -e '
    const fs = require("fs");
    const [json, dir, status] = process.argv.slice(1);
    const r = JSON.parse(fs.readFileSync(json, "utf8"));
    const lines = (f) => fs.readFileSync(`${dir}/${f}`, "utf8").trim().split("\n");
    r.data = {
      dir, cache: status, key: lines("key.txt"),
      sha256: Object.fromEntries(lines("SHA256SUMS").map((l) => l.split(/ +/).reverse())),
    };
    fs.writeFileSync(json, JSON.stringify(r, null, 1) + "\n");
    console.log(`webview ${r.env.webview}, ${r.env.os}, window ${r.env.window}, dpr ${r.env.devicePixelRatio}`);
    const ms = (s) => `median ${s.median?.toFixed(1)} max ${s.max?.toFixed(1)} ms, ${s.under}/${s.n} < ${r.bench?.limitMs} ms`;
    for (const f of r.bench?.files ?? []) {
      console.log(`${f.name}: ${f.pages} pages, goto page ${f.gotoPage}`);
      console.log(`  open  ${ms(f.open.totalMs)}`);
      console.log(`  goto  ${ms(f.goto.totalMs)}`);
      for (const [k, z] of Object.entries(f.zoom)) console.log(`  zoom ${k}× ${ms(z.totalMs)}`);
      console.log(`  decode ${f.decode.imagesPerPage} image(s)/page, ${f.decode.widthPx} px: page 1 ${ms(f.decode.firstMs)}`);
      console.log(`         goto page ${ms(f.decode.gotoMs)}`);
    }
    const t = r.bench?.textLayer;
    if (t) console.log(`text layer: ${t.equalPages}/${t.pages} pages equal to the source`);
    for (const f of r.failures ?? r.bench?.failures ?? []) console.log(`  ${f}`);
    console.log(`page checks: ${r.ok === true ? "ok" : "FAIL"}`);
    process.exit(r.ok === true ? 0 : 1);
  ' "$json" "$DATA_DIR" "$DATA_CACHE"
  [ "$st" = 0 ] || die "the app exited with $st"
}

# The host as key=value lines: its system and, on GitHub Actions, the runner
# image (ImageOS, ImageVersion). The engine's version is env.webview of the
# result: WebKitGTK, WebView2 Runtime, WebKit.framework (CFBundleVersion).
host_props() {
  local platform=$1
  echo "uname=$(uname -srm)"
  case $platform in
    macos)
      echo "os=$(sw_vers -productName) $(sw_vers -productVersion) ($(sw_vers -buildVersion))"
      echo "safari=$(defaults read /Applications/Safari.app/Contents/Info CFBundleShortVersionString 2>/dev/null || echo unknown)"
      ;;
    windows) echo "os=$(cmd //c ver | tr -d '\r' | sed '/^$/d')" ;;
    linux) echo "os=$(. /etc/os-release && echo "$PRETTY_NAME")" ;;
  esac
  [ -z "${ImageOS:-}" ] || echo "runnerImage=$ImageOS ${ImageVersion:-}"
}

# merge_props JSON KEY FILE: the key=value lines of FILE into the result as
# the object KEY (device: the phone; host: the desktop host).
merge_props() {
  node -e '
    const fs = require("fs");
    const [json, key, props] = process.argv.slice(1);
    const r = JSON.parse(fs.readFileSync(json, "utf8"));
    r[key] = Object.fromEntries(fs.readFileSync(props, "utf8").trim().split("\n")
      .map((l) => [l.slice(0, l.indexOf("=")), l.slice(l.indexOf("=") + 1)]));
    fs.writeFileSync(json, JSON.stringify(r, null, 1) + "\n");
  ' "$1" "$2" "$3"
}

# A self-test result counts only with all three suites present and ok, and
# without PDFium.
selftest_verdict() {
  local json=$1
  [ -f "$json" ] || die "no self-test result $json"
  node -e '
    const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
    console.log(`webview ${r.env.webview}, Unicode ${r.env.unicode}, ${r.env.os}, PDFium ${r.env.pdfium}`);
    if (r.host) console.log(`host ${Object.entries(r.host).map(([k, v]) => `${k}=${v}`).join("; ")}`);
    let ok = r.ok === true && r.env.pdfium === null;
    for (const k of ["criterion1", "criterion3", "criterion4"]) {
      const s = r.suites[k];
      console.log(`${k}: ${s ? (s.ok ? "ok" : "FAIL") + ` (${s.cases} cases)` : "MISSING"}`);
      if (!s || s.ok !== true) ok = false;
      for (const f of (s?.failures ?? []).slice(0, 5)) console.log(`  ${f}`);
    }
    process.exit(ok ? 0 : 1);
  ' "$json"
}

# Android (Linux host): the debug APK, arm64-v8a only, on the phone over adb
# and its self-test of criteria 1, 3, 4 in Android System WebView.
# MainActivity (app/gen/android) turns the extras of am start into
# IDRIS_SPIKE_MODE and IDRIS_SPIKE_OUT, a file in the app's directory on
# external storage, from where adb pull takes it.
android_steps() {
  local json=$1
  step "Android toolchain: JDK 17, NDK $NDK_VERSION, Rust target"
  export ANDROID_HOME=${ANDROID_HOME:-$HOME/Android/Sdk}
  export JAVA_HOME=${IDRIS_SPIKE_JDK17:-/usr/lib/jvm/java-17-openjdk}
  export NDK_HOME=$ANDROID_HOME/ndk/$NDK_VERSION
  echo "ANDROID_HOME=$ANDROID_HOME"; echo "JAVA_HOME=$JAVA_HOME"; echo "NDK_HOME=$NDK_HOME"
  [ -d "$NDK_HOME" ] || die "no NDK $NDK_VERSION in $NDK_HOME"
  local jv
  jv=$("$JAVA_HOME/bin/java" -version 2>&1) || die "no java in $JAVA_HOME"
  echo "$jv" | sed 's/^/  /'
  grep -q ' version "17\.' <<<"$jv" || die "JAVA_HOME is not a JDK 17 (IDRIS_SPIKE_JDK17)"
  rustup target list --installed | grep -qx aarch64-linux-android ||
    die "no Rust target aarch64-linux-android; rustup target add aarch64-linux-android --toolchain $(rustc --version | cut -d' ' -f2)"
  echo "Rust target aarch64-linux-android: installed"

  step "phone (adb)"
  adb() { "$ANDROID_HOME/platform-tools/adb" "$@"; }
  adb version | head -2
  [ "$(adb get-state 2>/dev/null)" = device ] ||
    { adb devices -l; die "no phone ready in adb: connect one, or set ANDROID_SERIAL"; }
  local props=$IDRIS_SPIKE_TMP/device.txt
  {
    for p in ro.product.manufacturer ro.product.model ro.soc.model ro.build.version.release \
      ro.build.version.sdk ro.build.version.incremental; do
      echo "$p=$(adb shell getprop "$p" | tr -d '\r')"
    done
    adb shell dumpsys webviewupdate | tr -d '\r' | grep -m1 'Current WebView package' |
      sed 's/^ *Current WebView package (name, version): /webview=/'
  } >"$props"
  sed 's/^/  /' "$props"
  grep -q '^webview=(' "$props" || die "no WebView package in dumpsys webviewupdate"

  step "pinned downloads without PDFium (fetch.sh --no-pdfium)"
  ./fetch.sh --no-pdfium

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "APK build: debug, arm64-v8a only (Tauri CLI from the lockfile)"
  local apk=app/gen/android/app/build/outputs/apk/universal/debug/app-universal-debug.apk
  # The build script of tauri 2.13.0 writes TauriActivity.kt into generated/
  # of the copy, but Cargo reruns it only when a file it wrote changes, not
  # when WRY_ANDROID_KOTLIN_FILES_OUT_DIR names another folder (wry's does):
  # with the shared target directory a copy got no TauriActivity.kt.
  cargo clean -p tauri --target aarch64-linux-android
  node_modules/.bin/tauri android build --ci --debug --apk --target aarch64
  [ -f "$apk" ] || die "no APK $apk"
  local changed
  changed=$(git status --porcelain --untracked-files=no -- .)
  [ -z "$changed" ] || { echo "$changed"; die "the build changed committed files"; }
  ls -l "$apk"
  sha256sum "$apk"

  step "the APK: arm64-v8a only, no PDFium"
  local libs so needed
  libs=$(unzip -Z1 "$apk" | grep '^lib/') || die "no native libraries in $apk"
  echo "$libs" | sed 's/^/  /'
  if grep -v '^lib/arm64-v8a/' <<<"$libs"; then die "native libraries outside arm64-v8a"; fi
  if grep -qi pdfium <<<"$libs"; then die "PDFium in the APK"; fi
  so=$IDRIS_SPIKE_TMP/libspike_app_lib.so
  unzip -p "$apk" lib/arm64-v8a/libspike_app_lib.so >"$so"
  needed=$("$NDK_HOME/toolchains/llvm/prebuilt/linux-x86_64/bin/llvm-readelf" -d "$so" | grep NEEDED) ||
    die "cannot read the libraries libspike_app_lib.so needs"
  rm -f "$so"
  echo "$needed" | sed 's/^/  /'
  if grep -qi pdfium <<<"$needed"; then die "libspike_app_lib.so needs PDFium"; fi

  step "Gradle report of the APK's dependencies (license check; android-gradle-deps.txt)"
  local deps=${json%.json}-gradle-deps.txt
  (cd app/gen/android && ./gradlew -q --console=plain :app:dependencies \
    --configuration universalDebugRuntimeClasspath) >"$deps"
  echo "$(wc -l <"$deps") lines: $deps"
  diff -u android-gradle-deps.txt "$deps" ||
    die "the report differs from the committed android-gradle-deps.txt"
  echo "equal to the committed android-gradle-deps.txt"

  step "install (after an uninstall: a clean app state)"
  adb uninstall "$ANDROID_PKG" >/dev/null 2>&1 || echo "was not installed"
  adb install "$apk"

  step "self-test of criteria 1, 3, 4 on the phone"
  local dev=/sdcard/Android/data/$ANDROID_PKG/files/selftest.json secs=0 front=
  adb shell input keyevent KEYCODE_WAKEUP
  adb logcat -b all -c
  adb shell am start -W -n "$ANDROID_PKG/.MainActivity" --es mode selftest --es out selftest.json
  local pid
  pid=$(adb shell pidof "$ANDROID_PKG") || die "the app did not start"
  echo "app pid $pid"
  until adb shell test -f "$dev"; do
    if [ -z "$front" ]; then
      if adb shell dumpsys activity activities | grep -q "topResumedActivity=.*$ANDROID_PKG/"; then
        front=yes
      elif [ "$secs" -ge 20 ]; then
        adb shell dumpsys activity activities | grep -m3 -i resumed || true
        die "the app is not in front after ${secs}s: unlock the phone and run again"
      fi
    fi
    adb shell pidof "$ANDROID_PKG" >/dev/null || { sleep 1; adb shell test -f "$dev" && break; android_log; die "the app exited without a result"; }
    [ "$secs" -lt "$SELFTEST_TIMEOUT" ] || { android_log; die "no result after ${secs}s"; }
    sleep 2
    secs=$((secs + 2))
  done
  echo "result on the phone after about ${secs}s: $dev"
  android_log
  adb pull "$dev" "$json"
  adb shell am force-stop "$ANDROID_PKG"
  # A crash of the app during the run fails it even after a result.
  local crash
  crash=$(adb logcat -d -b crash --pid="$pid")
  [ -z "$crash" ] || { echo "$crash" | sed 's/^/  /'; die "the app crashed (logcat -b crash)"; }
  echo "no crash of the app in logcat -b crash"
  # The phone and its WebView package (dumpsys), into the result.
  merge_props "$json" device "$props"
  selftest_verdict "$json"
}

# The app's lines in the phone's log: progress (stdout of the Rust side) and
# crashes.
android_log() {
  echo "logcat (RustStdoutStderr, AndroidRuntime, Tauri):"
  adb logcat -d -v time -s RustStdoutStderr:V AndroidRuntime:E 'Tauri/Console:V' Tauri:V | sed 's/^/  /'
}

# Steps in the clean copy; these functions are read from the checked revision.
steps() {
  local platform=$1 json=$2 mode=${3:-selftest} t0
  t0=$(date +%s)
  step() { echo; echo "== $* (+$(($(date +%s) - t0))s)"; }
  cd "$(dirname "$0")"

  step "revision $(git rev-parse HEAD), platform $platform, $mode"
  local host=$platform
  [ "$platform" = android ] && host=linux
  [ "$(host_os)" = "$host" ] || die "platform $platform on a $(host_os) host"
  if [ "$platform" = linux ] && [ -z "${DISPLAY:-}${WAYLAND_DISPLAY:-}" ]; then
    die "no display for the app window (DISPLAY, WAYLAND_DISPLAY); try xvfb-run"
  fi
  uname -srm; rustc --version; cargo --version; node --version; npm --version
  [ "$(node --version)" = "v$(cat .node-version)" ] ||
    die "node $(node --version), want v$(cat .node-version) (.node-version)"

  if [ "$mode" = bench ]; then
    bench_steps "$json"
    step "all steps passed"
    return
  fi
  if [ "$platform" = android ]; then
    android_steps "$json"
    step "all steps passed"
    return
  fi

  step "host and runner image (into the result as host)"
  local hostinfo=$IDRIS_SPIKE_TMP/host.txt
  host_props "$platform" >"$hostinfo"
  sed 's/^/  /' "$hostinfo"

  step "pinned downloads without PDFium (fetch.sh --no-pdfium)"
  ./fetch.sh --no-pdfium

  step "Rust tests"
  if [ "$platform" = linux ]; then
    echo "fribidi-check (criterion 3(г) against GNU FriBidi) runs: Linux"
    cargo test --workspace --locked
  else
    echo "SKIP fribidi-check (criterion 3(г) against GNU FriBidi): Linux only, host is $platform"
    cargo test --workspace --locked --exclude fribidi-check
  fi

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "interface tests"
  npm run test:ui

  step "app build (Tauri CLI from the lockfile)"
  local exe=spike-app
  [ "$platform" = windows ] && exe=spike-app.exe
  local bin=$CARGO_TARGET_DIR/debug/$exe
  rm -f "$bin" # the binary run below is the one this build links
  node_modules/.bin/tauri build --ci --debug --no-bundle -- --locked

  step "the app does not link PDFium (bound at run time for criterion 2 only)"
  local libs
  case $platform in
    macos) libs=$(otool -L "$bin") ;;
    *) libs=$(ldd "$bin") ;;
  esac || die "cannot list the libraries $bin links"
  echo "$libs" | sed 's/^/  /'
  if grep -qi pdfium <<<"$libs"; then die "$bin links PDFium"; fi
  echo "no PDFium among $(wc -l <<<"$libs") libraries"

  step "self-test of criteria 1, 3, 4, without PDFium"
  local st=0
  IDRIS_SPIKE_MODE=selftest IDRIS_SPIKE_OUT=$json \
    run_with_timeout "$SELFTEST_TIMEOUT" env -u IDRIS_SPIKE_PDFIUM "$bin" || st=$?
  echo "app exit status $st"
  if [ -f "$json" ]; then merge_props "$json" host "$hostinfo"; fi
  selftest_verdict "$json"
  [ "$st" = 0 ] || die "the app exited with $st"
  step "all steps passed"
}

if [ "${1:-}" = --steps ]; then
  shift
  steps "$@"
  exit
fi

# Bootstrap, from the working folder: the copy, the log and the exit status.
platform=${1:?usage: run.sh <platform> [<rev> [selftest|bench]]}
rev=${2:-HEAD}
mode=${3:-selftest}
case $platform in
  linux | macos | windows | android) ;;
  *) die "unknown platform $platform (linux, macos, windows, android)" ;;
esac
case $mode in
  selftest) suffix= ;;
  bench) suffix=-bench; [ "$platform" = linux ] || die "bench runs on linux only so far" ;;
  *) die "unknown mode $mode (selftest, bench)" ;;
esac
# Git Bash on Windows: paths in the mixed form C:/..., which bash and the
# native programs (git, cargo, node, the app) read alike.
hostpath() { if [ "$(host_os)" = windows ]; then cygpath -m "$1"; else echo "$1"; fi; }
here=$(hostpath "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)")
root=$(git -C "$here" rev-parse --show-toplevel)
sub=$(git -C "$here" rev-parse --show-prefix)
sub=${sub%/}
sha=$(git -C "$root" rev-parse --verify "$rev^{commit}")
cache=$(hostpath "${IDRIS_SPIKE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/idris-spike-p0}")
mkdir -p "$here/out" "$cache"
log=$here/out/$platform-$sha$suffix.log
json=$here/out/$platform-$sha$suffix.json
rm -f "$log" "$json"

echo "Revision $rev = $sha"
if [ -n "$(git -C "$root" status --porcelain)" ]; then
  echo "Note: uncommitted changes in the working folder are not checked"
fi

tmp=$(hostpath "$(mktemp -d)")
copy=$tmp/copy
trap 'git -C "$root" worktree remove --force "$copy" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
git -C "$root" worktree add --quiet --detach "$copy" "$sha"
[ -f "$copy/$sub/run.sh" ] || die "no $sub/run.sh at $sha"
[ "$mode" = selftest ] || grep -q '^bench_steps()' "$copy/$sub/run.sh" || die "no bench in run.sh at $sha"
[ "$platform" != android ] || grep -q '^android_steps()' "$copy/$sub/run.sh" || die "no android in run.sh at $sha"

start=$(date +%s)
set +e
CARGO_TARGET_DIR=$cache/target IDRIS_SPIKE_DOWNLOADS=$cache/downloads \
  IDRIS_SPIKE_DATA_CACHE=$cache/data IDRIS_SPIKE_TMP=$tmp \
  bash "$copy/$sub/run.sh" --steps "$platform" "$json" "$mode" 2>&1 | tee "$log"
st=${PIPESTATUS[0]}
set -e
secs=$(($(date +%s) - start))
if [ "$st" = 0 ]; then verdict=PASS; else verdict="FAIL (exit $st)"; fi
echo "Finished in ${secs}s" | tee -a "$log"
echo "$platform $sha $mode: $verdict" | tee -a "$log"
echo "Log: $log"
[ -f "$json" ] && echo "Result: $json"
exit "$st"
