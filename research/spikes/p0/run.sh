#!/usr/bin/env bash
# Runs a committed revision of the spike on a clean copy of its exact SHA
# (git worktree, as tools/reproduce-at.sh of the mechanization does).
# Uncommitted edits are never run.
#
# Usage: ./run.sh <platform> [<rev> [selftest|bench|interactive]]
#   platform: linux | macos | windows | android; rev: default HEAD
#   selftest (default): pinned downloads without PDFium, Rust tests, interface
#     tests, the app build and its self-test of criteria 1, 3 and 4 (README);
#     the app runs without the PDFium library and does not link it. Its
#     result carries host: the system and, on GitHub Actions, the runner
#     image. macos and windows run in CI (.github/workflows/spike-p0.yml),
#     windows in Git Bash. On linux and android, after the self-test,
#     criterion 3 by real input (#46): the app's input mode, driven by
#     input-driver.mjs — on linux xdotool on a private Xvfb (needs Xvfb and
#     xdotool), on android adb input on the phone, which must stay unlocked
#     and untouched. Its result is out/<platform>-<sha>-input.json; a failed
#     self-test does not skip it, IDRIS_SPIKE_INPUT=0 does (a SKIP line in
#     the log).
#   android (Linux host, the phone over adb): the APK, arm64-v8a only, is
#     built, installed and runs the same self-test in Android System WebView;
#     the result comes back by adb pull, with the phone's model, SoC, RAM,
#     Android and WebView. Rust and interface tests run on the host and
#     belong to the linux run. Needs ANDROID_HOME (default ~/Android/Sdk) with
#     NDK $NDK_VERSION, JDK 17 (IDRIS_SPIKE_JDK17, default
#     /usr/lib/jvm/java-17-openjdk), the Rust target aarch64-linux-android of the
#     pinned toolchain and one phone in adb devices (or ANDROID_SERIAL).
#   bench (linux, macos, android): criterion 2 in the release app on the
#     synthetic PDFs of gen-data.sh, taken from the data cache (below); the
#     PDFium bound must be the pinned file. macos runs in CI: the data are
#     generated on the runner (generators from Homebrew), and the result
#     carries host, as the self-test's does. On android the release APK carries
#     libpdfium.so of the pinned android-arm64 build, bound by its absolute
#     path in the app's native library folder, and the data are pushed to the
#     app's directory on the phone when missing there or a sum differs.
#   interactive (linux, android; #48): the app for the owner's manual check
#     (MANUAL_CHECKS.md): revisions, Q-blocks and a page of the bench PDFs
#     with page turns and zoom; the build and data as for bench. On linux the
#     window opens on DISPLAY and the run ends when it is closed; on android
#     the release APK is installed, the data pushed and the app started, and
#     the run ends at once: the app stays on the phone, and a start from the
#     home screen is interactive too.
# Result: out/<platform>-<sha>[-bench|-interactive].json and .log (the whole
#   run) in this folder; real input adds out/<platform>-<sha>-input.json,
#   android selftest out/android-<sha>-gradle-deps.txt. Exit
#   status 0 only if every step passed; bench times over 1 s do not fail a
#   run (criterion 2 is judged on the phone the owner names and, for macOS,
#   on the runner, README).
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
INPUT_TIMEOUT=3600   # seconds; criterion 3 by real input (#46)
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

# sha256 FILE (- for stdin): its sum; macOS may lack sha256sum.
sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# sums_write: SHA256SUMS of the files in this folder, in the format of
# sha256sum. sums_check: each file of SHA256SUMS has its sum.
sums_write() {
  local f out=
  for f in *; do out+="$(sha256 "$f")  $f"$'\n'; done
  printf '%s' "$out" >SHA256SUMS
}
sums_check() {
  local want f got
  while read -r want f; do
    got=$(sha256 "$f")
    [ "$got" = "$want" ] || { echo "$f: sha256 $got, want $want" >&2; return 1; }
  done <SHA256SUMS
}

# The PDFium build of this host: it rasters the scans (gen-data.sh) and
# binds in the desktop bench.
host_pdfium() {
  case "$(host_os)" in
    linux) echo linux-x64 ;;
    macos) echo mac-arm64 ;;
    *) die "no bench data on a $(host_os) host" ;;
  esac
}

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
  pdfium=$(sha256 "vendor/pdfium-$(host_pdfium).tgz")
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
    (cd "$dir" && sums_check) ||
      die "data cache $dir: a sum does not match; remove the directory to generate the data again"
    DATA_CACHE=hit
  else
    echo "cache miss: $DATA_PAGES pages into $dir"
    rm -rf "$dir.part"
    ./gen-data.sh "$DATA_PAGES" "$dir.part"
    printf '%s\n' "$keytext" >"$dir.part/key.txt"
    (cd "$dir.part" && sums_write)
    mv "$dir.part" "$dir"
    DATA_CACHE=miss
  fi
  cat "$dir/SHA256SUMS"
  DATA_DIR=$dir
}

# The release app on the desktop (Linux, macOS) with the PDFium of the pinned
# download and the bench data: sets BIN, SO (the library) and DATA_DIR.
release_build() {
  step "pinned downloads (fetch.sh)"
  ./fetch.sh

  step "bench data (cache by the generator inputs, gen-data.sh)"
  data

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "app build, release (Tauri CLI from the lockfile)"
  BIN=$CARGO_TARGET_DIR/release/spike-app
  rm -f "$BIN"
  node_modules/.bin/tauri build --ci --no-bundle -- --locked
  SO=$PWD/vendor/pdfium-$(host_pdfium)/lib/libpdfium.so
  [ "$(host_os)" = macos ] && SO=${SO%.so}.dylib
  return 0
}

# Criterion 2 on the synthetic PDFs on the desktop (Linux, macOS), release
# build; HOSTINFO (host_props) goes into the result as host.
bench_steps() {
  local json=$1 hostinfo=$2
  release_build
  step "bench of criterion 2"
  local st=0 bin=$BIN so=$SO
  IDRIS_SPIKE_MODE=bench IDRIS_SPIKE_OUT=$json IDRIS_SPIKE_PDFIUM=$so \
    IDRIS_SPIKE_DATA=$DATA_DIR run_with_timeout "$BENCH_TIMEOUT" "$bin" || st=$?
  echo "app exit status $st"
  if [ -f "$json" ]; then merge_props "$json" host "$hostinfo"; fi
  bench_summary "$json" "$so" "$so"
  [ "$st" = 0 ] || die "the app exited with $st"
}

# The interactive mode on Linux (#48): the release app as for bench, its
# window on DISPLAY until the owner closes it.
interactive_steps() {
  release_build
  step "interactive mode: the window stays until it is closed (MANUAL_CHECKS.md)"
  local st=0
  IDRIS_SPIKE_MODE=interactive IDRIS_SPIKE_PDFIUM=$SO IDRIS_SPIKE_DATA=$DATA_DIR \
    env -u IDRIS_SPIKE_OUT "$BIN" || st=$?
  echo "app exit status $st"
  [ "$st" = 0 ] || die "the app exited with $st"
}

# bench_summary JSON SO PATH [PHONE_DIR PUSHED]: the data the bench ran on
# (DATA_DIR, DATA_CACHE; on Android also the folder on the phone and the
# files pushed there this run) into the result, then a summary. Fails unless
# every page shown passed its check and the PDFium bound is the file PATH
# with the sha256 of SO (the library of the pinned download), and binding
# mapped exactly PATH into the app: no libpdfium file before it but the
# platform's own (/system/...: Android maps one into every app), exactly
# PATH added. Times over 1 s do not fail the run.
bench_summary() {
  local json=$1
  [ -f "$json" ] || die "no bench result $json"
  node -e '
    const fs = require("fs");
    const crypto = require("crypto");
    const [json, dir, status, so, path, phoneDir, pushed] = process.argv.slice(1);
    const r = JSON.parse(fs.readFileSync(json, "utf8"));
    const lines = (f) => fs.readFileSync(`${dir}/${f}`, "utf8").trim().split("\n");
    r.data = {
      dir, cache: status, key: lines("key.txt"),
      sha256: Object.fromEntries(lines("SHA256SUMS").map((l) => l.split(/ +/).reverse())),
    };
    if (phoneDir) r.data.phone = { dir: phoneDir, pushed: pushed ? pushed.split(" ") : [] };
    fs.writeFileSync(json, JSON.stringify(r, null, 1) + "\n");
    console.log(`webview ${r.env.webview}, ${r.env.os}, window ${r.env.window}, dpr ${r.env.devicePixelRatio}`);
    if (r.device) console.log(`device ${Object.entries(r.device).map(([k, v]) => `${k}=${v}`).join("; ")}`);
    if (r.host) console.log(`host ${Object.entries(r.host).map(([k, v]) => `${k}=${v}`).join("; ")}`);
    console.log(`data ${status}: ${r.data.key.filter((l) => l.startsWith("tool ")).map((l) => l.slice(5)).join("; ")}`);
    if (r.data.phone) console.log(`data on the phone: ${phoneDir}, pushed: ${r.data.phone.pushed.join(", ") || "none"}`);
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
    // The library bound: the pinned file at PATH and no other libpdfium.
    const lib = r.bench?.pdfium;
    const want = crypto.createHash("sha256").update(fs.readFileSync(so)).digest("hex");
    const before = lib?.mappedBefore ?? [];
    const added = (lib?.mapped ?? []).filter((f) => !before.includes(f));
    const foreign = before.filter((f) => !f.startsWith("/system/"));
    const libFail = !lib ? "no pdfium in the result"
      : lib.path !== path ? `bound ${lib.path}, want ${path}`
      : lib.sha256 !== want ? `sha256 ${lib.sha256}, want ${want} (${so})`
      : lib.mapped && foreign.length ? `mapped before binding: ${JSON.stringify(foreign)}`
      : lib.mapped && JSON.stringify(added) !== JSON.stringify([path]) ? `binding mapped ${JSON.stringify(added)}, want only ${path}`
      : null;
    console.log(`PDFium bound: ${lib?.path}, sha256 ${lib?.sha256}`);
    console.log(`  libpdfium mapped before binding ${JSON.stringify(lib?.mappedBefore)}, after ${JSON.stringify(lib?.mapped)}`);
    console.log(`PDFium check: ${libFail ?? "ok (the pinned file, by its path)"}`);
    process.exit(r.ok === true && !libFail ? 0 : 1);
  ' "$json" "$DATA_DIR" "$DATA_CACHE" "$2" "$3" "${4:-}" "${5:-}"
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
      // Criterion 3 (а), DECISION §33: raw offsets of the engine inside a
      // cluster, corrected by the interface, for information.
      const inside = s?.notes?.["(а) engine offsets inside a cluster"];
      if (inside) {
        console.log(`  for information: ${inside} engine offsets inside a cluster, corrected`);
        for (const f of s.notes["(а) engine offsets inside a cluster, first 50"].slice(0, 3)) console.log(`    ${f}`);
      }
    }
    process.exit(ok ? 0 : 1);
  ' "$json"
}

# Criterion 3 by real input (#46): the result of the input mode counts only
# with both suites present and ok: (а) gestures, (б) Shift+arrows.
input_verdict() {
  local json=$1
  [ -f "$json" ] || die "no input result $json"
  node -e '
    const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
    console.log(`webview ${r.env.webview}, ${r.env.os}, window ${r.env.window}, devicePixelRatio ${r.env.devicePixelRatio}`);
    let ok = r.ok === true;
    for (const k of ["gestures", "keys"]) {
      const s = r.suites?.[k];
      console.log(`${k}: ${s ? (s.ok ? "ok" : "FAIL") + ` (${s.cases} ${k === "keys" ? "stops" : "ends"})` : "MISSING"}`);
      if (!s || s.ok !== true) ok = false;
      for (const f of (s?.failures ?? []).slice(0, 5)) console.log(`  ${f}`);
    }
    const n = r.notes ?? {};
    for (const [k, v] of Object.entries(n)) {
      if (/reached$/.test(k)) console.log(`  ${k}: ${v}`);
      else if (k.includes("Shift+")) console.log(`  ${k}: ${v.keys.length} stops, same as Selection.modify: ${v.sameAsSelectionModify}`);
    }
    for (const l of r.ligatures ?? []) {
      console.log(`  ligature ${l.name} rev ${l.rev} [${l.start}, ${l.end}): inner ${JSON.stringify(l.inner)}, by gesture ${JSON.stringify(l.byGesture)}, by keys ${JSON.stringify(l.byKeys)}`);
    }
    process.exit(ok ? 0 : 1);
  ' "$json"
}

# Criterion 3 (а), (б) by real input on Linux (#46): the input mode of the app
# (ui/src/inputmode.ts) on a private X server (Xvfb), so the pointer and the
# keyboard of the owner's display are never touched; input-driver.mjs moves
# the pointer and presses keys by xdotool (XTEST). Result: JSON. Fails unless
# both suites pass (input_verdict).
linux_input() {
  local bin=$1 json=$2 hostinfo=$3
  local dir=$IDRIS_SPIKE_TMP/input fd xpid apid wid disp st=0 dst=0
  rm -f "$json"
  command -v Xvfb >/dev/null || die "no Xvfb (Arch: xorg-server-xvfb): the input runs on a private X server"
  command -v xdotool >/dev/null || die "no xdotool"
  echo "xdotool $(xdotool version | sed 's/^xdotool version //')"
  # Xvfb has no option that prints its version; the package's, where pacman is.
  echo "Xvfb $(pacman -Q xorg-server-xvfb 2>/dev/null || echo "(version unknown: no pacman)")"
  mkdir -p "$dir"
  exec {fd}>"$dir/display"
  Xvfb -displayfd "$fd" -screen 0 1280x1024x24 -nolisten tcp >"$dir/xvfb.log" 2>&1 &
  xpid=$!
  exec {fd}>&-
  for ((i = 0; i < 100; i++)); do [ -s "$dir/display" ] && break; sleep 0.1; done
  [ -s "$dir/display" ] || { kill "$xpid"; die "Xvfb did not start: $(cat "$dir/xvfb.log")"; }
  disp=:$(cat "$dir/display")
  echo "Xvfb on $disp, screen 1280x1024x24"
  DISPLAY=$disp IDRIS_SPIKE_MODE=input IDRIS_SPIKE_OUT=$dir/result.json \
    run_with_timeout "$INPUT_TIMEOUT" env -u IDRIS_SPIKE_PDFIUM -u WAYLAND_DISPLAY "$bin" &
  apid=$!
  wid=$(DISPLAY=$disp timeout 60 xdotool search --sync --onlyvisible --name '^Idris spike P0$' | head -1) || true
  if [ -z "$wid" ]; then kill "$apid" "$xpid" 2>/dev/null; die "no app window on $disp"; fi
  echo "window $wid: $(DISPLAY=$disp xdotool getwindowgeometry "$wid" | tr '\n' ' ')"
  # No window manager: focus the window for the keys.
  DISPLAY=$disp xdotool windowfocus --sync "$wid"
  DISPLAY=$disp node input-driver.mjs linux "$dir" "$wid" || dst=$?
  [ "$dst" = 0 ] || kill "$apid" 2>/dev/null || true
  wait "$apid" || st=$?
  kill "$xpid" 2>/dev/null || true
  wait "$xpid" 2>/dev/null || true
  echo "driver exit status $dst, app exit status $st"
  [ -f "$dir/result.json" ] && cp "$dir/result.json" "$json" && merge_props "$json" host "$hostinfo"
  input_verdict "$json"
  [ "$dst" = 0 ] || die "the driver exited with $dst"
  [ "$st" = 0 ] || die "the app exited with $st"
}

# Android (Linux host): the APK, arm64-v8a only, on the phone over adb.
# MainActivity (app/gen/android) turns the extras of am start into
# IDRIS_SPIKE_MODE and IDRIS_SPIKE_OUT, a file in the app's directory on
# external storage, from where adb pull takes it; in the bench mode also
# IDRIS_SPIKE_PDFIUM (libpdfium.so in nativeLibraryDir) and IDRIS_SPIKE_DATA
# (data/ in that directory).
ANDROID_FILES=/sdcard/Android/data/$ANDROID_PKG/files

# The toolchain and the phone, for both modes. Defines adb and writes the
# phone's properties, key=value, to DEVICE_PROPS: model, SoC, RAM (MemTotal),
# Android, screen, a system libpdfium.so if there is one, WebView package.
android_setup() {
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
  DEVICE_PROPS=$IDRIS_SPIKE_TMP/device.txt
  {
    for p in ro.product.manufacturer ro.product.model ro.soc.manufacturer ro.soc.model \
      ro.build.version.release ro.build.version.sdk ro.build.version.incremental; do
      echo "$p=$(adb shell getprop "$p" </dev/null | tr -d '\r')"
    done
    echo "memTotal=$(adb shell cat /proc/meminfo </dev/null | tr -d '\r' | sed -n 's/^MemTotal: *//p')"
    echo "screen=$(adb shell wm size </dev/null | tr -d '\r' | sed -n 's/^Physical size: //p')"
    echo "density=$(adb shell wm density </dev/null | tr -d '\r' | sed -n 's/^Physical density: //p')"
    echo "systemLibpdfium=$(adb shell 'ls /system/lib64/libpdfium.so 2>/dev/null || true' </dev/null | tr -d '\r')"
    adb shell dumpsys webviewupdate </dev/null | tr -d '\r' | grep -m1 'Current WebView package' |
      sed 's/^ *Current WebView package (name, version): /webview=/'
  } >"$DEVICE_PROPS"
  sed 's/^/  /' "$DEVICE_PROPS"
  grep -q '^webview=(' "$DEVICE_PROPS" || die "no WebView package in dumpsys webviewupdate"
}

# android_apk debug|release: the APK, arm64-v8a only, by the Tauri CLI of the
# lockfile; sets APK. The release APK is signed with the debug key
# (app/build.gradle.kts).
android_apk() {
  local profile=$1
  APK=app/gen/android/app/build/outputs/apk/universal/$profile/app-universal-$profile.apk
  # The build script of tauri 2.13.0 writes TauriActivity.kt into generated/
  # of the copy, but Cargo reruns it only when a file it wrote changes, not
  # when WRY_ANDROID_KOTLIN_FILES_OUT_DIR names another folder (wry's does):
  # with the shared target directory a copy got no TauriActivity.kt.
  if [ "$profile" = release ]; then
    cargo clean -p tauri --target aarch64-linux-android --release
    node_modules/.bin/tauri android build --ci --apk --target aarch64
  else
    cargo clean -p tauri --target aarch64-linux-android
    node_modules/.bin/tauri android build --ci --debug --apk --target aarch64
  fi
  [ -f "$APK" ] || die "no APK $APK"
  local changed
  changed=$(git status --porcelain --untracked-files=no -- .)
  [ -z "$changed" ] || { echo "$changed"; die "the build changed committed files"; }
  ls -l "$APK"
  sha256sum "$APK"
}

# android_apk_libs [SO]: the APK holds arm64-v8a libraries only; with SO,
# lib/arm64-v8a/libpdfium.so has the sha256 of SO and is the only PDFium,
# without, there is no PDFium; libspike_app_lib.so does not need PDFium (it
# binds it at run time).
android_apk_libs() {
  local so=${1:-} libs needed lib=$IDRIS_SPIKE_TMP/libspike_app_lib.so
  libs=$(unzip -Z1 "$APK" | grep '^lib/') || die "no native libraries in $APK"
  echo "$libs" | sed 's/^/  /'
  if grep -v '^lib/arm64-v8a/' <<<"$libs"; then die "native libraries outside arm64-v8a"; fi
  if [ -n "$so" ]; then
    local got want
    want=$(sha256 "$so")
    got=$(unzip -p "$APK" lib/arm64-v8a/libpdfium.so | sha256 -)
    [ "$got" = "$want" ] || die "lib/arm64-v8a/libpdfium.so: sha256 $got, want $want ($so)"
    echo "lib/arm64-v8a/libpdfium.so: sha256 $got, as $so"
    if grep -i pdfium <<<"$libs" | grep -vx lib/arm64-v8a/libpdfium.so; then die "another PDFium in the APK"; fi
  elif grep -qi pdfium <<<"$libs"; then
    die "PDFium in the APK"
  fi
  unzip -p "$APK" lib/arm64-v8a/libspike_app_lib.so >"$lib"
  needed=$("$NDK_HOME/toolchains/llvm/prebuilt/linux-x86_64/bin/llvm-readelf" -d "$lib" | grep NEEDED) ||
    die "cannot read the libraries libspike_app_lib.so needs"
  rm -f "$lib"
  echo "$needed" | sed 's/^/  /'
  if grep -qi pdfium <<<"$needed"; then die "libspike_app_lib.so needs PDFium"; fi
}

# APK installed as a replacement (install -r), never after an uninstall: an
# uninstall deletes the app's directory on external storage and with it the
# bench data pushed there (913 MB, 2026-12-11). Each mode removes its own
# result files before its run (android_launch, android_input). If the phone
# refuses the replacement, the run stops; the owner decides on an uninstall.
android_install() {
  adb install -r "$APK" || die "install -r refused (above); the app is not uninstalled: that deletes the bench data"
}

# android_launch MODE FILE TIMEOUT JSON: the app started by am start with the
# extras mode and out = FILE; once FILE exists in the app's directory it is
# pulled to JSON and the app stopped. A crash of the app fails the run even
# after a result.
android_launch() {
  local mode=$1 file=$2 timeout=$3 json=$4
  local dev=$ANDROID_FILES/$file secs=0 front= pid crash
  adb shell am force-stop "$ANDROID_PKG"
  adb shell rm -f "$dev"
  adb shell input keyevent KEYCODE_WAKEUP
  adb logcat -b all -c
  adb shell am start -W -n "$ANDROID_PKG/.MainActivity" --es mode "$mode" --es out "$file"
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
    if ! adb shell pidof "$ANDROID_PKG" >/dev/null; then
      # The A32 drops off USB now and then (kernel: "device not responding
      # to setup address", 2026-12-11): a lost phone is not an app exit.
      if [ "$(adb get-state 2>/dev/null)" != device ]; then
        echo "the phone left adb after about ${secs}s; waiting up to 120 s"
        timeout 120 "$ANDROID_HOME/platform-tools/adb" wait-for-device || die "the phone did not come back to adb"
        continue
      fi
      sleep 1; adb shell test -f "$dev" && break; android_log; die "the app exited without a result"
    fi
    [ "$secs" -lt "$timeout" ] || { android_log; die "no result after ${secs}s"; }
    sleep 2
    secs=$((secs + 2))
  done
  echo "result on the phone after about ${secs}s: $dev"
  android_log
  adb pull "$dev" "$json"
  adb shell am force-stop "$ANDROID_PKG"
  crash=$(adb logcat -d -b crash --pid="$pid")
  [ -z "$crash" ] || { echo "$crash" | sed 's/^/  /'; die "the app crashed (logcat -b crash)"; }
  echo "no crash of the app in logcat -b crash"
}

# Criteria 1, 3, 4 in Android System WebView: the debug APK without PDFium.
android_steps() {
  local json=$1
  android_setup

  step "pinned downloads without PDFium (fetch.sh --no-pdfium)"
  ./fetch.sh --no-pdfium

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "APK build: debug, arm64-v8a only (Tauri CLI from the lockfile)"
  android_apk debug

  step "the APK: arm64-v8a only, no PDFium"
  android_apk_libs

  step "Gradle report of the APK's dependencies (license check; android-gradle-deps.txt)"
  local deps=${json%.json}-gradle-deps.txt
  (cd app/gen/android && ./gradlew -q --console=plain :app:dependencies \
    --configuration universalDebugRuntimeClasspath) >"$deps"
  echo "$(wc -l <"$deps") lines: $deps"
  diff -u android-gradle-deps.txt "$deps" ||
    die "the report differs from the committed android-gradle-deps.txt"
  echo "equal to the committed android-gradle-deps.txt"

  step "install (a replacement: the app's directory and the bench data stay)"
  android_install

  step "self-test of criteria 1, 3, 4 on the phone"
  android_launch selftest selftest.json "$SELFTEST_TIMEOUT" "$json"
  # The phone and its WebView package (dumpsys), into the result.
  merge_props "$json" device "$DEVICE_PROPS"
  # A failed criterion does not skip the input run below; the run fails at the end.
  local failed=
  selftest_verdict "$json" || failed="the self-test"

  step "criterion 3 by real input: long presses, drags, Shift+arrows (adb input)"
  if [ "${IDRIS_SPIKE_INPUT:-1}" = 0 ]; then
    echo "SKIP criterion 3 by real input: IDRIS_SPIKE_INPUT=0"
  else
    (android_input "${json%.json}-input.json") || failed="${failed:+$failed; }the input run"
  fi
  [ -z "$failed" ] || die "failed: $failed"
}

# Criterion 3 (а), (б) by real input on the phone (#46): the input mode of the
# app driven by input-driver.mjs over adb (input motionevent, keycombination),
# the protocol files in the app's directory. The phone must stay unlocked and
# untouched while it runs.
android_input() {
  local json=$1 dpid dst=0
  rm -f "$json"
  adb shell "rm -f $ANDROID_FILES/input-*.json $ANDROID_FILES/input-*.part $ANDROID_FILES/input.json"
  ADB=$ANDROID_HOME/platform-tools/adb node input-driver.mjs android "$ANDROID_FILES" &
  dpid=$!
  # The pid now: the trap runs after this function's locals are gone.
  trap "kill $dpid 2>/dev/null || true" EXIT
  android_launch input input.json "$INPUT_TIMEOUT" "$json"
  wait "$dpid" || dst=$?
  echo "driver exit status $dst"
  merge_props "$json" device "$DEVICE_PROPS"
  input_verdict "$json"
  [ "$dst" = 0 ] || die "the driver exited with $dst"
}

# android_data DIR: the bench data (DATA_DIR) in DIR on the phone: each file
# of SHA256SUMS whose sum there differs, or that is missing, is pushed and
# its sum checked again. Sets PUSHED to the files pushed.
android_data() {
  local dir=$1 want f got
  PUSHED=
  adb shell mkdir -p "$dir" </dev/null
  while read -r want f; do
    got=$(adb shell sha256sum "$dir/$f" 2>/dev/null </dev/null | cut -d' ' -f1) || got=
    if [ "$got" = "$want" ]; then
      echo "  same sum: $f"
      continue
    fi
    echo "  push: $f (on the phone: ${got:-missing})"
    adb push "$DATA_DIR/$f" "$dir/$f" </dev/null
    got=$(adb shell sha256sum "$dir/$f" </dev/null | cut -d' ' -f1)
    [ "$got" = "$want" ] || die "$dir/$f: sha256 $got after the push, want $want"
    PUSHED+="${PUSHED:+ }$f"
  done <"$DATA_DIR/SHA256SUMS"
  echo "pushed: ${PUSHED:-none}"
}

# The release APK with libpdfium.so of the pinned android-arm64 build
# installed, and the bench data from the cache (as on Linux, generated on the
# host) pushed to the phone when missing there or a sum differs: for bench
# and interactive. Sets SO (the library in the APK), LIBDIR (its folder on
# the phone) and PUSHED.
android_release() {
  android_setup

  step "pinned downloads: PDFium for the data (linux-x64) and for the APK (android-arm64)"
  ./fetch.sh linux-x64 android-arm64

  step "bench data (cache by the generator inputs, gen-data.sh)"
  data

  step "npm ci (from the npm cache)"
  npm ci --prefer-offline --no-audit --no-fund

  step "APK build: release, arm64-v8a only, libpdfium.so in jniLibs (Tauri CLI from the lockfile)"
  local so=vendor/pdfium-android-arm64/lib/libpdfium.so
  mkdir -p app/gen/android/app/src/main/jniLibs/arm64-v8a
  cp "$so" app/gen/android/app/src/main/jniLibs/arm64-v8a/libpdfium.so
  android_apk release

  step "the APK: arm64-v8a only, libpdfium.so of the pinned build"
  android_apk_libs "$so"

  step "install (a replacement: the app's directory and the bench data stay)"
  android_install
  LIBDIR=$(adb shell dumpsys package "$ANDROID_PKG" | tr -d '\r' | sed -n 's/^ *legacyNativeLibraryDir=//p' | head -1)
  [ -n "$LIBDIR" ] || die "no legacyNativeLibraryDir in dumpsys package"
  LIBDIR=$LIBDIR/arm64
  echo "nativeLibraryDir $LIBDIR:"
  adb shell ls -l "$LIBDIR" | sed 's/^/  /'
  echo "  sha256 $(adb shell sha256sum "$LIBDIR/libpdfium.so" | cut -d' ' -f1)"

  step "bench data on the phone (pushed if missing or a sum differs)"
  android_data "$ANDROID_FILES/data"
  SO=$so
}

# Criterion 2 on the phone (android_release).
android_bench_steps() {
  local json=$1
  android_release
  step "bench of criterion 2 on the phone"
  android_launch bench bench.json "$BENCH_TIMEOUT" "$json"
  merge_props "$json" device "$DEVICE_PROPS"
  bench_summary "$json" "$SO" "$LIBDIR/libpdfium.so" "$ANDROID_FILES/data" "$PUSHED"
}

# The interactive mode on the phone (#48): android_release, then the app
# started; it stays for the owner's check (MANUAL_CHECKS.md).
android_interactive_steps() {
  android_release
  step "interactive mode started on the phone (MANUAL_CHECKS.md)"
  adb shell am force-stop "$ANDROID_PKG"
  adb shell input keyevent KEYCODE_WAKEUP
  adb shell am start -W -n "$ANDROID_PKG/.MainActivity" --es mode interactive
  adb shell pidof "$ANDROID_PKG" >/dev/null || die "the app did not start"
  echo "the app runs on the phone; this run ends here"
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

  if [ "$platform" = android ]; then
    case $mode in
      bench) android_bench_steps "$json" ;;
      interactive) android_interactive_steps ;;
      *) android_steps "$json" ;;
    esac
    step "all steps passed"
    return
  fi

  if [ "$mode" = interactive ]; then
    interactive_steps
    step "all steps passed"
    return
  fi

  step "host and runner image (into the result as host)"
  local hostinfo=$IDRIS_SPIKE_TMP/host.txt
  host_props "$platform" >"$hostinfo"
  sed 's/^/  /' "$hostinfo"

  if [ "$mode" = bench ]; then
    bench_steps "$json" "$hostinfo"
    step "all steps passed"
    return
  fi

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
  # A failed criterion does not skip the input run below; the run fails at the end.
  local failed=
  selftest_verdict "$json" || failed="the self-test"
  [ "$st" = 0 ] || failed="${failed:+$failed; }the app exited with $st"

  if [ "$platform" = linux ]; then
    step "criterion 3 by real input: drags and Shift+arrows (xdotool on Xvfb)"
    if [ "${IDRIS_SPIKE_INPUT:-1}" = 0 ]; then
      echo "SKIP criterion 3 by real input: IDRIS_SPIKE_INPUT=0"
    else
      (linux_input "$bin" "${json%.json}-input.json" "$hostinfo") || failed="${failed:+$failed; }the input run"
    fi
  fi
  [ -z "$failed" ] || die "failed: $failed"
  step "all steps passed"
}

if [ "${1:-}" = --steps ]; then
  shift
  steps "$@"
  exit
fi

# Bootstrap, from the working folder: the copy, the log and the exit status.
platform=${1:?usage: run.sh <platform> [<rev> [selftest|bench|interactive]]}
rev=${2:-HEAD}
mode=${3:-selftest}
case $platform in
  linux | macos | windows | android) ;;
  *) die "unknown platform $platform (linux, macos, windows, android)" ;;
esac
case $mode in
  selftest) suffix= ;;
  bench) suffix=-bench; [ "$platform" != windows ] || die "bench runs on linux, macos and android" ;;
  interactive) suffix=-interactive; [ "$platform" = linux ] || [ "$platform" = android ] || die "interactive runs on linux and android" ;;
  *) die "unknown mode $mode (selftest, bench, interactive)" ;;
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
[ "$platform-$mode" != android-bench ] || grep -q '^android_bench_steps()' "$copy/$sub/run.sh" || die "no android bench in run.sh at $sha"
[ "$mode" != interactive ] || grep -q '^interactive_steps()' "$copy/$sub/run.sh" || die "no interactive in run.sh at $sha"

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
