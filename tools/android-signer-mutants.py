#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of the key store on Android, android_keystore.rs of idris-signer: the device
check, tools/android-signer-check.sh, refuses each of them.

Usage (from anywhere): python3 -I tools/android-signer-mutants.py [PART OF A NAME]
  ANDROID_SERIAL is an emulator, not a phone: before each mutant the app is removed with its
  data, or the keys of the last one would fail the next. ANDROID_HOME and NDK_HOME are set.
  With an argument only the mutants with this text in their names.

A mutant is a name and replacements, each of a text that stands in the file exactly once.
The working folder, uncommitted changes included, is copied into a temporary one with a
build folder of its own, and every mutant is built and run there, one after another. The
first build takes a few minutes, a mutant about 20 seconds.
The exit code is 0 only if the unchanged code passes, every mutant compiles and is refused,
and the equivalent one, which answers as the code does, is not. What the check cannot see is not in the list: sync_all, the release of the
references of Java, and that only a wrong tag, not another error of doFinal, is no seed:
no other error could be caused there.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILE = "crates/signer/src/android_keystore.rs"
ADB = f"{os.environ.get('ANDROID_HOME', '')}/platform-tools/adb"
SECONDS = 900

WRONG_LENGTH = "        if sealed.len() != SEALED {\n            return Ok(None);\n        }\n"
NO_FILE = "            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),\n"
NO_KEY = "            if key.is_null() {\n                return Ok(None);\n            }\n"
REFUSED = "                &[mode, (&key).into(), (&spec).into()],\n            )?;\n"
DELETE_KEY = '"deleteEntry",\n                "(Ljava/lang/String;)V"'
CLEAR = "    if answer.is_err() {\n        let _ = env.exception_clear();\n    }\n"

MUTANTS = [
    ("name: one for every seed", ('format!("release-key-{}", hex(key_id))',
                                  '{ let _ = hex(key_id); "release-key-".to_owned() }')),
    ("name: another prefix", ('"release-key-{}"', '"key-{}"')),
    ("new: another directory", ('"getNoBackupFilesDir"', '"getFilesDir"')),
    ("key: of 128 bits", ("&[256.into()]", "&[128.into()]")),
    ("key: only encrypts", ("i32 = 1 | 2;", "i32 = 1;")),
    ("put: the seed as it is", ("Ok(content)\n        })?;", "Ok(content)\n        })?;\n"
                                "        let content = [&content[..], seed.as_bytes()].concat();")),
    ("put: without the nonce", ("let mut content = env.convert_byte_array(JByteArray::from(nonce.l()?))?;",
                                "nonce.l()?;\n            let mut content = Vec::new();")),
    ("put: an error of the file is not told", ("self.write(&name, &content).map_err(|_| Unavailable)",
                                               "let _ = self.write(&name, &content);\n        Ok(())")),
    ("get: without a file it is unavailable", (NO_FILE, "")),
    ("get: an unreadable file is none", ("            Err(_) => return Err(Unavailable),\n",
                                         "            Err(_) => return Ok(None),\n")),
    ("get: a file shorter than the nonce is unavailable",
     ("split_first_chunk::<NONCE>() else {\n            return Ok(None);",
      "split_first_chunk::<NONCE>() else {\n            return Err(Unavailable);")),
    ("get: any length", (WRONG_LENGTH, "")),
    ("get: a longer file", ("sealed.len() != SEALED", "sealed.len() < SEALED")),
    ("get: a shorter file", ("sealed.len() != SEALED", "sealed.len() > SEALED")),
    ("get: without a key it is unavailable", (NO_KEY, "")),
    ("get: a wrong tag is unavailable", ("if is_wrong_tag(env)? => return Ok(None)",
                                         "if is_wrong_tag(env)? => return Err(Error::JavaException)")),
    ("get: a refused key is none",
     (REFUSED, REFUSED.replace("?;", ";\n            if env.exception_check()? {\n                env.exception_clear()?;\n"
                                     "                return Ok(None);\n            }"))),
    ("delete: the key stays", (DELETE_KEY, DELETE_KEY.replace("deleteEntry", "containsAlias").replace(")V", ")Z"))),
    ("delete: the file stays", ("match fs::remove_file(self.dir.join(&name)) {", "match fs::metadata(self.dir.join(&name)).map(|_| ()) {")),
    ("delete: a file that is not there is an error", ("Err(e) if e.kind() != ErrorKind::NotFound", "Err(_)")),
    ("delete: an error of the file is not told", ("ErrorKind::NotFound => Err(Unavailable),", "ErrorKind::NotFound => Ok(()),")),
    ("java: an exception stays in the thread", (CLEAR, "")),
]

# The tag of a longer file is wrong, and the answer is the same.
EQUIVALENT = {"get: a longer file"}


def check(copy: Path) -> tuple[str, str]:
    """How the device check ends in `copy`, and what has failed."""
    # Without debug information the library is a tenth in size, and faster to link and install.
    env = dict(os.environ, CARGO_TARGET_DIR=str(copy / "target/cargo"), CARGO_PROFILE_DEV_DEBUG="0")
    # It fails if the app is not there.
    subprocess.run([ADB, "uninstall", "org.sidrlab.idris"], capture_output=True)
    try:
        run = subprocess.run([copy / "tools/android-signer-check.sh"], cwd=copy, env=env, stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, errors="replace", timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return "FAILED", f"no end in {SECONDS} s"
    if run.returncode == 0:
        return "SURVIVED", ""
    if "the build failed" in run.stderr:
        return "DOES NOT COMPILE", "; ".join(re.findall(r"error.*", run.stdout)[:2])
    failed = re.findall(r"^FAIL: (.*)", run.stdout, re.M)
    if failed:
        return "refused", failed[0]
    if "no result of the run" in run.stderr:
        return "refused", "the app has ended without a report"
    return "FAILED", run.stderr[-300:]


def main() -> int:
    part = sys.argv[1] if len(sys.argv) > 1 else ""
    chosen = [m for m in MUTANTS if part in m[0]]
    if not chosen:
        print(f"no mutant with {part!r} in its name", file=sys.stderr)
        return 1
    if not os.environ.get("ANDROID_SERIAL", "").startswith("emulator-"):
        print("ANDROID_SERIAL is not an emulator: the app would be removed from the phone", file=sys.stderr)
        return 1
    # On the disk: /tmp may lie in memory, and the build takes a few gigabytes.
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    with tempfile.TemporaryDirectory(prefix="idris-android-mutants.", dir=cache) as parent:
        copy = Path(parent) / "copy"
        names = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                               cwd=ROOT, check=True, capture_output=True, text=True).stdout
        for name in filter(None, names.split("\0")):
            if name.startswith(("verification/", "research/")) or not (ROOT / name).is_file():
                continue
            (copy / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, copy / name)
        (copy / "apps/client/node_modules").symlink_to(ROOT / "apps/client/node_modules")
        shutil.copytree(ROOT / "target/pdfium", copy / "target/pdfium")
        path = copy / FILE
        original = path.read_text(encoding="utf-8")
        unchanged = check(copy)
        if unchanged[0] != "SURVIVED":
            print(f"the check fails on the unchanged code: {unchanged}", file=sys.stderr)
            return 1
        wrong = 0
        for name, *replacements in chosen:
            text = original
            for old, new in replacements:
                if text.count(old) != 1:
                    result, why = "NOT APPLIED", f"{text.count(old)} times: {old!r}"
                    break
                text = text.replace(old, new)
            else:
                path.write_text(text, encoding="utf-8")
                result, why = check(copy)
            wrong += result != ("SURVIVED" if name in EQUIVALENT else "refused")
            print(f"{result}: {name}. {why[:160]}", flush=True)
    same = sum(m[0] in EQUIVALENT for m in chosen)
    print(f"mutants {len(chosen)}: to be refused {len(chosen) - same}, equivalent {same}, "
          f"not as expected {wrong}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
