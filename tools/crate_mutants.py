# SPDX-License-Identifier: MPL-2.0
"""The run of the mutants of a crate that are written by hand. The lists are in
codec-mutants.py, verifier-mutants.py and signer-mutants.py, which call `main` and are run
  python3 -I tools/<name>-mutants.py [PART OF A NAME]     (from anywhere)
With an argument they take only the mutants with this text in their names.

A mutant is a name, a file, named from src/ of the crate, and replacements in it, each of a
text that stands there exactly once. The crates that the tests need are copied from the working
folder, uncommitted changes included, into a temporary folder, and the tests of the crate
run there on every mutant, WORKERS at a time. The working folder is not touched. Each copy
builds in a folder of its own: in a common CARGO_TARGET_DIR the copies run the binaries of
each other, and every mutant looks refused. The dependencies are built once: the other copies
are made of the first one when it is built.

When the code changes, a mutant may not find its text: this is a failure too, and the
mutant is to be written anew, not dropped. Mutants made by an operator, as those of
cargo-mutants, are not in the lists.
The exit code is 0 only if the unchanged code passes, every mutant compiles and is refused,
and the equivalent ones, which answer as the code does, are not.
"""
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Queue

ROOT = Path(__file__).resolve().parent.parent
WORKERS = 4
# A mutant that reserves memory by a declared length has to fail, not to fill the machine.
MEMORY = 8 << 30
SECONDS = 300


def workspace(parent: Path, number: int, crates: list[str], other: list[str]) -> Path:
    """A copy of `crates` and of the files `other`, a workspace of its own."""
    w = parent / f"copy-{number}"
    for crate in crates:
        shutil.copytree(ROOT / crate, w / crate)
    for name in ["Cargo.lock", "rust-toolchain.toml", *other]:
        (w / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / name, w / name)
    manifest = (ROOT / "Cargo.toml").read_text(encoding="utf-8")
    members = ", ".join(f'"{c}"' for c in crates)
    manifest, n = re.subn(r"^members = \[.*?\]", f"members = [{members}]", manifest, flags=re.S | re.M)
    assert n == 1, "no list of members in Cargo.toml"
    (w / "Cargo.toml").write_text(manifest, encoding="utf-8")
    return w


def outcome(w: Path, package: str, opt: int) -> tuple[str, str]:
    """How the tests of `package` end in the copy `w`, and the tests that failed."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(w / "target"), CARGO_PROFILE_DEV_OPT_LEVEL=str(opt),
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_TERM_COLOR="never")
    try:
        run = subprocess.run(["cargo", "test", "-q", "--offline", "-p", package, "--tests"],
                             cwd=w, env=env, capture_output=True, text=True, errors="replace", timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return "refused", f"no end in {SECONDS} s"
    if run.returncode == 0:
        return "SURVIVED", ""
    text = run.stdout + run.stderr
    if "could not compile" in text:
        return "DOES NOT COMPILE", "; ".join(re.findall(r"^error.*", text, re.M)[:2])
    failed = sorted(set(re.findall(r"^([\w:]+) --- FAILED", text, re.M)))
    if failed:
        return "refused", ", ".join(failed)
    # Not a failed test: only an abort of the tests themselves counts.
    if "signal" in text and "running " in text:
        return "refused", "the tests were aborted"
    return "FAILED", text[-300:].replace("\n", " | ")


def main(crate: str, mutants: list[tuple], equivalent: set[str], needs: list[str] = (),
         other: list[str] = (), opt: int = 1) -> int:
    """Runs the mutants of `crates/<crate>`, whose package is `idris-<crate>`. `needs` are
    the other crates that it depends on, `other` the files that its tests read. `opt` is the
    level of optimization: with 1 the tests of idris-codec take a second instead of fourteen,
    with 0 a crate with short tests is built faster."""
    part = sys.argv[1] if len(sys.argv) > 1 else ""
    chosen = [m for m in mutants if part in m[0]]
    names = [m[0] for m in mutants]
    assert len(set(names)) == len(names), "two mutants with one name"
    assert equivalent <= set(names), "an equivalent mutant is not in the list"
    if not chosen:
        print(f"no mutant with {part!r} in its name", file=sys.stderr)
        return 1
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    crates, package = [*needs, f"crates/{crate}"], f"idris-{crate}"
    free = Queue()

    def judge(mutant) -> tuple[str, str, str]:
        name, file, *replacements = mutant
        w = free.get()
        path = w / f"crates/{crate}/src" / file
        original = path.read_text(encoding="utf-8")
        try:
            text = original
            for old, new in replacements:
                if text.count(old) != 1:
                    return name, "NOT APPLIED", f"{file} has {text.count(old)} times: {old!r}"
                text = text.replace(old, new)
            path.write_text(text, encoding="utf-8")
            return name, *outcome(w, package, opt)
        finally:
            path.write_text(original, encoding="utf-8")
            free.put(w)

    with tempfile.TemporaryDirectory(prefix=f"{package}-mutants.") as parent:
        first = workspace(Path(parent), 0, crates, other)
        for number in range(WORKERS):
            w = Path(parent) / f"copy-{number}"
            if w != first:
                shutil.copytree(first, w, symlinks=True)
            # In a copy that does not work every mutant would look refused.
            unchanged = outcome(w, package, opt)
            if unchanged[0] != "SURVIVED":
                print(f"the tests fail on the unchanged code: {unchanged}", file=sys.stderr)
                return 1
            free.put(w)
        with ThreadPoolExecutor(WORKERS) as pool:
            wrong = 0
            for name, result, why in pool.map(judge, chosen):
                expected = "SURVIVED" if name in equivalent else "refused"
                if result != expected:
                    wrong += 1
                    print(f"{result}: {name}. {why}", flush=True)
    same = sum(m[0] in equivalent for m in chosen)
    print(f"mutants {len(chosen)}: to be refused {len(chosen) - same}, equivalent {same}, "
          f"not as expected {wrong}")
    return 1 if wrong else 0
