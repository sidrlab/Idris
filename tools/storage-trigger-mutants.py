#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of the core database schema (ADR-0015): each trigger is caught by a test.

Usage (from the repository root, with a clean build environment):
  python3 -I tools/storage-trigger-mutants.py [MIGRATION]

MIGRATION is the name of one file, as 0004_quote.sql; without it all are taken.
For every CREATE TRIGGER in crates/storage/migrations/*.sql the script removes
that one trigger, runs `cargo test -p idris-storage --locked` and expects a
failure: about 20 s for each. The migration is restored after each run, also on interrupt. The
crate embeds the SQL with include_str!, so the file itself is edited.
Exit code 0 only if every mutant is caught.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MIGRATIONS = sorted((ROOT / "crates/storage/migrations").glob("*.sql"))
TRIGGER = re.compile(r"CREATE TRIGGER (\w+).*?END;\n", re.S)


def caught(path: Path, original: str, start: int, end: int) -> bool:
    path.write_text(original[:start] + original[end:])
    try:
        run = subprocess.run(
            ["cargo", "test", "-p", "idris-storage", "--locked", "-q"],
            cwd=ROOT, capture_output=True, text=True)
    finally:
        path.write_text(original)
    return run.returncode != 0


def main(names: list[str]) -> int:
    chosen = [path for path in MIGRATIONS if not names or path.name in names]
    if len(names) > 1 or not chosen:
        print(f"expected at most one of {[path.name for path in MIGRATIONS]}, got {names}",
              file=sys.stderr)
        return 2
    survivors, total = [], 0
    for path in chosen:
        original = path.read_text()
        for m in TRIGGER.finditer(original):
            total += 1
            ok = caught(path, original, m.start(), m.end())
            print(("caught  " if ok else "SURVIVED"), path.name, m.group(1), flush=True)
            if not ok:
                survivors.append(f"{path.name}:{m.group(1)}")
    if total == 0:
        print("no triggers found: the pattern sees nothing", file=sys.stderr)
        return 1
    print(f"triggers {total}; survivors {len(survivors)}: {survivors}")
    return 0 if not survivors else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
