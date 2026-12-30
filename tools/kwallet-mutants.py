#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Mutants of the key store on Linux, secret_service.rs of idris-signer: its tests, with a
real KWallet too, refuse each of them. How they are written, run and judged is in
crate_mutants.py, what the tests need in kwallet_runner.py.

Usage (from anywhere): python3 -I tools/kwallet-mutants.py [PART OF A NAME]
"""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from crate_mutants import main
from kwallet_runner import RUNNER

FILE = "secret_service.rs"
OPEN = "unlocked(&service)?"
ANY = "service.get_default_collection()?"
GET = "find(&unlocked(&service)?, &name)"
CLOSED = """\
    if seed.is_none() && collection.is_locked()? {
        return Err(Error::Locked);
    }
"""
DELETE = "            let collection = unlocked(&service)?;\n            for item"
LATE = "        if late.as_ref().is_some_and(|thread| !thread.is_finished()) {\n"

MUTANTS = [
    ("name: another attribute", FILE, ('"org.sidrlab.idris.release-key"', '"org.sidrlab.idris.key"')),
    ("name: in capitals", "key.rs", ("{byte:02x}", "{byte:02X}")),
    ("name: without the zeros", "key.rs", ("{byte:02x}", "{byte:x}")),
    ("put: as a text", FILE, ('"application/octet-stream"', '"text/plain"')),
    ("put: beside the seed of the same name", FILE, ("secret, true,", "secret, false,")),
    ("put: into a locked wallet", FILE, (f"{OPEN}.create_item", f"{ANY}.create_item")),
    ("get: from a locked wallet", FILE, (GET, GET.replace(OPEN, ANY))),
    ("get: a wallet closed meanwhile has no seed", FILE, (CLOSED, "")),
    ("get: a wallet closed meanwhile has no seed of this name", FILE, ("None => None,", "None => return Ok(None),")),
    ("get: any secret of the wallet", FILE, ("collection.search_items(named(name))?", "collection.get_all_items()?")),
    ("delete: from a locked wallet", FILE, (DELETE, DELETE.replace(OPEN, ANY))),
    ("delete: every secret of the wallet", FILE,
     ("in collection.search_items(named(&name))? {", "in collection.get_all_items()? {")),
    ("unlocked: the password is not asked for", FILE, ("    collection.ensure_unlocked()?;\n", "")),
    ("unlocked: a window closed by the user is no refusal", FILE,
     ("    collection.ensure_unlocked()?;\n", "    let _ = collection.ensure_unlocked();\n")),
    ("connect: a silent bus is waited for without an end", FILE,
     ("SecretService::connect_with_connection_timeout(EncryptionType::Plain, CONNECTION)",
      "SecretService::connect(EncryptionType::Plain)")),
    ("connect: a silent bus is waited for too long", FILE, ("Duration::from_secs(2)", "Duration::from_secs(200)")),
    ("ask: without a limit", FILE, ("recv_timeout(self.limit)", "recv_timeout(self.limit * 500)")),
    ("ask: beside a call given up", FILE, (LATE, "        if false {\n")),
    ("ask: never again after a call given up", FILE, (LATE, "        if late.is_some() {\n")),
    ("ask: a call given up is forgotten", FILE, ("                *late = Some(thread);\n", "                drop(thread);\n")),
    ("ask: refused while the thread of an ended call runs", FILE,
     ("        match answers.recv_timeout(self.limit) {\n",
      "        *late = Some(thread);\n        match answers.recv_timeout(self.limit) {\n"),
     ("                *late = Some(thread);\n                Err(Unavailable)\n", "                Err(Unavailable)\n")),
    ("ask: refused because of a call of another thread", FILE,
     ("self.late.lock().unwrap_or_else(PoisonError::into_inner)", "self.late.try_lock().map_err(|_| Unavailable)?")),
    ("ask: a late answer is kept", FILE,
     ("                *late = Some(thread);\n", "                std::mem::forget(answers);\n                *late = Some(thread);\n")),
]


if __name__ == "__main__":
    os.environ.update(RUNNER)
    sys.exit(main("signer", MUTANTS, set(),
                  needs=[f"crates/{c}" for c in ("core", "evidence-core", "codec", "package", "graphemes", "storage", "verifier")]))
