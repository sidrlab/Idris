"""Synthetic F-016 projections for identical one-scalar windows, run from repo root."""
import sqlite3
import subprocess
from hashlib import sha256
from itertools import product

P = "efea310aa55622df20abddb3bf63d92778f74938"


def digest(data):
    return sha256(data).digest()


# Toy container: one header byte followed by the complete UTF-8 transcription.
a, b = b"Ax", b"Bx"
text = a[1:]
assert text == b[1:] == b"x"
r, oa, ob = map(digest, (text, a, b))
assert oa != ob


def k4(entries):
    # All lengths, windows and positions agree by construction.
    return all(u != v or x == y for (u, x), (v, y) in product(entries, repeat=2))


def compare(first, second):
    # New acquisition against the first, then against an empty active set.
    # Selection and the sole live citation rule both name the first RevId.
    selected = first[0]
    one_of = [first[0]]
    return (k4([first, second]), k4([second]),
            second[0] == selected, second[0] in one_of)


cases = [
    ("text", (r, oa), (r, ob), (False, True, True, True)),
    ("bound", (digest(oa + text), oa), (digest(ob + text), ob),
     (True, True, False, False)),
    ("shared", (r, r), (r, r), (True, True, True, True)),
]
for name, first, second, expected in cases:
    result = compare(first, second)
    assert result == expected
    print(name, result)

# Exercise only the actual provenance constraints, not a package importer.
sql = subprocess.check_output(
    ["git", "show", f"{P}:crates/storage/migrations/0001_initial.sql"], text=True
)
db = sqlite3.connect(":memory:")
db.execute("PRAGMA foreign_keys = ON")
db.executescript(sql)
db.execute("INSERT INTO watermark VALUES (1, 10)")
insert = """INSERT INTO provenance(obj, kind, method, source, core_version, t)
            VALUES (?, 1, 1, ?, 'synthetic', ?)"""
for t, container in [(10, a), (30, b)]:
    db.execute("UPDATE watermark SET t = ?", (t,))
    db.execute(insert, (r, digest(b"package" + container), t))
try:
    db.execute(insert, (r, digest(b"package" + b), 30))
except sqlite3.IntegrityError as error:
    assert str(error) == "idris:append-only"
else:
    raise AssertionError("duplicate provenance accepted")
counts = db.execute("SELECT count(*), count(DISTINCT obj), count(DISTINCT source) "
                    "FROM provenance WHERE kind = 1 AND method = 1").fetchone()
assert counts == (2, 1, 2)
print("SQLite", sqlite3.sqlite_version, counts, "duplicate rejected")
db.close()
