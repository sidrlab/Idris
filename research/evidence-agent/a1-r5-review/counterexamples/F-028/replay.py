"""Exercise the storage lookup with symbolic object addresses."""
import sqlite3
import subprocess

P = "efea310aa55622df20abddb3bf63d92778f74938"
schema = subprocess.check_output(
    ["git", "show", f"{P}:crates/storage/migrations/0001_initial.sql"], text=True
)
package = b"P" * 32
print(sqlite3.sqlite_version)
for kind in (3, 4):
    for second in (b"A", b"B"):
        db = sqlite3.connect(":memory:")
        db.executescript("PRAGMA foreign_keys=ON;\n" + schema)
        for t, obj in [(100, b"A" * 32), (200, second * 32)]:
            with db:
                if t == 100:
                    db.execute("INSERT INTO watermark VALUES (1, ?)", (t,))
                else:
                    db.execute("UPDATE watermark SET t=?", (t,))
                old = db.execute(
                    "SELECT kind, declared FROM provenance "
                    "WHERE obj=? AND method=1 AND source=?", (obj, package)
                ).fetchone()
                if old is None:
                    db.execute(
                        "INSERT INTO provenance "
                        "(obj,kind,method,source,core_version,t,declared) "
                        "VALUES (?,?,1,?,'v',?,?)", (obj, kind, package, t, b"D")
                    )
                else:
                    assert old == (kind, b"D")
        times = [r[0] for r in db.execute("SELECT t FROM provenance ORDER BY seq")]
        print(kind, second.decode(), times)
        assert times == ([100] if second == b"A" else [100, 200])
        db.close()
