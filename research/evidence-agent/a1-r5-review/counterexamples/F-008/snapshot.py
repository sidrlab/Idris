"""F-008. Только время. Схема P1 приходит из git show через stdin."""

import os
import sqlite3
import subprocess
import sys
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple


class Snapshot(NamedTuple):
    t_s: int


def connect(path):
    db = sqlite3.connect(path, isolation_level=None)
    db.executescript("""
        PRAGMA locking_mode=EXCLUSIVE;
        PRAGMA journal_mode=WAL;
        PRAGMA synchronous=FULL;
        PRAGMA foreign_keys=ON;
        PRAGMA recursive_triggers=ON;
        PRAGMA secure_delete=ON;
    """)
    return db


def watermark(db):
    return db.execute("SELECT t FROM watermark").fetchone()[0]


def transition(db, t, snapshot=None):
    db.execute("BEGIN IMMEDIATE")
    if t < watermark(db) or (snapshot is not None and t < snapshot.t_s):
        db.execute("ROLLBACK")
        return False
    db.execute("UPDATE watermark SET t=?", (t,))
    db.execute("COMMIT")
    return True


def read(db, mode):
    db.execute("BEGIN" if mode == "read" else "BEGIN IMMEDIATE")
    snapshot = Snapshot(12)
    assert snapshot.t_s >= watermark(db)
    if mode == "reserve":
        db.execute("UPDATE watermark SET t=?", (snapshot.t_s,))
    db.execute("COMMIT")
    return snapshot


def crash(path, mode, point):
    db = connect(path)
    read(db, mode)
    if point == "after11":
        transition(db, 11)
    os._exit(42)  # Без закрытия соединения и без сохранения снимка.


def run(schema, path, mode, point):
    with closing(connect(path)) as db:
        db.executescript(schema)
        db.execute("INSERT INTO watermark(one,t) VALUES(1,10)")

    if point == "live":
        with closing(connect(path)) as db:
            snapshot = read(db, mode)
            before = watermark(db)
            accepted = transition(db, 11)
            after = watermark(db)
            signed = transition(db, 13, snapshot)
            result = (before, accepted, after, signed, watermark(db))
            print(mode, point, result)
            assert result == ((10, True, 11, True, 13) if mode == "read"
                              else (12, False, 12, True, 13))
        return

    child = subprocess.run([sys.executable, __file__, path, mode, point])
    assert child.returncode == 42
    with closing(connect(path)) as db:
        recovered = watermark(db)
        retry = transition(db, 11)
        print(mode, point, recovered, retry)
        expected = 10 if point == "afterRead" else 11
        assert (recovered, retry) == ((expected, True) if mode == "read"
                                      else (12, False))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Нужны включённые assert")
    if len(sys.argv) > 1:
        crash(*sys.argv[1:])
    print(sys.version.split()[0], sqlite3.sqlite_version)
    sql = sys.stdin.read()
    for mode in ("read", "reserve"):
        for point in ("live", "afterRead", "after11"):
            with TemporaryDirectory() as directory:
                run(sql, Path(directory) / "test.db", mode, point)
