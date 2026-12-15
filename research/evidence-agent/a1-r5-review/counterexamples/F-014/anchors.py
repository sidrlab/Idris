"""F-014. Схема P1 из stdin. Условные адреса и проекция QS6 на одну позицию."""

import sqlite3
import sys
from hashlib import sha256


def encode(*fields):
    # Только синтетические кортежи этого опыта. Не кодек Idris.
    return repr(fields).encode("ascii")


def digest(*fields):
    return sha256(encode(*fields)).digest()


def publish(db, iss, rva):
    body = encode("policy", iss, 30, rva)
    pid = sha256(body).digest()
    with db:
        db.execute("UPDATE watermark SET t=?", (iss,))
        db.execute("INSERT INTO policy_revision VALUES (?,1,?,30,?)", (pid, iss, body))
        db.executemany("INSERT INTO policy_revocation VALUES (?,1,?,?)",
                       [(pid, aid, theta) for aid, theta in rva])
        if db.execute("SELECT pid FROM current_policy").fetchone():
            db.execute("UPDATE current_policy SET pid=?", (pid,))
        else:
            db.execute("INSERT INTO current_policy VALUES (1,?)", (pid,))
    return pid


def observe(db, t, package, page):
    source = digest(package)
    origin = digest("Anchor", "import", source, "build", t)
    aid = digest("rev", 0, 1, "fac", page, "label", "verified", (1, None, origin))
    with db:
        db.execute("UPDATE watermark SET t=?", (t,))
        db.execute("""INSERT INTO provenance(obj,kind,method,source,core_version,t)
                      VALUES (?,3,1,?,'build',?)""", (aid, source, t))
    return aid, page


def release(db, t, anchors):
    # Все Anchor verified и покрывают [0,1) для одной пары rev, fac.
    with db:
        db.execute("UPDATE watermark SET t=?", (t,))
        pid, iss, delta = db.execute(
            "SELECT pid,iss,delta FROM current_policy JOIN policy_revision USING(pid)"
        ).fetchone()
        assert iss <= t < iss + delta
        revoked = {row[0] for row in db.execute(
            "SELECT id FROM policy_revocation WHERE pid=? AND list=1 AND theta<=?",
            (pid, t))}
    live = [(aid, page) for aid, page in anchors if aid not in revoked]
    pages = {page for _, page in live}
    if len(pages) != 1:  # Нет покрытия или нет PgCoh, fb=false.
        return None, ()
    return pages.pop(), tuple(sorted(aid for aid, _ in live))


schema = sys.stdin.read()
stores = [sqlite3.connect(":memory:") for _ in range(2)]
for db in stores:
    db.execute("PRAGMA foreign_keys=ON")
    db.executescript(schema)
    db.execute("INSERT INTO watermark VALUES (1,0)")
    publish(db, 5, ())

old = [observe(db, t, "P", 0) for db, t in zip(stores, (10, 11))]
a, b = (row[0] for row in old)
assert a != b
policies = [publish(db, 18, ((a, 20),)) for db in stores]
assert policies[0] == policies[1]


def check(name, t, sets, expected):
    actual = [release(db, t, rows) for db, rows in zip(stores, sets)]
    assert actual == expected, (name, actual, expected)
    print(name, *("unverified_page" if p is None else f"Verified[{p}]" for p, _ in actual))


held = (None, ())
check("19", 19, [[x] for x in old], [(0, (a,)), (0, (b,))])
check("20", 20, [[x] for x in old], [held, (0, (b,))])
new = [observe(db, 21, "P2", 1) for db in stores]
corrected = [(1, (aid,)) for aid, _ in new]
check("append", 22, list(zip(old, new)), [corrected[0], held])
# Сравнение альтернативных входов сборки при тех же Cur и t.
check("replace", 22, [[x] for x in new], corrected)
for db in stores:
    try:
        publish(db, 23, ((b, 20),))
    except sqlite3.IntegrityError as error:
        assert str(error) == "idris:S9"
    else:
        raise AssertionError("S9 allowed dropping a")
    publish(db, 23, ((a, 20), (b, 20)))
check("both IDs", 23, list(zip(old, new)), corrected)
