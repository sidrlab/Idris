"""F-015. Реальные триггеры Cur из P1, синтетические политики и одна Entry."""

import sqlite3
import subprocess
from contextlib import closing
from hashlib import sha256

P1 = "efea310aa55622df20abddb3bf63d92778f74938"
SQL = subprocess.check_output(
    ["git", "show", f"{P1}:crates/storage/migrations/0001_initial.sql"], text=True
)
# Дни. У всех политик одинаковые подходящие Allow в [0,100).
DELTA = 30
R = "x"
REV = sha256(R.encode()).digest()
EV = sha256(b"synthetic Entry, orig=(11,1)").digest()
RVO = {10: (), 20: ((REV, 20),), 30: ()}


def publish(db, iss, revoke_entry=False):
    # Обозначения для проверки SQL, без кодека A1 и Rust publish_policy.
    body = repr((iss, RVO[iss], revoke_entry)).encode()
    pid = sha256(body).digest()
    with db:
        db.execute("UPDATE watermark SET t = ?", (iss,))
        db.execute("INSERT INTO policy_revision VALUES (?,1,?,?,?)",
                   (pid, iss, DELTA, body))
        if revoke_entry:
            db.execute("INSERT INTO policy_revocation VALUES (?,0,?,?)", (pid, EV, iss))
        if db.execute("UPDATE current_policy SET pid = ?", (pid,)).rowcount == 0:
            db.execute("INSERT INTO current_policy VALUES (1,?)", (pid,))


def current(db):
    return db.execute(
        "SELECT iss FROM current_policy JOIN policy_revision USING(pid)"
    ).fetchone()[0]


def allowed(iss, t, op):
    return (op in {"storage", "acquisition", "citation", "offline", "cache"}
            and 0 <= t < 100
            and not any(obj == REV and theta <= t for obj, theta in RVO[iss]))


def request(store, iss, t):
    # Новый SQ(ev,0,1,None). rve пуст, границы и контекст фиксированы.
    if not iss <= t < iss + DELTA:
        return "UnitW stale_policy"
    if EV not in store:
        return "DW missing_entry"
    if not allowed(iss, t, "citation"):
        return "DW permission_revoked"
    assert all(allowed(iss, t, op) for op in ("storage", "offline", "cache"))
    return "DQ", EV, store[EV][0:1], min(100, iss + DELTA)


def run(updates, control=False):
    with closing(sqlite3.connect(":memory:")) as db:
        db.executescript("PRAGMA foreign_keys=ON; PRAGMA recursive_triggers=ON;" + SQL)
        db.execute("INSERT INTO watermark VALUES (1,10)")
        publish(db, 10)
        assert all(allowed(current(db), 11, op) for op in ("storage", "acquisition"))
        db.execute("UPDATE watermark SET t = 11")
        db.commit()
        store = {EV: R}  # Единственное acquisition.
        for iss in updates:
            publish(db, iss, revoke_entry=control and iss == 20)
            assert current(db) == iss
            if not allowed(current(db), iss, "storage"):
                store.clear()
        return request(store, current(db), 52)


if __name__ == "__main__":
    full = run([20, 30])
    skip = run([30])
    assert full == "DW missing_entry"
    assert skip == ("DQ", EV, R, 60)
    assert request({EV: R}, 10, 52) == "UnitW stale_policy"
    print("10->20->30:", full)
    print("10->30: DQ(ev, x, vu=60)")
    try:
        run([20, 30], control=True)
    except sqlite3.IntegrityError as error:
        assert str(error) == "idris:S9"
        print("dropping rve:", error)
    else:
        raise AssertionError("S9 accepted removal of rve")
