"""F-027. Проверка ссылок схемы 1 без имитации отсутствующей очистки."""
import sqlite3
import sys


def check(db):
    db.execute("PRAGMA foreign_keys = ON")
    db.executescript(sys.stdin.read())
    print("Python", sys.version.split()[0], "SQLite", sqlite3.sqlite_version)
    print("events", db.execute("SELECT name FROM audit_event ORDER BY id").fetchall())
    print("references", [(r[3], r[2], r[4]) for r in db.execute(
        "PRAGMA foreign_key_list(audit_log)")])

    # Синтетические метки для SQL. Здесь нет кодека, PEP и подписи.
    old, new, rev, unit = (bytes([i]) * 32 for i in range(1, 5))
    db.execute("INSERT INTO watermark VALUES (1, 10)")
    db.execute("INSERT INTO policy_revision VALUES (?, 1, 10, 50, X'01')", (old,))
    db.execute("INSERT INTO current_policy VALUES (1, ?)", (old,))
    decision = db.execute("""
        INSERT INTO audit_log (t,event,op,outcome,ppid,subj,ter,pur,obj,lease)
        VALUES (10,2,14,0,?,zeroblob(8),zeroblob(8),zeroblob(8),?,60)
    """, (old, rev)).lastrowid
    db.execute("""
        INSERT INTO audit_log (t,event,op,ppid,subj,ter,pur,obj,unit,decision)
        VALUES (10,3,14,?,zeroblob(8),zeroblob(8),zeroblob(8),?,?,?)
    """, (old, rev, unit, decision))
    db.commit()

    with db:
        db.execute("UPDATE watermark SET t = 20")
        db.execute("INSERT INTO policy_revision VALUES (?, 1, 20, 50, X'02')", (new,))
        db.execute("UPDATE current_policy SET pid = ?", (new,))

    rows = db.execute("""
        SELECT e.obj, e.unit, d.seq, d.outcome, p.pid, c.pid
        FROM audit_log e JOIN audit_log d ON e.decision = d.seq
        JOIN policy_revision p ON p.pid = d.ppid AND p.pid = e.ppid
        CROSS JOIN current_policy c WHERE e.event = 3 AND d.event = 2
    """).fetchall()
    assert rows == [(rev, unit, decision, 0, old, new)]
    print("Exec -> Decide -> old policy, obj and unit unchanged")
    try:
        db.execute("DELETE FROM audit_log WHERE event = 3")
    except sqlite3.IntegrityError as error:
        assert str(error) == "idris:append-only"
        print("DELETE Exec:", error)
    else:
        raise AssertionError("Exec deleted")


if __name__ == "__main__":
    check(sqlite3.connect(":memory:"))
