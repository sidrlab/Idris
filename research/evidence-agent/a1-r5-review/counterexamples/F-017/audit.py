"""F-017. Сравнение проекций двух историй в схеме 1."""
import sqlite3
import sys

schema = sys.stdin.read()
rev, pid = b"r" * 32, b"p" * 32
anchors = {b"a" * 32: (rev, b"A" * 32, 0), b"b" * 32: (rev, b"B" * 32, 0)}


def history(selected, page_shift=0):
    db = sqlite3.connect(":memory:")
    db.executescript("PRAGMA foreign_keys=ON;\n" + schema)
    db.execute("INSERT INTO watermark VALUES(1,10)")
    db.execute("INSERT INTO policy_revision VALUES(?,1,10,20,?)", (pid, b"stub"))
    db.execute("INSERT INTO current_policy VALUES(1,?)", (pid,))
    db.execute("INSERT INTO audit_log(t,event,ppid) VALUES(10,1,?)", (pid,))

    def imported(obj, kind, source, t):
        db.execute("""INSERT INTO provenance(obj,kind,method,source,core_version,t)
                      VALUES(?,?,1,?,'test',?)""", (obj, kind, source, t))

    for aid, (_, fac, _) in anchors.items():
        imported(fac, 2, b"x" * 32, 10)
        imported(aid, 3, b"x" * 32, 10)

    obj, actual_fac, page = anchors[selected]
    for op, index in [(6, None), (14, page + page_shift)]:
        fields = (op, pid, bytes(8), bytes(8), bytes(8), obj)
        did = db.execute("""INSERT INTO audit_log
            (t,event,outcome,lease,op,ppid,subj,ter,pur,obj)
            VALUES(10,2,0,30,?,?,?,?,?,?)""", fields).lastrowid
        db.execute("""INSERT INTO audit_log
            (t,event,op,ppid,subj,ter,pur,obj,decision,page)
            VALUES(10,3,?,?,?,?,?,?,?,?)""", (*fields, did, index))
    db.commit()
    before = list(db.iterdump())
    db.execute("UPDATE watermark SET t=11")
    imported(b"C" * 32, 2, b"y" * 32, 11)
    imported(b"c" * 32, 3, b"y" * 32, 11)
    db.commit()
    assert not db.execute("PRAGMA foreign_key_check").fetchall()
    return actual_fac, before, list(db.iterdump())


a, b = anchors
left, right = history(a), history(b)
assert left[0] != right[0]
assert left[1:] == right[1:]
assert history(a, 1)[2] != left[2]
print(sys.version.split()[0], sqlite3.sqlite_version, "same before and after, page control differs")
