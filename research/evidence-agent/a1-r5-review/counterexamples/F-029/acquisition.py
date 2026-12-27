"""Synthetic address functions over the P1 migration. Run from repository root."""
import sqlite3
import subprocess
from hashlib import sha256

P = "efea310aa55622df20abddb3bf63d92778f74938"
migration = subprocess.check_output(
    ["git", "show", P + ":crates/storage/migrations/0001_initial.sql"]
).decode()


def digest(data):
    return sha256(data).digest()


source = digest(b"revision A")
pid = digest(b"policy")
context = (bytes(8),) * 3


def addresses(n):
    # Fixed synthetic fields, separate domains, no product codec assumed.
    suffix = b"" if n is None else n.to_bytes(8, "big")
    orig = digest(b"origin/entry/acquisition/" + source + b"/v1/10/" + suffix)
    ev = digest(b"entry/" + source + b"/0/1/A/" + orig)
    return orig, ev


def run(mode):
    db = sqlite3.connect(":memory:")
    sql = db.execute
    db.executescript("PRAGMA foreign_keys=ON; PRAGMA recursive_triggers=ON;" + migration)
    with db:
        sql("INSERT INTO watermark VALUES(1,10)")
        sql("INSERT INTO policy_revision VALUES(?,1,10,10,?)", (pid, b"policy"))
        sql("INSERT INTO current_policy VALUES(1,?)", (pid,))
        sql("INSERT INTO audit_log(t,event,ppid) VALUES(10,1,?)", (pid,))
    observed = []
    for _ in range(2):
        with db:
            sql("UPDATE watermark SET t=10")
            fields = (pid, *context, source)
            decision = sql("""INSERT INTO audit_log
                (t,event,op,outcome,ppid,subj,ter,pur,obj,lease)
                VALUES(10,2,5,0,?,?,?,?,?,15)""", fields).lastrowid
            n = sql("""INSERT INTO audit_log
                (t,event,op,ppid,subj,ter,pur,obj,off,len,decision)
                VALUES(10,3,5,?,?,?,?,?,0,1,?)""", (*fields, decision)).lastrowid
            used = {"bound": n, "omit": None, "decision": decision}[mode]
            orig, ev = addresses(used)
            observed.append((orig, ev))
            # record_provenance for fixed kind and NULL declared bytes.
            prior = sql("""SELECT kind,declared FROM provenance
                           WHERE obj=? AND method=2 AND source=?""", (ev, source)).fetchone()
            if prior is None:
                sql("""INSERT INTO provenance(obj,kind,method,source,core_version,t)
                       VALUES(?,4,2,?,'v1',10)""", (ev, source))
            else:
                assert prior == (4, None)
    events = sql("SELECT decision,seq FROM audit_log WHERE event=3 ORDER BY seq").fetchall()
    rows = sql("SELECT seq,obj FROM provenance ORDER BY seq").fetchall()
    assert events == [(2, 3), (4, 5)]
    assert not sql("PRAGMA foreign_key_check").fetchall()
    # Reconstruct from stored objects with the synthetic Passage and codec known.
    links = [[n for _, n in events if addresses(n)[1] == obj] for _, obj in rows]
    counts = tuple(len(set(values)) for values in zip(*observed))
    print(mode, counts, [seq for seq, _ in rows], links)
    db.close()
    return counts, links


print(sqlite3.sqlite_version)
assert run("bound") == ((2, 2), [[3], [5]])
assert run("omit") == ((1, 1), [[]])
assert run("decision") == ((2, 2), [[], []])
