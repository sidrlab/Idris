"""Синтетические проекции R5 и проверка триггера S9 на схеме из stdin."""

import sqlite3
import sys
import unittest
from hashlib import sha256


def anchor(t):
    # Адреса представлены прообразами. Фиксированы один диапазон и одна страница.
    origin = ("Anchor", "import", "package", "build", t)
    return ("rev", 0, 1, "fac", 0, "label", "verified", (1, None, origin))


def page(aid, rva, now):
    # Единственный покрывающий verified Anchor, fb = false.
    if any(aid == x and theta <= now for x, theta in rva):
        return "unverified_page"
    return "Verified"


def entry(n):
    origin = ("Entry", "acquisition", "rev", "build", 10, n)
    return ("rev", 1, "obj", 0, "x", "", "", (), origin)


def surviving_entries(delivered):
    # 0 и 2 разрешают storage. В 1 действует rvo. Новых acquisition нет.
    stored = {entry(7)}
    for revision in delivered:
        if revision == 1:
            stored.clear()
    return stored


def u64(n):
    return n.to_bytes(8, "big")


def policy(rva):
    # §5.1, §15. Фиксированы schema, iss, Δ. Пусты rules, rvb, rvo, rve и auth.
    tag = b"idris:e0:policy"
    body = u64(len(tag)) + tag + u64(1) + u64(10) + u64(100) + u64(0) * 4
    body += u64(len(rva)) + b"".join(x + u64(theta) for x, theta in rva) + u64(0)
    return sha256(body).digest()


class Identity(unittest.TestCase):
    def test_import_time(self):
        rva = [(anchor(10), 20)]
        self.assertEqual(page(anchor(10), rva, 19), "Verified")
        self.assertEqual(page(anchor(10), rva, 20), "unverified_page")
        self.assertEqual(page(anchor(11), rva, 20), "Verified")

    def test_acquisition_number(self):
        self.assertEqual(entry(7)[:-1], entry(8)[:-1])
        self.assertNotEqual(entry(7), entry(8))

    def test_delivery(self):
        self.assertEqual(surviving_entries([0, 1, 2]), set())
        self.assertEqual(surviving_entries([0, 2]), {entry(7)})

    def test_policy_identity(self):
        a = (bytes(32), 20)
        b = (u64(1) + bytes(24), 20)
        lists = [[a, b], [b, a], [a, b, a]]
        self.assertEqual(len({policy(xs) for xs in lists}), 3)
        self.assertTrue(all(set(xs) == {a, b} for xs in lists))

    def test_sql_s9(self):
        # Только сравнение проекций в current_policy_s9. pid и body условны.
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.executescript("PRAGMA foreign_keys=ON; PRAGMA recursive_triggers=ON;" + SQL)
        old, lost, later, earlier = (bytes([i]) * 32 for i in range(4))
        for iss, pid in enumerate([old, lost, later, earlier], 1):
            db.execute("INSERT INTO policy_revision VALUES (?,1,?,100,?)", (pid, iss, b""))
        for pid, theta in [(old, 20), (later, 21), (earlier, 19)]:
            db.execute("INSERT INTO policy_revocation VALUES (?,1,?,?)", (pid, bytes(32), theta))
        db.execute("INSERT INTO current_policy VALUES (1,?)", (old,))
        for pid in (lost, later):
            with self.assertRaisesRegex(sqlite3.IntegrityError, "idris:S9"):
                db.execute("UPDATE current_policy SET pid=?", (pid,))
            self.assertEqual(db.execute("SELECT pid FROM current_policy").fetchone(), (old,))
        db.execute("UPDATE current_policy SET pid=?", (earlier,))
        self.assertEqual(db.execute("SELECT pid FROM current_policy").fetchone(), (earlier,))


if __name__ == "__main__":
    SQL = sys.stdin.read()
    unittest.main(verbosity=2)
