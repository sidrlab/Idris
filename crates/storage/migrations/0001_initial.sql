-- SPDX-License-Identifier: MPL-2.0
-- Schema 1 of the core database (ADR-0015). Every table is STRICT: a column
-- holds only its declared type, so a BLOB column cannot hold text.

-- S11: the persistent watermark of accepted transitions, one row.
CREATE TABLE watermark (
    one INTEGER PRIMARY KEY CHECK (one = 1),
    t   INTEGER NOT NULL CHECK (t >= 0)
) STRICT;

-- PolicyStore: accepted revisions of Π by pid (A1-r5 §8, H), canonical bytes.
CREATE TABLE policy_revision (
    pid    BLOB PRIMARY KEY CHECK (length(pid) = 32),
    schema INTEGER NOT NULL CHECK (schema >= 0),
    iss    INTEGER NOT NULL CHECK (iss >= 0),
    delta  INTEGER NOT NULL CHECK (delta >= 1),
    body   BLOB NOT NULL
) STRICT, WITHOUT ROWID;

-- Revocations of Entry (list 0, rve) and Anchor (list 1, rva) of a revision,
-- decoded from its bytes; the subject of S9.
CREATE TABLE policy_revocation (
    pid   BLOB NOT NULL REFERENCES policy_revision (pid),
    list  INTEGER NOT NULL CHECK (list IN (0, 1)),
    id    BLOB NOT NULL CHECK (length(id) = 32),
    theta INTEGER NOT NULL CHECK (theta >= 0),
    PRIMARY KEY (pid, list, id, theta)
) STRICT, WITHOUT ROWID;

-- Cur: the last revision accepted by the device, one row.
CREATE TABLE current_policy (
    one INTEGER PRIMARY KEY CHECK (one = 1),
    pid BLOB NOT NULL REFERENCES policy_revision (pid)
) STRICT;

-- W never goes back and is never removed (S11). INSERT OR REPLACE would delete
-- the row without a DELETE trigger, so a second insert is refused as well.
CREATE TRIGGER watermark_once BEFORE INSERT ON watermark
WHEN EXISTS (SELECT 1 FROM watermark)
BEGIN SELECT RAISE(ABORT, 'idris:watermark'); END;

CREATE TRIGGER watermark_forward BEFORE UPDATE ON watermark
WHEN NEW.t < OLD.t OR NEW.one IS NOT OLD.one
BEGIN SELECT RAISE(ABORT, 'idris:watermark'); END;

CREATE TRIGGER watermark_kept BEFORE DELETE ON watermark
BEGIN SELECT RAISE(ABORT, 'idris:watermark'); END;

-- PolicyStore only grows (S2). A second insert of a key is refused: INSERT OR
-- REPLACE would otherwise replace a record without a DELETE trigger. A row of
-- policy_revocation is its whole key, so REPLACE there writes the same row.
CREATE TRIGGER policy_revision_once BEFORE INSERT ON policy_revision
WHEN EXISTS (SELECT 1 FROM policy_revision WHERE pid = NEW.pid)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER policy_revision_no_update BEFORE UPDATE ON policy_revision
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER policy_revision_no_delete BEFORE DELETE ON policy_revision
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER policy_revocation_no_update BEFORE UPDATE ON policy_revocation
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER policy_revocation_no_delete BEFORE DELETE ON policy_revocation
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

-- Revocations are written only for a revision newer than Cur, that is, in the
-- publication that makes it Cur; afterwards its projection is sealed.
CREATE TRIGGER policy_revocation_sealed BEFORE INSERT ON policy_revocation
WHEN EXISTS (SELECT 1 FROM current_policy c JOIN policy_revision r ON r.pid = c.pid
             WHERE r.iss >= (SELECT iss FROM policy_revision WHERE pid = NEW.pid))
BEGIN SELECT RAISE(ABORT, 'idris:sealed'); END;

-- Cur moves only forward: a newer iss (ADR-0014) and monotone revocations S9:
-- every (x, θ) of rve and rva of Cur is in the new revision with θ' ≤ θ.
CREATE TRIGGER current_policy_once BEFORE INSERT ON current_policy
WHEN EXISTS (SELECT 1 FROM current_policy)
BEGIN SELECT RAISE(ABORT, 'idris:cur'); END;

CREATE TRIGGER current_policy_kept BEFORE DELETE ON current_policy
BEGIN SELECT RAISE(ABORT, 'idris:cur'); END;

CREATE TRIGGER current_policy_newer BEFORE UPDATE ON current_policy
WHEN NEW.one IS NOT OLD.one
  OR (SELECT iss FROM policy_revision WHERE pid = NEW.pid)
     <= (SELECT iss FROM policy_revision WHERE pid = OLD.pid)
BEGIN SELECT RAISE(ABORT, 'idris:policy-not-newer'); END;

CREATE TRIGGER current_policy_s9 BEFORE UPDATE ON current_policy
WHEN EXISTS (
    SELECT 1 FROM policy_revocation o
    WHERE o.pid = OLD.pid AND NOT EXISTS (
        SELECT 1 FROM policy_revocation n
        WHERE n.pid = NEW.pid AND n.list = o.list AND n.id = o.id AND n.theta <= o.theta))
BEGIN SELECT RAISE(ABORT, 'idris:S9'); END;

-- AuditLog (ADR-0015): decisions of gate and PEP, executions and publications.
-- No column can hold text: only integers and BLOBs of fixed length (STRICT).
CREATE TABLE audit_event (
    id   INTEGER PRIMARY KEY,
    name TEXT NOT NULL UNIQUE
) STRICT;

INSERT INTO audit_event (id, name) VALUES
    (1, 'policy_published'),
    (2, 'decide'),
    (3, 'exec');

-- The list is closed: a migration that adds an event drops this trigger,
-- inserts the event with the trigger of its shape and creates it again.
CREATE TRIGGER audit_event_closed BEFORE INSERT ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

CREATE TRIGGER audit_event_no_update BEFORE UPDATE ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER audit_event_no_delete BEFORE DELETE ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TABLE audit_log (
    seq      INTEGER PRIMARY KEY AUTOINCREMENT,
    t        INTEGER NOT NULL CHECK (t >= 0),
    event    INTEGER NOT NULL REFERENCES audit_event (id),
    op       INTEGER CHECK (op BETWEEN 0 AND 15),
    outcome  INTEGER CHECK (outcome BETWEEN 0 AND 3),
    ppid     BLOB CHECK (length(ppid) = 32),
    subj     BLOB CHECK (length(subj) = 8),
    ter      BLOB CHECK (length(ter) = 8),
    pur      BLOB CHECK (length(pur) = 8),
    obj      BLOB CHECK (length(obj) = 32),
    unit     BLOB CHECK (length(unit) = 32),
    off      INTEGER CHECK (off >= 0),
    len      INTEGER CHECK (len >= 1),
    page     INTEGER CHECK (page >= 0),
    decision INTEGER REFERENCES audit_log (seq),
    lease    INTEGER CHECK (lease >= 0)
) STRICT;

CREATE TRIGGER audit_log_once BEFORE INSERT ON audit_log
WHEN EXISTS (SELECT 1 FROM audit_log WHERE seq = NEW.seq)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER audit_log_no_update BEFORE UPDATE ON audit_log
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER audit_log_no_delete BEFORE DELETE ON audit_log
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

-- Every record carries the moment of its transition, which is W.
CREATE TRIGGER audit_log_time BEFORE INSERT ON audit_log
WHEN NEW.t IS NOT (SELECT t FROM watermark)
BEGIN SELECT RAISE(ABORT, 'idris:audit-time'); END;

-- A policy revision named in a record is Cur at the moment of the record.
CREATE TRIGGER audit_log_ppid BEFORE INSERT ON audit_log
WHEN NEW.ppid IS NOT NULL AND NEW.ppid IS NOT (SELECT pid FROM current_policy)
BEGIN SELECT RAISE(ABORT, 'idris:ppid'); END;

-- Shapes of the events; a new event brings its own trigger in its migration.
CREATE TRIGGER audit_policy_published_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 1 AND NOT (
    NEW.ppid IS NOT NULL AND NEW.op IS NULL AND NEW.outcome IS NULL
    AND NEW.subj IS NULL AND NEW.ter IS NULL AND NEW.pur IS NULL AND NEW.obj IS NULL
    AND NEW.unit IS NULL AND NEW.off IS NULL AND NEW.len IS NULL AND NEW.page IS NULL
    AND NEW.decision IS NULL AND NEW.lease IS NULL)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- Decide of the PEP: only protected operations (Prot = Op ∖ RelOp, codes 3–15),
-- with the lease of the decision (A1-r5 Def. 5.4), which is after its moment.
CREATE TRIGGER audit_decide_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 2 AND NOT (
    NEW.op BETWEEN 3 AND 15 AND NEW.outcome IS NOT NULL AND NEW.ppid IS NOT NULL
    AND NEW.subj IS NOT NULL AND NEW.ter IS NOT NULL AND NEW.pur IS NOT NULL
    AND NEW.obj IS NOT NULL AND NEW.unit IS NULL AND NEW.off IS NULL AND NEW.len IS NULL
    AND NEW.page IS NULL AND NEW.decision IS NULL AND NEW.lease > NEW.t)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- PEP-1: Fresh(Π, t₀) for the revision of the decision, and its lease within
-- Π.iss + Π.Δ (A1-r5 Def. 5.4), so an execution before the lease is Fresh too.
CREATE TRIGGER audit_decide_fresh BEFORE INSERT ON audit_log
WHEN NEW.event = 2 AND NEW.ppid IN (SELECT pid FROM policy_revision) AND NOT EXISTS (
    SELECT 1 FROM policy_revision r
    WHERE r.pid = NEW.ppid AND r.iss <= NEW.t AND NEW.lease <= r.iss + r.delta)
BEGIN SELECT RAISE(ABORT, 'idris:fresh'); END;

-- Exec: what was shown is the object, a unit digest, a range or a page.
CREATE TRIGGER audit_exec_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 3 AND NOT (
    NEW.op BETWEEN 3 AND 15 AND NEW.outcome IS NULL AND NEW.ppid IS NOT NULL
    AND NEW.subj IS NOT NULL AND NEW.ter IS NOT NULL AND NEW.pur IS NOT NULL
    AND NEW.obj IS NOT NULL AND NEW.decision IS NOT NULL AND NEW.lease IS NULL
    AND (NEW.off IS NULL) = (NEW.len IS NULL)
    AND (NEW.unit IS NOT NULL) + (NEW.off IS NOT NULL) + (NEW.page IS NOT NULL) <= 1)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- PEP-1: an execution refers to an Allow decision of the same request — operation,
-- object, context c — under the same Cur, and comes before its lease; a later
-- execution under one decision is the repeated display of ADR-0014 (L5.2).
CREATE TRIGGER audit_exec_allowed BEFORE INSERT ON audit_log
WHEN NEW.event = 3 AND NOT EXISTS (
    SELECT 1 FROM audit_log d
    WHERE d.seq = NEW.decision AND d.event = 2 AND d.outcome = 0
      AND d.op = NEW.op AND d.obj = NEW.obj AND d.ppid = NEW.ppid
      AND d.subj = NEW.subj AND d.ter = NEW.ter AND d.pur = NEW.pur
      AND NEW.t < d.lease)
BEGIN SELECT RAISE(ABORT, 'idris:exec'); END;

-- Provenance of objects (ADR-0015, I11): observed by the core — source, method,
-- build of the core, moment — beside the declared provenance as package bytes.
CREATE TABLE object_kind (
    id   INTEGER PRIMARY KEY,
    name TEXT NOT NULL UNIQUE
) STRICT;

INSERT INTO object_kind (id, name) VALUES
    (1, 'text_revision'),
    (2, 'facsimile_revision'),
    (3, 'anchor'),
    (4, 'entry');

CREATE TABLE provenance_method (
    id   INTEGER PRIMARY KEY,
    name TEXT NOT NULL UNIQUE
) STRICT;

INSERT INTO provenance_method (id, name) VALUES
    (1, 'package_import'),
    (2, 'acquisition');

-- Closed lists, as audit_event.
CREATE TRIGGER object_kind_closed BEFORE INSERT ON object_kind
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

CREATE TRIGGER provenance_method_closed BEFORE INSERT ON provenance_method
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

CREATE TRIGGER object_kind_no_update BEFORE UPDATE ON object_kind
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER object_kind_no_delete BEFORE DELETE ON object_kind
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER provenance_method_no_update BEFORE UPDATE ON provenance_method
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER provenance_method_no_delete BEFORE DELETE ON provenance_method
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TABLE provenance (
    seq          INTEGER PRIMARY KEY AUTOINCREMENT,
    obj          BLOB NOT NULL CHECK (length(obj) = 32),
    kind         INTEGER NOT NULL REFERENCES object_kind (id),
    method       INTEGER NOT NULL REFERENCES provenance_method (id),
    source       BLOB NOT NULL CHECK (length(source) = 32),
    core_version TEXT NOT NULL,
    t            INTEGER NOT NULL CHECK (t >= 0),
    declared     BLOB,
    UNIQUE (obj, method, source)
) STRICT;

CREATE TRIGGER provenance_once BEFORE INSERT ON provenance
WHEN EXISTS (SELECT 1 FROM provenance
             WHERE seq = NEW.seq
                OR (obj = NEW.obj AND method = NEW.method AND source = NEW.source))
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER provenance_no_update BEFORE UPDATE ON provenance
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER provenance_no_delete BEFORE DELETE ON provenance
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER provenance_time BEFORE INSERT ON provenance
WHEN NEW.t IS NOT (SELECT t FROM watermark)
BEGIN SELECT RAISE(ABORT, 'idris:audit-time'); END;
