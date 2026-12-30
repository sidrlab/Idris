-- SPDX-License-Identifier: MPL-2.0
-- Schema 3 of the core database: what a book package brings and the event
-- `cleanup` of AuditLog (docs/specs/book-package.md, ADR-0015). The tables have no
-- rowid, so REPLACE cannot delete a row of another key past the triggers.

-- The manifests of the packages as they came, by the digest of the package: the
-- declared provenance and the record of rights.
CREATE TABLE package_manifest (
    digest BLOB PRIMARY KEY CHECK (length(digest) = 32),
    body   BLOB NOT NULL
) STRICT, WITHOUT ROWID;

CREATE TRIGGER package_manifest_once BEFORE INSERT ON package_manifest
WHEN EXISTS (SELECT 1 FROM package_manifest WHERE digest = NEW.digest)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER package_manifest_no_update BEFORE UPDATE ON package_manifest
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER package_manifest_no_delete BEFORE DELETE ON package_manifest
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

-- Anchors, canonical bytes by their address (S2). `rev`, `fac` and `st` repeat the
-- bytes; the status can only be verified, number 0 of A1-r5 Def. 3.3. An Anchor has no
-- text of the source and outlives it.
CREATE TABLE anchor (
    aid  BLOB PRIMARY KEY CHECK (length(aid) = 32),
    rev  BLOB NOT NULL CHECK (length(rev) = 32),
    fac  BLOB NOT NULL CHECK (length(fac) = 32),
    st   INTEGER NOT NULL CHECK (st = 0),
    body BLOB NOT NULL
) STRICT, WITHOUT ROWID;

CREATE INDEX anchor_rev ON anchor (rev);

CREATE TRIGGER anchor_once BEFORE INSERT ON anchor
WHEN EXISTS (SELECT 1 FROM anchor WHERE aid = NEW.aid)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER anchor_no_update BEFORE UPDATE ON anchor
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER anchor_no_delete BEFORE DELETE ON anchor
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

-- The content of the source: the only records that are ever deleted, and only by the
-- cleanup. A text is written before its PDF, so the reference is checked at COMMIT.
CREATE TABLE facsimile_revision (
    fac  BLOB PRIMARY KEY CHECK (length(fac) = 32),
    body BLOB NOT NULL
) STRICT, WITHOUT ROWID;

-- `body` is UTF-8; `obj` is the PDF that the text was taken from.
CREATE TABLE text_revision (
    rev  BLOB PRIMARY KEY CHECK (length(rev) = 32),
    obj  BLOB NOT NULL REFERENCES facsimile_revision (fac) DEFERRABLE INITIALLY DEFERRED,
    body BLOB NOT NULL
) STRICT, WITHOUT ROWID;

CREATE TRIGGER facsimile_revision_once BEFORE INSERT ON facsimile_revision
WHEN EXISTS (SELECT 1 FROM facsimile_revision WHERE fac = NEW.fac)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER facsimile_revision_no_update BEFORE UPDATE ON facsimile_revision
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER text_revision_once BEFORE INSERT ON text_revision
WHEN EXISTS (SELECT 1 FROM text_revision WHERE rev = NEW.rev)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER text_revision_no_update BEFORE UPDATE ON text_revision
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

DROP TRIGGER audit_event_closed;

INSERT INTO audit_event (id, name) VALUES (5, 'cleanup');

CREATE TRIGGER audit_event_closed BEFORE INSERT ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

-- Why a text is deleted: any outcome but Allow, number 0. It is no decision of the PEP:
-- a policy that has ended is a ground too, so there is no lease. audit_release_fields
-- keeps rqid, key_id and reason out.
CREATE TRIGGER audit_cleanup_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 5 AND NOT (
    NEW.obj IS NOT NULL AND NEW.outcome IS NOT NULL AND NEW.outcome <> 0
    AND NEW.ppid IS NOT NULL
    AND NEW.subj IS NOT NULL AND NEW.ter IS NOT NULL AND NEW.pur IS NOT NULL
    AND NEW.op IS NULL AND NEW.unit IS NULL AND NEW.off IS NULL AND NEW.len IS NULL
    AND NEW.page IS NULL AND NEW.decision IS NULL AND NEW.lease IS NULL)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- A text comes with the execution of storage, number 6 of Op, for this revision. A trigger
-- does not see the bounds of a transaction, but with the same moment and the same Cur the
-- answer of the policy is the same.
CREATE TRIGGER text_revision_allowed BEFORE INSERT ON text_revision
WHEN NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 3 AND op = 6 AND obj = NEW.rev
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

CREATE TRIGGER text_revision_cleaned BEFORE DELETE ON text_revision
WHEN NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 5 AND obj = OLD.rev
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

-- A PDF has no decision of its own: its right is that of its texts. It comes after a text
-- that refers to it and goes, in a cleanup, after the last one.
CREATE TRIGGER facsimile_revision_needed BEFORE INSERT ON facsimile_revision
WHEN NOT EXISTS (SELECT 1 FROM text_revision WHERE obj = NEW.fac)
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

CREATE TRIGGER facsimile_revision_cleaned BEFORE DELETE ON facsimile_revision
WHEN EXISTS (SELECT 1 FROM text_revision WHERE obj = OLD.fac)
  OR NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 5
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;
