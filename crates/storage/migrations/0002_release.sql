-- SPDX-License-Identifier: MPL-2.0
-- Schema 2 of the core database: the release keys and the event `release` of
-- AuditLog (docs/specs/signer.md, ADR-0015).

-- Public keys of the release (Ed25519, RFC 8032) by key_id. The current key is
-- the last one; the seed is never here.
CREATE TABLE release_key (
    seq    INTEGER PRIMARY KEY AUTOINCREMENT,
    key_id BLOB NOT NULL UNIQUE CHECK (length(key_id) = 32),
    public BLOB NOT NULL CHECK (length(public) = 32),
    t      INTEGER NOT NULL CHECK (t >= 0)
) STRICT;

CREATE TRIGGER release_key_once BEFORE INSERT ON release_key
WHEN EXISTS (SELECT 1 FROM release_key WHERE seq = NEW.seq OR key_id = NEW.key_id)
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER release_key_no_update BEFORE UPDATE ON release_key
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER release_key_no_delete BEFORE DELETE ON release_key
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER release_key_time BEFORE INSERT ON release_key
WHEN NEW.t IS NOT (SELECT t FROM watermark)
BEGIN SELECT RAISE(ABORT, 'idris:audit-time'); END;

-- The fields of a release. `reason` is the number of Reason (A1-r5 Def. 9.2) if
-- the whole unit is withheld.
ALTER TABLE audit_log ADD COLUMN rqid BLOB CHECK (length(rqid) = 32);
ALTER TABLE audit_log ADD COLUMN key_id BLOB CHECK (length(key_id) = 32);
ALTER TABLE audit_log ADD COLUMN reason INTEGER CHECK (reason BETWEEN 0 AND 5);

DROP TRIGGER audit_event_closed;

INSERT INTO audit_event (id, name) VALUES (4, 'release');

CREATE TRIGGER audit_event_closed BEFORE INSERT ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

-- No digest of the unit: it says what was read, and at the signature there is no
-- decision of the PEP to refer to (PEP-3, DECISION §78).
CREATE TRIGGER audit_release_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 4 AND NOT (
    NEW.ppid IS NOT NULL AND NEW.rqid IS NOT NULL AND NEW.key_id IS NOT NULL
    AND NEW.op IS NULL AND NEW.outcome IS NULL
    AND NEW.subj IS NULL AND NEW.ter IS NULL AND NEW.pur IS NULL AND NEW.obj IS NULL
    AND NEW.unit IS NULL AND NEW.off IS NULL AND NEW.len IS NULL AND NEW.page IS NULL
    AND NEW.decision IS NULL AND NEW.lease IS NULL)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- The shapes of the events 1 to 3 do not know these columns.
CREATE TRIGGER audit_release_fields BEFORE INSERT ON audit_log
WHEN NEW.event <> 4
  AND (NEW.rqid IS NOT NULL OR NEW.key_id IS NOT NULL OR NEW.reason IS NOT NULL)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- A release is signed by the current key.
CREATE TRIGGER audit_log_key_id BEFORE INSERT ON audit_log
WHEN NEW.key_id IS NOT NULL
  AND NEW.key_id IS NOT (SELECT key_id FROM release_key ORDER BY seq DESC LIMIT 1)
BEGIN SELECT RAISE(ABORT, 'idris:release-key'); END;
