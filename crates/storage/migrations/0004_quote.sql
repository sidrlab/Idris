-- SPDX-License-Identifier: MPL-2.0
-- Schema 4 of the core database: the Entries, the requests of quotes and their saved units,
-- and the event `units_cleanup` of AuditLog (docs/specs/quote-path.md, ADR-0015).

-- Canonical bytes of an Entry by its address (S2). `rev`, `aoff` and `len` repeat the bytes;
-- a place has one Entry. It has the text of the source and goes with it.
CREATE TABLE entry (
    ev   BLOB PRIMARY KEY CHECK (length(ev) = 32),
    rev  BLOB NOT NULL REFERENCES text_revision (rev),
    aoff INTEGER NOT NULL CHECK (aoff >= 0),
    len  INTEGER NOT NULL CHECK (len >= 1),
    body BLOB NOT NULL,
    UNIQUE (rev, aoff, len)
) STRICT, WITHOUT ROWID;

-- Fields and not the bytes of ReqAPI and the skeleton: the codec builds them. `fb`: whether
-- the quote may come without its page. All the requests are of the current key.
CREATE TABLE quote_request (
    rqid BLOB PRIMARY KEY CHECK (length(rqid) = 32),
    rev  BLOB NOT NULL,
    aoff INTEGER NOT NULL,
    len  INTEGER NOT NULL,
    fb   INTEGER NOT NULL CHECK (fb IN (0, 1)),
    loc  BLOB NOT NULL CHECK (length(loc) = 8),
    UNIQUE (rev, aoff, len, fb, loc),
    FOREIGN KEY (rev, aoff, len) REFERENCES entry (rev, aoff, len)
) STRICT, WITHOUT ROWID;

-- By either key: REPLACE would delete a row that has only one of them in common.
CREATE TRIGGER entry_once BEFORE INSERT ON entry
WHEN EXISTS (
    SELECT 1 FROM entry
    WHERE ev = NEW.ev OR (rev = NEW.rev AND aoff = NEW.aoff AND len = NEW.len))
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER entry_no_update BEFORE UPDATE ON entry
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER quote_request_once BEFORE INSERT ON quote_request
WHEN EXISTS (
    SELECT 1 FROM quote_request
    WHERE rqid = NEW.rqid
       OR (rev = NEW.rev AND aoff = NEW.aoff AND len = NEW.len
           AND fb = NEW.fb AND loc = NEW.loc))
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

CREATE TRIGGER quote_request_no_update BEFORE UPDATE ON quote_request
BEGIN SELECT RAISE(ABORT, 'idris:append-only'); END;

-- An Entry comes with the execution of acquisition, number 5 of Op, for its place. As with a
-- text, the same moment and the same Cur stand for the same transaction.
CREATE TRIGGER entry_allowed BEFORE INSERT ON entry
WHEN NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 3 AND op = 5 AND obj = NEW.rev AND off = NEW.aoff AND len = NEW.len
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

CREATE TRIGGER entry_cleaned BEFORE DELETE ON entry
WHEN NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 5 AND obj = OLD.rev
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

-- A request goes with its text or when the key is replaced.
CREATE TRIGGER quote_request_cleaned BEFORE DELETE ON quote_request
WHEN NOT EXISTS (SELECT 1 FROM release_key WHERE t = (SELECT t FROM watermark))
 AND NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 5 AND obj = OLD.rev
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

-- The unit that answers a request: the object of SU with its address, the signature and the
-- object of its manifest M with its address, the `kid` in SU. Both objects have the text of
-- the source.
CREATE TABLE release_unit (
    rqid      BLOB PRIMARY KEY REFERENCES quote_request (rqid),
    unit      BLOB NOT NULL CHECK (length(unit) = 32),
    su        BLOB NOT NULL,
    signature BLOB NOT NULL CHECK (length(signature) = 64),
    kid       BLOB NOT NULL CHECK (length(kid) = 32),
    manifest  BLOB NOT NULL
) STRICT, WITHOUT ROWID;

DROP TRIGGER audit_event_closed;

INSERT INTO audit_event (id, name) VALUES (6, 'units_cleanup');

CREATE TRIGGER audit_event_closed BEFORE INSERT ON audit_event
BEGIN SELECT RAISE(ABORT, 'idris:closed-list'); END;

-- Why the units of a text are deleted without it: any outcome of cache but Allow. The shape
-- is that of the event `cleanup`.
CREATE TRIGGER audit_units_cleanup_shape BEFORE INSERT ON audit_log
WHEN NEW.event = 6 AND NOT (
    NEW.obj IS NOT NULL AND NEW.outcome IS NOT NULL AND NEW.outcome <> 0
    AND NEW.ppid IS NOT NULL
    AND NEW.subj IS NOT NULL AND NEW.ter IS NOT NULL AND NEW.pur IS NOT NULL
    AND NEW.op IS NULL AND NEW.unit IS NULL AND NEW.off IS NULL AND NEW.len IS NULL
    AND NEW.page IS NULL AND NEW.decision IS NULL AND NEW.lease IS NULL)
BEGIN SELECT RAISE(ABORT, 'idris:audit-shape'); END;

-- A unit comes with the execution of cache, number 13 of Op, for its address and the
-- revision of its request. The next release of the request changes the row.
CREATE TRIGGER release_unit_allowed BEFORE INSERT ON release_unit
WHEN NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 3 AND op = 13 AND unit = NEW.unit
      AND obj = (SELECT rev FROM quote_request WHERE rqid = NEW.rqid)
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

CREATE TRIGGER release_unit_replaced BEFORE UPDATE ON release_unit
WHEN NEW.rqid IS NOT OLD.rqid OR NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event = 3 AND op = 13 AND unit = NEW.unit
      AND obj = (SELECT rev FROM quote_request WHERE rqid = NEW.rqid)
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

-- A unit goes with its text, by the cleanup of the units alone or when the key is replaced.
CREATE TRIGGER release_unit_cleaned BEFORE DELETE ON release_unit
WHEN NOT EXISTS (SELECT 1 FROM release_key WHERE t = (SELECT t FROM watermark))
 AND NOT EXISTS (
    SELECT 1 FROM audit_log
    WHERE event IN (5, 6) AND obj = (SELECT rev FROM quote_request WHERE rqid = OLD.rqid)
      AND t = (SELECT t FROM watermark) AND ppid = (SELECT pid FROM current_policy))
BEGIN SELECT RAISE(ABORT, 'idris:content'); END;

-- The triggers of the content look for a record of the moment W. Every display adds records,
-- and without the index each of these triggers would read the whole log.
CREATE INDEX audit_log_t ON audit_log (t);
