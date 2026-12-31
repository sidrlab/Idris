-- SPDX-License-Identifier: MPL-2.0
-- Schema 4 of the core database: the Entries and the requests of quotes
-- (docs/specs/quote-path.md, ADR-0015).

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
