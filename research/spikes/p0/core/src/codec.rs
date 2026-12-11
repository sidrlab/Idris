//! Canonical encoding of Entry and QuoteOut by A1-r5 §15.
//!
//! obj(Tag, v) := enc_bytes(DS_Tag) ‖ enc_u64(schema) ‖ enc(v); records are
//! their fields in schema order without names. Digests are 32 bytes (SHA-256,
//! the A1 §15 candidate), written without a length prefix.

/// Schema version used by the spike. Not a product schema.
pub const SCHEMA: u64 = 1;

pub type Digest = [u8; 32];

/// Entry without its `id` (A1-r5, Def. 3.2): `id` is the digest of this encoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub rev: Digest,
    pub rlen: Option<u64>,
    pub obj: Digest,
    pub base: u64,
    pub txt: String,
    pub cl: String,
    pub cr: String,
    pub att: Vec<u64>,
    pub orig: Digest,
}

/// QuoteOut (A1-r5, Def. 9.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quote {
    pub pid: u64,
    pub txt: String,
    pub ev: Digest,
    pub off: u64,
    pub len: u64,
    pub rev: Digest,
    pub obj: Digest,
    pub orig: Digest,
    pub aoff: u64,
    pub kid: Digest,
    pub ppid: Digest,
    pub page: PageSt,
    pub vu: u64,
}

/// PageSt; constructor bytes follow the declaration order of Def. 9.1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PageSt {
    NoClaim,
    Verified {
        fac: Digest,
        pages: Vec<u64>,
        anchors: Vec<Digest>,
    },
    TextOnly {
        fac: Digest,
    },
}

const DS_ENTRY: &str = "idris:e0:entry";
const DS_QUOTE: &str = "idris:e0:quote";

struct Enc(Vec<u8>);

impl Enc {
    fn obj(tag: &str) -> Self {
        let mut e = Enc(Vec::new());
        e.bytes(tag.as_bytes());
        e.u64(SCHEMA);
        e
    }
    fn u64(&mut self, n: u64) {
        self.0.extend_from_slice(&n.to_be_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.0.extend_from_slice(b);
    }
    fn text(&mut self, t: &str) {
        self.bytes(t.as_bytes());
    }
    fn digest(&mut self, d: &Digest) {
        self.0.extend_from_slice(d);
    }
    fn opt_u64(&mut self, v: Option<u64>) {
        match v {
            None => self.0.push(0),
            Some(n) => {
                self.0.push(1);
                self.u64(n);
            }
        }
    }
    fn list_digest(&mut self, xs: &[Digest]) {
        self.u64(xs.len() as u64);
        for x in xs {
            self.digest(x);
        }
    }
    fn list_u64(&mut self, xs: &[u64]) {
        self.u64(xs.len() as u64);
        for &x in xs {
            self.u64(x);
        }
    }
}

pub fn encode_entry(e: &Entry) -> Vec<u8> {
    let mut w = Enc::obj(DS_ENTRY);
    w.digest(&e.rev);
    w.opt_u64(e.rlen);
    w.digest(&e.obj);
    w.u64(e.base);
    w.text(&e.txt);
    w.text(&e.cl);
    w.text(&e.cr);
    w.list_u64(&e.att);
    w.digest(&e.orig);
    w.0
}

pub fn encode_quote(q: &Quote) -> Vec<u8> {
    let mut w = Enc::obj(DS_QUOTE);
    w.u64(q.pid);
    w.text(&q.txt);
    w.digest(&q.ev);
    w.u64(q.off);
    w.u64(q.len);
    w.digest(&q.rev);
    w.digest(&q.obj);
    w.digest(&q.orig);
    w.u64(q.aoff);
    w.digest(&q.kid);
    w.digest(&q.ppid);
    match &q.page {
        PageSt::NoClaim => w.0.push(0),
        PageSt::Verified {
            fac,
            pages,
            anchors,
        } => {
            w.0.push(1);
            w.digest(fac);
            w.list_u64(pages);
            w.list_digest(anchors);
        }
        PageSt::TextOnly { fac } => {
            w.0.push(2);
            w.digest(fac);
        }
    }
    w.u64(q.vu);
    w.0
}

/// Why bytes are not the canonical encoding of a value (A1-r5 §15, C2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// Input ends inside a field, or a length prefix exceeds the input.
    Truncated,
    /// Bytes remain after the value.
    Trailing,
    /// Wrong domain tag, or an unknown Option or constructor byte.
    Tag,
    /// Schema version other than [`SCHEMA`].
    Schema,
    /// Text is not UTF-8 by RFC 3629.
    Utf8,
}

struct Dec<'a>(&'a [u8]);

impl<'a> Dec<'a> {
    fn obj(b: &'a [u8], tag: &str) -> Result<Self, DecodeError> {
        let mut d = Dec(b);
        if d.bytes()? != tag.as_bytes() {
            return Err(DecodeError::Tag);
        }
        if d.u64()? != SCHEMA {
            return Err(DecodeError::Schema);
        }
        Ok(d)
    }
    fn take(&mut self, n: u64) -> Result<&'a [u8], DecodeError> {
        if n > self.0.len() as u64 {
            return Err(DecodeError::Truncated);
        }
        let (head, rest) = self.0.split_at(n as usize);
        self.0 = rest;
        Ok(head)
    }
    fn byte(&mut self) -> Result<u8, DecodeError> {
        Ok(self.take(1)?[0])
    }
    fn u64(&mut self) -> Result<u64, DecodeError> {
        Ok(u64::from_be_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn bytes(&mut self) -> Result<&'a [u8], DecodeError> {
        let n = self.u64()?;
        self.take(n)
    }
    fn text(&mut self) -> Result<String, DecodeError> {
        let b = self.bytes()?;
        std::str::from_utf8(b)
            .map(str::to_owned)
            .map_err(|_| DecodeError::Utf8)
    }
    fn digest(&mut self) -> Result<Digest, DecodeError> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn opt_u64(&mut self) -> Result<Option<u64>, DecodeError> {
        match self.byte()? {
            0 => Ok(None),
            1 => Ok(Some(self.u64()?)),
            _ => Err(DecodeError::Tag),
        }
    }
    /// Element count of a list whose elements take at least `min` bytes each;
    /// a count the remaining input cannot hold is rejected before allocating.
    fn count(&mut self, min: u64) -> Result<usize, DecodeError> {
        let n = self.u64()?;
        if n.checked_mul(min)
            .is_none_or(|need| need > self.0.len() as u64)
        {
            return Err(DecodeError::Truncated);
        }
        Ok(n as usize)
    }
    fn list_u64(&mut self) -> Result<Vec<u64>, DecodeError> {
        let n = self.count(8)?;
        (0..n).map(|_| self.u64()).collect()
    }
    fn list_digest(&mut self) -> Result<Vec<Digest>, DecodeError> {
        let n = self.count(32)?;
        (0..n).map(|_| self.digest()).collect()
    }
    fn end<T>(self, v: T) -> Result<T, DecodeError> {
        if self.0.is_empty() {
            Ok(v)
        } else {
            Err(DecodeError::Trailing)
        }
    }
}

pub fn decode_entry(b: &[u8]) -> Result<Entry, DecodeError> {
    let mut d = Dec::obj(b, DS_ENTRY)?;
    let e = Entry {
        rev: d.digest()?,
        rlen: d.opt_u64()?,
        obj: d.digest()?,
        base: d.u64()?,
        txt: d.text()?,
        cl: d.text()?,
        cr: d.text()?,
        att: d.list_u64()?,
        orig: d.digest()?,
    };
    d.end(e)
}

pub fn decode_quote(b: &[u8]) -> Result<Quote, DecodeError> {
    let mut d = Dec::obj(b, DS_QUOTE)?;
    let q = Quote {
        pid: d.u64()?,
        txt: d.text()?,
        ev: d.digest()?,
        off: d.u64()?,
        len: d.u64()?,
        rev: d.digest()?,
        obj: d.digest()?,
        orig: d.digest()?,
        aoff: d.u64()?,
        kid: d.digest()?,
        ppid: d.digest()?,
        page: match d.byte()? {
            0 => PageSt::NoClaim,
            1 => PageSt::Verified {
                fac: d.digest()?,
                pages: d.list_u64()?,
                anchors: d.list_digest()?,
            },
            2 => PageSt::TextOnly { fac: d.digest()? },
            _ => return Err(DecodeError::Tag),
        },
        vu: d.u64()?,
    };
    d.end(q)
}

/// Hash of A1 §15: SHA-256, the candidate the threat model has not yet replaced.
pub fn digest(b: &[u8]) -> Digest {
    use sha2::{Digest as _, Sha256};
    Sha256::digest(b).into()
}
