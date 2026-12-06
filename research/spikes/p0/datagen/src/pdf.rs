//! Minimal PDF writer for scanned pages: one image XObject per page, drawn over
//! the whole page. Streams page by page; the page tree and xref come last.

use std::io::{self, Write};

pub enum Codec {
    /// DCTDecode; 1 or 3 components.
    Jpeg { components: u8 },
    /// JPXDecode; the JP2 header carries the colour space.
    Jpx,
    /// JBIG2Decode; embedded stream, optionally with shared globals (object 3).
    Jbig2,
}

pub struct ImageWriter<W: Write> {
    out: W,
    at: u64,
    offsets: Vec<u64>, // by object number - 1
    pages: Vec<usize>,
    has_globals: bool,
}

impl<W: Write> ImageWriter<W> {
    /// Objects: 1 catalog, 2 page tree, 3 JBIG2 globals or null, then three
    /// per page: page, content, image.
    pub fn new(mut out: W, jbig2_globals: Option<&[u8]>) -> io::Result<Self> {
        let head = b"%PDF-1.7\n%\xE2\xE3\xCF\xD3\n";
        out.write_all(head)?;
        let mut w = ImageWriter {
            out,
            at: head.len() as u64,
            offsets: vec![0; 3],
            pages: Vec::new(),
            has_globals: jbig2_globals.is_some(),
        };
        match jbig2_globals {
            Some(g) => w.stream(3, "", g)?,
            None => w.object(3, "null")?,
        }
        Ok(w)
    }

    fn put(&mut self, b: &[u8]) -> io::Result<()> {
        self.out.write_all(b)?;
        self.at += b.len() as u64;
        Ok(())
    }

    fn begin(&mut self, n: usize) -> io::Result<()> {
        if self.offsets.len() < n {
            self.offsets.resize(n, 0);
        }
        self.offsets[n - 1] = self.at;
        self.put(format!("{n} 0 obj\n").as_bytes())
    }

    fn object(&mut self, n: usize, body: &str) -> io::Result<()> {
        self.begin(n)?;
        self.put(format!("{body}\nendobj\n").as_bytes())
    }

    fn stream(&mut self, n: usize, dict: &str, data: &[u8]) -> io::Result<()> {
        self.begin(n)?;
        self.put(format!("<< /Length {} {dict} >>\nstream\n", data.len()).as_bytes())?;
        self.put(data)?;
        self.put(b"\nendstream\nendobj\n")
    }

    /// One page of `width`×`height` pixels at `dpi`.
    pub fn page(
        &mut self,
        codec: &Codec,
        width: u32,
        height: u32,
        dpi: u32,
        data: &[u8],
    ) -> io::Result<()> {
        let n = 4 + 3 * self.pages.len();
        let (wpt, hpt) = (
            width as f64 * 72.0 / dpi as f64,
            height as f64 * 72.0 / dpi as f64,
        );
        let filter = match codec {
            Codec::Jpeg { components } => format!(
                "/Filter /DCTDecode /ColorSpace /{} /BitsPerComponent 8",
                if *components == 1 {
                    "DeviceGray"
                } else {
                    "DeviceRGB"
                }
            ),
            Codec::Jpx => "/Filter /JPXDecode".to_string(),
            Codec::Jbig2 => format!(
                "/Filter /JBIG2Decode /ColorSpace /DeviceGray /BitsPerComponent 1{}",
                if self.has_globals {
                    " /DecodeParms << /JBIG2Globals 3 0 R >>"
                } else {
                    ""
                }
            ),
        };
        let image =
            format!("/Type /XObject /Subtype /Image /Width {width} /Height {height} {filter}");
        self.stream(n + 2, &image, data)?;
        let content = format!("q {wpt:.4} 0 0 {hpt:.4} 0 0 cm /Im0 Do Q");
        self.stream(n + 1, "", content.as_bytes())?;
        self.object(
            n,
            &format!(
                "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {wpt:.4} {hpt:.4}] \
                 /Resources << /XObject << /Im0 {} 0 R >> >> /Contents {} 0 R >>",
                n + 2,
                n + 1
            ),
        )?;
        self.pages.push(n);
        Ok(())
    }

    pub fn finish(mut self) -> io::Result<W> {
        let kids: Vec<String> = self.pages.iter().map(|n| format!("{n} 0 R")).collect();
        let tree = format!(
            "<< /Type /Pages /Count {} /Kids [{}] >>",
            self.pages.len(),
            kids.join(" ")
        );
        self.object(2, &tree)?;
        self.object(1, "<< /Type /Catalog /Pages 2 0 R >>")?;
        let xref = self.at;
        let mut t = format!("xref\n0 {}\n0000000000 65535 f \n", self.offsets.len() + 1);
        for off in &self.offsets {
            t.push_str(&format!("{off:010} 00000 n \n"));
        }
        t.push_str(&format!(
            "trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n",
            self.offsets.len() + 1
        ));
        self.put(t.as_bytes())?;
        Ok(self.out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
        hay.windows(needle.len()).rposition(|w| w == needle)
    }

    /// Every xref entry points at "N 0 obj" of its own number (byte offsets:
    /// the header holds binary bytes, so no lossy text conversion).
    #[test]
    fn xref_offsets_point_at_their_objects() {
        let mut w = ImageWriter::new(Vec::new(), Some(b"globals")).unwrap();
        w.page(&Codec::Jbig2, 10, 20, 300, b"page0").unwrap();
        w.page(&Codec::Jpeg { components: 3 }, 10, 20, 300, b"page1")
            .unwrap();
        let pdf = w.finish().unwrap();
        let xref = find(&pdf, b"\nxref\n").unwrap() + 1;
        let tail = std::str::from_utf8(&pdf[xref..]).unwrap();
        let entries: Vec<&str> = tail
            .lines()
            .skip(3)
            .take_while(|l| l.ends_with(" n "))
            .collect();
        assert_eq!(entries.len(), 3 + 2 * 3);
        for (k, e) in entries.iter().enumerate() {
            let off: usize = e[..10].parse().unwrap();
            let want = format!("{} 0 obj\n", k + 1);
            assert!(pdf[off..].starts_with(want.as_bytes()), "object {}", k + 1);
        }
        assert!(find(&pdf, b"/Count 2 /Kids [4 0 R 7 0 R]").is_some());
        let startxref: usize = tail.lines().rev().nth(1).unwrap().parse().unwrap();
        assert_eq!(startxref, xref);
    }
}
