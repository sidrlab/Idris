//! Criterion 2: the binary IPC response of a rendered page (no JSON). A
//! 20-byte header of u32 little-endian fields — width, height, page load,
//! render and copy times in µs — then the RGBA rows, top to bottom, without
//! padding. ui/src/frame.ts reads it.

pub const HEADER_LEN: usize = 20;

pub struct FrameHeader {
    pub width: u32,
    pub height: u32,
    /// FPDF_LoadPage.
    pub page_us: u32,
    /// FPDF_RenderPageBitmap with the bitmap allocation.
    pub render_us: u32,
    /// Copy of the PDFium bitmap into this frame.
    pub copy_us: u32,
}

/// A frame with a zero header followed by `rgba`; `FrameHeader::write` fills
/// the header once the copy time is known.
pub fn with_pixels(rgba: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(HEADER_LEN + rgba.len());
    f.resize(HEADER_LEN, 0);
    f.extend_from_slice(rgba);
    f
}

impl FrameHeader {
    /// Writes the header into `frame`, whose pixel part must hold exactly
    /// width × height RGBA pixels.
    pub fn write(&self, frame: &mut [u8]) -> Result<(), String> {
        let want = self.width as usize * self.height as usize * 4;
        let got = frame.len().saturating_sub(HEADER_LEN);
        if frame.len() < HEADER_LEN || got != want {
            return Err(format!(
                "frame {}×{} needs {want} pixel bytes, has {got}",
                self.width, self.height
            ));
        }
        let fields = [
            self.width,
            self.height,
            self.page_us,
            self.render_us,
            self.copy_us,
        ];
        for (i, v) in fields.iter().enumerate() {
            frame[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
        }
        Ok(())
    }
}
