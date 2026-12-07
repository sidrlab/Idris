//! Criterion 2, seam (б): the binary IPC response of a rendered page is a
//! 20-byte header (u32 little-endian: width, height, page load, render and
//! copy times in µs) followed by the RGBA rows. The expected bytes are a
//! hand-written literal; ui/test/frame.test.ts decodes the same literal.

use spike_core::frame::{FrameHeader, HEADER_LEN, with_pixels};

// 2×1 px: two RGBA pixels.
const PIXELS: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
const FRAME: [u8; 28] = [
    0x02, 0x00, 0x00, 0x00, // width 2
    0x01, 0x00, 0x00, 0x00, // height 1
    0x04, 0x03, 0x02, 0x01, // page load 0x01020304 µs
    0x2C, 0x01, 0x00, 0x00, // render 300 µs
    0x70, 0x11, 0x01, 0x00, // copy 70000 µs
    1, 2, 3, 4, 5, 6, 7, 8,
];

#[test]
fn header_then_rgba_rows() {
    let mut frame = with_pixels(&PIXELS);
    let h = FrameHeader {
        width: 2,
        height: 1,
        page_us: 0x0102_0304,
        render_us: 300,
        copy_us: 70_000,
    };
    h.write(&mut frame).unwrap();
    assert_eq!(HEADER_LEN, 20);
    assert_eq!(frame, FRAME);
}

#[test]
fn pixel_count_must_match_the_size() {
    let mut frame = with_pixels(&PIXELS);
    let h = FrameHeader {
        width: 3,
        height: 1,
        page_us: 0,
        render_us: 0,
        copy_us: 0,
    };
    assert!(h.write(&mut frame).is_err());
}
