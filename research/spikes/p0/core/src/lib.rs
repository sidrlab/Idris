//! Spike P0 core: canonical encoding (A1-r5 §15), grapheme oracle, Passage,
//! the page frame and the text-layer comparison of criterion 2, the samples
//! of the interactive mode.
//! Isolated research code; P1 does not inherit it.

pub mod bidi;
pub mod codec;
pub mod frame;
pub mod graphemes;
pub mod passage;
pub mod qblocks;
pub mod revisions;
pub mod textlayer;
pub mod vectors;
