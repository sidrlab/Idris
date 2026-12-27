// SPDX-License-Identifier: MPL-2.0
//! gate_a of A1-r5 Def. 10.4. Expected answers are written out from the
//! definitions of A1-r5; those of `examples` were computed by the accepted
//! Rocq model.

mod examples;
mod order;
#[allow(dead_code, reason = "shared with tests/admit_q")]
#[path = "../admit_q/phrase.rs"]
mod phrase;
mod policy;
mod release;
mod request;
mod snapshot;
#[allow(dead_code, reason = "shared with tests/admit_q")]
#[path = "../admit_q/world.rs"]
mod world;
