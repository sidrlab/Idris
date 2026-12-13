// SPDX-License-Identifier: MPL-2.0
//! evidence-core: small deterministic functions of snapshot resolution, policy,
//! slice, admission and package check; no network, LLM or search
//! (ARCHITECTURE §3, contract docs/specs/evidence-agent.md). Of the Idris
//! crates it may depend only on `idris-core` and `idris-verifier`, and on no
//! external crate yet; tools/check-workspace.py enforces this.
//!
//! Empty in P1 #71: the workspace and its dependency rules only.
