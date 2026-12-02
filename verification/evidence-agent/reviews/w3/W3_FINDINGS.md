# W3 — findings and limitations

| ID | Status | Finding / required resolution |
|---|---|---|
| W3-B01 | CLOSED (remote CI) | Local Rocq/direct network unavailable; complete remote CI 46772617174 succeeded. No local execution claimed. |
| W3-B02 | CLOSED (machine) | Full clean compilation, 78/78 assumptions and kernel check passed. |
| W3-B03 | OPEN | Full final semantic correspondence audit remains required; this session focused on frozen §11, §13.2, accepted bridge signatures, gate implementation, relevant spec modules and owner errata. It did not exhaustively rereview the entire frozen document or every proof body in W0–W2. Previously accepted blobs were preserved and verified, not reaccepted. |
| W3-B04 | CLOSED (machine) | 13 targeted checks and both independent shared-compress witnesses rejected; pristine independent regressions passed. |
| W3-R01 | MACHINE PASS | Actual transitive dependency guard passed in CI 46772617174. |
| W3-R02 | STATIC PASS | 71 protected blobs match accepted base; both frozen texts and independent W2 materials preserved. |
| W3-R03 | DESIGN | New W3 file decomposition and proof-layer GateAt are implementation choices; GateAt is never imported by AdmissibleA. _CoqProject only appended, new CI isolated to W3 branch. |
| W3-R04 | OPEN | No new frozen contradiction established in this targeted audit. This is not evidence of global consistency; if proof failure exposes one, record a counterexample rather than weaken formulas. |

The intended semantic scope is safety of a successful output; no statement of completeness, exact diagnostic codes, or non-vacuity is inferred. No changes to W0–W2 or frozen, no merge, no W4–W8/E0b/P1/refinement. The machine completion gate is now passed; PR for independent review is allowed, not merge. The historical entries below preserve earlier failed states.

## Observed CI defect W3-B05
CI 46769006094 on ce73bf5ba7d0655f77c83dd201ad72dace0de44f compiled the independent semantic and uniqueness modules, then failed at GateASound.v:45 (page_claim_sound). The destruct of fallback pr rewrote the goal to true=true; exact F had the original fallback pr=true type. Proof-only correction in cdb80b66f88c8325fbbca5ebaca433a1f70b02e0; corrected CI 46769440369 pending. This is a real Rocq tactic/elaboration failure, not a counterexample to the frozen theorem. Do not mark resolved until the correction passes CI. Actual rocq dep guard passed in that run. W3-B01/B02/B04 remain open for the comprehensive check.

## Observed CI defect W3-B06
CI 46769440369 on cdb80b66f88c8325fbbca5ebaca433a1f70b02e0 reached GateASound.v:86 after passing the previous line 45 and compiling both declarative and uniqueness modules. Error: Unable to find an instance for the variable x. Explicit implication application replaces apply-in, then specializes HS, in be223e9e166fcc26d33bd5febfbc16e26be81b85. The fix is unverified. No frozen theorem weakening, no normative contradiction established. W3 remains BLOCKED.

## CP02
- W3-B05 and W3-B06 passed subsequent machine run. W3-B07: missing Scheme inference in finishT_no_Q; fixed at d6fde4c0ef61cb59d8d8eab7d6b1d5cdfb50a3b2, confirmed by CI 46771047837 compiling GateASound and GateANegative.
- W3-B08: independent example arithmetic failed at ExamplesW3.v:36, fixed with explicit coordinate inequalities at deefcd602f6ef3c8b0dbf8926eccf1f5265f22df; machine confirmation pending.
- W3-B09: enhanced reproduction script syntax error at f54a754; repaired at ee22a905; no normative code affected. W3-B10: mutation test dependency hazard (GateASound imports GateARefl); corrected by rebuilding latter against mutated GateA and again on restoration. Both changes require actual machine verification.
- W3-B02: core proof scripts now compiled (53 declarations); no full W3 assumption/kernel audit yet. W3-B01/B03/B04 remain open. No known frozen contradiction. Current source 7521b384955322ce965f2643cd3d600630760f49.

## CP03
W3-B08 CLOSED: all original W3 examples compiled and 75/75 assumptions closed in CI 46771458197; rocq check and independent regression passed. W3-B11: mutation diagnostic parser mistook prior warning location (ExamplesA.v:269) for proof error (285). Fixed at 7717344c83832f117128742b42a01f2e56efd9e0, requires actual rerun. First 3 local semantic mutants rejected at designated goals. Overall W3 remains BLOCKED solely on remaining machine/mutation and semantic completion criteria; no normative change.

## CP04 — closure of machine blockers
CI 46772617174, job 143089783846, attempt 1, source `faee67508a2b9314355856e2fe51967cf0320bf8`, completed SUCCESS; [run](https://github.com/sidrlab/Idris/actions/runs/46772617174).
W3-B01/B02/B04 closed on actual remote machine evidence. W3-B05–B11 closed: all corrected proof and harness locations passed full clean reproduction, including the previously misattributed mutation error. W3-B03 and W3-R04 remain open for independent semantic review. W3-R03 records design choices (module decomposition, GateAt, isolated CI), not normative changes. No global consistency, completeness, non-vacuity, or owner acceptance asserted.
