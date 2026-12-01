# W3 — findings and limitations

| ID | Status | Finding / required resolution |
|---|---|---|
| W3-B01 | BLOCKED | No local Rocq 9.1.1 or usable direct GitHub network; exact source CI observed in_progress. Obtain actual complete logs, fix any compile failures, rerun clean reproduction. |
| W3-B02 | OPEN | Proof scripts and 75 assumption requests authored; correctness of tactics, elaboration, all proof terms and exact audit results not yet confirmed. No MACHINE PASS claim. |
| W3-B03 | OPEN | Full final semantic correspondence audit remains required; this session focused on frozen §11, §13.2, accepted bridge signatures, gate implementation, relevant spec modules and owner errata. It did not exhaustively rereview the entire frozen document or every proof body in W0–W2. Previously accepted blobs were preserved and verified, not reaccepted. |
| W3-B04 | OPEN | Mutation and independent regression harness scripted; no measured mutation outcome yet. In particular shared compress defect must be checked using independent anchors, not just T4. |
| W3-R01 | STATIC PASS | Direct and transitive source imports for AdmissibleA match the whitelist; actual dependency graph execution pending. |
| W3-R02 | STATIC PASS | 71 protected blobs match accepted base; both frozen texts and independent W2 materials preserved. |
| W3-R03 | DESIGN | New W3 file decomposition and proof-layer GateAt are implementation choices; GateAt is never imported by AdmissibleA. _CoqProject only appended, new CI isolated to W3 branch. |
| W3-R04 | OPEN | No new frozen contradiction established in this targeted audit. This is not evidence of global consistency; if proof failure exposes one, record a counterexample rather than weaken formulas. |

The intended semantic scope is safety of a successful output; no statement of completeness, exact diagnostic codes, or non-vacuity is inferred. No changes to W0–W2 or frozen, no merge, no W4–W8/E0b/P1/refinement. No completed PR is opened before the requested completion gate.

## Observed CI defect W3-B05
CI 46769006094 on ce73bf5ba7d0655f77c83dd201ad72dace0de44f compiled the independent semantic and uniqueness modules, then failed at GateASound.v:45 (page_claim_sound). The destruct of fallback pr rewrote the goal to true=true; exact F had the original fallback pr=true type. Proof-only correction in cdb80b66f88c8325fbbca5ebaca433a1f70b02e0; corrected CI 46769440369 pending. This is a real Rocq tactic/elaboration failure, not a counterexample to the frozen theorem. Do not mark resolved until the correction passes CI. Actual rocq dep guard passed in that run. W3-B01/B02/B04 remain open for the comprehensive check.

## Observed CI defect W3-B06
CI 46769440369 on cdb80b66f88c8325fbbca5ebaca433a1f70b02e0 reached GateASound.v:86 after passing the previous line 45 and compiling both declarative and uniqueness modules. Error: Unable to find an instance for the variable x. Explicit implication application replaces apply-in, then specializes HS, in be223e9e166fcc26d33bd5febfbc16e26be81b85. The fix is unverified. No frozen theorem weakening, no normative contradiction established. W3 remains BLOCKED.
