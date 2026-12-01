# W3 — BLOCKED (partial machine result; correction awaiting verification)

Дата: 2026-12-02. Это статус разработчика, не независимая приемка.

- Base: `01e179825912ef14ee047519d26e9f121e1c835e`, formal/a2-w2-accepted, PR #18.
- Latest source candidate: `be223e9e166fcc26d33bd5febfbc16e26be81b85`, formal/a2-e0a-w3.
- Frozen r5: `474ea4e340b28c14b8a61ce51185461ad15be751`, blob `ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5`. DECISION §10.1–10.2 apply.
- 7 added Rocq modules: AdmissibleA, AdmissibleAUnique, GateASound, GateANegative, ExamplesW3, W3GateCases, AuditW3; the accepted _CoqProject prefix is unchanged (7 lines appended).
- 26 declarative definitions; 75 Print Assumptions requests. AdmissibleA and AdmissibleAUnique compiled on prior source SHA; the remainder is candidate proof scripts. No complete assumption audit.
- Static Git comparison: 71 protected blobs unchanged relative to base, including both freeze documents and all accepted .v and W2 review materials.
- Static local dependency closure: 14 modules including AdmissibleA; no prohibited imports or direct algorithm calls identified. Machine dependency guard passed in CI 46769006094; comprehensive final audit remains pending.
- [CI 46769006094](https://github.com/sidrlab/Idris/actions/runs/46769006094) on ce73bf5ba7d0655f77c83dd201ad72dace0de44f completed FAILURE. Rocq 9.1.1; source checks and machine dependency guard passed. AdmissibleA.v and AdmissibleAUnique.v compiled; GateASound.v stopped at page_claim_sound (line 45) because a destruct had reduced fallback pr = true to true = true. Corrected proof-only in cdb80b66f88c8325fbbca5ebaca433a1f70b02e0.
- [Corrected candidate CI 46769440369](https://github.com/sidrlab/Idris/actions/runs/46769440369) completed FAILURE; the prior line 45 issue was passed, AdmissibleA and AdmissibleAUnique compiled again, but GateASound.v:86 failed (Unable to find an instance for the variable x). Proof-only correction in be223e9e166fcc26d33bd5febfbc16e26be81b85 explicitly applies the reflection implication to S, then specializes HS. This correction is not machine-verified.
- Local Rocq and direct repository network access unavailable. No local compilation is claimed. No complete W3 assumption output, rocq check, mutation outcome or completed regression is claimed. The source and uniqueness modules compiled in the new remote run, not a historical W2 run.

Reproduction: [reproduce.sh](../reviews/w3/reproduce.sh), pinned CI workflow. Matrix: [SEMANTIC_CORRESPONDENCE](../reviews/w3/SEMANTIC_CORRESPONDENCE.md). [Obligations](../reviews/w3/W3_OBLIGATIONS.md), [dependency audit](../reviews/w3/DEPENDENCY_AUDIT.md), [actual observations](../reviews/w3/W3_VERIFICATION.log), [findings](../reviews/w3/W3_FINDINGS.md).

Next gate: retrieve the actual CI result for exact source SHA, correct any build/test errors in W3-only files, repeat clean machine checks and full semantic correspondence review. Do not merge or proceed to W4. Do not open a ready-for-review PR until the requested W3 machine criteria are actually met. No claim of acceptance, T4c, NV, E0b, Rust refinement, or product implementation.
