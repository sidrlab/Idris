# W3 — MACHINE PASS; independent semantic acceptance OPEN

Дата: 2026-12-02. Статус разработчика, не независимая приёмка.

## Baselines

- Accepted base: `01e179825912ef14ee047519d26e9f121e1c835e` (formal/a2-w2-accepted, PR #18).
- Machine-tested candidate: `faee67508a2b9314355856e2fe51967cf0320bf8` (formal/a2-e0a-w3).
- Frozen A1-r5: `474ea4e340b28c14b8a61ce51185461ad15be751`, blob `ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5`. DECISION §10.1–10.2 apply.
- Frozen A1-r4 blob: `f549e4266778ed9e96235ba97fa9ad2c38f915f8`.
- Seven new Rocq modules; accepted _CoqProject prefix unchanged. No accepted W0–W2 proof/review or frozen document changed.

## Final machine evidence

CI 46772617174, job 143089783846, attempt 1, source `faee67508a2b9314355856e2fe51967cf0320bf8`, completed SUCCESS; [run](https://github.com/sidrlab/Idris/actions/runs/46772617174).
A second successful execution, CI 46772450244, tested source commit 7717344c83832f117128742b42a01f2e56efd9e0. The final candidate above includes its documentation checkpoint.

| Criterion | Result |
|---|---|
| Clean compilation, pinned Rocq 9.1.1 / OCaml 4.14.2 | PASS |
| Frozen documents and accepted proof/review blobs | PASS (18 W0, 31 W1, 49 W2; 69 at accepted base + 2 frozen documents) |
| Actual transitive dependency guard | PASS |
| Core assumptions and kernel check | 7/7 closed, PASS |
| Full W3 Print Assumptions | 78/78 closed |
| Full pristine rocq check | PASS |
| IndependentW1R5, IndependentW2, RunAnchor, FinalCases | PASS |
| Local targeted mutation checks | 13/13 rejected at designated proof/example (11 distinct mutations) |
| Coordinated compress mutation | Recompiled W3 bridge and legacy checks; 2/2 independent anchors rejected |
| Final reproduction marker | W3 MACHINE PASS |

The core claims are L11.2-Q without WF_K, L11.2-T with exactly NoDup, universal T4, N-U/N-Q/N-X/N-T. The 78 statements include helper lemmas and examples; they are not 78 new normative theorems. See [theorem register](../reviews/w3/THEOREM_REGISTER.tsv), [obligations](../reviews/w3/W3_OBLIGATIONS.md), [semantic correspondence](../reviews/w3/SEMANTIC_CORRESPONDENCE.md), [findings](../reviews/w3/W3_FINDINGS.md), [verification log](../reviews/w3/W3_VERIFICATION.log), [reproduction](../reviews/w3/reproduce.sh).

## Remaining acceptance gate

The machine-pass evidence is from actual remote CI, not a local Rocq installation. Final documentation updates do not change the tested sources or workflow. Independent semantic review must establish exact frozen-formula correspondence, evaluate shared specification primitives and test adequacy, and distinguish T4 safety from completeness/non-vacuity. N-GR is conditional on FV-A4/A5/A17; T4c, NV, E0b and later work remain outside scope. Developer's machine pass is not owner acceptance. PR may be opened for independent review; no merge or W4 without owner authorization.
