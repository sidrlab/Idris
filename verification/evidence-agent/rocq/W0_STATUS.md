# W0 — ACCEPTED by owner (2026-12-01)

Owner authorized W0 in the project chat on 2026-12-01. W0 only: no P1, E0b, W1, merge or modification of frozen statements. Normative source: A1-r4 at `8bb45d626aac07efe014a749483e55f020ecd716`; PROOF_PLAN §6 at `451d44724e5af789ed3479c2a123aec78a1ac4c7`.

## Remediation of independent review (2026-12-01)

- Verified proof revision: `7550847ab4341efd8b2a69c15acb567bc766a079`.
- [Successful full PR build 46566964030](https://github.com/sidrlab/Idris/actions/runs/46566964030): all 18 modules compile, frozen blob check passes, final Audit.v has 20 closed-context outputs, 32 outputs including repeated early audits, and `rocq check` reports `Modules were successfully checked`.
- W0-S1-02: `GenericRefl.LG_2` now uses only an arbitrary relation, irreflexivity and transitivity. `LG_1` retains the computational order contract. `RegressionW0.LG2_without_comparator` checks the generalized signature.
- W0-S1-01: `Types.Byte` intrinsically enforces `byte_nat < 256`; `Bytes = list Byte`. `ByteAlg` implements checked conversion without truncation; `ByteRefl` proves bounds, existence iff the raw list is valid, round-trip, representation equivalence, and injectivity. Equality of boolean certificates is constructive via decidable equality; the audit is closed.
- `RegressionW0.v` contains six positive/negative proof examples and two expected type-check failures (out-of-range byte and raw integer list). These are newly implemented regression tests, not the reviewer's temporary 22 examples.
- No changes to frozen A1-r4 or the manifest/text proof semantics. At the time of remediation, a targeted independent re-review remained required. See the acceptance record below.

## Historical verified revision and reproducibility

- Proof revision: `62632d96a123dd61a439c3dbb10313505d5257cb`.
- [Successful build 46561315599](https://github.com/sidrlab/Idris/actions/runs/46561315599), 2026-12-01.
- Rocq 9.1.1, stdlib 9.0.0, OCaml 4.14.2. Docker image pinned by digest in workflow.
- Frozen specification blob `f549e4266778ed9e96235ba97fa9ad2c38f915f8` verified before compilation.
- All 15 listed modules compiled; ExamplesW0 compiled (seven synthetic examples).
- Final Audit.v: 13 outputs of `Closed under the global context`; 7 target results plus 6 auxiliary results. 25 such outputs overall, including repeated early audits.
- `rocq check -Q . Idris Idris.Audit`: `Modules were successfully checked`.
- Workflow rejects forbidden source declarations/imports and checks assumption counts. No claim about the correctness of the intended mathematical specification follows merely from these checks.

| Goal | Frozen source | Artifact | Machine result |
|---|---|---|---|
| LG.1 | §1.4, §13 list | GenericRefl.LG_1 | PASS |
| LG.2 | same | GenericRefl.LG_2 | PASS |
| L2.2 | §2 | TextRefl.L2_2 | PASS |
| L3.1 | §3.6 | ManifestRefl.L3_1 | PASS |
| L3.2 | §3.6 | ManifestRefl.L3_2 | PASS |
| L3.4 | §3.7 | ManifestRefl.L3_4 | PASS |
| L3.5 | §3.4 | ManifestRefl.L3_5 | PASS |

## Development history and limitations

Earlier failures remain visible in Git history and Actions logs. Key failures: implicit argument inference; proof-script binder and bullet mistakes; malformed workflow YAML; unary power normalization stack overflow during K8 reflection; universal witness instantiation in K4 and K7; excessive automatic splitting in K8. Corrections did not alter the frozen file. The final run also emitted a non-blocking checkout action Node.js deprecation warning.

## Representation decisions and independent acceptance

- Phantom-tagged natural identifiers; width checks separate from carrier types; explicit schema hash width.
- Option indices; adjacent StrictlySorted and list Forall validity have positional correspondence proofs. Empty intervals included in L3.2.
- Finite K4 enumeration over half-open intervals; K7(c) over closed intervals. Width check uses repeated div2, with proof of equivalence to the power bound.
- Constructive natural, tagged-ID and lexicographic order instances.
- Later-stage types deferred. Independent reviewer must check exact correspondence of each theorem, every K1–K8 clause and field width, oracle/coordinate conventions, representation adequacy, module dependency boundaries, and generic helper interfaces. Any discrepancy must be corrected without silently changing the frozen specification.

**Historical machine verification PASS at the revision above.** Independent review [PR #10](https://github.com/sidrlab/Idris/pull/10) blocks semantic acceptance on W0-S1-01 (byte carrier) and W0-S1-02 (LG.2 comparator). Remediation candidate generalizes LG.2 to a relation with irreflexivity and transitivity and uses an intrinsic Byte carrier with a checked bijection to valid natural lists. LG.1 retains its computational order interface. New regression tests and seven additional final audit requests are added. The new full build passed as recorded above; this paragraph is historical. The subsequent re-review and owner decision are recorded below.

## Final acceptance and W1 handoff — 2026-12-01

Owner explicitly approved W0 in the Idris project chat ("Утверждаю"). Accepted proof revision: `7550847ab4341efd8b2a69c15acb567bc766a079`. Frozen A1-r4 remains `8bb45d626aac07efe014a749483e55f020ecd716`, blob `f549e4266778ed9e96235ba97fa9ad2c38f915f8`.

- Independent reacceptance: [PR #11 — PASS](https://github.com/sidrlab/Idris/pull/11), [report at exact review SHA](https://github.com/sidrlab/Idris/blob/d75a96e84d922f1f05dada8e5cc6f4c5ed559350/W0_REACCEPTANCE.md); W0-S1-01 and W0-S1-02 CLOSED.
- [Independent 22 examples](https://github.com/sidrlab/Idris/blob/d75a96e84d922f1f05dada8e5cc6f4c5ed559350/research/reviews/w0/IndependentExamples.v), retained on the review branch; reviewer reports successful local compilation and kernel check. The architect verified the report and CI but did not independently rerun these examples locally.
- [CI 46566964030](https://github.com/sidrlab/Idris/actions/runs/46566964030): 18 modules, 7 target theorems, 20 final closed-context outputs (32 including repeated audits), successful kernel check.
- [Architect confirmation](https://github.com/sidrlab/Idris/pull/11#issuecomment-7299715839).

W0 is closed. Proceed to W1 under PROOF_PLAN §6.1–6.2, preserving accepted W0 and frozen specification. Start the W1 session from this decision record; no W1 code is included here. Review artifacts are linked by immutable revision; no merge, P1, E0b or product release is authorized by this acceptance.
