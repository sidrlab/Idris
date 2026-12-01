# W0 experimental mechanization — iteration 7

Owner authorized beginning W0 in project chat 2026-12-01. W0 only: no P1, E0b or modifications to frozen statements. Normative source A1-r4 at 8bb45d626aac07efe014a749483e55f020ecd716; PROOF_PLAN §6 at 451d44724e5af789ed3479c2a123aec78a1ac4c7.

## Toolchain and evidence

Bootstrap run [46552255459](https://github.com/sidrlab/Idris/actions/runs/46552255459) passed: Rocq 9.1.1, stdlib 9.0.0, OCaml 4.14.2. W0 workflow pins the observed Docker digest and checks the frozen file blob before compiling. Initial W0 run [46553819928](https://github.com/sidrlab/Idris/actions/runs/46553819928) failed at GenericRefl.v:29 (uninferred Forall_forall placeholder). The proof was changed to explicit arguments. Run [46554331300](https://github.com/sidrlab/Idris/actions/runs/46554331300) subsequently reached TextRefl.v:71 (duplicate binder l); thus the earlier GenericRefl and first text proofs compiled on that revision. The binder has been corrected. Neither result substitutes for the complete audit on the current revision. Run 46554581598 stopped in the newly added positional bridge (uninferred Prop placeholder in change); replaced with explicit formula. Independent Generic/Text audit modules added so their assumption results remain observable even if a later module fails.

| Goal | Source | Candidate artifact | Status |
|---|---|---|---|
| LG.1 | §1.4, §13 list | GenericRefl.LG_1 | candidate |
| LG.2 | same | GenericRefl.LG_2 | candidate |
| L2.2 | §2 | TextRefl.L2_2 | candidate |
| L3.1 | §3.6 | ManifestRefl.L3_1 | candidate |
| L3.2 | §3.6 | ManifestRefl.L3_2 | candidate |
| L3.4 | §3.7 | ManifestRefl.L3_4 | candidate |
| L3.5 | §3.4 | ManifestRefl.L3_5 | candidate |

## Decisions and outstanding review

- Phantom-tagged natural identifiers; width checks are separate, not subtype restrictions. Schema hash length is explicit rather than fixed to the SHA-256 candidate.
- Option indices avoid invented defaults. Adjacent StrictlySorted and list Forall validity have candidate positional correspondence proofs. L3.2 includes empty intervals without adding endpoint restrictions.
- Finite K4 comparison enumerates the first window's half-open interval; K7(c) enumerates the closed interval and checks membership of the second. Reflection bridges these enumerations to the frozen quantifiers.
- Bounded-width algorithm consumes at most w binary digits with div2, avoiding construction of 2^w; the mathematical bound remains unchanged.
- Natural, tagged ID and lexicographic comparison instances and synthetic positive/conflict examples are candidates.
- The remaining non-W0 types are deferred; review full §2 field widths, boundaries, lexicographic ordering and exact correspondence of each theorem before acceptance. The future W1/W2 types and L10.3 remain outside this iteration. Review whether generic helper count/compress interfaces fully support later uses.

No W0 goal is claimed machine-verified as a completed goal yet. Full build, individual assumptions, kernel check, example execution and independent semantic review remain required. W1 not started.

Run 46554728490 collected independent errors: invalid intro syntax, an identifier removed by substitution, unnamed induction hypothesis, and an extra bullet after automation. Corrections made; a subsequent malformed CI YAML was also repaired. Full success still pending.
