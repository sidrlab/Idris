# W0 experimental mechanization — iteration 1

Owner authorized beginning W0 in the project chat on 2026-12-01. Scope is W0 only, no P1, no E0b, no changes to the frozen statements. Normative source: A1-r4 at 8bb45d626aac07efe014a749483e55f020ecd716; plan §6 at 451d44724e5af789ed3479c2a123aec78a1ac4c7.

Toolchain smoke succeeded in run 46552255459: Rocq 9.1.1, stdlib 9.0.0. The observed image digest is pinned by the W0 workflow.

| Goal | Source | Candidate artifact | Status |
|---|---|---|---|
| LG.1 | §1.4, §13.5 list of lemmas | GenericRefl.LG_1 | written, CI pending; order instantiations pending |
| LG.2 | same | GenericRefl.LG_2 | written, CI pending |
| L2.2 | §2 | TextRefl.L2_2 | written, CI pending |
| L3.1 | §3.6 | ManifestRefl.L3_1 | written, CI pending |
| L3.2 | §3.6 | — | open |
| L3.4 | §3.7 | ManifestRefl.L3_4 | written, CI pending |
| L3.5 | §3.4 | — | open, requires ManifestAlg and reflection of K1–K8 |

Representation decisions: phantom-tagged natural identifiers (not bounded subtypes); symbolic scheme hash length passed explicitly; positional operations over Unicode scalars; option lookup of indices rather than an arbitrary default; StrictlySorted adjacent comparison; constructive explicit strict order interface. The relation of indexed validity to Forall, the comparison instances (naturals, tagged IDs, lexicographic pairs), width-check reflection, slice extensionality and full WF_K reflection are not yet discharged. Later-stage Types fields are deliberately not implemented in this iteration.

No theorem is claimed mechanically verified before the CI run. No independent semantic acceptance has occurred. W0 remains open.
