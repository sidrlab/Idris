# W1 independent control review

Date: 2026-12-01. **PASS WITH NON-BLOCKING REMARKS** relative to candidate A1-r5 (not currently frozen). **A1-r5 READY WITH NON-BLOCKING REMARKS** for single positive-width E0a scheme. See A1_R5_REVIEW.md for scope and new remarks. Owner approval still required. No merge or W2 performed.

## Provenance
Proof/spec SHA 728d45831f35dae51e6232565ab7f8a16fd1baa3. Documentation SHA 84114f852b3552f5b9065a5f8ff09e237688f94a changes only W1_REMEDIATION.md and adds selected CI log. PR13 base c02d4b50f0240673d6e7958985689a06732eca62, open draft unmerged, 14 files. Candidate proof SHA is 5 commits ahead of initial W1 8cf10aab74cceecfcf8d489783cdd96067ef3879 and 14 ahead of W0 7550847ab4341efd8b2a69c15acb567bc766a079, no behind commits. Full recursive Git trees untruncated: all 18 W0 .v blobs identical at both candidate SHAs. A1-r4 blob f549e4266778ed9e96235ba97fa9ad2c38f915f8 identical to frozen 8bb45d626aac07efe014a749483e55f020ecd716. Review branch based on documentation SHA. GitHub API PR patches obtained; large candidate spec omitted from API patch, compared full text separately. Reviewed all changed Rocq files, candidate test/reproduction/workflow, prior PR12 report, relevant architecture/vision/roadmap/AGENTS/DECISION/PROOF_PLAN and normative sections. Not a full re-audit of accepted W0 or entire unchanged A1. No candidate source edited.

## Statement matrix
| Target | Rocq export | Semantic verification |
|---|---|---|
| L3.8 §3.8 | BoundaryRefl.L3_8 | unchanged; WF_K, membership, same revision, range/window; excludes Some false, permits None |
| L4.1 §4.2 | BoundaryRefl.L4_1 | all positions, no new hypotheses |
| L5.1 §5.5 | PolicyRefl.L5_1 | exact Allow iff Permitted, no Fresh/WF |
| L5.2 §5.5 | PolicyRefl.L5_2 | Fresh, t<=u<lease at t -> Fresh u, full eval equality, lease equality |
| L5.3 §5.4 | PolicyRefl.L5_3 | MinOK lower bound and membership/cap, uniqueness; no Fresh/WF |
| L5.4 §5.4 | PolicyRefl.L5_4 | full typed WF; checks widths of every pattern, auth structurally only; ttl, NoDup, interval and iss+ttl |
| L5.6 §13.5 | PolicyRefl.L5_6 | Fresh reflection |
| L5.7 §13.5 | PolicyRefl.L5_7 | arbitrary P:AnchorId->Prop with exact membership equivalence; no decidability assumption |
| L5.8 §5.3a | PolicyRefl.eval_result_ref | all four outcomes exact iff, no Fresh/WF |
| L5.8 specialized | eval_allow_ref, eval_rule_denied_ref, eval_revoked_ref, eval_unknown_ref | corollaries, no weakened hypotheses |
| §4.3 | inline_safeb_ref, bidi_ctrlb_ref | unchanged local predicates, not UAX conformance |
| §5.1 | IndependentW1R5.typed_revision_separation, typed_revision_boolean, typed_revision_policy | symbolic full-width pattern and WF policy distinction |
| control | Control.deny_witness, outcome_exists_unique, singleton_selects_exactly | independent declarative witness, constructive total unique result and singleton equivalence |

PolicySpec uses typed membership, LiveAllow/LiveDeny/RevokedAllow/Permitted etc. All 16 Op, three RelOp unchanged. Any provider matches None, OneOf never matches None. RevB removes only Allow; RevO takes priority; RevE/RevA affect leaseQ and later gate, not eval. Chg includes matching rule start/end, matching basis revocations and object revocation; no altered deadline definitions. L5.2 proof remains full result, including reason; L5.7 handles arbitrary P. Structural auth bounds do not validate semantic authority, uniqueness, ordering or revocation meaning, preserving E0a/E0b. Independent outcome formulas checked by cases over O,D,A,R, including coexistence of live and revoked allows. Spec graph verified directly: GenericSpec no Idris imports; Types none; TextSpec -> Types; ManifestSpec -> Types, TextSpec; BoundarySpec -> Types, ManifestSpec; PolicySpec -> Types, TextSpec, PolicyTypes -> Types. No path from Spec to Alg/Refl. AdmissibleA is not implemented; independence there is future obligation, not current theorem.

## Prior remarks
- **W1-S1-01 CLOSED** in candidate mathematical and Rocq scope: full-width typed obj, symbolic separation for all distinct encodable values, complete WF witness, appropriate narrow rejection, no casts, schema-version obligation. Original r4 blindness preserved as archive. Mixed-schema migration separately S2-01.
- **W1-S1-02 CLOSED**: independent EvalResult and exact total iff; proof-level reason mutant independently rejected. See below.
- **W1-S1-03 CLOSED** in scoped engineering analysis. nat is symbolic; N/positive/logarithmic representations and fixed-width bytes sensible. Refinement ledger includes round trips, injection, equality/order, checked arithmetic and widths, field tags, canonical encoding, all policy outputs and lease, fail-closed resource handling. Runtime/refinement and benchmarks not verified; retain W0. For real exhaustion, distinguish pre-fixation deterministic parser rejection from post-fixation transport refusal (§16.2), never substitute signed results.

## Machine results and independent tests
Author CI https://github.com/sidrlab/Idris/actions/runs/46587538204 job 142436989071 actual log read: Rocq 9.1.1, 29 project modules + IndependentW1R5, 50 actual closed-context lines, successful kernel, both mutants rejected. Counted 21 policy and 10 boundary author examples, 26 adapted/new review examples, three symbolic theorems. This is author evidence.

Independent run https://github.com/sidrlab/Idris/actions/runs/46590155391 job 142445737053, review SHA 5519bdf4da1654f1a6c6a016253ad6b416ef7273: SUCCESS. Independently authored workflow and reproduction in separate review branch using pinned Rocq image digest 9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba. Exact source diff and W0/frozen integrity passed. 29 project modules + author adaptation + Control.v = 31 modules; 53 actual Closed under the global context outputs (50 repeated baseline plus three new). Kernel checked all audit roots and both regression modules, no forbidden declarations by grep, no additional global assumptions in audited closure. 10 new Examples, two negative cross-tag checks, three new audited theorems/lemmas, no author examples imported by Control. Test coverage: live beats revoked allow, all allow revoked, deny survives revocation of basis, object priority, inactive revoked allow unknown, empty and duplicate patterns, 255/256 full WF and width zero. Independent deny_witness constructed using Prop without evaluator/reflection in proof; outcome_exists_unique derives existence and uniqueness constructively from full reflection; singleton_selects_exactly checks membership. No concrete unary giant integers.

Three independent isolated mutations, each PolicyAlg compiled; failure location restricted to intended theorem:
| Mutation | Actual result | Semantic falsification |
|---|---|---|
| RuleDenied -> Revoked | PolicyRefl.v:423 in eval_result_ref | policy [r3] no revocation, time 2; deny_witness gives EvalResult Deny RuleDenied, mutant eval= Deny Revoked. Both directions of original full iff cannot hold. Not merely proof syntax. |
| omit object time from Chg | PolicyRefl.v:132 chg_times_ref | prior cpol at t=10, u=18: mutant lease=25, actual reason changes; In(18,rvo) satisfies Chg but mutant list excludes it |
| live Deny -> Allow | PolicyRefl.v:100 L5_1 | same deny-only witness, no live allow; mutant Allow but Permitted false |
These are limited mutation experiments; not a proof that every mutant will be caught.

Reproduce from review SHA:
```bash
docker run --rm -v "$PWD:/source:ro" --entrypoint bash rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba -c 'eval "$(opam env)"; bash /source/verification/evidence-agent/reviews/w1-control/reproduce.sh /source'
```
The actual selected lines are in verification/evidence-agent/reviews/w1-control/CONTROL_CI.log. Independent computation used GitHub Actions, not local Rocq. Shared toolchain/TCB remains. CI warning for Node20 checkout action is infrastructure maintenance, not proof failure.

## New remarks and gates
S2-01 versioned history/identity, S2-02 zero-width NV scope (inherited), S2-03 post-freeze ledger synchronization: see A1_R5_REVIEW.md. No regression of frozen W0 or existing 8 W1 targets relative to r5. No mathematical blocker for same-schema W2 after explicit owner freeze and W1 acceptance with the scope/ledger recorded; no claim of mixed-schema execution or zero-width NV. W7 must respect positive hash length; deployment must resolve migration, actual Rust representation/refinement, codec, P0/P1, E0b separately. No candidate, frozen, author or previous review branch modification; no merge, W2, E0b, P1.
