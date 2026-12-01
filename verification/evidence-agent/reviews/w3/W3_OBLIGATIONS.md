# W3 — реестр обязательств

Current source candidate `7521b384955322ce965f2643cd3d600630760f49`. CI 46771047837 compiled the entire core proof layer at d6fde4c0ef61cb59d8d8eab7d6b1d5cdfb50a3b2. The exact source signatures and line numbers for all 78 declarations are recorded in THEOREM_REGISTER.tsv. All 53 core declarations compiled; 25 example declarations await full audit. Compilation is not complete machine or semantic acceptance.

## Normative goals

| Frozen obligation | Candidate signature / location | Exact premises and bridge dependencies | Result |
|---|---|---|---|
| §11 AdmUnit | AdmissibleA.AdmUnit p m pi c t sk : Prop | WF_K scheme gbw m /\\ WF_Policy scheme pi /\\ Fresh pi t /\\ WF_c scheme c /\\ WF_unit scheme nmax sk | COMPILED; final audit OPEN |
| §11 AQ1–AQ9, PageOK | AdmissibleA.AdmQ p m pi c t s q : Prop | Source witness; all nine clauses in named predicates; False outside SQ; no gate imports | COMPILED; final audit OPEN |
| §11 AT1–AT8 | AdmissibleA.AdmT_a p e payload items i s tr : Prop | j,q,b,tp,r,src,vT,vD witnesses; all eight clauses; False outside ST | COMPILED; final audit OPEN |
| §11 Admissible_a | AdmissibleA.Admissible_a p e u out : Prop | All successful headers/items; exact decoded skeleton; ordered map; index-wise DQ/DT implications and SX refusal | COMPILED; final audit OPEN |
| L11.2 Q | AdmissibleAUnique.L11_2_Q: forall p m pi c t s q1 q2, AdmQ p m pi c t s q1 -> AdmQ p m pi c t s q2 -> q1 = q2 | No WF_K; AQ1 uniqueness, AQ3 list indices, AQ7 fields, PageOK_unique/L3_3/LG_2, LeaseQOK_unique/MinOK_unique | COMPILED; assumptions OPEN |
| L11.2 T | AdmissibleAUnique.L11_2_T: forall p e payload items i s tr1 tr2, NoDup (map item_pid items) -> AdmT_a p e payload items i s tr1 -> AdmT_a p e payload items i s tr2 -> tr1 = tr2 | Only explicit NoDup; AT1/nodup_map_unique; exact singleton counts L10_4; AT5; MinOK_unique; AT8 | COMPILED; assumptions OPEN |
| L11.2 consequence | admissible_items_nodup: forall p e u h items, Admissible_a p e u (UnitOk h items) -> NoDup (map item_pid items) | AdmUnit.WF_unit and equality of ordered pid/kind maps | COMPILED; assumptions OPEN |
| T4 | GateASound.T4: forall p e u, Admissible_a p e u (gate_a p e u) | No global hypothesis; preflight_sound, admitQ_sound, admitT_sound, earlier_basis_sound, release_alignment; UnitW vacuity | COMPILED; assumptions OPEN |
| N-U | GateANegative.N_U: nonexistence of decoded admissible skeleton implies forall h items, gate_a p e u <> UnitOk h items | T4; N_U_decode and N_U_invalid enumerate decode and full WF failures | COMPILED; assumptions OPEN |
| N-Q | GateANegative.N_Q: not AdmQ -> not GateAt ... (DQ q) | T4 via GateAt_semantics; actual indexed successful output | COMPILED; assumptions OPEN |
| N-X | GateANegative.N_X: GateAt ... (SX id tag bytes) d -> d = DW unsupported_type | T4; exact unsupported_type, not generalized DW | COMPILED; assumptions OPEN |
| N-T | GateANegative.N_T: not AdmT_a -> not GateAt ... (DT tr) | T4 via GateAt_semantics; actual indexed successful output | COMPILED; assumptions OPEN |

The complete named AQ/AT mapping with normative conditions and bridges is in SEMANTIC_CORRESPONDENCE.md. Source definitions themselves are the exact candidate formulas; they are not Boolean checks. The two indexed nth_error hypotheses in Admissible_a encode the frozen indexed implication; map equality ensures same length and ordering.

## Negative catalogue and proof dependencies

| §13.2 case | Candidate theorem(s) in GateANegative | Normative antecedent |
|---|---|---|
| N-U decode, invalid unit | N_U_decode, N_U_invalid | decoder=None, or decoded sk and disjunction of not WF_K, WF_Policy, Fresh, WF_c, WF_unit |
| N-Q no source, revocation | N_Q_missing, N_Q_revoked | all entries with matching id absent; RevE on selected ev |
| N-Q range | N_Q_span | known matching entry; len=0 or length(txt) < off+len |
| N-Q boundary | N_Q_boundary | known matching entry, not BoundaryOK at either relative endpoint |
| N-Q selection | N_Q_selection | known matching entry, not AQ5 |
| N-Q rights | N_Q_permission, not_permitted_cases | not Permitted on citation request; RevO, live Deny, or no live Allow; not revocation of one arbitrary Allow |
| N-Q page | N_Q_required_page, PageOK_verified_facts, N_Q_verified_facts | fallback=false and not(Covered /\\ PgCoh); Verified requires coverage, coherence, PagesRel, CanonSet of UsedSet |
| N-T missing or withheld basis | N_T_no_basis | no earlier exact DQ item at reference pid |
| N-T payload | N_T_payload_count, N_T_payload_decode | count differs from 1 or all matching payloads fail decode |
| N-T record | N_T_record_count | for every valid AT2 witness, record key_count differs from 1 |
| N-T PEP binding | N_T_record_bind | all AT1/AT2/AT3 witness tuples violate RecBind |
| N-T history | N_T_history | all AT2/AT3 witnesses violate RecPol, including full WF_Policy and freshness |
| N-T language/response | N_T_language, N_T_response | all matched records have wrong language or parseT=None |
| N-T segmentation | N_T_partition, N_T_segment | every basis violates Partition, or every matching source has some offending segment (boundary, empty/invalid/bidi target) |
| N-T rights | N_T_rights | every AT1/AT2/AT3 tuple violates at least one of the two independent release permissions |

All negative lemmas compiled as consequences of T4, not exact diagnostic codes. All 78 helper lemmas/theorems/examples are listed in AuditW3.v. The full assumption module was not reached in CI 46771047837.

## Machine gates

| Gate | Observation |
|---|---|
| protected source hashes | PASS, Git object comparison and actual CI source guard |
| dependency audit | PASS, static inspection and actual rocq dep guard at ce73bf5; latest CI pending |
| clean Rocq 9.1.1 compile | PARTIAL: all core modules compiled; ExamplesW3 stopped at line 36; corrected CI pending |
| Print Assumptions | OPEN, 78 requests plus early 7-core audit, no complete W3 result yet |
| rocq check | COMPILED; assumptions OPEN |
| independent regressions | OPEN, source fixtures preserved |
| 13 local mutation checks + common compress mutation | OPEN, scripted not yet executed |

N-GR remains a conditional external result under FV-A4/A5/A17. T4c optional and NV W7 are not attempted. No additional assumptions or admitted proof declarations are intended; source-level absence is not a substitute for kernel checking.
