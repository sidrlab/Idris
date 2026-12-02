# W3 — semantic correspondence and proof dependency plan

Status: **implemented and MACHINE PASS; semantic correspondence pending independent review**. Baseline 01e179825912ef14ee047519d26e9f121e1c835e; frozen A1-r5 ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5 and DECISION §10.1–10.2. The original mapping was prepared before implementation.

## Formula-to-Rocq matrix (implemented identifiers in AdmissibleA.v)

| Normative clause | Rocq predicate / exact content | Proof bridge (outside specification) |
|---|---|---|
| AdmUnit | WF_K scheme gbw M /\ WF_Policy scheme Pi /\ Fresh Pi t /\ WF_c scheme c /\ WF_unit scheme nmax sk | L3_5, L5_4, L5_6, L6_1, L7_1 |
| AQ1 | AQ1: membership, eid=ev, all matching entries equal witness, not RevE | L10_3 (K1 from preflight), revEb_ref |
| AQ2 | AQ2: 1 <= len and off+len <= length txt | arithmetic reflection |
| AQ3 | AQ3: exists y z, txt = y ++ q_txt ++ z; length y=off; length q_txt=len | L2_2, list decomposition uniqueness |
| AQ4 | AQ4: BoundaryOK at off and off+len | L4_1; boundary_failure None |
| AQ5 | AQ5: c_sel=None or Some erev | opt_b_spec, id_eqb_spec |
| AQ6 | AQ6: Permitted on explicit citation request | L5_1 / release_result_ref |
| AQ7 | AQ7: exact pid, ev, off, len, rev, obj, orig, aoff, kid, ppid fields | constructor equality |
| AQ8 | PageOK: no request iff NoClaim; Verified with Covered, PgCoh, PagesRel, CanonSet; TextOnly iff fallback=true and not (Covered /\ PgCoh) | L10_2_some, L10_2_none |
| AQ9 | LeaseQOK on citation request, ev and UsedSet for requested fac (including TextOnly); empty predicate for no request | used_ref, L5_7 |
| AdmQ non-SQ | False | case elimination |
| AT1 | earlier index j<i with exact mkItem qref KQ (DQ q) | EarlierQ, NoDup map pid, QR correspondence, find_basis |
| AT2 | key_count fst pid pay=1, In (pid,b) pay, decoder gives tp | L10_4_payload |
| AT3 | key_count rec_id proc O=1, In r O, rec_id=proc | L10_4_record |
| AT4 | RecOK scheme H r c q t and language equality | L8_1_match, L8_1_pol |
| AT5 | parseT response = Some tr_segs | decoder branch |
| AT6 | Partition, In e M.E, eid e=q_ev, all segment left boundaries, nonempty valid target, no bidi_ctrl | segments_ref, L10_3 (K1) |
| AT7 | Permitted and LeaseOK for both translation and provider-scoped derived_display | L5_1, L5_3 |
| AT8 | equality with complete mkTrans, Unreviewed, min(vT,vD,q_vu) | constructor equality |
| AdmT_a non-ST | False | case elimination |
| Admissible_a | UnitOk implies decoded sk, AdmUnit, exact header, ordered pid/kind map, indexed DQ/DT admissibility and SX refusal | preflight, plan/release alignment, local soundness |

UnitW is unrestricted by this predicate; the universal theorem T4 does not establish T4c, precise refusal reasons, or NV. No positive width assumptions.

## Proof DAG

1. AdmissibleA imports only Types, W2Types, PolicyTypes, ManifestSpec, BoundarySpec, PolicySpec, PageSpec, PepSpec, InputSpec, SegSpec, GenericSpec, TextSpec and Stdlib. CanonSet order is the proposition id_nat x < id_nat y; no comparator required in definitions.
2. L11.2-Q: AQ1 identifies entry without WF_K; AQ3 fixes text via list indices; AQ7 fixes all provenance fields; PageOK uniqueness by mutually exclusive alternatives, L3_3 and LG_2; AQ9 by uniqueness of MinOK twice (or L5_7 with canonical used list).
3. L11.2-T: NoDup(map item_pid items) and AT1 identify the exact basis; AT2/AT3 use count=1, not mere existence; AT5 determines segments; AT7 fixes both leases; AT8 fixes all fields. Do not add WF_K or prior admissibility of Q to this theorem.
4. Bridge preflight, quote construction, finishT and admitT. For AT1 prove that the row selected by find_basis is the earlier skeleton SQ referenced by EarlierQ, not just some row. The released item list preserves each planned Q row.
5. T4: split decoding and preflight; failure cases are vacuous; success uses map/nth alignment, quote and translation soundness and explicit SX refusal.
6. Negative results follow from T4 by extracting the relevant conjunct, with exact quantification over witnesses. For N-Q use the negation of Permitted, not revocation of one Allow. For N-T an absent earlier DQ basis prevents DT; distinguish missing, ambiguous, malformed. N-GR is external conditional consequence, not a new unconditional theorem.

## Errata and mutation targets

Full WF_Policy checks representation of auth in current policy and exactly one selected historical policy; it does not decide reviewer authorization. Page conflict is local; no fallback holds dependent T, while TextOnly retains the Q lease dependency on UsedSet. No global assumptions. Test removing each AQ/AT clause, allowing a second payload/record, a second Allow after one revocation, reordered items, skipped derived_display, dropped Q lease, conflict/no fallback and conflict/fallback. Shared primitives require independent semantic witnesses, not just reusing reflection. W0–W2 proof and review files remain unchanged.

Machine evidence is recorded in CP04 below; this mapping is not independent semantic acceptance.

## CP02 evidence
Core definitions and all normative proof modules compiled in CI 46771047837 at d6fde4c0ef61cb59d8d8eab7d6b1d5cdfb50a3b2; exact proof register: THEOREM_REGISTER.tsv. This result does not establish final assumptions, complete semantic review or mutation sensitivity. Additional independent semantic anchors are scripted for AQ3 exact text, AQ7 absolute coordinate, AT2/3 exact counts, AT7 two rights and AT8 Q lease. See W3_VERIFICATION.log.

## CP04 evidence
CI 46772617174, job 143089783846, attempt 1, source `faee67508a2b9314355856e2fe51967cf0320bf8`, completed SUCCESS; [run](https://github.com/sidrlab/Idris/actions/runs/46772617174).
All 78 assumptions closed, full kernel checks and independent regressions passed, all 13 targeted checks and both shared-compress anchors rejected. The final machine status is PASS; independent clause-by-clause and countermodel review remains required. The mutation suite is targeted, not exhaustive over all AQ/AT subclauses; no exhaustive mutation coverage is claimed.
