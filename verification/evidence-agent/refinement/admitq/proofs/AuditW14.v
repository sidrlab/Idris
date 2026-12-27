(* SPDX-License-Identifier: MPL-2.0 *)
(* Assumption audit of W14: the translated function, every lemma, theorem and example of
   proofs/, and those of the proofs of W12 that this stage takes, on the library and the
   translation of this directory. Each must be closed under the global context. *)
Require Import IdrisEvidenceCore_Funs.
Require Import ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs.
Require Import Loops ReprAdmitQProofs PolicyProofs BoundaryProofs PageProofs AdmitQProofs
  ExamplesReprAdmitQ ExamplesAdmitQ.

Print Assumptions IdrisEvidenceCore_Funs.admit_admit_q.

(* ReprProofs of W12 *)
Print Assumptions content_inj.
Print Assumptions to_Z_bounds.
Print Assumptions num_inj.
Print Assumptions char_nonneg.
Print Assumptions char_inj.
Print Assumptions map_inj.
Print Assumptions option_map_inj.
Print Assumptions be_Z_inj.
Print Assumptions be_Z_nonneg.
Print Assumptions array_length.
Print Assumptions R1_digest_holds.
Print Assumptions absDigest_inj.
Print Assumptions absText_inj.
Print Assumptions R1_entry_holds.
Print Assumptions absBasis_inj.
Print Assumptions absA_inj.
Print Assumptions R1_manifest_holds.
Print Assumptions scalar_char_in_S.
Print Assumptions R2_valid_holds.
Print Assumptions R2_text_holds.
Print Assumptions be_Z_bound.
Print Assumptions R2_digest_bound_holds.
Print Assumptions be_Z_onto.
Print Assumptions R2_digest_holds.
Print Assumptions R3_holds.

(* LookupProofs of W12 *)
Print Assumptions array_eq_u8.
Print Assumptions L2_holds.
Print Assumptions L1_holds.
Print Assumptions find_first.
Print Assumptions find_absent.
Print Assumptions L3_holds.

(* QuoteEndProofs of W12 *)
Print Assumptions mk_scalar_spec.
Print Assumptions checked_add_spec.
Print Assumptions widening_cast.
Print Assumptions Q1_holds.
Print Assumptions Q2_admissible_holds.
Print Assumptions Q2_gate_holds.

(* SliceProofs of W12 *)
Print Assumptions u64_max_usize.
Print Assumptions absT_length.
Print Assumptions S1_holds.
Print Assumptions S2_holds.

(* CompositionProofs of W12 *)
Print Assumptions num_slice_len.
Print Assumptions text_length.
Print Assumptions C1_holds.
Print Assumptions C2_holds.
Print Assumptions C3_missing_holds.
Print Assumptions C3_span_holds.

(* Loops *)
Print Assumptions num_Z.
Print Assumptions num_eqb.
Print Assumptions num_leb.
Print Assumptions num_ltb.
Print Assumptions checked_add_num.
Print Assumptions vec_fits.
Print Assumptions vec_len_u64.
Print Assumptions push_ok.
Print Assumptions id_eqb_sym.
Print Assumptions eq_digest.
Print Assumptions eq_RevId.
Print Assumptions eq_EvId.
Print Assumptions eq_AnchorId.
Print Assumptions eq_BasisId.
Print Assumptions eq_SubjId.
Print Assumptions eq_TerrId.
Print Assumptions eq_PurpId.
Print Assumptions eq_ProvId.
Print Assumptions extends_refl.
Print Assumptions extends_fail.
Print Assumptions extends_bind.
Print Assumptions bind_ok.

(* ReprAdmitQProofs *)
Print Assumptions absNum_inj.
Print Assumptions vec_map_inj.
Print Assumptions absPat_inj.
Print Assumptions absRev_inj.
Print Assumptions absOp_inj.
Print Assumptions absRule_inj.
Print Assumptions absAuth_inj.
Print Assumptions R4_policy_holds.
Print Assumptions R4_context_holds.
Print Assumptions absPreq_inj.
Print Assumptions R4_item_holds.
Print Assumptions absPage_inj.
Print Assumptions R4_quote_holds.
Print Assumptions R4_refusal_holds.
Print Assumptions R4_answer_holds.
Print Assumptions number_ge.
Print Assumptions number_lt.
Print Assumptions R5_cmp_holds.
Print Assumptions R5_op_holds.

(* PolicyProofs *)
Print Assumptions Pol1_holds.
Print Assumptions pat_matches.
Print Assumptions pat_matches_option.
Print Assumptions op_code.
Print Assumptions rule_matches.
Print Assumptions rule_active.
Print Assumptions decision_cons.
Print Assumptions rules_size_cons.
Print Assumptions Pol2_holds.
Print Assumptions extends_revoked.
Print Assumptions extends_pat_matches.
Print Assumptions extends_pat_matches_option.
Print Assumptions extends_rule_matches.
Print Assumptions extends_eval.
Print Assumptions eval_any_bound.
Print Assumptions future_min_cap.
Print Assumptions future_min_app.
Print Assumptions future_min_caps.
Print Assumptions sooner.
Print Assumptions next_revocation.
Print Assumptions Pol3_holds.
Print Assumptions extends_next_revocation.
Print Assumptions extends_lease.
Print Assumptions extends_lease_q.
Print Assumptions lease_any_bound.

(* BoundaryProofs *)
Print Assumptions append_content.
Print Assumptions append_returns.
Print Assumptions extends_append.
Print Assumptions absText_length.
Print Assumptions ends_revision.
Print Assumptions Bnd1_holds.
Print Assumptions extends_window.
Print Assumptions window_returned_fits.
Print Assumptions window_any_bound.
Print Assumptions Bnd2_holds.
Print Assumptions extends_confirmed.
Print Assumptions bstat_any_bound.

(* PageProofs *)
Print Assumptions checked_sub_num.
Print Assumptions contains.
Print Assumptions overlaps.
Print Assumptions kept_intersecting.
Print Assumptions kept_length.
Print Assumptions push_returns.
Print Assumptions vlen_push.
Print Assumptions cover_pieces.
Print Assumptions less.
Print Assumptions next_address.
Print Assumptions insert_uniq_length.
Print Assumptions sort_uniq_length.
Print Assumptions addresses.
Print Assumptions compress_fresh.
Print Assumptions u64_fits_usize.
Print Assumptions pages.
Print Assumptions Pag_holds.
Print Assumptions extends_live.
Print Assumptions extends_next_address.
Print Assumptions extends_page_at.
Print Assumptions extends_addresses.
Print Assumptions extends_pages.
Print Assumptions extends_cover_loop.
Print Assumptions extends_cover.
Print Assumptions cover_any_bound.

(* AdmitQProofs *)
Print Assumptions lookup_found.
Print Assumptions revoked_any_bound.
Print Assumptions accepted_span.
Print Assumptions selected.
Print Assumptions page_claim_any_bound.
Print Assumptions A2_holds.
Print Assumptions returns_ok.
Print Assumptions returns_bind.
Print Assumptions page_claim_returns.
Print Assumptions size_in_sum.
Print Assumptions A1_holds.
Print Assumptions K3_bounds.
Print Assumptions A3_holds.
Print Assumptions A4_holds.

(* ExamplesReprAdmitQ *)
Print Assumptions policy_in_place.
Print Assumptions req_in_place.
Print Assumptions context_in_place.
Print Assumptions item_in_place.
Print Assumptions quote_in_place.
Print Assumptions op_constructors.
Print Assumptions refusal_constructors.
Print Assumptions decision_constructors.
Print Assumptions boundary_constructors.
Print Assumptions ordering_constructors.

(* ExamplesAdmitQ *)
Print Assumptions model_graphemes_agree.
Print Assumptions the_inputs_are_all_the_examples_of_the_contract.
Print Assumptions the_lines_of_the_contract_end_with_the_answers.
Print Assumptions the_values_built_for_the_contract_are_its_values.
Print Assumptions the_answers_on_the_contract_are_those_of_the_gate.
Print Assumptions the_contract_has_every_refusal.
Print Assumptions the_requests_are_those_of_the_set.
Print Assumptions the_values_built_for_the_set_are_its_values.
Print Assumptions the_answers_on_the_set_are_those_of_the_gate.
Print Assumptions a_page_may_return_and_the_anchors_are_in_the_order_of_their_numbers.
Print Assumptions the_premises_of_A3_and_A4_hold_with_a_quote_with_pages.
Print Assumptions edge_quoted.
Print Assumptions edge_without_a_page.
Print Assumptions far_ends_beyond_u64.
Print Assumptions an_end_at_2_64_is_bad_span_where_the_gate_quotes.
Print Assumptions an_end_at_2_64_is_bad_span_where_the_gate_has_no_page.
Print Assumptions an_end_at_2_64_minus_1_is_quoted.
Print Assumptions a_policy_may_end_beyond_u64.
