(* SPDX-License-Identifier: MPL-2.0 *)
(* Assumption audit of W15: the translated function, every lemma, theorem and example of proofs/,
   and those of the proofs of W12 and W14 that this stage takes, on the library and the
   translation of this directory. Each must be closed under the global context. The names are
   qualified: ExamplesAdmitQ of W14 and ExamplesGateA share some. *)
Require Import IdrisEvidenceCore_Funs.
Require ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs.
Require Loops ReprAdmitQProofs PolicyProofs BoundaryProofs PageProofs AdmitQProofs ExamplesAdmitQ.
Require ReprGateA ReprGateAProofs SeenProofs WidthProofs FrameProofs PairProofs AttestedProofs
  AnchoredProofs ManifestProofs GateProofs UnitProofs ExamplesReprGateA ExamplesGateA
  ExamplesContractGateA.

Print Assumptions IdrisEvidenceCore_Funs.gate_gate_a.

(* ReprProofs of W12 *)
Print Assumptions ReprProofs.content_inj.
Print Assumptions ReprProofs.to_Z_bounds.
Print Assumptions ReprProofs.num_inj.
Print Assumptions ReprProofs.char_nonneg.
Print Assumptions ReprProofs.char_inj.
Print Assumptions ReprProofs.map_inj.
Print Assumptions ReprProofs.option_map_inj.
Print Assumptions ReprProofs.be_Z_inj.
Print Assumptions ReprProofs.be_Z_nonneg.
Print Assumptions ReprProofs.array_length.
Print Assumptions ReprProofs.R1_digest_holds.
Print Assumptions ReprProofs.absDigest_inj.
Print Assumptions ReprProofs.absText_inj.
Print Assumptions ReprProofs.R1_entry_holds.
Print Assumptions ReprProofs.absBasis_inj.
Print Assumptions ReprProofs.absA_inj.
Print Assumptions ReprProofs.R1_manifest_holds.
Print Assumptions ReprProofs.scalar_char_in_S.
Print Assumptions ReprProofs.R2_valid_holds.
Print Assumptions ReprProofs.R2_text_holds.
Print Assumptions ReprProofs.be_Z_bound.
Print Assumptions ReprProofs.R2_digest_bound_holds.
Print Assumptions ReprProofs.be_Z_onto.
Print Assumptions ReprProofs.R2_digest_holds.
Print Assumptions ReprProofs.R3_holds.

(* LookupProofs of W12 *)
Print Assumptions LookupProofs.array_eq_u8.
Print Assumptions LookupProofs.L2_holds.
Print Assumptions LookupProofs.L1_holds.
Print Assumptions LookupProofs.find_first.
Print Assumptions LookupProofs.find_absent.
Print Assumptions LookupProofs.L3_holds.

(* QuoteEndProofs of W12 *)
Print Assumptions QuoteEndProofs.mk_scalar_spec.
Print Assumptions QuoteEndProofs.checked_add_spec.
Print Assumptions QuoteEndProofs.widening_cast.
Print Assumptions QuoteEndProofs.Q1_holds.
Print Assumptions QuoteEndProofs.Q2_admissible_holds.
Print Assumptions QuoteEndProofs.Q2_gate_holds.

(* SliceProofs of W12 *)
Print Assumptions SliceProofs.u64_max_usize.
Print Assumptions SliceProofs.absT_length.
Print Assumptions SliceProofs.S1_holds.
Print Assumptions SliceProofs.S2_holds.

(* CompositionProofs of W12 *)
Print Assumptions CompositionProofs.num_slice_len.
Print Assumptions CompositionProofs.text_length.
Print Assumptions CompositionProofs.C1_holds.
Print Assumptions CompositionProofs.C2_holds.
Print Assumptions CompositionProofs.C3_missing_holds.
Print Assumptions CompositionProofs.C3_span_holds.

(* Loops of W14 *)
Print Assumptions Loops.num_Z.
Print Assumptions Loops.num_eqb.
Print Assumptions Loops.num_leb.
Print Assumptions Loops.num_ltb.
Print Assumptions Loops.checked_add_num.
Print Assumptions Loops.vec_fits.
Print Assumptions Loops.vec_len_u64.
Print Assumptions Loops.push_ok.
Print Assumptions Loops.id_eqb_sym.
Print Assumptions Loops.eq_digest.
Print Assumptions Loops.eq_RevId.
Print Assumptions Loops.eq_EvId.
Print Assumptions Loops.eq_AnchorId.
Print Assumptions Loops.eq_BasisId.
Print Assumptions Loops.eq_SubjId.
Print Assumptions Loops.eq_TerrId.
Print Assumptions Loops.eq_PurpId.
Print Assumptions Loops.eq_ProvId.
Print Assumptions Loops.extends_refl.
Print Assumptions Loops.extends_fail.
Print Assumptions Loops.extends_bind.
Print Assumptions Loops.bind_ok.

(* ReprAdmitQProofs of W14 *)
Print Assumptions ReprAdmitQProofs.absNum_inj.
Print Assumptions ReprAdmitQProofs.vec_map_inj.
Print Assumptions ReprAdmitQProofs.absPat_inj.
Print Assumptions ReprAdmitQProofs.absRev_inj.
Print Assumptions ReprAdmitQProofs.absOp_inj.
Print Assumptions ReprAdmitQProofs.absRule_inj.
Print Assumptions ReprAdmitQProofs.absAuth_inj.
Print Assumptions ReprAdmitQProofs.R4_policy_holds.
Print Assumptions ReprAdmitQProofs.R4_context_holds.
Print Assumptions ReprAdmitQProofs.absPreq_inj.
Print Assumptions ReprAdmitQProofs.R4_item_holds.
Print Assumptions ReprAdmitQProofs.absPage_inj.
Print Assumptions ReprAdmitQProofs.R4_quote_holds.
Print Assumptions ReprAdmitQProofs.R4_refusal_holds.
Print Assumptions ReprAdmitQProofs.R4_answer_holds.
Print Assumptions ReprAdmitQProofs.number_ge.
Print Assumptions ReprAdmitQProofs.number_lt.
Print Assumptions ReprAdmitQProofs.R5_cmp_holds.
Print Assumptions ReprAdmitQProofs.R5_op_holds.

(* PolicyProofs of W14 *)
Print Assumptions PolicyProofs.Pol1_holds.
Print Assumptions PolicyProofs.pat_matches.
Print Assumptions PolicyProofs.pat_matches_option.
Print Assumptions PolicyProofs.op_code.
Print Assumptions PolicyProofs.rule_matches.
Print Assumptions PolicyProofs.rule_active.
Print Assumptions PolicyProofs.decision_cons.
Print Assumptions PolicyProofs.rules_size_cons.
Print Assumptions PolicyProofs.Pol2_holds.
Print Assumptions PolicyProofs.extends_revoked.
Print Assumptions PolicyProofs.extends_pat_matches.
Print Assumptions PolicyProofs.extends_pat_matches_option.
Print Assumptions PolicyProofs.extends_rule_matches.
Print Assumptions PolicyProofs.extends_eval.
Print Assumptions PolicyProofs.eval_any_bound.
Print Assumptions PolicyProofs.future_min_cap.
Print Assumptions PolicyProofs.future_min_app.
Print Assumptions PolicyProofs.future_min_caps.
Print Assumptions PolicyProofs.sooner.
Print Assumptions PolicyProofs.next_revocation.
Print Assumptions PolicyProofs.Pol3_holds.
Print Assumptions PolicyProofs.extends_next_revocation.
Print Assumptions PolicyProofs.extends_lease.
Print Assumptions PolicyProofs.extends_lease_q.
Print Assumptions PolicyProofs.lease_any_bound.

(* BoundaryProofs of W14 *)
Print Assumptions BoundaryProofs.append_content.
Print Assumptions BoundaryProofs.append_returns.
Print Assumptions BoundaryProofs.extends_append.
Print Assumptions BoundaryProofs.absText_length.
Print Assumptions BoundaryProofs.ends_revision.
Print Assumptions BoundaryProofs.Bnd1_holds.
Print Assumptions BoundaryProofs.extends_window.
Print Assumptions BoundaryProofs.window_returned_fits.
Print Assumptions BoundaryProofs.window_any_bound.
Print Assumptions BoundaryProofs.Bnd2_holds.
Print Assumptions BoundaryProofs.extends_confirmed.
Print Assumptions BoundaryProofs.bstat_any_bound.

(* PageProofs of W14 *)
Print Assumptions PageProofs.checked_sub_num.
Print Assumptions PageProofs.contains.
Print Assumptions PageProofs.overlaps.
Print Assumptions PageProofs.kept_intersecting.
Print Assumptions PageProofs.kept_length.
Print Assumptions PageProofs.push_returns.
Print Assumptions PageProofs.vlen_push.
Print Assumptions PageProofs.cover_pieces.
Print Assumptions PageProofs.less.
Print Assumptions PageProofs.next_address.
Print Assumptions PageProofs.insert_uniq_length.
Print Assumptions PageProofs.sort_uniq_length.
Print Assumptions PageProofs.addresses.
Print Assumptions PageProofs.compress_fresh.
Print Assumptions PageProofs.u64_fits_usize.
Print Assumptions PageProofs.pages.
Print Assumptions PageProofs.Pag_holds.
Print Assumptions PageProofs.extends_live.
Print Assumptions PageProofs.extends_next_address.
Print Assumptions PageProofs.extends_page_at.
Print Assumptions PageProofs.extends_addresses.
Print Assumptions PageProofs.extends_pages.
Print Assumptions PageProofs.extends_cover_loop.
Print Assumptions PageProofs.extends_cover.
Print Assumptions PageProofs.cover_any_bound.

(* AdmitQProofs of W14 *)
Print Assumptions AdmitQProofs.lookup_found.
Print Assumptions AdmitQProofs.revoked_any_bound.
Print Assumptions AdmitQProofs.accepted_span.
Print Assumptions AdmitQProofs.selected.
Print Assumptions AdmitQProofs.page_claim_any_bound.
Print Assumptions AdmitQProofs.A2_holds.
Print Assumptions AdmitQProofs.returns_ok.
Print Assumptions AdmitQProofs.returns_bind.
Print Assumptions AdmitQProofs.page_claim_returns.
Print Assumptions AdmitQProofs.size_in_sum.
Print Assumptions AdmitQProofs.A1_holds.
Print Assumptions AdmitQProofs.K3_bounds.
Print Assumptions AdmitQProofs.A3_holds.
Print Assumptions AdmitQProofs.A4_holds.

(* ExamplesAdmitQ of W14 *)
Print Assumptions ExamplesAdmitQ.model_graphemes_agree.
Print Assumptions ExamplesAdmitQ.the_inputs_are_all_the_examples_of_the_contract.
Print Assumptions ExamplesAdmitQ.the_lines_of_the_contract_end_with_the_answers.
Print Assumptions ExamplesAdmitQ.the_values_built_for_the_contract_are_its_values.
Print Assumptions ExamplesAdmitQ.the_answers_on_the_contract_are_those_of_the_gate.
Print Assumptions ExamplesAdmitQ.the_contract_has_every_refusal.
Print Assumptions ExamplesAdmitQ.the_requests_are_those_of_the_set.
Print Assumptions ExamplesAdmitQ.the_values_built_for_the_set_are_its_values.
Print Assumptions ExamplesAdmitQ.the_answers_on_the_set_are_those_of_the_gate.
Print Assumptions ExamplesAdmitQ.a_page_may_return_and_the_anchors_are_in_the_order_of_their_numbers.
Print Assumptions ExamplesAdmitQ.the_premises_of_A3_and_A4_hold_with_a_quote_with_pages.
Print Assumptions ExamplesAdmitQ.edge_quoted.
Print Assumptions ExamplesAdmitQ.edge_without_a_page.
Print Assumptions ExamplesAdmitQ.far_ends_beyond_u64.
Print Assumptions ExamplesAdmitQ.an_end_at_2_64_is_bad_span_where_the_gate_quotes.
Print Assumptions ExamplesAdmitQ.an_end_at_2_64_is_bad_span_where_the_gate_has_no_page.
Print Assumptions ExamplesAdmitQ.an_end_at_2_64_minus_1_is_quoted.
Print Assumptions ExamplesAdmitQ.a_policy_may_end_beyond_u64.

(* ReprGateA *)
Print Assumptions ReprGateA.byte_lt.

(* ReprGateAProofs *)
Print Assumptions ReprGateAProofs.absByte_inj.
Print Assumptions ReprGateAProofs.absSItem_inj.
Print Assumptions ReprGateAProofs.R6_skeleton_holds.
Print Assumptions ReprGateAProofs.absHeader_inj.
Print Assumptions ReprGateAProofs.absOut_inj.
Print Assumptions ReprGateAProofs.R6_unit_holds.

(* SeenProofs *)
Print Assumptions SeenProofs.eq_RuleId.
Print Assumptions SeenProofs.eq_PropId.
Print Assumptions SeenProofs.listed_existsb.
Print Assumptions SeenProofs.listed_In.
Print Assumptions SeenProofs.Snp1_holds.
Print Assumptions SeenProofs.nodupb_next.
Print Assumptions SeenProofs.collects.

(* WidthProofs *)
Print Assumptions WidthProofs.num_b_Z.
Print Assumptions WidthProofs.num_b_num.
Print Assumptions WidthProofs.num_b_exceeds.
Print Assumptions WidthProofs.num_b_absNum.
Print Assumptions WidthProofs.vlen_fits.
Print Assumptions WidthProofs.num_b_vlen.
Print Assumptions WidthProofs.dig_b_absDigest.
Print Assumptions WidthProofs.opt_b_map.
Print Assumptions WidthProofs.forallb_map.
Print Assumptions WidthProofs.forallb_ext.
Print Assumptions WidthProofs.forallb_and.
Print Assumptions WidthProofs.forallb_swap.
Print Assumptions WidthProofs.forallb_all.
Print Assumptions WidthProofs.bounded_listb_vec.
Print Assumptions WidthProofs.bounded_patb_pat.
Print Assumptions WidthProofs.bounded_revlistb_rev.
Print Assumptions WidthProofs.rule_widths.
Print Assumptions WidthProofs.auth_widths.
Print Assumptions WidthProofs.policy_widths.
Print Assumptions WidthProofs.context_widths.
Print Assumptions WidthProofs.item_widths.
Print Assumptions WidthProofs.text_widths.
Print Assumptions WidthProofs.entry_widths.
Print Assumptions WidthProofs.anchor_widths.
Print Assumptions WidthProofs.manifest_widths.

(* FrameProofs *)
Print Assumptions FrameProofs.lo_num.
Print Assumptions FrameProofs.hi_num.
Print Assumptions FrameProofs.win_num.
Print Assumptions FrameProofs.K3_num.
Print Assumptions FrameProofs.within_num.
Print Assumptions FrameProofs.Snp2_holds.
Print Assumptions FrameProofs.place_num.
Print Assumptions FrameProofs.ask_num.
Print Assumptions FrameProofs.at_num.
Print Assumptions FrameProofs.agree_scalars.
Print Assumptions FrameProofs.agree_answers.
Print Assumptions FrameProofs.Snp3_holds.

(* PairProofs *)
Print Assumptions PairProofs.agreed_sym.
Print Assumptions PairProofs.agreed_apart.
Print Assumptions PairProofs.agreed_same.
Print Assumptions PairProofs.agreed_self.
Print Assumptions PairProofs.coherent_agreed.
Print Assumptions PairProofs.joined_ref.
Print Assumptions PairProofs.entries_ok_ref.
Print Assumptions PairProofs.entries_ok_snoc.
Print Assumptions PairProofs.entries_ok_prefix.
Print Assumptions PairProofs.Snp4_holds.

(* AttestedProofs *)
Print Assumptions AttestedProofs.k7bpair_allows.
Print Assumptions AttestedProofs.denied_num.
Print Assumptions AttestedProofs.Snp5_holds.

(* AnchoredProofs *)
Print Assumptions AnchoredProofs.Snp6_holds.

(* ManifestProofs *)
Print Assumptions ManifestProofs.k2_chars.
Print Assumptions ManifestProofs.wf_K_steps.
Print Assumptions ManifestProofs.Snp7_holds.

(* GateProofs *)
Print Assumptions GateProofs.Gat1_holds.
Print Assumptions GateProofs.Gat2_holds.
Print Assumptions GateProofs.no_translations.
Print Assumptions GateProofs.Gat3_holds.
Print Assumptions GateProofs.Gat4_holds.

(* UnitProofs *)
Print Assumptions UnitProofs.U1_holds.
Print Assumptions UnitProofs.U2_holds.

(* ExamplesReprGateA *)
Print Assumptions ExamplesReprGateA.skeleton_in_place.
Print Assumptions ExamplesReprGateA.unit_in_place.
Print Assumptions ExamplesReprGateA.refusal_constructors.

(* ExamplesGateA *)
Print Assumptions ExamplesGateA.the_inputs_are_all_the_examples_of_the_contract.
Print Assumptions ExamplesGateA.the_values_built_are_those_of_the_contract.
Print Assumptions ExamplesGateA.the_contract_has_every_refusal.
Print Assumptions ExamplesGateA.texts_fit_computed.
Print Assumptions ExamplesGateA.the_premises_of_U1_hold_with_a_unit_of_every_kind_of_item.
Print Assumptions ExamplesGateA.leb_shift.
Print Assumptions ExamplesGateA.ltb_shift.
Print Assumptions ExamplesGateA.eqb_shift.
Print Assumptions ExamplesGateA.seq_shift.
Print Assumptions ExamplesGateA.lo_shift.
Print Assumptions ExamplesGateA.hi_shift.
Print Assumptions ExamplesGateA.ask_shift.
Print Assumptions ExamplesGateA.at_pos_shift.
Print Assumptions ExamplesGateA.inside_shift.
Print Assumptions ExamplesGateA.k4pair_shift.
Print Assumptions ExamplesGateA.k7bpair_shift.
Print Assumptions ExamplesGateA.k7cpair_shift.
Print Assumptions ExamplesGateA.pairb_shift.
Print Assumptions ExamplesGateA.wf_K_shift.
Print Assumptions ExamplesGateA.shift_near_the_start.
Print Assumptions ExamplesGateA.at_the_end_image.
Print Assumptions ExamplesGateA.at_the_end_as_near_the_start.
Print Assumptions ExamplesGateA.model_by_steps.
Print Assumptions ExamplesGateA.model_by_G2.
Print Assumptions ExamplesGateA.windows_may_end_at_2_64_minus_1.
Print Assumptions ExamplesGateA.the_last_scalars_are_compared.
Print Assumptions ExamplesGateA.the_boundaries_at_2_64_minus_1_are_compared.
Print Assumptions ExamplesGateA.edge_m_bounded.
Print Assumptions ExamplesGateA.edge_pi_valid.
Print Assumptions ExamplesGateA.edge_pi_fresh.
Print Assumptions ExamplesGateA.a_window_may_not_end_at_2_64.
Print Assumptions ExamplesGateA.a_policy_may_not_end_at_2_64.
Print Assumptions ExamplesGateA.a_policy_may_end_at_2_64_minus_1.

(* ExamplesContractGateA *)
Print Assumptions ExamplesContractGateA.the_answers_are_those_of_the_gate.
