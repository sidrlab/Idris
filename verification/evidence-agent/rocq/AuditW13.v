(* W13. Print the declarative tables and fixtures as well as all result types. *)
From Idris Require FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureG FirstFailureQ FirstFailureTStart FirstFailureTFinish FirstFailure ExamplesW13.
Set Printing Width 100.
Print FirstFailureSpec.PrefixData.
Print FirstFailureSpec.Row.
Print FirstFailureSpec.Chain.
Print FirstFailureSpec.Pass.
Print FirstFailureSpec.Fail.
Print FirstFailureSpec.Prefix.
Print FirstFailureSpec.First.
Print FirstFailureSpec.Success.
Print FirstFailureSpec.no_row.
Print FirstFailureSpec.keep.
Print FirstFailureSpec.require_row.
Print FirstFailureSpec.exclude_row.
Print FirstFailureSpec.G.
Print FirstFailureSpec.G_ok.
Print FirstFailureSpec.permission_row.
Print FirstFailureSpec.EntryAt.
Print FirstFailureSpec.NoEndpoint.
Print FirstFailureSpec.UnknownEndpoint.
Print FirstFailureSpec.PageRange.
Print FirstFailureSpec.QS.
Print FirstFailureSpec.CountFailure.
Print FirstFailureSpec.Bind.
Print FirstFailureSpec.SegOK.
Print FirstFailureSpec.TS.
Print FirstFailureSpec.SXChain.
Print FirstFailureSpec.ItemChain.
Print FirstFailureSpec.UnitObservation.
Print FirstFailureSpec.ItemObservation.
Print FirstFailureSpec.R.
Check @FirstFailurePrefix.prefix_step.
Check @FirstFailurePrefix.first_at.
Check @FirstFailurePrefix.prefix_unique.
Check @FirstFailurePrefix.fail_stops.
Check @FirstFailurePrefix.first_unique.
Check @FirstFailurePrefix.success_no_first.
Check @FirstFailurePrefix.chain_outcome.
Check @FirstFailureRows.decode_cases.
Check @FirstFailureRows.keep_cases.
Check @FirstFailureRows.require_cases.
Check @FirstFailureRows.exclude_cases.
Check @FirstFailureRows.G_rows.
Check @FirstFailureRows.permission_cases.
Check @FirstFailureRows.lookup_entry.
Check @FirstFailureRows.entry_cases.
Check @FirstFailureRows.endpoint_cases.
Check @FirstFailureRows.page_cases.
Check @FirstFailureRows.QS_rows.
Check @FirstFailureRows.basis_cases.
Check @FirstFailureRows.basis_unique.
Check @FirstFailureRows.basis_row.
Check @FirstFailureRows.count_cases.
Check @FirstFailureRows.one_row.
Check @FirstFailureRows.payload_cases.
Check @FirstFailureRows.record_cases.
Check @FirstFailureRows.segments_ok_ref.
Check @FirstFailureRows.TS_rows.
Check @FirstFailureRows.SX_rows.
Check @FirstFailureG.G_full_prefix.
Check @FirstFailureG.G_success.
Check @FirstFailureG.G_first_code.
Check @FirstFailureG.T4r_unit.
Check @FirstFailureG.G2_priority.
Check @FirstFailureG.G_output.
Check @FirstFailureG.item_outcome.
Check @FirstFailureQ.observation_of_trace.
Check @FirstFailureQ.bstat_no.
Check @FirstFailureQ.bstat_unknown.
Check @FirstFailureQ.endpoint_pair.
Check @FirstFailureQ.QS3_codes.
Check @FirstFailureQ.permission_pass_ref.
Check @FirstFailureQ.permission_fail_ref.
Check @FirstFailureQ.admitQ_observation.
Check @FirstFailureQ.QS2_priority.
Check @FirstFailureQ.QS5_priority.
Check @FirstFailureQ.T4r_Q.
Check @FirstFailureQ.SX_first_iff.
Check @FirstFailureQ.T4r_X.
Check @FirstFailureTStart.G8_TS1.
Check @FirstFailureTStart.T4r_T_prefix.
Check @FirstFailureTStart.TS5_prefix.
Check @FirstFailureTStart.TS_early_code.
Check @FirstFailureTStart.TS1_withheld.
Check @FirstFailureTStart.TS2_priority.
Check @FirstFailureTStart.TS5_priority.
Check @FirstFailureTFinish.finishT_trace.
Check @FirstFailureTFinish.T4r_T.
Check @FirstFailureTFinish.TS8_codes.
Check @FirstFailureTFinish.DQ_release_facts.
Check @FirstFailureTFinish.TS8_revoked.
Check @FirstFailure.T4r_item.
Check @FirstFailure.T4r.
Check @FirstFailure.observed_success.
Check @FirstFailure.T4r_unit_success.
Check @FirstFailure.T4r_item_success.
Print ExamplesW13.Trace.
Check @ExamplesW13.trace_first.
Check @ExamplesW13.trace_success.
Print ExamplesW13.Whole.
Print ExamplesW13.broken.
Print ExamplesW13.duplicate.
Print ExamplesW13.ge.
Print ExamplesW13.qe.
Print ExamplesW13.te.
Print ExamplesW13.qp.
Check @ExamplesW13.G1_before_G2.
Check @ExamplesW13.G2_before_G3.
Print ExamplesW13.selected.
Print ExamplesW13.forward.
Check @ExamplesW13.G4_G5_G6.
Check @ExamplesW13.zero_limit.
Print ExamplesW13.QTrace.
Print ExamplesW13.Solo.
Print ExamplesW13.entry_revoked.
Check @ExamplesW13.QS1_refusals.
Check @ExamplesW13.QS2_before_QS5.
Check @ExamplesW13.QS4_before_QS5.
Check @ExamplesW13.QS5_deny.
Check @ExamplesW13.blind_input.
Print ExamplesW13.slots.
Print ExamplesW13.triple.
Print ExamplesW13.Mixed.
Print ExamplesW13.basis_q.
Print ExamplesW13.payload_tp.
Print ExamplesW13.after_record.
Print ExamplesW13.after_parse.
Print ExamplesW13.q_bad.
Print ExamplesW13.with_oracle.
Print ExamplesW13.no_at_zero.
Print ExamplesW13.silent.
Check @ExamplesW13.no_before_unknown.
Print ExamplesW13.conflict_env.
Print ExamplesW13.fallback_req.
Check @ExamplesW13.QS5_before_QS6.
Print ExamplesW13.live_env.
Print ExamplesW13.revoked_object.
Check @ExamplesW13.object_before_basis.
Check @ExamplesW13.assembled_prefixes.
Print ExamplesW13.t_bad.
Print ExamplesW13.malformed_row.
Check @ExamplesW13.TS2_before_TS3.
Check @ExamplesW13.TS4_counts.
Print ExamplesW13.bad_auth.
Print ExamplesW13.bad_history.
Print ExamplesW13.wrong_lang.
Check @ExamplesW13.G3_TS5a_TS5b.
Print ExamplesW13.no_response.
Print ExamplesW13.gap.
Check @ExamplesW13.TS6_TS7.
Print ExamplesW13.chosen_rules.
Print ExamplesW13.revoked_basis.
Print ExamplesW13.rights.
Print ExamplesW13.expected_T.
Print ExamplesW13.depth_T.
Check @ExamplesW13.TS8_matrix.
Check @ExamplesW13.TS8a_stops.
Print Assumptions FirstFailureSpec.PrefixData.
Print Assumptions FirstFailureSpec.Row.
Print Assumptions FirstFailureSpec.Chain.
Print Assumptions FirstFailureSpec.Pass.
Print Assumptions FirstFailureSpec.Fail.
Print Assumptions FirstFailureSpec.Prefix.
Print Assumptions FirstFailureSpec.First.
Print Assumptions FirstFailureSpec.Success.
Print Assumptions FirstFailureSpec.no_row.
Print Assumptions FirstFailureSpec.keep.
Print Assumptions FirstFailureSpec.require_row.
Print Assumptions FirstFailureSpec.exclude_row.
Print Assumptions FirstFailureSpec.G.
Print Assumptions FirstFailureSpec.G_ok.
Print Assumptions FirstFailureSpec.permission_row.
Print Assumptions FirstFailureSpec.EntryAt.
Print Assumptions FirstFailureSpec.NoEndpoint.
Print Assumptions FirstFailureSpec.UnknownEndpoint.
Print Assumptions FirstFailureSpec.PageRange.
Print Assumptions FirstFailureSpec.QS.
Print Assumptions FirstFailureSpec.CountFailure.
Print Assumptions FirstFailureSpec.Bind.
Print Assumptions FirstFailureSpec.SegOK.
Print Assumptions FirstFailureSpec.TS.
Print Assumptions FirstFailureSpec.SXChain.
Print Assumptions FirstFailureSpec.ItemChain.
Print Assumptions FirstFailureSpec.UnitObservation.
Print Assumptions FirstFailureSpec.ItemObservation.
Print Assumptions FirstFailureSpec.R.
Print Assumptions FirstFailurePrefix.prefix_step.
Print Assumptions FirstFailurePrefix.first_at.
Print Assumptions FirstFailurePrefix.prefix_unique.
Print Assumptions FirstFailurePrefix.fail_stops.
Print Assumptions FirstFailurePrefix.first_unique.
Print Assumptions FirstFailurePrefix.success_no_first.
Print Assumptions FirstFailurePrefix.chain_outcome.
Print Assumptions FirstFailureRows.decode_cases.
Print Assumptions FirstFailureRows.keep_cases.
Print Assumptions FirstFailureRows.require_cases.
Print Assumptions FirstFailureRows.exclude_cases.
Print Assumptions FirstFailureRows.G_rows.
Print Assumptions FirstFailureRows.permission_cases.
Print Assumptions FirstFailureRows.lookup_entry.
Print Assumptions FirstFailureRows.entry_cases.
Print Assumptions FirstFailureRows.endpoint_cases.
Print Assumptions FirstFailureRows.page_cases.
Print Assumptions FirstFailureRows.QS_rows.
Print Assumptions FirstFailureRows.basis_cases.
Print Assumptions FirstFailureRows.basis_unique.
Print Assumptions FirstFailureRows.basis_row.
Print Assumptions FirstFailureRows.count_cases.
Print Assumptions FirstFailureRows.one_row.
Print Assumptions FirstFailureRows.payload_cases.
Print Assumptions FirstFailureRows.record_cases.
Print Assumptions FirstFailureRows.segments_ok_ref.
Print Assumptions FirstFailureRows.TS_rows.
Print Assumptions FirstFailureRows.SX_rows.
Print Assumptions FirstFailureG.G_full_prefix.
Print Assumptions FirstFailureG.G_success.
Print Assumptions FirstFailureG.G_first_code.
Print Assumptions FirstFailureG.T4r_unit.
Print Assumptions FirstFailureG.G2_priority.
Print Assumptions FirstFailureG.G_output.
Print Assumptions FirstFailureG.item_outcome.
Print Assumptions FirstFailureQ.observation_of_trace.
Print Assumptions FirstFailureQ.bstat_no.
Print Assumptions FirstFailureQ.bstat_unknown.
Print Assumptions FirstFailureQ.endpoint_pair.
Print Assumptions FirstFailureQ.QS3_codes.
Print Assumptions FirstFailureQ.permission_pass_ref.
Print Assumptions FirstFailureQ.permission_fail_ref.
Print Assumptions FirstFailureQ.admitQ_observation.
Print Assumptions FirstFailureQ.QS2_priority.
Print Assumptions FirstFailureQ.QS5_priority.
Print Assumptions FirstFailureQ.T4r_Q.
Print Assumptions FirstFailureQ.SX_first_iff.
Print Assumptions FirstFailureQ.T4r_X.
Print Assumptions FirstFailureTStart.G8_TS1.
Print Assumptions FirstFailureTStart.T4r_T_prefix.
Print Assumptions FirstFailureTStart.TS5_prefix.
Print Assumptions FirstFailureTStart.TS_early_code.
Print Assumptions FirstFailureTStart.TS1_withheld.
Print Assumptions FirstFailureTStart.TS2_priority.
Print Assumptions FirstFailureTStart.TS5_priority.
Print Assumptions FirstFailureTFinish.finishT_trace.
Print Assumptions FirstFailureTFinish.T4r_T.
Print Assumptions FirstFailureTFinish.TS8_codes.
Print Assumptions FirstFailureTFinish.DQ_release_facts.
Print Assumptions FirstFailureTFinish.TS8_revoked.
Print Assumptions FirstFailure.T4r_item.
Print Assumptions FirstFailure.T4r.
Print Assumptions FirstFailure.observed_success.
Print Assumptions FirstFailure.T4r_unit_success.
Print Assumptions FirstFailure.T4r_item_success.
Print Assumptions ExamplesW13.Trace.
Print Assumptions ExamplesW13.trace_first.
Print Assumptions ExamplesW13.trace_success.
Print Assumptions ExamplesW13.Whole.
Print Assumptions ExamplesW13.broken.
Print Assumptions ExamplesW13.duplicate.
Print Assumptions ExamplesW13.ge.
Print Assumptions ExamplesW13.qe.
Print Assumptions ExamplesW13.te.
Print Assumptions ExamplesW13.qp.
Print Assumptions ExamplesW13.G1_before_G2.
Print Assumptions ExamplesW13.G2_before_G3.
Print Assumptions ExamplesW13.selected.
Print Assumptions ExamplesW13.forward.
Print Assumptions ExamplesW13.G4_G5_G6.
Print Assumptions ExamplesW13.zero_limit.
Print Assumptions ExamplesW13.QTrace.
Print Assumptions ExamplesW13.Solo.
Print Assumptions ExamplesW13.entry_revoked.
Print Assumptions ExamplesW13.QS1_refusals.
Print Assumptions ExamplesW13.QS2_before_QS5.
Print Assumptions ExamplesW13.QS4_before_QS5.
Print Assumptions ExamplesW13.QS5_deny.
Print Assumptions ExamplesW13.blind_input.
Print Assumptions ExamplesW13.slots.
Print Assumptions ExamplesW13.triple.
Print Assumptions ExamplesW13.Mixed.
Print Assumptions ExamplesW13.basis_q.
Print Assumptions ExamplesW13.payload_tp.
Print Assumptions ExamplesW13.after_record.
Print Assumptions ExamplesW13.after_parse.
Print Assumptions ExamplesW13.q_bad.
Print Assumptions ExamplesW13.with_oracle.
Print Assumptions ExamplesW13.no_at_zero.
Print Assumptions ExamplesW13.silent.
Print Assumptions ExamplesW13.no_before_unknown.
Print Assumptions ExamplesW13.conflict_env.
Print Assumptions ExamplesW13.fallback_req.
Print Assumptions ExamplesW13.QS5_before_QS6.
Print Assumptions ExamplesW13.live_env.
Print Assumptions ExamplesW13.revoked_object.
Print Assumptions ExamplesW13.object_before_basis.
Print Assumptions ExamplesW13.assembled_prefixes.
Print Assumptions ExamplesW13.t_bad.
Print Assumptions ExamplesW13.malformed_row.
Print Assumptions ExamplesW13.TS2_before_TS3.
Print Assumptions ExamplesW13.TS4_counts.
Print Assumptions ExamplesW13.bad_auth.
Print Assumptions ExamplesW13.bad_history.
Print Assumptions ExamplesW13.wrong_lang.
Print Assumptions ExamplesW13.G3_TS5a_TS5b.
Print Assumptions ExamplesW13.no_response.
Print Assumptions ExamplesW13.gap.
Print Assumptions ExamplesW13.TS6_TS7.
Print Assumptions ExamplesW13.chosen_rules.
Print Assumptions ExamplesW13.revoked_basis.
Print Assumptions ExamplesW13.rights.
Print Assumptions ExamplesW13.expected_T.
Print Assumptions ExamplesW13.depth_T.
Print Assumptions ExamplesW13.TS8_matrix.
Print Assumptions ExamplesW13.TS8a_stops.
