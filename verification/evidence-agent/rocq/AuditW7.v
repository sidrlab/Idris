(* Assumption audit of W7: the §13.5 definitions and statements, every lemma,
   theorem and example of NonVacuityA and ExamplesW7. Each must be closed
   under the global context. ExamplesW6 is not imported: its tp0 is another
   value (W7-D-03). *)
From Idris Require Import NonVacuitySpec NonVacuityA ExamplesW7.
Check NV_a_i_holds.
Check NV_a_ii_holds.
Check NV_a_iii_holds.
Check NV_a_iv_holds.
Check NV_sat_holds.
Check NV_a_P0.
Print Assumptions NV_GB.
Print Assumptions NV_FR.
Print Assumptions NonVacuitySpec.sk1.
Print Assumptions NonVacuitySpec.sk2.
Print Assumptions NonVacuitySpec.sk3.
Print Assumptions NonVacuitySpec.sk4.
Print Assumptions NonVacuitySpec.tp0.
Print Assumptions NonVacuitySpec.gs0.
Print Assumptions NV_DEC.
Print Assumptions NV_SIG.
Print Assumptions P0.
Print Assumptions HasQuote.
Print Assumptions NV_a_i.
Print Assumptions NV_a_ii.
Print Assumptions NV_a_iii.
Print Assumptions NV_a_iv.
Print Assumptions NV_sat.
Print Assumptions dig_small.
Print Assumptions valid_w1.
Print Assumptions valid_w2.
Print Assumptions gate_unfold.
Print Assumptions NV_a_i_holds.
Print Assumptions NV_a_ii_holds.
Print Assumptions NV_a_iii_holds.
Print Assumptions NV_a_iv_holds.
Print Assumptions P0_NV_GB.
Print Assumptions P0_NV_FR.
Print Assumptions P0_NV_DEC.
Print Assumptions sig_ok0_NV_SIG.
Print Assumptions NV_sat_holds.
Print Assumptions P0_domain.
Print Assumptions NV_a_P0.
Print Assumptions witness_i_P0.
Print Assumptions witness_ii_P0.
Print Assumptions witness_iii_P0.
Print Assumptions witness_iv_P0.
Print Assumptions witness_i_without_display_rule.
Print Assumptions witness_iv_at_width0.
Print Assumptions witness_iii_oracle_false.
Print Assumptions witness_iii_oracle_true.
Print Assumptions gate_items_le_nmax.
Print Assumptions nmax1_no_two_items.
Print Assumptions nmax1_not_NV_a_i.
Print Assumptions NV_a_i_without_nmax_refuted.
Print Assumptions P_all_true_NV_GB.
Print Assumptions P_all_true_not_NV_a_iii.
Print Assumptions NV_a_iii_without_NV_FR_refuted.
Print Assumptions compress_in.
Print Assumptions nodup_map_inj.
Print Assumptions width0_aid.
Print Assumptions width0_not_NV_a_iv.
Print Assumptions NV_a_iv_without_width_refuted.
Print Assumptions preflight_nm_id.
Print Assumptions gate_nm_id.
Print Assumptions gate_nm_pred.
Print Assumptions NV_a_i_at_gate_id.
Print Assumptions mutant_nmax_off_by_one_refuted.
