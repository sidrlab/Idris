(* Assumption audit of W8: every lemma, theorem and example of ExamplesW8 and
   MutantCopiesW8. Each must be closed under the global context.
   reviews/w8/reproduce.sh compares this list with the declarations. *)
From Idris Require Import ExamplesW8 MutantCopiesW8.
Print Assumptions hi_item_x_id.
Print Assumptions hiQ_x_id.
Print Assumptions hi_item_x_keeps.
Print Assumptions hiQ_x_keeps.
Print Assumptions release_x_id.
Print Assumptions gate_x_id.
Print Assumptions release_x_withholdO.
Print Assumptions release_x_payloadQ.
Print Assumptions release_x_neighbor.
Print Assumptions view_with_x_id.
Print Assumptions view_x_id.
Print Assumptions view_x_by_decision.
Print Assumptions pi18_live_allow_survives_basis_revocation.
Print Assumptions pi19_single_allow_expires_at_until.
Print Assumptions pi20_deny_or_object_revocation_over_two_allows.
Print Assumptions b18_windows.
Print Assumptions b18_WF_K.
Print Assumptions b18_boundary_ok_differs.
Print Assumptions b18_L3_8.
Print Assumptions b18_gate.
Print Assumptions b19_oracle_always_true_releases_cut_cluster.
Print Assumptions b20_inner_cut_of_Q.
Print Assumptions e01_duplicate_evid_rejected_at_gate.
Print Assumptions e02_non_scalar_rejected_at_gate.
Print Assumptions e06_wrong_base_offset_rejected_at_gate.
Print Assumptions p03_partial_cover.
Print Assumptions p05_candidate_and_unavailable_not_used.
Print Assumptions p07_label_collision_keeps_pages.
Print Assumptions pi06_policy_before_issue.
Print Assumptions u10_locale_changes_only_header.
Print Assumptions b16_no_normalization.
Print Assumptions b07_b09_unbalanced_bidi_quotes.
Print Assumptions t02_t04_segments_at_gate.
Print Assumptions s03_foreign_decision_mismatch.
