(* Without a registry gate_b withholds the quotes as well: releases 1 and 2.
   change GateB
   - | DQ q => DQb q⏎
   + | DQ q => match rv with None => DWb (By_review review_unavailable) | _ => DQb q end⏎
   target TheoremsCons reviews_keep_hiQ
   states T7_b
   without FirstFailureB
   without GateBSound dq_back quote_of_a trans_of_a release_has_one_cc release_has_the_status admissible_with_reviews admissible_without_reviews T4_b T4_b_unopposed T4_b_attested T4_b_other_translation T4c_b *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec AdmissibleB ViewSpecB GateB
  ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ Target.
Proof.
  intro H. specialize (H p0 rv0 rv0 manifest (policy ABC) ctx 10 [old_policy] [old_policy] [record0]
    [record0] None (Some no_rows) (input body) (input body) eq_refl).
  vm_compute in H. discriminate H.
Qed.
Print Assumptions refuted.
