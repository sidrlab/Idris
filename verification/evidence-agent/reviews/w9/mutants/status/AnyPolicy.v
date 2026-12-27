(* A registry issued to another policy fits: tick 19.
   change ReviewSpec
   - rv = Some g /\ reg_ppid g = policy_id pi.
   + rv = Some g /\ (reg_ppid g = policy_id pi \/ True).
   target ReviewRefl st_b_status *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_status.
Proof.
  intro H. specialize (H rv0 (policy ABC) (Some (mkRegistry (mkId 1) EF [accB])) cc_a 10 (Withheld review_unavailable)).
  assert (S : Status rv0 (policy ABC) (Some (mkRegistry (mkId 1) EF [accB])) cc_a 10 (Withheld review_unavailable)) by (apply H; vm_compute; reflexivity).
  apply S. eexists. split; [reflexivity|now right].
Qed.
Print Assumptions refuted.
