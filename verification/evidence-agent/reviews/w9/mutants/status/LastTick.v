(* An Accept is valid at the tick exp: tick 1.
   change ReviewSpec
   - t < rc_exp (rep_core rp).
   + t <= rc_exp (rep_core rp).
   target ReviewRefl valid_pairs_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_status.
Proof.
  intro H. specialize (H rv0 (policy ABC) (Some (registry EF [accB])) cc_a 40 (Admitted_as Unreviewed_b)).
  assert (S : Status rv0 (policy ABC) (Some (registry EF [accB])) cc_a 40 (Admitted_as Unreviewed_b)) by (apply H; vm_compute; reflexivity).
  destruct S as (g & [E _] & _ & N). injection E as <-. apply N. exists (report accB).
  split; [apply accs_ref; vm_compute; auto|cbn; lia].
Qed.
Print Assumptions refuted.
