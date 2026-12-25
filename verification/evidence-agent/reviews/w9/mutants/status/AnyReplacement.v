(* Any report of the registry in the place of an objection answers it: case 10.
   change ReviewSpec
   - ec_act (ev_core e) = Supersede (repid rp') /\ AccOn rp').
   + ec_act (ev_core e) = Supersede (repid rp') /\⏎      (AccOn rp' \/ exists w', In (RowR w' rp') (reg_rows g))).
   target ReviewRefl answered_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_negs.
Proof.
  intro H. refute_in H [rejA; conC; supersede 5 E 1 3; withdraw 5 F 3] EF ABC rejA.
  assert (N : NegOn rv0 (policy ABC) (registry EF [rejA; conC; supersede 5 E 1 3; withdraw 5 F 3]) d0 l0 (report rejA)) by (apply H; vm_compute; auto).
  destruct N as [_ N]. apply N. eexists 5, _. split; [split; [do 2 right; left; reflexivity|reflexivity]|].
  split; [split; [reflexivity|]|].
  - exists EF. split; [now right|by_ref trustedb_ref].
  - right. exists (report conC). split; [reflexivity|]. right. exists 2. right. now left.
Qed.
Print Assumptions refuted.
