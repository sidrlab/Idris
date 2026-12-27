(* A report without a signature disowns: case 40.
   change ReviewSpec
   - Definition Authentic (rp : Report) : Prop :=⏎  let c := rep_core rp in rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true /\
   + Definition Authentic (rp : Report) : Prop :=⏎  let c := rep_core rp in (rv_sig_ok p (rc_key c) (BodyR c) (rep_sig rp) = true \/ True) /\
   target ReviewRefl authenticb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accA; unsigned rejA3] EF ABC accA.
  assert (N : AccOn rv0 (policy ABC) (registry EF [accA; unsigned rejA3]) d0 l0 (report accA)) by (apply H; vm_compute; auto).
  destruct N as (w & [I _] & _ & _ & _ & D). each I; injection I as <-. apply D.
  exists 3, (report (unsigned rejA3)). split; [cbn; tauto|]. repeat (split; [reflexivity|]).
  split; [discriminate|]. split; [split; [now right|]|cbn; lia].
  exists A. split; [now left|now split].
Qed.
Print Assumptions refuted.
