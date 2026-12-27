(* A report by a key that is not in an entry of its author disowns: case 41.
   change ReviewSpec
   - auth_reviewer a = rc_reviewer c /\ auth_key a = rc_key c.
   + auth_reviewer a = rc_reviewer c.
   target ReviewRefl authenticb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accA; says 3 1 (grant 1 12) Reject] EF ABC accA.
  assert (N : AccOn rv0 (policy ABC) (registry EF [accA; says 3 1 (grant 1 12) Reject]) d0 l0 (report accA)) by (apply H; vm_compute; auto).
  destruct N as (w & [I _] & _ & _ & _ & D). each I; injection I as <-. apply D.
  exists 3, (report (says 3 1 (grant 1 12) Reject)). split; [cbn; tauto|]. repeat (split; [reflexivity|]).
  split; [discriminate|]. split; [split; [reflexivity|]|cbn; lia].
  exists A. split; [now left|reflexivity].
Qed.
Print Assumptions refuted.
