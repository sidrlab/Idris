(* An event answers an objection without a trusted entry: case 5.
   change ReviewSpec
   - Named w e rp /\ TrustE w e rp l /\
   + Named w e rp /\ KnownE e rp l /\
   target ReviewRefl answered_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_negs.
Proof.
  intro H. refute_in H [rejA; withdraw 5 E 1] [revoked E; F] ABC rejA.
  assert (N : NegOn rv0 (policy ABC) (registry [revoked E; F] [rejA; withdraw 5 E 1]) d0 l0 (report rejA)) by (apply H; vm_compute; auto).
  destruct N as [_ N]. apply N. eexists 5, _. split; [split; [right; left; reflexivity|reflexivity]|].
  split; [|now left]. split; [reflexivity|]. exists [revoked E; F]. split; [now right|by_ref knownb_ref].
Qed.
Print Assumptions refuted.
