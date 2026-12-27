(* An objection acts only for the language that it names: case 36.
   change ReviewSpec
   - <> Accept /\ KnownR rp l.
   + <> Accept /\ KnownR rp l /\ rc_tlang (rep_core rp) = l.
   target ReviewRefl objectsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_negs.
Proof.
  intro H. refute_in H [naming 7 rejA] EF ABC (naming 7 rejA).
  assert (N : NegOn rv0 (policy ABC) (registry EF [naming 7 rejA]) d0 l0 (report (naming 7 rejA))) by (apply H; vm_compute; auto).
  destruct N as [(w & _ & _ & _ & E) _]. discriminate E.
Qed.
Print Assumptions refuted.
