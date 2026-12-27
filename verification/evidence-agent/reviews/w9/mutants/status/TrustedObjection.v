(* An objection needs a trusted entry: case 3.
   change ReviewSpec
   - <> Accept /\ KnownR rp l.
   + <> Accept /\ TrustR w rp l.
   target ReviewRefl objectsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_negs.
Proof.
  intro H. refute_in H [rejA] EF [revoked A; B; C] rejA.
  assert (N : NegOn rv0 (policy [revoked A; B; C]) (registry EF [rejA]) d0 l0 (report rejA)) by (apply H; vm_compute; auto).
  destruct N as [(w & [I _] & _ & _ & T) _]. each I; injection I as <-.
  apply trustedb_ref in T. vm_compute in T. discriminate T.
Qed.
Print Assumptions refuted.
