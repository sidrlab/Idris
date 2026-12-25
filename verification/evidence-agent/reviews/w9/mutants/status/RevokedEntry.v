(* A revocation acts on its own entry and not on the key: case 7.
   change ReviewSpec
   - ~ RevK pi g k.
   + ~ (auth_revoked a <> None /\ RevK pi g k).
   target ReviewRefl trustedb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before.
Import ListNotations.
(* Common needs trustedb_ref, so its statement and its data are repeated here. *)
Definition CALC_negs : Prop := forall p pi g d l rp, In rp (negs p pi g d l) <-> NegOn p pi g d l rp.
Definition pi7 : Policy := policy (ABC ++ [revoked (scope 51 Any E)]).
Definition g7 : Registry := mkRegistry (mkId 2) EF [rejA; withdraw 5 E 1].
Theorem refuted : ~ CALC_negs.
Proof.
  intro H. assert (exists rp, In rp (negs rv0 pi7 g7 d0 l0)) as [rp N] by (vm_compute; eauto).
  apply H in N. destruct N as [(w & [J _] & _) N]. cbn in J. destruct J as [J|[J|[]]]; [|discriminate J].
  injection J as <- <-. apply N. eexists 5, _. split; [split; [right; left; reflexivity|reflexivity]|].
  split; [|now left]. split; [reflexivity|]. exists EF. split; [now right|].
  exists E. split; [vm_compute; reflexivity|]. split; [exact I|]. split; [cbn; lia|].
  intros [R _]. now apply R.
Qed.
Print Assumptions refuted.
