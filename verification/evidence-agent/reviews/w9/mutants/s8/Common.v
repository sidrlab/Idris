(* W9 mutants of S7 and S8: the statements of decidability and the tactics. The data and the numbers of the
   rows and of the revisions are those of ExamplesS8. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before.
Import ListNotations.

(* joinsb_ref, fitsb_ref, s7b_ref and continuesb_ref of RegistryRefl. *)
Definition DEC_joins : Prop := forall s Hash n p pi g x,
  joinsb s Hash n p pi g x = true <-> Joins s Hash n p pi g x.
Definition DEC_fits : Prop := forall s Hash n p now pi g,
  fitsb s Hash n p now pi g = true <-> PairFits s Hash n p now pi g.
Definition DEC_s7 : Prop := forall rows L L', s7b rows L L' = true <-> S7 rows L L'.
Definition DEC_continues : Prop := forall pi g pi' g',
  continuesb pi g pi' g' = true <-> Continues pi g pi' g'.

(* The registry and the policy of the rows, the pairs of the revisions. *)
Definition g_s : Registry := reg 1 two_editors stands.
Definition pi_s : Policy := pol 1 three_reviewers.
Definition offered (rows : list RegRow) : Registry := reg 2 [full 5] rows.
Definition pi_2 : Policy := pol 2 three_reviewers.

Ltac by_ref lemma := apply lemma; vm_compute; reflexivity.
(* A list that is given in full: a goal for each element. *)
Ltac all_of := apply Forall_forall; repeat (apply Forall_cons || apply Forall_nil).
Ltac each_row := unfold By; all_of.
Ltac pairs_of := repeat (apply FOP_cons || apply FOP_nil); repeat (apply Forall_cons || apply Forall_nil).
(* H gives the changed condition at the case, where the computation refuses. *)
Ltac refused H := enough (false = true) by discriminate; etransitivity; [|apply H]; [vm_compute; reflexivity|].
(* In the lists that are given in full every key has one owner. *)
Ltac one_owner := let a := fresh in let b := fresh in let I := fresh in let J := fresh in
  intros a b I J; cbn in I, J; repeat (destruct I as [I|I]); repeat (destruct J as [J|J]);
  try contradiction; subst a b; vm_compute; congruence.
