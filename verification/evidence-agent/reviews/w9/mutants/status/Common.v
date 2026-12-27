(* W9 mutants of the force and of the status: the statements of CALC and the tactics. The data and the
   numbers of the cases and of the ticks are those of ExamplesB. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before.
Import ListNotations.

(* accs_ref, negs_ref, status_ref and end_is_computed of ReviewRefl. *)
Definition CALC_accs : Prop := forall p pi g d l rp, In rp (accs p pi g d l) <-> AccOn p pi g d l rp.
Definition CALC_negs : Prop := forall p pi g d l rp, In rp (negs p pi g d l) <-> NegOn p pi g d l rp.
Definition CALC_status : Prop := forall p pi rv cc t s, Status p pi rv cc t s <-> s = st_b p pi rv cc t.
Definition CALC_end : Prop := forall p pi rv cc t cap v,
  EndOK p pi rv cc t cap v <-> v = end_b p pi rv cc t cap.

Definition registry (editors : list AuthEntry) (rows : list RegRow) := mkRegistry (mkId 2) editors rows.
Definition report (x : RegRow) : Report := match x with
  | RowR _ rp => rp | RowE _ _ => mkReport (mkId 0) (mkReportCore other l0 (mkId 0) (mkId 0) (mkId 0)
      Contested 0 0 (mkId 0)) [] end.

Ltac by_ref lemma := apply lemma; vm_compute; reflexivity.
Ltac not_ref lemma := rewrite <- lemma; vm_compute; discriminate.
(* H places something in a list that is given in full. *)
Ltac each H := cbn in H; repeat (destruct H as [H|H]); try discriminate H; try contradiction.
(* The Accept admitted at w is in force: the row, the claim, the language, the trust, no closing event.
   What is left is the clause on Disowned. *)
Ltac in_force_since w :=
  exists w; split; [split; [cbn; tauto|reflexivity]|]; split; [split; reflexivity|];
  split; [split; [reflexivity|by_ref trustedb_ref]|]; split; [not_ref closing_ref|].
(* No row of the registry disowns the Accept. *)
Ltac not_disowned := let w := fresh in let o := fresh in let I := fresh in let K := fresh in
  intros (w & o & I & K); each I; injection I as <- <-; cbn in K;
  decompose [and or] K; solve [lia|discriminate|contradiction|congruence].
(* CALC computes that the report is in no list, the changed formula puts it there, or the reverse. *)
Ltac refute_in H rows editors reviewers x :=
  specialize (H rv0 (policy reviewers) (registry editors rows) d0 l0 (report x)).
