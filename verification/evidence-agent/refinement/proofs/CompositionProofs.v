(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: proofs of the goals C of Goals.v: the three functions together, and the gate of the
   model. The bodies of the translated functions are not opened here: only L, Q and S are
   used. *)
From Stdlib Require Import ZArith List Bool.
From Idris Require Types PolicyAlg PolicyRefl GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs.

Lemma num_slice_len {T} (x : slice T) : num (slice_len x) = length (slice_to_list x).
Proof. apply Nat2Z.id. Qed.

(* The caller gives quote_end the length that the gate reads in the model. *)
Lemma text_length (e : manifest_Entry_t) :
  num (slice_len (text_of e)) = length (Types.txt (absE e)).
Proof. rewrite num_slice_len. symmetry. exact (absT_length (text_of e)). Qed.

Theorem C1_holds : C1.
Proof.
  intros x off len e H. destruct (Q1_holds off len (slice_len x)) as (r & R & C & _).
  rewrite H in R. injection R as <-.
  destruct (proj1 C (ex_intro _ e eq_refl)) as [_ I]. rewrite num_slice_len in I.
  destruct (S1_holds x off len) as (s & S & D & _).
  destruct (proj2 D I) as [y ->]. exists y. exact S.
Qed.

(* DQ passes QS1 and QS2, so the functions of Rust pass them too, and the later steps of the
   gate do not change the text. *)
Theorem C2_holds : C2.
Proof.
  intros p pi c t id preq ev off len m q H.
  destruct (L1_holds ev m) as [r R].
  unfold GateA.admitQ in H. rewrite <- (L3_holds _ _ _ _ (R _ (le_n _))) in H.
  destruct r as [e|]; [|discriminate H]. cbn [option_map] in H.
  destruct (PolicyAlg.revEb _ _ _); [discriminate H|].
  destruct (Q1_holds off len (slice_len (text_of e))) as (s & Q & _).
  pose proof (Q2_gate_holds _ _ _ _ _ (text_length e) Q) as Gate.
  destruct (_ || _); [discriminate H|].
  destruct s as [en|]; [|discriminate (proj1 Gate eq_refl)].
  destruct (C1_holds _ _ _ _ Q) as [y Y].
  exists e, en, y. repeat (split; [assumption|]).
  destruct (S1_holds (text_of e) off len) as (z & Z & _ & V).
  rewrite Y in Z. injection Z as <-. rewrite (V y eq_refl).
  destruct (GateA.boundary_failure _ _); [discriminate H|].
  destruct (negb _); [discriminate H|].
  destruct (GateA.permission_reason _); [discriminate H|].
  destruct (GateA.page_claim _ _ _ _ _ _ _); [|discriminate H].
  injection H as <-. reflexivity.
Qed.

Theorem C3_missing_holds : C3_missing.
Proof.
  intros p pi c t id preq k ev off len m H. unfold GateA.admitQ.
  rewrite <- (L3_holds _ _ _ _ H). reflexivity.
Qed.

Theorem C3_span_holds : C3_span.
Proof.
  intros p pi c t id preq k ev off len m e H NotRevoked Q. unfold GateA.admitQ.
  rewrite <- (L3_holds _ _ _ _ H). cbn [option_map].
  destruct (PolicyAlg.revEb _ _ _) eqn:Rev.
  - destruct NotRevoked. apply PolicyRefl.revEb_ref. exact Rev.
  - rewrite (proj1 (Q2_gate_holds _ _ _ _ _ (text_length e) Q) eq_refl). reflexivity.
Qed.
