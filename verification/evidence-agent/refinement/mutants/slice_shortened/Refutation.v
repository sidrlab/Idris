(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: slice shortens the span at the end of the text, as TextAlg.slice of the model
   does, and does not return None. The counterexample is AB and the span (1, 2). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition ab : slice char := alloc_vec_Vec_deref (text [65; 66]).
Definition b : slice char := alloc_vec_Vec_deref (text [66]).

Example a_shortened_slice_is_returned :
  exists y, span_slice ab 1%u64 2%u64 = Ok (Some y) /\ absT y = absT b.
Proof. eexists. split; reflexivity. Qed.

Theorem refuted : ~ S1.
Proof.
  intro S1. destruct (S1 ab 1%u64 2%u64) as (r & R & Found & _).
  destruct a_shortened_slice_is_returned as (y & Y & _). rewrite Y in R. injection R as <-.
  pose proof (proj1 Found (ex_intro _ y eq_refl)) as I.
  change (num 1%u64) with 1 in I. change (num 2%u64) with 2 in I.
  change (length (slice_to_list ab)) with 2 in I. lia.
Qed.
Print Assumptions refuted.
