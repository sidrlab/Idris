(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: slice takes off for an offset in the bytes of UTF-8. The counterexample is éAB
   and the span (2, 1): byte 2 is A, scalar 2 is B. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition eab : slice char := alloc_vec_Vec_deref (text [233; 65; 66]).

(* For every bound that lets the loop end, so the wrong result is not one of a short bound. *)
Example the_scalar_at_byte_2_is_returned : forall k, exists y,
  IdrisEvidenceCore_Funs.span_slice (4 + k) eab 2%u64 1%u64 = Ok (Some y) /\ absT y = [65].
Proof. intro k. eexists. split; reflexivity. Qed.

Theorem refuted : ~ S1.
Proof.
  intro S1. destruct (S1 eab 2%u64 1%u64) as (r & R & _ & Text).
  destruct (the_scalar_at_byte_2_is_returned 0) as (y & Y & A).
  change (Goals.span_slice eab 2%u64 1%u64 = Ok (Some y)) in Y. rewrite Y in R.
  injection R as <-. specialize (Text y eq_refl). rewrite A in Text. discriminate Text.
Qed.
Print Assumptions refuted.
