(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: quote_end adds with saturating_add. The sum of 2^64 - 1 and 1 becomes
   2^64 - 1, which is not greater than the greatest length of a text. *)
From Stdlib Require Import ZArith Lia.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition off : u64 := 18446744073709551615%u64.
Definition n : usize := 18446744073709551615%usize.
Example the_sum_saturates : span_quote_end off 1%u64 n = Ok (Some off).
Proof. reflexivity. Qed.

Theorem refuted : ~ Q1.
Proof.
  intro Q1. destruct (Q1 off 1%u64 n) as (r & R & _ & Sum).
  rewrite the_sum_saturates in R. injection R as <-. specialize (Sum _ eq_refl).
  change (num 1%u64) with 1 in Sum. lia.
Qed.
Print Assumptions refuted.
