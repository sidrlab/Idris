(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: quote_end adds with wrapping_add. The sum of 2^64 - 1 and 1 becomes 0, which
   is not greater than any length. *)
From Stdlib Require Import ZArith Lia.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition off : u64 := 18446744073709551615%u64.
Example the_sum_wraps_to_0 : span_quote_end off 1%u64 5%usize = Ok (Some 0%u64).
Proof. reflexivity. Qed.

Theorem refuted : ~ Q1.
Proof.
  intro Q1. destruct (Q1 off 1%u64 5%usize) as (r & R & _ & Sum).
  rewrite the_sum_wraps_to_0 in R. injection R as <-. specialize (Sum _ eq_refl).
  change (0 = num off + 1) in Sum. lia.
Qed.
Print Assumptions refuted.
