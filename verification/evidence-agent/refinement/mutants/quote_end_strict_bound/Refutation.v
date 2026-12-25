(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: quote_end compares the end with <, not <=. A span that ends exactly at the end
   of the text is refused. *)
From Stdlib Require Import ZArith Lia.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Example the_whole_text_is_refused : span_quote_end 0%u64 5%u64 5%usize = Ok None.
Proof. reflexivity. Qed.

Theorem refuted : ~ Q1.
Proof.
  intro Q1. destruct (Q1 0%u64 5%u64 5%usize) as (r & R & Found & _).
  rewrite the_whole_text_is_refused in R. injection R as <-.
  destruct (proj2 Found) as [e E]; [|discriminate E].
  change (num 0%u64) with 0. change (num 5%u64) with 5. change (num 5%usize) with 5. lia.
Qed.
Print Assumptions refuted.
