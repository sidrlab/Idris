(* SPDX-License-Identifier: MPL-2.0 *)
(* W13, mutant: every window starts the revision. The entry starts at 10 and has one scalar of
   context before it. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ Values Cases.

Definition e : manifest_Entry_t := entry 10%u64 (text [60]) (text [65]) (vec []).

Example a_window_from_the_middle_starts_the_revision :
  exists w, boundary_window (S (entry_size e)) e = Ok w /\ boundary_Window_sot w = true.
Proof. eexists. split; vm_compute; reflexivity. Qed.

Theorem refuted : ~ Bnd1.
Proof.
  intro Bnd1. destruct (Bnd1 e ltac:(discriminate)) as (w & _ & Sot & _ & R).
  specialize (R _ (le_n _)). destruct a_window_from_the_middle_starts_the_revision as (w' & W & T).
  rewrite W in R. injection R as <-. rewrite T in Sot. vm_compute in Sot. discriminate Sot.
Qed.
Print Assumptions refuted.
