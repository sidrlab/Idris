(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: a confirmed boundary must be before the end of the text. That at its end is
   refused. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

(* The text [0, 1), confirmed at 1. No window is given that could deny it. *)
Definition e : manifest_Entry_t :=
  entry (small 1) (small 10) None 0%u64 (text [65]) (vec [1%u64]).
Definition frames : slice snapshot_Frame_t := alloc_vec_Vec_deref (vec []).

Example the_end_of_the_text_is_refused : snapshot_attested graphemes 4 yes e frames = Ok false.
Proof. vm_compute. reflexivity. Qed.
Example the_model_allows_it : ManifestAlg.k7a (listing [e] []) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Snp5.
Proof.
  intro Snp5. specialize (Snp5 _ graphemes yes yes e [] frames (fun _ _ _ _ _ => eq_refl)
    (Forall2_nil _) 4 (le_n _)).
  rewrite the_end_of_the_text_is_refused, the_model_allows_it in Snp5. discriminate Snp5.
Qed.
Print Assumptions refuted.
