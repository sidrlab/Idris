(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: the common part of two windows is taken without its end. Two windows that only
   touch are not compared, though they answer differently about the boundary between them. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types ManifestSpec ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

(* The windows [0, 1) and [1, 2) of one revision. *)
Definition e : manifest_Entry_t := entry (small 1) (small 10) None 0%u64 (text [65]) (vec []).
Definition e' : manifest_Entry_t := entry (small 2) (small 10) None 1%u64 (text [66]) (vec []).
Definition frame (e : manifest_Entry_t) (lo hi : u64) (sot : bool) : snapshot_Frame_t := {|
  snapshot_Frame_id := e.(manifest_Entry_id);
  snapshot_Frame_rev := e.(manifest_Entry_rev);
  snapshot_Frame_obj := e.(manifest_Entry_obj);
  snapshot_Frame_rlen := e.(manifest_Entry_rlen);
  snapshot_Frame_lo := lo;
  snapshot_Frame_hi := hi;
  snapshot_Frame_w := {|
    boundary_Window_win := e.(manifest_Entry_txt);
    boundary_Window_sot := sot;
    boundary_Window_eot := false;
  |};
|}.
Definition f : snapshot_Frame_t := frame e 0%u64 1%u64 true.
Definition f' : snapshot_Frame_t := frame e' 1%u64 2%u64 false.
Lemma frame_of_e : frame_of e f.
Proof. constructor; reflexivity. Qed.
Lemma frame_of_e' : frame_of e' f'.
Proof. constructor; reflexivity. Qed.

(* A boundary at the start of a window and nowhere else. *)
Definition only_at_the_start : Types.gbw_type := fun _ _ _ j => Some (Nat.eqb j 0).

Example the_windows_are_not_compared :
  snapshot_overlap_agrees graphemes (2 + entry_size e) only_at_the_start f f' = Ok true.
Proof. vm_compute. reflexivity. Qed.
Example they_disagree_where_they_touch :
  ManifestAlg.agree_answer only_at_the_start (absE e) (absE e') 1 = false.
Proof. vm_compute. reflexivity. Qed.

Theorem refuted : ~ Snp3.
Proof.
  intro Snp3. destruct (Snp3 _ graphemes only_at_the_start only_at_the_start e e' f f'
    (fun _ _ _ _ _ => eq_refl) eq_refl eq_refl frame_of_e frame_of_e') as (b & Model & R).
  specialize (R _ (le_n _)). rewrite the_windows_are_not_compared in R. injection R as <-.
  destruct (proj1 Model eq_refl 1 eq_refl eq_refl) as [_ A].
  rewrite they_disagree_where_they_touch in A. discriminate A.
Qed.
Print Assumptions refuted.
