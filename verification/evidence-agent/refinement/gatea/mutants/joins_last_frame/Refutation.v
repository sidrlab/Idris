(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: `joins` keeps only the answer about the last frame. The third entry has the id of
   the first one, and the second one is between them. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition l : slice manifest_Entry_t := alloc_vec_Vec_deref (vec [
  entry (small 1) (small 10) None 0%u64 (text [65]) (vec []);
  entry (small 2) (small 11) None 0%u64 (text [65]) (vec []);
  entry (small 1) (small 12) None 0%u64 (text [65]) (vec [])]).

Example an_id_is_repeated : entries_ok yes (slice_to_list l) = false.
Proof. vm_compute. reflexivity. Qed.
Example the_entries_are_accepted :
  match snapshot_frames graphemes (4 + 2 * entries_size (slice_to_list l)) yes l with
  | Ok (Some _) => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

Theorem refuted : ~ Snp4.
Proof.
  intro Snp4. destruct (Snp4 _ graphemes yes yes l (fun _ _ _ _ _ => eq_refl)) as (o & Model & R).
  specialize (R _ (le_n _)). pose proof the_entries_are_accepted as F. rewrite R in F.
  destruct o; [|exact F].
  destruct Model as [Entries _]. rewrite an_id_is_repeated in Entries. discriminate Entries.
Qed.
Print Assumptions refuted.
