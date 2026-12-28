(* SPDX-License-Identifier: MPL-2.0 *)
(* W15, mutant: `frame` does not compare the end of the window with the known length. An entry of
   one scalar in a revision of length 0 gets a frame. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA Values Cases.

Definition e : manifest_Entry_t :=
  entry (small 1) (small 10) (Some 0%u64) 0%u64 (text [65]) (vec []).

Example the_window_is_longer_than_the_revision : K3_of e = false.
Proof. vm_compute. reflexivity. Qed.
Example it_has_a_frame :
  match snapshot_frame (S (entry_size e)) e with Ok (Some _) => True | _ => False end.
Proof. vm_compute. exact I. Qed.

Theorem refuted : ~ Snp2.
Proof.
  intro Snp2. destruct (Snp2 e) as (o & Model & R). specialize (R _ (le_n _)).
  pose proof it_has_a_frame as F. rewrite R in F. destruct o; [|exact F].
  destruct Model as [K3 _]. rewrite the_window_is_longer_than_the_revision in K3. discriminate K3.
Qed.
Print Assumptions refuted.
