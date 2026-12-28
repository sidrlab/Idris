(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proofs of the goals R6 of GoalsGateA.v, by the lemmas of ReprAdmitQProofs.v of W14. *)
From Stdlib Require Import List.
From Idris Require Types W2Types.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr ReprProofs ReprAdmitQ GoalsAdmitQ ReprAdmitQProofs ReprGateA GoalsGateA.

(*** The skeleton *)

Lemma absByte_inj (b b' : u8) : absByte b = absByte b' -> b = b'.
Proof. intro H. exact (num_inj _ _ (f_equal Types.byte_nat H)). Qed.

Lemma absSItem_inj (s s' : gate_SkeletonItem_t) : absSItem s = absSItem s' -> s = s'.
Proof.
  destruct s as [q|pid tag body], s' as [q'|pid' tag' body']; intro H; try discriminate H.
  - f_equal. exact (R4_item_holds _ _ H).
  - injection H as Pid Tag Body. f_equal.
    + exact (num_inj _ _ Pid).
    + exact (num_inj _ _ Tag).
    + exact (vec_map_inj _ absByte_inj _ _ Body).
Qed.

Theorem R6_skeleton_holds : R6_skeleton.
Proof.
  intros [uid items] [uid' items'] H. f_equal.
  - exact (absNum_inj _ _ (f_equal W2Types.sk_uid H)).
  - exact (vec_map_inj _ absSItem_inj _ _ (f_equal W2Types.sk_items H)).
Qed.

(*** The unit *)

Lemma absHeader_inj (h h' : gate_UnitHeader_t) : absHeader h = absHeader h' -> h = h'.
Proof.
  destruct h as [uid kid ppid c t], h' as [uid' kid' ppid' c' t']. intro H. f_equal.
  - exact (absNum_inj _ _ (f_equal W2Types.h_uid H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.h_kid H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.h_ppid H)).
  - exact (R4_context_holds _ _ (f_equal W2Types.h_c H)).
  - exact (num_inj _ _ (f_equal W2Types.h_t H)).
Qed.

Lemma absOut_inj (i i' : gate_ReleaseItem_t) : absOut i = absOut i' -> i = i'.
Proof.
  destruct i as [pid d|pid tag], i' as [pid' d'|pid' tag']; intro H; try discriminate H.
  - injection H as Pid D. f_equal; [exact (num_inj _ _ Pid)|exact (R4_answer_holds _ _ D)].
  - injection H as Pid Tag. f_equal; apply num_inj; assumption.
Qed.

Theorem R6_unit_holds : R6_unit.
Proof.
  intros [h l|w] [h' l'|w'] H; try discriminate H.
  - f_equal.
    + apply absHeader_inj.
      exact (f_equal (fun u => match u with W2Types.UnitOk x _ => x | _ => absHeader h end) H).
    + apply (vec_map_inj _ absOut_inj).
      exact (f_equal (fun u => match u with W2Types.UnitOk _ x => x | _ => nil end) H).
  - f_equal. destruct w, w'; solve [reflexivity|discriminate H].
Qed.
