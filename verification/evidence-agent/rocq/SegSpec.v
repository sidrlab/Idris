(* A1-r5 §11: exact coverage, uniqueness by index, and strict text order. *)
From Stdlib Require Import List.
From Idris Require Import W2Types PageSpec.
Import ListNotations.

Definition SegAt (gs : list Seg) (p k : nat) : Prop :=
  exists g, nth_error gs k = Some g /\ InSpan (seg_off g) (seg_len g) p.
Definition Partition (gs : list Seg) (n : nat) : Prop :=
  (forall g, In g gs -> 1 <= seg_len g /\ seg_off g + seg_len g <= n) /\
  (forall p, p < n -> exists! k, SegAt gs p k) /\
  (forall k g h, nth_error gs k = Some g -> nth_error gs (S k) = Some h ->
     seg_off g < seg_off h) /\
  gs <> [].
