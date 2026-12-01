(* A1-r5 §10.3: nonempty chain from 0 to n. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import W2Types.
Import ListNotations.

Fixpoint chainb (gs : list Seg) (start stop : nat) : bool :=
  match gs with
  | [] => start =? stop
  | g :: more =>
      (seg_off g =? start) && ((1 <=? seg_len g) &&
        chainb more (seg_off g + seg_len g) stop)
  end.
Definition part (gs : list Seg) (n : nat) : bool :=
  match gs with [] => false | _ => chainb gs 0 n end.
