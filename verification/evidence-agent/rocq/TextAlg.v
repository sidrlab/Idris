From Stdlib Require Import List Arith Bool.
From Idris Require Import Types TextSpec.
Definition slice {A : Type} (x : list A) (off len : nat) : list A :=
  firstn len (skipn off x).
Definition scalarb (n : nat) : bool :=
  (n <? 1114112) && negb ((55296 <=? n) && (n <=? 57343)).
Definition validb (x : Text) : bool := forallb scalarb x.
(* Width check consumes at most w binary digits, never computes 2^w. *)
Fixpoint bounded_widthb (w n : nat) : bool :=
  match w with
  | 0 => n =? 0
  | S w' => bounded_widthb w' (Nat.div2 n)
  end.
