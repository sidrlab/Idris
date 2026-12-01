(* A1-r4 §1.4. No imports from an algorithmic layer. *)
From Stdlib Require Import List Arith Bool.
Import ListNotations.
Fixpoint count {A : Type} (p : A -> bool) (l : list A) : nat :=
  match l with [] => 0 | x :: xs => (if p x then 1 else 0) + count p xs end.
Fixpoint compress {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  match l with
  | [] => []
  | x :: xs => match xs with
               | [] => [x]
               | y :: _ => if eqb x y then compress eqb xs
                            else x :: compress eqb xs
               end
  end.
Definition min_nonempty (x : nat) (xs : list nat) : nat :=
  fold_left Nat.min xs x.
Section Sets.
Context {A : Type} (ltA : A -> A -> Prop).
Fixpoint StrictlySorted (l : list A) : Prop :=
  match l with
  | [] => True
  | x :: xs => match xs with
               | [] => True
               | y :: _ => ltA x y /\ StrictlySorted xs
               end
  end.
Definition CanonSet (l : list A) (P : A -> Prop) : Prop :=
  StrictlySorted l /\ forall x, In x l <-> P x.
End Sets.
(* Explicit strict linear order interface, not axioms about the model. *)
Record StrictOrder (A : Type) := {
  order_lt : A -> A -> Prop;
  order_cmp : A -> A -> comparison;
  order_irrefl : forall x, ~ order_lt x x;
  order_trans : forall x y z, order_lt x y -> order_lt y z -> order_lt x z;
  cmp_eq : forall x y, order_cmp x y = Eq <-> x = y;
  cmp_lt : forall x y, order_cmp x y = Lt <-> order_lt x y;
  cmp_gt : forall x y, order_cmp x y = Gt <-> order_lt y x
}.
Arguments order_lt {A} _ _ _.
Arguments order_cmp {A} _ _ _.
