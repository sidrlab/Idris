(* A1-r4 §1.4: algorithms isolated from CanonSet. *)
From Stdlib Require Import List.
From Idris Require Import GenericSpec.
Import ListNotations.
Section Sorting.
Context {A : Type} (O : StrictOrder A).
Fixpoint insert_uniq (x : A) (l : list A) : list A :=
  match l with
  | [] => [x]
  | y :: ys => match order_cmp O x y with
               | Eq => y :: ys
               | Lt => x :: y :: ys
               | Gt => y :: insert_uniq x ys
               end
  end.
Fixpoint sort_uniq (l : list A) : list A :=
  match l with [] => [] | x :: xs => insert_uniq x (sort_uniq xs) end.
Fixpoint insert (x : A) (l : list A) : list A :=
  match l with
  | [] => [x]
  | y :: ys => match order_cmp O x y with
               | Gt => y :: insert x ys
               | _ => x :: y :: ys
               end
  end.
Fixpoint sort (l : list A) : list A :=
  match l with [] => [] | x :: xs => insert x (sort xs) end.
End Sorting.
