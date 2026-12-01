(* A1-r4 §4.2: a definite oracle answer takes precedence over att. *)
From Stdlib Require Import List Arith Bool ZArith.
From Idris Require Import Types ManifestSpec BoundarySpec.
Definition bstat (g : gbw_type) (e : Entry) (i : nat) : BoundaryStatus :=
  match boundary_oracle g e i with
  | Some true => BYes
  | Some false => BNo
  | None => if existsb (Nat.eqb (base e + i)) (att e) then BYes else BUnk
  end.

(* Decisions for the two independent §4.3 predicates; no normalization. *)
Fixpoint balanced_from (n : Z) (x : Text) : bool :=
  Z.leb 0 n &&
  match x with
  | nil => Z.eqb n 0
  | c :: cs => balanced_from (n + delta c)%Z cs
  end.
Definition has_Bb (x : Text) :=
  existsb (fun c => existsb (Nat.eqb c) (10 :: 13 :: 28 :: 29 :: 30 :: 133 :: 8233 :: nil)) x.
Definition inline_safeb (x : Text) := balanced_from 0%Z x && negb (has_Bb x).
Definition bidi_ctrlb (x : Text) :=
  existsb (fun c => ((8234 <=? c) && (c <=? 8238)) ||
                    ((8294 <=? c) && (c <=? 8297))) x.
