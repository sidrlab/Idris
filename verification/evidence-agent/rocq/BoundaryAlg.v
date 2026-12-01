(* A1-r4 §4.2: a definite oracle answer takes precedence over att. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types ManifestSpec BoundarySpec.
Definition bstat (g : gbw_type) (e : Entry) (i : nat) : BoundaryStatus :=
  match boundary_oracle g e i with
  | Some true => BYes
  | Some false => BNo
  | None => if existsb (Nat.eqb (base e + i)) (att e) then BYes else BUnk
  end.
