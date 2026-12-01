(* Frozen A1-r4 §§3.8, 4.2–4.3. No algorithm imports. *)
From Stdlib Require Import List Arith Bool ZArith.
From Idris Require Import Types ManifestSpec.
Definition boundary_oracle (g : gbw_type) (e : Entry) (i : nat) :=
  g (win e) (sotb e) (eotb e) (length (cl e) + i).
Definition BoundaryOK (g : gbw_type) (e : Entry) (i : nat) : Prop :=
  boundary_oracle g e i = Some true \/
  (boundary_oracle g e i = None /\ In (base e + i) (att e)).
Inductive BoundaryStatus := BYes | BNo | BUnk.
Definition delta (c : nat) : Z :=
  if ((8294 <=? c) && (c <=? 8296))%bool then 1%Z
  else if c =? 8297 then (-1)%Z else 0%Z.
Fixpoint delta_sum (x : Text) : Z :=
  match x with nil => 0%Z | c :: cs => (delta c + delta_sum cs)%Z end.
Definition prefix (y x : Text) : Prop := exists z, x = y ++ z.
Definition isolate_balanced (x : Text) : Prop :=
  (forall y, prefix y x -> (0 <= delta_sum y)%Z) /\ delta_sum x = 0%Z.
Definition has_B (x : Text) : Prop :=
  exists c, In c x /\ In c (10 :: 13 :: 28 :: 29 :: 30 :: 133 :: 8233 :: nil).
Definition inline_safe (x : Text) : Prop := isolate_balanced x /\ ~ has_B x.
Definition bidi_ctrl (x : Text) : Prop :=
  exists c, In c x /\ (8234 <= c <= 8238 \/ 8294 <= c <= 8297).
