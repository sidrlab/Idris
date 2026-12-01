(* A1-r4 §2: scalar positions, not bytes or UTF-16 units. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types.
Definition scalar (n : nat) : Prop :=
  n < 1114112 /\ ~ (55296 <= n <= 57343).
Definition valid (x : Text) : Prop := Forall scalar x.
(* Raw list predicate for the checked conversion to the intrinsic carrier. *)
Definition valid_byte_nats (x : list nat) : Prop := Forall (fun n => n < 256) x.
Definition u8 (c : nat) : nat :=
  if c <? 128 then 1 else if c <? 2048 then 2
  else if c <? 65536 then 3 else 4.
Fixpoint utf8len (x : Text) : nat :=
  match x with nil => 0 | c :: cs => u8 c + utf8len cs end.
Definition bounded_width (w n : nat) : Prop := n < 2 ^ w.
Definition bounded (n : nat) : Prop := bounded_width 64 n.
Definition bounded_digest (s : Scheme) (n : nat) : Prop :=
  bounded_width (8 * hash_bytes s) n.
Definition bounded_text (x : Text) : Prop :=
  bounded (length x) /\ bounded (utf8len x) /\ Forall bounded x.
