(* Checked conversion at the symbolic byte boundary; no truncation. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types.
Definition byte_of_nat (n : nat) : option Byte :=
  match Bool.bool_dec (n <? 256) true with
  | left H => Some (mkByte n H)
  | right _ => None
  end.
Fixpoint bytes_of_nats (ns : list nat) : option Bytes :=
  match ns with
  | nil => Some nil
  | n :: rest =>
      match byte_of_nat n, bytes_of_nats rest with
      | Some b, Some bs => Some (b :: bs)
      | _, _ => None
      end
  end.
