(* Permanent regression witnesses for both independent review findings.
   These are new tests, not copies of the reviewer's temporary examples. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types GenericSpec GenericRefl ByteAlg ByteRefl TextSpec.
Import ListNotations.
Section NoComparator.
  Context (A : Type) (R : A -> A -> Prop).
  Context (Hirr : forall x, ~ R x x).
  Context (Htrans : forall x y z, R x y -> R y z -> R x z).
  Example LG2_without_comparator : forall l m P,
    CanonSet R l P -> CanonSet R m P -> l = m.
  Proof. exact (@LG_2 A R Hirr Htrans). Qed.
End NoComparator.
Fail Definition impossible_byte_list : Bytes := [256].
Fail Definition impossible_byte : Byte := mkByte 256 eq_refl.
Example byte_max : option_map byte_nat (byte_of_nat 255) = Some 255.
Proof. vm_compute. reflexivity. Qed.
Example byte_outside : byte_of_nat 256 = None.
Proof. vm_compute. reflexivity. Qed.
Example byte_list_order_and_duplicates :
  option_map bytes_to_nats (bytes_of_nats [0;255;0;128]) = Some [0;255;0;128].
Proof. vm_compute. reflexivity. Qed.
Example byte_list_no_truncation : bytes_of_nats [1;256;2] = None.
Proof. vm_compute. reflexivity. Qed.
Example byte_list_empty : bytes_of_nats [] = Some [].
Proof. reflexivity. Qed.
