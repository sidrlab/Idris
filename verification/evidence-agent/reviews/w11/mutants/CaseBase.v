(* W11 mutants: what the refutations share. It needs CodecSpec only, since the
   proofs after a mutant do not compile. *)
From Stdlib Require Import List Arith NArith Lia.
From Idris Require Import Types TextSpec CodecSpec.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque Nat.pow.
Definition s1 : Scheme := mkScheme 1.
Definition bs (l : list nat) : Bytes := map byte l.
Definition n8 (n : nat) : list nat := repeat 0 7 ++ [n].
Lemma w64 n : (N.of_nat n < 2 ^ 64)%N -> bounded n.
Proof.
  intro H. unfold bounded, bounded_width.
  assert (E : (2 ^ 64)%N = N.of_nat (2 ^ 64)) by (rewrite Nat2N.inj_pow; reflexivity).
  rewrite E in H. lia.
Qed.
Ltac fits := apply w64; vm_compute; reflexivity.
