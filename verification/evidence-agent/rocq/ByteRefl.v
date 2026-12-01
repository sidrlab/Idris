From Stdlib Require Import List Arith Bool Eqdep_dec.
From Idris Require Import Types TextSpec ByteAlg.
Lemma byte_nat_bound : forall b : Byte, byte_nat b < 256.
Proof. intros [n H]. simpl. now apply Nat.ltb_lt. Qed.

Lemma byte_of_nat_sound : forall n b, byte_of_nat n = Some b -> byte_nat b = n.
Proof.
  intros n b. unfold byte_of_nat.
  destruct (Bool.bool_dec (n <? 256) true) as [H|H].
  - intro E. inversion E. reflexivity.
  - discriminate.
Qed.

Lemma byte_of_nat_exists : forall n, (exists b, byte_of_nat n = Some b) <-> n < 256.
Proof.
  intro n. unfold byte_of_nat.
  destruct (Bool.bool_dec (n <? 256) true) as [H|H].
  - split.
    + intros _. now apply Nat.ltb_lt.
    + intros _. eexists. reflexivity.
  - split.
    + intros [b E]. discriminate.
    + intro E. apply Nat.ltb_lt in E. contradiction.
Qed.

(* Equality of the certificate is derived from decidable equality of bool,
   not from a global proof-irrelevance principle. *)
Lemma byte_of_nat_roundtrip : forall b : Byte, byte_of_nat (byte_nat b) = Some b.
Proof.
  intros [n H]. unfold byte_of_nat. simpl.
  destruct (Bool.bool_dec (n <? 256) true) as [E|E].
  - assert (E = H) by (apply UIP_dec; decide equality).
    now subst E.
  - contradiction.
Qed.

Lemma bytes_to_nats_valid : forall bs, valid_byte_nats (bytes_to_nats bs).
Proof.
  induction bs as [|b bs IH]; simpl; constructor; auto using byte_nat_bound.
Qed.

Lemma bytes_of_nats_sound : forall ns bs,
  bytes_of_nats ns = Some bs -> bytes_to_nats bs = ns.
Proof.
  induction ns as [|n ns IH]; intros bs H; simpl in H.
  - inversion H. reflexivity.
  - destruct (byte_of_nat n) as [b|] eqn:E; [|discriminate].
    destruct (bytes_of_nats ns) as [tail|] eqn:F; [|discriminate].
    inversion H; subst bs. simpl.
    rewrite (byte_of_nat_sound n b E), (IH tail eq_refl). reflexivity.
Qed.

Lemma bytes_of_nats_roundtrip : forall bs,
  bytes_of_nats (bytes_to_nats bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; simpl; [reflexivity|].
  rewrite byte_of_nat_roundtrip, IH. reflexivity.
Qed.

Theorem bytes_representation : forall ns bs,
  bytes_of_nats ns = Some bs <-> bytes_to_nats bs = ns.
Proof.
  split; [apply bytes_of_nats_sound|].
  intro E. rewrite <- E. apply bytes_of_nats_roundtrip.
Qed.

Theorem bytes_of_nats_exists : forall ns,
  (exists bs, bytes_of_nats ns = Some bs) <-> valid_byte_nats ns.
Proof.
  intro ns. split.
  - intros [bs E]. apply bytes_of_nats_sound in E.
    rewrite <- E. apply bytes_to_nats_valid.
  - intro H. induction H as [|n ns Hn Hns IH].
    + exists nil. reflexivity.
    + destruct (proj2 (byte_of_nat_exists n) Hn) as [b E].
      destruct IH as [bs F]. exists (b :: bs). simpl. now rewrite E, F.
Qed.

Theorem bytes_to_nats_injective : forall a b,
  bytes_to_nats a = bytes_to_nats b -> a = b.
Proof.
  intros a b H.
  pose proof (bytes_of_nats_roundtrip a) as E.
  rewrite H, bytes_of_nats_roundtrip in E. now inversion E.
Qed.
