From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg.
Lemma scalarb_spec : forall n, scalarb n = true <-> scalar n.
Proof.
  intro n. unfold scalarb, scalar.
  rewrite andb_true_iff, Nat.ltb_lt, negb_true_iff, andb_false_iff.
  rewrite !Nat.leb_gt. lia.
Qed.
Lemma validb_spec : forall x, validb x = true <-> valid x.
Proof.
  intro x. unfold validb, valid. rewrite forallb_forall, Forall_forall.
  split; intros H n Hin; specialize (H n Hin); now apply scalarb_spec.
Qed.
Lemma Forall_firstn_local : forall (A : Type) (P : A -> Prop) n l,
  Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n; induction n; intros l H; simpl; [constructor|].
  destruct l; simpl; [constructor|].
  inversion H; subst. constructor; auto.
Qed.
Lemma Forall_skipn_local : forall (A : Type) (P : A -> Prop) n l,
  Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n; induction n; intros l H; simpl; auto.
  destruct l; simpl; [constructor|].
  inversion H; subst; auto.
Qed.
Theorem L2_2 : forall x off len, off + len <= length x ->
  length (slice x off len) = len /\
  (exists y z, x = y ++ slice x off len ++ z /\ length y = off) /\
  (valid x -> valid (slice x off len)).
Proof.
  intros x off len H. unfold slice. split.
  - rewrite firstn_length, skipn_length. lia.
  - split.
    + exists (firstn off x), (skipn len (skipn off x)).
      split.
      * rewrite firstn_skipn. symmetry. apply firstn_skipn.
      * rewrite firstn_length. lia.
    + unfold valid. intro Hv. apply Forall_firstn_local, Forall_skipn_local. exact Hv.
Qed.
