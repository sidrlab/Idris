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

(* Width reflection, without constructing a huge bound in the algorithm. *)
Lemma div2_bounds : forall n, 2 * Nat.div2 n <= n <= 2 * Nat.div2 n + 1.
Proof.
  fix IH 1. intro n. destruct n as [|[|n]]; simpl; try lia.
  specialize (IH n). lia.
Qed.
Lemma bounded_widthb_spec : forall w n,
  bounded_widthb w n = true <-> bounded_width w n.
Proof.
  unfold bounded_width.
  induction w as [|w IH]; intro n.
  - simpl. rewrite Nat.eqb_eq. lia.
  - change (bounded_widthb w (Nat.div2 n) = true <-> n < 2 ^ S w).
    rewrite IH, Nat.pow_succ_r by lia.
    pose proof (div2_bounds n). lia.
Qed.
Lemma valid_index : forall x, valid x <->
  forall i c, nth_error x i = Some c -> scalar c.
Proof.
  intro x. unfold valid. rewrite Forall_forall.
  split.
  - intros H i c E. apply H. eapply nth_error_In; eauto.
  - intros H c Hin. apply In_nth_error in Hin. destruct Hin as [i E].
    eapply H; eauto.
Qed.
Lemma firstn_index : forall (A : Type) (l : list A) n i,
  i < n -> nth_error (firstn n l) i = nth_error l i.
Proof.
  intros A l n; revert l. induction n as [|n IH]; intros l i H; [lia|].
  destruct l as [|x xs]; [destruct i; reflexivity|].
  destruct i; simpl; [reflexivity|]. apply IH. lia.
Qed.
Lemma skipn_index : forall (A : Type) (l : list A) off i,
  nth_error (skipn off l) i = nth_error l (off+i).
Proof.
  intros A l off; revert l. induction off as [|off IH]; intros l i; simpl; [reflexivity|].
  destruct l as [|x xs]; simpl; [destruct i; reflexivity|].
  apply IH.
Qed.
Lemma slice_index : forall (A : Type) (l : list A) off n i,
  i < n -> nth_error (slice l off n) i = nth_error l (off+i).
Proof. intros. unfold slice. rewrite firstn_index by assumption. apply skipn_index. Qed.
Lemma list_index_ext : forall (A : Type) (l m : list A),
  length l = length m ->
  (forall i, i < length l -> nth_error l i = nth_error m i) -> l = m.
Proof.
  intros A l. induction l as [|x xs IH]; intros m Hlen H.
  - destruct m; simpl in Hlen; [reflexivity|discriminate].
  - destruct m as [|y ys]; simpl in Hlen; [discriminate|].
    assert (E : x = y).
    { specialize (H 0). simpl in H. assert (Hpos : 0 < S (length xs)) by lia.
      specialize (H Hpos). congruence. }
    subst y. f_equal. apply IH; [lia|].
    intros i Hi. specialize (H (S i)). simpl in H.
    apply H. lia.
Qed.
