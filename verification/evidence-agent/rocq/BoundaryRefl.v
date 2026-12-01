From Stdlib Require Import List Arith Bool ZArith Lia.
From Idris Require Import Types ManifestSpec ManifestRefl BoundarySpec BoundaryAlg.
Theorem L4_1 : forall g e i, bstat g e i = BYes <-> BoundaryOK g e i.
Proof.
  intros g e i. unfold bstat, BoundaryOK.
  destruct (boundary_oracle g e i) as [[|]|] eqn:H.
  - split; intros; [left; reflexivity|reflexivity].
  - split; [discriminate|intros [E|[E _]]; discriminate].
  - destruct (existsb (Nat.eqb (base e + i)) (att e)) eqn:E.
    + apply existsb_exists in E. destruct E as [p [Hp Eq]].
      apply Nat.eqb_eq in Eq. subst p.
      split; intros; [right; split; [reflexivity|exact Hp]|reflexivity].
    + split; [discriminate|].
      intros [F|[_ Hp]]; [discriminate|].
      assert (T : existsb (Nat.eqb (base e + i)) (att e) = true).
      { apply existsb_exists. exists (base e + i). split; [exact Hp|apply Nat.eqb_refl]. }
      congruence.
Qed.

(* A1-r4 L3.8: no conclusion of Some true; None remains possible. *)
Theorem L3_8 : forall s g m e f i,
  WF_K s g m -> In e (entries m) -> In f (entries m) ->
  erev e = erev f -> i <= length (txt e) ->
  lo f <= base e + i <= hi f ->
  BoundaryOK g e i -> ask g f (base e + i) <> Some false.
Proof.
  intros s g m e f i HW He Hf Hr Hi Hwin HB.
  destruct HW as [_ [_ [H3 [_ [_ [_ [H7 _]]]]]]].
  destruct H7 as [_ [H7b H7c]].
  pose proof (H3 e He) as [Hcl _].
  assert (Hpos : lo e <= base e + i <= hi e) by (unfold lo, hi; lia).
  assert (Hindex : base e + i - lo e = length (cl e) + i)
    by (unfold lo; lia).
  assert (Hask : ask g e (base e + i) = boundary_oracle g e i).
  { unfold ask, boundary_oracle. now rewrite Hindex. }
  destruct HB as [Htrue|[_ Hatt]].
  - intro Hfalse.
    assert (Hyes : ask g e (base e + i) = Some true) by congruence.
    pose proof (H7c e f (base e + i) true false He Hf Hr Hpos Hwin Hyes Hfalse) as C.
    discriminate C.
  - exact (H7b e f (base e + i) He Hf Hr Hatt Hwin).
Qed.

(* A1 §4.3 auxiliary decisions needed by later consumers, not UAX proofs. *)
Lemma prefix_nil_local : forall y, prefix y nil -> y = nil.
Proof. intros [|c cs] [z E]; [reflexivity|discriminate]. Qed.
Lemma prefix_cons_local : forall c x y, prefix y (c :: x) <->
  y = nil \/ exists z, y = c :: z /\ prefix z x.
Proof.
  intros c x [|h ys].
  - split; intros; [now left|exists (c :: x); reflexivity].
  - split.
    + intros [z E]. simpl in E. inversion E; subst.
      right. exists ys. split; [reflexivity|exists z; reflexivity].
    + intros [E|[z [E [rest H]]]]; [discriminate|].
      inversion E; subst. exists rest. simpl. now rewrite <- H.
Qed.
Definition balance_from_spec (n : Z) (x : Text) : Prop :=
  (forall y, prefix y x -> (0 <= n + delta_sum y)%Z) /\
  (n + delta_sum x = 0)%Z.
Lemma balanced_from_ref : forall x n,
  balanced_from n x = true <-> balance_from_spec n x.
Proof.
  induction x as [|c xs IH]; intro n.
  - cbn [balanced_from]. rewrite andb_true_iff, Z.leb_le, Z.eqb_eq.
    unfold balance_from_spec. cbn [delta_sum].
    split.
    + intros [Hn He]. split.
      * intros y Hy. apply prefix_nil_local in Hy. subst y. cbn [delta_sum]. lia.
      * lia.
    + intros [Hp Hsum]. split.
      * assert (H : prefix nil nil) by (exists nil; reflexivity).
        specialize (Hp nil H). cbn [delta_sum] in Hp. lia.
      * lia.
  - cbn [balanced_from]. rewrite andb_true_iff, Z.leb_le, IH.
    unfold balance_from_spec. cbn [delta_sum].
    split.
    + intros [Hn [Hp Hsum]]. split.
      * intros y Hy. apply prefix_cons_local in Hy. destruct Hy as [->|[z [-> Hz]]].
        -- cbn [delta_sum]. lia.
        -- specialize (Hp z Hz). cbn [delta_sum]. lia.
      * lia.
    + intros [Hp Hsum]. split.
      * assert (H : prefix nil (c :: xs)) by (exists (c :: xs); reflexivity).
        specialize (Hp nil H). cbn [delta_sum] in Hp. lia.
      * split.
        -- intros y Hy.
           assert (H : prefix (c :: y) (c :: xs)).
           { apply prefix_cons_local. right. exists y. auto. }
           specialize (Hp (c :: y) H). cbn [delta_sum] in Hp. lia.
        -- lia.
Qed.
Lemma has_Bb_ref : forall x, has_Bb x = true <-> has_B x.
Proof.
  intro x. unfold has_Bb, has_B. rewrite existsb_exists.
  split; intros [c [Hin H]]; exists c; split; try exact Hin.
  - apply (proj1 (exists_eq_ref nat Nat.eqb c _ Nat.eqb_eq)). exact H.
  - apply (proj2 (exists_eq_ref nat Nat.eqb c _ Nat.eqb_eq)). exact H.
Qed.
Lemma inline_safeb_ref : forall x, inline_safeb x = true <-> inline_safe x.
Proof.
  intro x. unfold inline_safeb, inline_safe, isolate_balanced.
  rewrite andb_true_iff, balanced_from_ref, negb_true_iff.
  unfold balance_from_spec. rewrite !Z.add_0_l.
  pose proof (has_Bb_ref x) as H.
  destruct (has_Bb x); simpl in *; intuition congruence.
Qed.
Lemma bidi_ctrlb_ref : forall x, bidi_ctrlb x = true <-> bidi_ctrl x.
Proof.
  intro x. unfold bidi_ctrlb, bidi_ctrl. rewrite existsb_exists.
  split; intros [c [Hin H]]; exists c; split; try exact Hin.
  - rewrite orb_true_iff, !andb_true_iff, !Nat.leb_le in H. exact H.
  - rewrite orb_true_iff, !andb_true_iff, !Nat.leb_le. exact H.
Qed.
