From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types ManifestSpec BoundarySpec BoundaryAlg.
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
