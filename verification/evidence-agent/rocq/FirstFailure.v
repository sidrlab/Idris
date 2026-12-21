(* W13, T4r. Exact refusal codes at release, A1-r5 §§9.2, 10. *)
From Stdlib Require Import List.
From Idris Require Import W2Types FirstFailureSpec FirstFailurePrefix FirstFailureRows
  FirstFailureG FirstFailureQ FirstFailureTFinish GateA.
Import PrefixNotations.

Lemma T4r_item : forall p e u sk h items i s,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some s ->
  exists x, nth_error items i = Some x /\
    ItemObservation (ItemChain p e (pay u) items i s) (item_dec x).
Proof.
  intros p e u sk h items i [id ev off len preq|id qr|id tag body] OK OUT POS.
  - exact (T4r_Q p e u sk h items i id ev off len preq OK OUT POS).
  - destruct (T4r_T p e u sk h items i id qr OK OUT POS) as (d & SLOT & OBS).
    exists (mkItem id (KT qr) d). now split.
  - exact (T4r_X p e u sk h items i id tag body OK OUT POS).
Qed.

(* G_output chooses h and items before the index and reason. The same
   alignment forces items = [] when the skeleton is empty. *)
Theorem T4r : forall p e u, FirstFailureSpec.R p e u (gate_a p e u).
Proof.
  intros p e u. split; [apply T4r_unit|]. intros sk OK.
  destruct (G_output p e u sk OK) as (h & items & OUT & HDR & AL & _).
  exists h, items. split; [exact OUT|]. split; [exact HDR|]. split; [exact AL|].
  intros i s. exact (T4r_item p e u sk h items i s OK OUT).
Qed.

(* A full prefix rules out every observed refusal and conversely.
   T4 and T4c characterize the values of the successful decisions. *)
Lemma observed_success : forall C (refused : Reason -> Prop),
  Determinate C -> (forall why, refused why <-> First C why) ->
  (Success C <-> forall why, ~ refused why).
Proof.
  intros C refused ROWS OBS. split.
  - intros SUC why H. apply (success_no_first C ROWS SUC why). now apply OBS.
  - intro H. destruct (chain_outcome C ROWS) as [[SUC _]|[_ (why & F & _)]].
    + exact SUC.
    + contradiction (H why (proj2 (OBS why) F)).
Qed.

Corollary T4r_unit_success : forall p e u,
  Success (FirstFailureSpec.G p e u) <-> forall why, gate_a p e u <> UnitW why.
Proof.
  intros p e u. apply (observed_success _ (fun why => gate_a p e u = UnitW why)).
  - apply G_rows.
  - apply T4r_unit.
Qed.

Corollary T4r_item_success : forall p e u sk h items i s x,
  G_ok p e u sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some s -> nth_error items i = Some x ->
  (Success (ItemChain p e (pay u) items i s) <-> forall why, item_dec x <> DW why).
Proof.
  intros p e u sk h items i s x OK OUT POS SLOT.
  destruct (item_outcome p e u sk h items i s OK OUT POS) as (_ & ROWS & _).
  destruct (T4r_item p e u sk h items i s OK OUT POS) as (y & AT & OBS).
  rewrite SLOT in AT. injection AT as <-.
  exact (observed_success _ (fun why => item_dec x = DW why) ROWS OBS).
Qed.
