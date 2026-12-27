(* W13. The six generated copies of GateA and the original blind of
   IndependentW10 are compiled before this module. Each expected replacement
   is an entire Unit. Refute it using the reached row, independently of T4r. *)
From Stdlib Require Import List Lia.
From Idris Require Import Types W2Types PolicyTypes GateA ExamplesA ExamplesW4
  ExamplesW10 FirstFailureSpec FirstFailurePrefix FirstFailureG ExamplesW13.
From Idris Require GateW13G GateW13Q GateW13B GateW13P GateW13T GateW13X
  IndependentW10 IndependentW13 ExamplesW5.
Import ListNotations.

Lemma wrong_slot : forall p e u sk h xs i s x why,
  Prefix (FirstFailureSpec.G p e u) 6 (GSk sk) ->
  nth_error (sk_items sk) i = Some s ->
  nth_error xs i = Some x ->
  First (ItemChain p e (pay u) xs i s) why ->
  item_dec x <> DW why ->
  ~ FirstFailureSpec.R p e u (UnitOk h xs).
Proof.
  intros p e u sk h xs i s x why P POS SLOT F N [_ ITEMS].
  apply G_full_prefix in P as (sk' & E & OK). injection E as <-.
  destruct (ITEMS sk OK) as (h' & ys & OUT & _ & _ & ALL).
  injection OUT as _ <-. destruct (ALL i s POS) as (y & Y & OBS).
  rewrite SLOT in Y. injection Y as <-. exact (N (proj2 (OBS why) F)).
Qed.

(* Changing the ST code cannot change the earlier DQ read by TS1. *)
Lemma wrong_T : forall p e pl k w why other,
  t_bad p e pl why k w -> other <> why ->
  ~ FirstFailureSpec.R p e (mkRawUnit [] pl) (fails_t other).
Proof.
  intros p e pl k w why other (_ & P & _ & TRACE & _) N.
  eapply wrong_slot with (i := 1) (s := translation_item) (why := why)
    (x := mkItem tid (KT qid) (DW other)); [exact P|reflexivity|reflexivity| |cbn [item_dec]; congruence].
  assert (same : forall j, j < 1 ->
    nth_error (slots ok_quote (DW why)) j = nth_error (slots ok_quote (DW other)) j).
  { intros [|j] L; [reflexivity|lia]. }
  apply (proj1 (proj1 (IndependentW13.TS_reads_earlier p e pl _ _ 1 tid qid same) why)).
  exact (trace_first _ k w why TRACE).
Qed.

Local Ltac wrong_Q P trace code :=
  eapply wrong_slot with (i := 0) (why := code);
    [exact P|reflexivity|reflexivity|eapply trace_first; exact trace|discriminate].

Theorem refute_G : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13G.gate_a p e u)).
Proof.
  intro ALL. destruct G2_before_G3 as [(_ & B & P & F) _].
  pose proof (proj2 (proj1 (ALL p0 ge no_payload) invalid_snapshot)
    (first_at (FirstFailureSpec.G p0 ge no_payload) 1 _ invalid_snapshot B P F)) as E.
  assert (OUT : GateW13G.gate_a p0 ge no_payload = UnitW invalid_policy) by
    (vm_compute; reflexivity).
  rewrite OUT in E. discriminate.
Qed.

Theorem refute_Q : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13Q.gate_a p e u)).
Proof.
  intro ALL. specialize (ALL qp qe no_payload).
  assert (OUT : GateW13Q.gate_a qp qe no_payload =
    UnitOk header0 [mkItem qid KQ (DW permission_unknown)]) by (vm_compute; reflexivity).
  rewrite OUT in ALL. revert ALL. destruct QS2_before_QS5 as [(_ & P & T) _].
  wrong_Q P T bad_span.
Qed.

Example both_orders : forall g, g = no_at_zero \/ g = no_at_four ->
  GateW13B.gate_a (with_oracle g) ExamplesW5.env0 ExamplesW5.u0 =
    result (DW unverified_boundary) (DW missing_basis) /\
  ~ FirstFailureSpec.R (with_oracle g) ExamplesW5.env0 ExamplesW5.u0
    (result (DW unverified_boundary) (DW missing_basis)).
Proof.
  intros g H. split.
  - destruct H as [->| ->]; vm_compute; reflexivity.
  - destruct no_before_unknown as (L & R' & _).
    assert (BAD : q_bad (with_oracle g) ExamplesW5.env0 bad_span 3)
      by (destruct H as [->| ->]; assumption).
    destruct BAD as (_ & P & T & _). wrong_Q P T bad_span.
Qed.

Theorem refute_B : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13B.gate_a p e u)).
Proof.
  intro ALL. destruct (both_orders no_at_four (or_intror eq_refl)) as [OUT N].
  apply N. rewrite <- OUT. apply ALL.
Qed.

Theorem refute_P : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13P.gate_a p e u)).
Proof.
  intro ALL. specialize (ALL p0 te no_payload).
  assert (OUT : GateW13P.gate_a p0 te no_payload = fails_t malformed_payload)
    by (vm_compute; reflexivity).
  rewrite OUT in ALL.
  apply (wrong_T p0 te [] 1 (TBasis 0 basis_q) W2Types.missing_payload
    malformed_payload (proj1 TS2_before_TS3)); [discriminate|exact ALL].
Qed.

Theorem refute_T : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13T.gate_a p e u)).
Proof.
  intro ALL. set (e := live_env (rights Unknown (Deny RuleDenied))).
  specialize (ALL p0 e ExamplesW5.u0).
  assert (OUT : GateW13T.gate_a p0 e ExamplesW5.u0 = fails_t permission_denied)
    by (vm_compute; reflexivity).
  rewrite OUT in ALL.
  pose proof (proj2 (proj2 (TS8_matrix Unknown (Deny RuleDenied)))) as MIX.
  apply (wrong_T p0 e body 8 (after_parse translated) permission_unknown permission_denied MIX);
    [discriminate|exact ALL].
Qed.

Theorem refute_X : ~ (forall p e u, FirstFailureSpec.R p e u (GateW13X.gate_a p e u)).
Proof.
  intro ALL. specialize (ALL p0 te no_payload).
  assert (OUT : GateW13X.gate_a p0 te no_payload = UnitOk header0
    [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DW W2Types.missing_payload);
     mkItem xid (KX 99) (DW W2Types.missing_payload)]) by (vm_compute; reflexivity).
  rewrite OUT in ALL. revert ALL.
  destruct TS2_before_TS3 as [(_ & P & _ & _ & X) _].
  eapply wrong_slot with (i := 2) (why := unsupported_type);
    [exact P|reflexivity|reflexivity|eapply trace_first; exact X|discriminate].
Qed.

Theorem refute_blind : ~ (forall p e u,
  FirstFailureSpec.R p e u (IndependentW10.blind (gate_a p e u))).
Proof.
  intro ALL. specialize (ALL (page_p false) page_env no_payload).
  rewrite (proj2 IndependentW10.blind_differs) in ALL. revert ALL.
  destruct blind_input as (_ & P & T). wrong_Q P T unverified_page.
Qed.

(* The remaining paired controls in T4R.md change only the reason.
   G3 must reject the entire unit even with a defective historical policy. *)
Example other_conflicts :
  ~ FirstFailureSpec.R p0 (conflict_env (new_policy [])) ExamplesW5.u0
    (result (DW unverified_page) (DW missing_basis)) /\
  ~ FirstFailureSpec.R p0 (bad_history (bad_auth current) record0) ExamplesW5.u0
    (UnitW invalid_record) /\
  ~ FirstFailureSpec.R p0 (bad_history current wrong_lang) ExamplesW5.u0
    (fails_t invalid_record).
Proof.
  destruct G3_TS5a_TS5b as ((_ & B & P & F) & LANG & _).
  split; [|split].
  - destruct QS5_before_QS6 as [(_ & G0 & Q & _) _]. wrong_Q G0 Q permission_unknown.
  - intros [OBS _]. pose proof (proj2 (OBS invalid_policy)
      (first_at (FirstFailureSpec.G p0 (bad_history (bad_auth current) record0) ExamplesW5.u0)
        2 (GSk skeleton) invalid_policy B P F)) as E. discriminate.
  - apply (wrong_T _ _ _ _ _ _ invalid_record LANG). discriminate.
Qed.

(* The reversed gate still computes a full DT in the Allow/Allow cell.
   Only a pair of distinct refusals changes the expected ST. *)
Example reversed_matrix : forall a b,
  GateW13T.gate_a p0 (live_env (rights a b)) ExamplesW5.u0 =
    result ok_quote (expected_T b a) /\
  (expected_T b a <> expected_T a b <-> a <> Allow /\ b <> Allow /\ a <> b).
Proof.
  intros [|[|]|] [|[|]|].
  all: split; [vm_compute; reflexivity|cbn [expected_T]; intuition congruence].
Qed.

Set Printing Width 100.
Check @wrong_slot.
Check @wrong_T.
Check @refute_G.
Check @refute_Q.
Check @both_orders.
Check @refute_B.
Check @refute_P.
Check @refute_T.
Check @refute_X.
Check @refute_blind.
Check @other_conflicts.
Check @reversed_matrix.
Print Assumptions wrong_slot.
Print Assumptions wrong_T.
Print Assumptions refute_G.
Print Assumptions refute_Q.
Print Assumptions both_orders.
Print Assumptions refute_B.
Print Assumptions refute_P.
Print Assumptions refute_T.
Print Assumptions refute_X.
Print Assumptions refute_blind.
Print Assumptions other_conflicts.
Print Assumptions reversed_matrix.
