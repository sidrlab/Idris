(* AT8b does not fix the status: release 3, the translation with Reviewed and the same one Unreviewed.
   change AdmissibleB
   - Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\⏎
   + True /\⏎
   target GateBSound UNIQ
   without GateBSound admissible_with_reviews admissible_without_reviews T4_b T4_b_unopposed T4_b_attested T4_b_other_translation *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA ExamplesA ReviewSpec
  AdmissibleB ReviewAlg ReviewRefl GateA GateASound ExamplesB Before Common.
Import ListNotations.
Definition row3 : option Registry := Some (mkRegistry (mkId 2) EF [accB]).
Definition items3 : list ItemB := [mkItemB qid KQ (DQb (quote0 verified0 28))].
Definition with_any (st : TStB) : TransOutB := with_status (trans0 test_provider 14) st 14.
Theorem refuted : ~ Target.
Proof.
  intro H. assert (forall st, AdmT_b p0 rv0 (env_at 10) row3 body items3 1 translation_item (with_any st))
    as both_admitted.
  { intro st.
    destruct (T4 p0 (env_at 10) (input body) _ _ (proj1 gate_a_releases)) as (sk & D & _ & _ & _ & E).
    assert (Some skeleton = Some sk) as S by exact D. injection S as <-.
    destruct (E 1 _ _ eq_refl eq_refl) as (_ & A & _). specialize (A _ eq_refl).
    destruct A as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    destruct A1 as [L N]. assert (j = 0) as -> by now apply Nat.lt_1_r.
    cbn in N. injection N as <-.
    exists 0, (quote0 verified0 28), b, tp, r, src, vT, vD.
    split; [now split|]. do 6 (split; [assumption|]). split; [|split; [exact I|]].
    - unfold with_any. rewrite A8. reflexivity.
    - assert (canonT (quote0 verified0 28) r translated = cc_a) as C.
      { unfold cc_a, canonT. unfold trans0 in A8. injection A8. intros. cbn. f_equal; congruence. }
      cbv zeta. change (trb_segs (with_any st)) with translated. rewrite C.
      replace (Nat.min (Nat.min vT vD) (q_vu (quote0 verified0 28))) with 14
        by (unfold trans0 in A8; congruence).
      replace (trb_vu (with_any st)) with (end_b rv0 (env_policy (env_at 10)) row3 cc_a 10 14)
        by (vm_compute; reflexivity).
      apply end_ok. }
  assert (NoDup (map ib_pid items3)) as ND by (repeat constructor; easy).
  pose proof (H _ _ _ _ _ _ _ _ _ _ ND (both_admitted Unreviewed_b)
    (both_admitted (Reviewed [(mkId 50, mkId 2)]))) as E.
  discriminate E.
Qed.
Print Assumptions refuted.
