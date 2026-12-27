(* Without a registry gate_b gives its reason before missing_payload of E0a: release 7.
   change GateB
   - | DW w => DWb (Known_a w)
   + | DW w => DWb match w, rv with missing_payload, None => By_review review_unavailable | _, _ => Known_a w end
   target FirstFailureB reason_of_a
   states T4r_b
   without GateBSound T4_b T4_b_unopposed T4_b_attested T4_b_other_translation T4c_b *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA FirstFailureSpec FirstFailure
  ExamplesA ReviewSpec AdmissibleB StatementsB GateA GateASound GateB ExamplesB Before Common.
Import ListNotations.
(* AT1 reads only the quote. *)
Lemma same_quotes h items : gate_b p0 rv0 (env_at 10) None (input []) = UnitOkB h items ->
  forall j q, AT1 (quotes_of items) 1 j qid q <->
    AT1 [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DW W2Types.missing_payload);
      mkItem xid (KX 99) (DW unsupported_type)] 1 j qid q.
Proof.
  intros G j q. vm_compute in G. injection G as _ <-.
  split; intros [L N]; (split; [exact L|]); apply Nat.lt_1_r in L; subst j; exact N.
Qed.
(* T4r of the accepted E0a gives missing_payload as the first failure of the element. *)
Theorem refuted : ~ Target.
Proof.
  intro H. destruct (H p0 rv0 (env_at 10) None (input [])) as [_ I].
  destruct (T4r p0 (env_at 10) (input [])) as [_ Ia].
  assert (gate_a p0 (env_at 10) (input []) = result ok_quote (DW W2Types.missing_payload)) as Ga
    by (vm_compute; reflexivity).
  assert (G_ok p0 (env_at 10) (input []) skeleton) as OK.
  { destruct (T4 p0 (env_at 10) (input []) _ _ Ga) as (sk & D & A & _).
    assert (Some skeleton = Some sk) as E by exact D. injection E as <-. exact (conj D A). }
  destruct (I _ OK) as (h & items & G & _ & _ & Each).
  destruct (Each 1 _ eq_refl) as (x & N & R).
  assert (ib_dec x = DWb (By_review review_unavailable)) as D.
  { vm_compute in G. injection G as <- <-. cbn in N. injection N as <-. reflexivity. }
  assert (First (ItemChain p0 (env_at 10) [] (quotes_of items) 1 translation_item)
    W2Types.missing_payload) as F.
  { destruct (Ia _ OK) as (ha & la & Ga' & _ & _ & Ea). rewrite Ga in Ga'. injection Ga' as _ <-.
    destruct (Ea 1 _ eq_refl) as (xa & Na & Ra). cbn in Na. injection Na as <-.
    exact (proj2 (proj2 (TS_same p0 (env_at 10) [] _ _ 1 tid qid (same_quotes _ _ G)) _)
      (proj1 (Ra _) eq_refl)). }
  pose proof (proj2 (R (Known_a W2Types.missing_payload)) F) as K. rewrite D in K. discriminate K.
Qed.
Print Assumptions refuted.
