(* Independent semantic review of W3. Review-only, synthetic. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec BoundarySpec
  TextSpec PolicySpec PageSpec PepSpec SegSpec InputSpec GenericSpec
  AdmissibleA AdmissibleAUnique GateA GateASound GateANegative ExamplesA.
Import ListNotations.

(* The frozen explanation about different ranges in L11.2 is too strong:
   the unique processing record already fixes revision and absolute range. *)
Theorem independent_range_unique_without_nodup : forall p e pay items i s tr1 tr2,
  AdmT_a p e pay items i s tr1 -> AdmT_a p e pay items i s tr2 ->
  (tr_rev tr1, tr_aoff tr1, tr_len tr1) =
  (tr_rev tr2, tr_aoff tr2, tr_len tr2).
Proof.
  intros p e pay items i [id ev off len preq|id qr|id tag bytes] tr1 tr2 H J;
    cbn [AdmT_a] in H,J; try contradiction.
  destruct H as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  destruct J as (j' & q' & b' & tp' & r' & src' & vT' & vD' & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  destruct (AT2_unique p pay id b b' tp tp' A2 B2) as [_ E].
  subst tp'.
  assert (ER : r = r') by (eapply AT3_unique; eauto). subst r'.
  destruct A4 as [[RA _] _]. destruct B4 as [[RB _] _].
  unfold RecBind in RA, RB.
  destruct RA as (_ & _ & _ & _ & R1 & S1 & _).
  destruct RB as (_ & _ & _ & _ & R2 & S2 & _).
  unfold AT8 in A8,B8. rewrite A8,B8. cbn.
  congruence.
Qed.

Definition dup_items :=
 [mkItem qid KQ (DQ (quote0 verified0 11));
  mkItem qid KQ (DQ (quote0 verified0 12))].
Definition dup_env := env manifest current [old_policy] [record0].
Definition dup_tp := mkTP (mkId 9) (mkId 4).

(* Uses finishT_sound only for AT4–8 on concrete data, never T4 or
   L11.2-T for the conclusion. AT1–3 and inequality are explicit. *)
Lemma independent_dup_adm : forall j v,
  j < 2 ->
  nth_error dup_items j = Some (mkItem qid KQ (DQ (quote0 verified0 v))) ->
  finishT p0 dup_env tid qid (quote0 verified0 v) dup_tp record0 =
    DT (trans0 test_provider v) ->
  AdmT_a p0 dup_env body dup_items 2 translation_item (trans0 test_provider v).
Proof.
  intros j v LT IX F.
  assert (K : K1 manifest).
  { unfold K1, manifest, snapshot. simpl.
    repeat constructor; simpl; intuition discriminate. }
  destruct (finishT_sound p0 dup_env tid qid (quote0 verified0 v) dup_tp
    record0 (trans0 test_provider v) K F)
    as (src & vT & vD & A4 & A5 & A6 & A7 & A8).
  cbn [AdmT_a translation_item].
  exists j,(quote0 verified0 v),[],dup_tp,record0,src,vT,vD.
  split; [exact (conj LT IX)|].
  split.
  { unfold AT2. split; [reflexivity|]. split; [simpl; auto|reflexivity]. }
  split.
  { unfold AT3. split; [reflexivity|]. split; [simpl; auto|reflexivity]. }
  exact (conj A4 (conj A5 (conj A6 (conj A7 A8)))).
Qed.

Example independent_NoDup_countermodel :
  AdmT_a p0 dup_env body dup_items 2 translation_item (trans0 test_provider 11) /\
  AdmT_a p0 dup_env body dup_items 2 translation_item (trans0 test_provider 12) /\
  trans0 test_provider 11 <> trans0 test_provider 12.
Proof.
  split.
  - apply independent_dup_adm with (j:=0); [lia|reflexivity|vm_compute; reflexivity].
  - split.
    + apply independent_dup_adm with (j:=1); [lia|reflexivity|vm_compute; reflexivity].
    + discriminate.
Qed.

(* Input-oriented strengthening of the catalogue, not T4c. *)
Lemma independent_parsed_partition_refusal : forall p e u items i id qr,
  (forall j q b tp r gs, AT1 items i j qr q -> AT2 p (pay u) id b tp ->
    AT3 e tp r -> gp_parseT p (rec_resp r) = Some gs ->
    ~ Partition gs (q_len q)) ->
  forall tr, ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr BAD tr G.
  pose proof (proj1 (proj2 (GateAt_semantics _ _ _ _ _ _ _ G)) tr eq_refl) as A.
  cbn [AdmT_a] in A.
  destruct A as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & (P & _) & _).
  exact (BAD j q b tp r (tr_segs tr) A1 A2 A3 A5 P).
Qed.

Lemma independent_parsed_segment_refusal : forall p e u items i id qr,
  (forall j q b tp r gs src, AT1 items i j qr q -> AT2 p (pay u) id b tp ->
    AT3 e tp r -> gp_parseT p (rec_resp r) = Some gs ->
    In src (entries (env_m e)) -> eid src = q_ev q ->
    exists g, In g gs /\
      (~ BoundaryOK (gp_gbw p) src (q_off q + seg_off g) \/
       seg_tgt g = [] \/ ~ valid (seg_tgt g) \/ bidi_ctrl (seg_tgt g))) ->
  forall tr, ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr BAD tr G.
  pose proof (proj1 (proj2 (GateAt_semantics _ _ _ _ _ _ _ G)) tr eq_refl) as A.
  cbn [AdmT_a] in A.
  destruct A as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & (_ & I & E & B) & _).
  destruct (BAD j q b tp r (tr_segs tr) src A1 A2 A3 A5 I E) as (g & G' & N).
  specialize (B g G'). tauto.
Qed.

(* Safety does not exclude an all-withheld implementation. *)
Lemma independent_UnitW_vacuous : forall p e u why,
  Admissible_a p e u (UnitW why).
Proof. intros p e u why h items H; discriminate. Qed.

Definition att_entry :=
  mkEntry (mkId 2) test_rev (Some 7) (mkId 7) 3 source [] [] [4] (mkId 9).
Example independent_att_unknown_only :
  BoundaryOK (fun _ _ _ _ => None) att_entry 1 /\
  ~ BoundaryOK (fun _ _ _ _ => Some false) att_entry 1.
Proof.
  split.
  - right. split; [reflexivity|simpl; auto].
  - intros [F|[F _]]; discriminate.
Qed.

Example independent_empty_request_no_anchor :
  forall x, ~ QuoteAnchorSet manifest current 10 None test_rev 3 4 x.
Proof. intros x H; exact H. Qed.

Example independent_strict_policy_end :
  active cite 27 /\ ~ active cite 28.
Proof. unfold active, cite, assume_allow; simpl; lia. Qed.

Example independent_exact_lease_not_arbitrary_shortening :
  ~ MinOK 10 20 (fun b => b = 15) 12.
Proof.
  intros (_ & _ & [E|[E _]]); discriminate.
Qed.

Print Assumptions independent_range_unique_without_nodup.
Print Assumptions independent_dup_adm.
Print Assumptions independent_NoDup_countermodel.
Print Assumptions independent_parsed_partition_refusal.
Print Assumptions independent_parsed_segment_refusal.
Print Assumptions independent_UnitW_vacuous.
Print Assumptions independent_att_unknown_only.
Print Assumptions independent_empty_request_no_anchor.
Print Assumptions independent_strict_policy_end.
Print Assumptions independent_exact_lease_not_arbitrary_shortening.
