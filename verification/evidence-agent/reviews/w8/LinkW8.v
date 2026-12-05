(* W8: machine link of the text mutants to the parameterized copies of
   MutantCopiesW8 and to the refutations of the mutated statements (W6-R-05;
   W6-R-02 and W5-R-01 with the reviewers' refutations).
   reviews/w8/reproduce.sh generates the modules below from the pristine
   sources with the same strings and the same awk replacement as its mutants;
   each differs from its source in exactly one line:
   - GateAW8O, GateAW8P, GateAW8N — the three GateA mutants of reviews/w6/reproduce.sh
     (response in O, payload, neighbour); GateAW8H — Q withheld when H is not
     empty (W6-R-02, the probe of reviews/w6-review/reproduce-independent-final.sh);
   - HiQSpecW8K — the HiQSpec mutant of reviews/w6/reproduce.sh (hi keeps the
     decision of T); ViewSpecW8T — its ViewSpec mutant (tail by decision);
   - ViewSpecW8M — the (f2) mutant: refers_to negated, a TB in the group of every
     other Q head; ViewSpecW8R — the (f5) mutant: groups in reverse order.
   A mutant GateA declares its own PlannedItem, so its gate_a is linked to
   gate_rel (release_x f) by induction over the skeleton. A mutant HiQSpec or
   ViewSpec declares its own records; conv_* maps each record or constructor to
   the original one with the same fields, and the link is stated after the
   conversion. Each refutation below takes the statement of a target theorem
   with the generated module in place of the pristine one (transported by
   conv_* where the types differ) and refutes it with the existing refutation. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types InputSpec BoundarySpec GateA ViewSpec HiQSpec
  ExamplesW6 MutantCopiesW8.
From Idris Require GateAW8O GateAW8P GateAW8N GateAW8H HiQSpecW8K ViewSpecW8T ViewSpecW8M
  ViewSpecW8R T5View ExamplesW4 IndependentW5Final IndependentW6Final.
Import ListNotations.

(* ---------- GateA mutants ---------- *)

Ltac qr_link :=
  intros p m pi c t l; induction l as [|[id ev off len preq|id qr|id tag body] l IH];
  cbn; [reflexivity| |exact IH|exact IH]; f_equal; solve [reflexivity|exact IH].
Ltac items_link :=
  intros p e pay qs m pi c t l; induction l as [|[id ev off len preq|id qr|id tag body] l IH];
  cbn; [reflexivity| | |]; f_equal; solve [reflexivity|exact IH].

Lemma O_qr : forall p m pi c t l,
  flat_map GateAW8O.qr_row (map (GateAW8O.plan_item p m pi c t) l) =
  flat_map qr_row (map (plan_item p m pi c t) l).
Proof. qr_link. Qed.
Lemma O_items : forall p e pay qs m pi c t l,
  map (GateAW8O.release_item p e pay qs) (map (GateAW8O.plan_item p m pi c t) l) =
  map (release_x fQ_withholdO p e pay qs) (map (plan_item p m pi c t) l).
Proof. items_link. Qed.
Lemma link_O : forall p e u, GateAW8O.gate_a p e u = gate_rel (release_x fQ_withholdO) p e u.
Proof.
  intros p e u. unfold GateAW8O.gate_a, gate_rel. cbv zeta.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|reflexivity].
  change GateAW8O.preflight with preflight.
  destruct (preflight _ _ _ _ _ sk) as [w|]; [reflexivity|].
  rewrite O_qr, O_items. reflexivity.
Qed.

Lemma P_qr : forall p m pi c t l,
  flat_map GateAW8P.qr_row (map (GateAW8P.plan_item p m pi c t) l) =
  flat_map qr_row (map (plan_item p m pi c t) l).
Proof. qr_link. Qed.
Lemma P_items : forall p e pay qs m pi c t l,
  map (GateAW8P.release_item p e pay qs) (map (GateAW8P.plan_item p m pi c t) l) =
  map (release_x fQ_payloadQ p e pay qs) (map (plan_item p m pi c t) l).
Proof. items_link. Qed.
Lemma link_P : forall p e u, GateAW8P.gate_a p e u = gate_rel (release_x fQ_payloadQ) p e u.
Proof.
  intros p e u. unfold GateAW8P.gate_a, gate_rel. cbv zeta.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|reflexivity].
  change GateAW8P.preflight with preflight.
  destruct (preflight _ _ _ _ _ sk) as [w|]; [reflexivity|].
  rewrite P_qr, P_items. reflexivity.
Qed.

Lemma N_qr : forall p m pi c t l,
  flat_map GateAW8N.qr_row (map (GateAW8N.plan_item p m pi c t) l) =
  flat_map qr_row (map (plan_item p m pi c t) l).
Proof. qr_link. Qed.
Lemma N_items : forall p e pay qs m pi c t l,
  map (GateAW8N.release_item p e pay qs) (map (GateAW8N.plan_item p m pi c t) l) =
  map (release_x fQ_neighbor p e pay qs) (map (plan_item p m pi c t) l).
Proof. items_link. Qed.
Lemma link_N : forall p e u, GateAW8N.gate_a p e u = gate_rel (release_x fQ_neighbor) p e u.
Proof.
  intros p e u. unfold GateAW8N.gate_a, gate_rel. cbv zeta.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|reflexivity].
  change GateAW8N.preflight with preflight.
  destruct (preflight _ _ _ _ _ sk) as [w|]; [reflexivity|].
  rewrite N_qr, N_items. reflexivity.
Qed.

Lemma H_qr : forall p m pi c t l,
  flat_map GateAW8H.qr_row (map (GateAW8H.plan_item p m pi c t) l) =
  flat_map qr_row (map (plan_item p m pi c t) l).
Proof. qr_link. Qed.
Lemma H_items : forall p e pay qs m pi c t l,
  map (GateAW8H.release_item p e pay qs) (map (GateAW8H.plan_item p m pi c t) l) =
  map (release_x fQ_withholdH p e pay qs) (map (plan_item p m pi c t) l).
Proof. items_link. Qed.
Lemma link_H : forall p e u, GateAW8H.gate_a p e u = gate_rel (release_x fQ_withholdH) p e u.
Proof.
  intros p e u. unfold GateAW8H.gate_a, gate_rel. cbv zeta.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|reflexivity].
  change GateAW8H.preflight with preflight.
  destruct (preflight _ _ _ _ _ sk) as [w|]; [reflexivity|].
  rewrite H_qr, H_items. reflexivity.
Qed.
(* The copy of the W6 reviewer is the same instance. *)
Lemma release_x_withholdH : forall p e pay qs s,
  release_x fQ_withholdH p e pay qs s = IndependentW6Final.release_withholdH p e pay qs s.
Proof. reflexivity. Qed.

(* T7 and Lemma 13.4.1 with a mutant gate_a in place of gate_a are false. *)
Lemma T7_O_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (GateAW8O.gate_a p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (GateAW8O.gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. apply mutant_withhold_by_response_refuted. intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  assert (E : forall e u, gate_rel release_withholdO p e u = GateAW8O.gate_a p e u).
  { intros e u. rewrite link_O. unfold gate_rel. destruct (gp_dec_sk p (sb u)); [|reflexivity].
    destruct (preflight _ _ _ _ _ _); [reflexivity|]. reflexivity. }
  rewrite !E. exact (S p M Pi c t H1 H2 O1 O2 u1 u2 D).
Qed.
Lemma T7_P_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (GateAW8P.gate_a p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (GateAW8P.gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. apply mutant_quote_reads_payload_refuted. intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  assert (E : forall e u, gate_rel release_payloadQ p e u = GateAW8P.gate_a p e u).
  { intros e u. rewrite link_P. reflexivity. }
  rewrite !E. exact (S p M Pi c t H1 H2 O1 O2 u1 u2 D).
Qed.
Lemma L13_4_1_N_refuted :
  ~ (forall p M Pi H O c t u h items sk i id ev off len preq,
       GateAW8N.gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
       gp_dec_sk p (sb u) = Some sk ->
       nth_error (sk_items sk) i = Some (SQ id ev off len preq) ->
       exists it, nth_error items i = Some it /\
         item_dec it = admitQ p M Pi c t id ev off len preq).
Proof.
  intro S. apply mutant_quote_reads_neighbor_refuted.
  intros p M Pi H O c t u h items sk i id ev off len preq G.
  apply (S p M Pi H O c t u h items sk i id ev off len preq).
  rewrite link_N. exact G.
Qed.
Lemma T7_H_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (GateAW8H.gate_a p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (GateAW8H.gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. apply IndependentW6Final.rv_mutant_withhold_by_history_refuted.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  assert (E : forall e u, gate_rel IndependentW6Final.release_withholdH p e u = GateAW8H.gate_a p e u).
  { intros e u. rewrite link_H. reflexivity. }
  rewrite !E. exact (S p M Pi c t H1 H2 O1 O2 u1 u2 D).
Qed.

(* ---------- HiQSpec mutant ---------- *)

Definition conv_hi (x : HiQSpecW8K.HiItem) : HiItem :=
  mkHiItem (HiQSpecW8K.hi_pid x) (HiQSpecW8K.hi_kind x) (HiQSpecW8K.hi_dec x).
Definition conv_hiu (x : HiQSpecW8K.HiUnit) : HiUnit :=
  match x with
  | HiQSpecW8K.HW w => HW w
  | HiQSpecW8K.HOk h l => HOk h (map conv_hi l)
  end.
Lemma link_hi_item : forall i, conv_hi (HiQSpecW8K.hi_item i) = hi_item_x fT_keeps i.
Proof. intros [p [|qr|g] d]; reflexivity. Qed.
Lemma link_hiQ : forall U, conv_hiu (HiQSpecW8K.hiQ U) = hiQ_x fT_keeps U.
Proof.
  intros [h l|w]; [|reflexivity]. cbn. f_equal. rewrite map_map.
  apply map_ext. exact link_hi_item.
Qed.
Lemma T7_K_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       HiQSpecW8K.hiQ (gate_a p (mkEnv M Pi H1 O1 c t) u1) =
       HiQSpecW8K.hiQ (gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. apply mutant_projection_keeps_T_refuted. intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  rewrite <- !hiQ_x_keeps, <- !link_hiQ. f_equal. exact (S p M Pi c t H1 H2 O1 O2 u1 u2 D).
Qed.

(* ---------- ViewSpec mutants ---------- *)

Lemma inl_T : forall x, ViewSpecW8T.inl_of x = inl_of x.
Proof.
  intro x. destruct (ViewSpecW8T.inl_of x) eqn:A, (inl_of x) eqn:B; try reflexivity.
  - apply ViewSpecW8T.inl_of_spec, inl_of_spec in A. congruence.
  - apply inl_of_spec, ViewSpecW8T.inl_of_spec in B. congruence.
Qed.
Definition conv_b_T (b : ViewSpecW8T.Block) : Block :=
  match b with
  | ViewSpecW8T.QB q => QB (mkQBlock (ViewSpecW8T.qb_pid q) (ViewSpecW8T.qb_txt q)
      (ViewSpecW8T.qb_rev q) (ViewSpecW8T.qb_obj q) (ViewSpecW8T.qb_orig q)
      (ViewSpecW8T.qb_aoff q) (ViewSpecW8T.qb_len q) (ViewSpecW8T.qb_page q)
      (ViewSpecW8T.qb_vu q) FoundFragment IsoBlock (ViewSpecW8T.qb_inl q))
  | ViewSpecW8T.TB t => TB (mkTBlock (ViewSpecW8T.tb_pid t) (ViewSpecW8T.tb_qref t)
      (ViewSpecW8T.tb_tlang t) (ViewSpecW8T.tb_segs t)
      (match ViewSpecW8T.tb_label t with
       | ViewSpecW8T.MachineUnreviewed => MachineUnreviewed
       | ViewSpecW8T.ReviewedBy l => ReviewedBy l end)
      (ViewSpecW8T.tb_prov t) (ViewSpecW8T.tb_mver t) (ViewSpecW8T.tb_gl t)
      (ViewSpecW8T.tb_vu t) IsoBlock)
  | ViewSpecW8T.WB p k w => WB p k w
  | ViewSpecW8T.XB p k => XB p k
  end.
Definition conv_v_T (V : ViewSpecW8T.View) : View :=
  (fst V, map (fun g => mkGroup (conv_b_T (ViewSpecW8T.head g))
    (map conv_b_T (ViewSpecW8T.tail g))) (snd V)).
Lemma blk_T : forall i, conv_b_T (ViewSpecW8T.blk i) = blk i.
Proof.
  intros [p k [q|tr|w]]; cbn; [rewrite inl_T|unfold TB_of; destruct (tr_st tr)|]; reflexivity.
Qed.
Lemma link_view_T : forall U, conv_v_T (ViewSpecW8T.view U) = view_with_x tl_by_decision ord_id blk U.
Proof.
  intros [h items|w]; [|reflexivity]. unfold conv_v_T. cbn [fst snd ViewSpecW8T.view
    ViewSpecW8T.view_with view_with_x ord_id]. f_equal. rewrite map_map. apply map_ext.
  intro i. cbn [ViewSpecW8T.head ViewSpecW8T.tail]. rewrite blk_T, map_map. f_equal.
  apply map_ext. exact blk_T.
Qed.
Lemma T7_view_T_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       map head (snd (conv_v_T (ViewSpecW8T.view (gate_a p (mkEnv M Pi H1 O1 c t) u1)))) =
         map head (snd (conv_v_T (ViewSpecW8T.view (gate_a p (mkEnv M Pi H2 O2 c t) u2)))) /\
       HiQSpec.shape (conv_v_T (ViewSpecW8T.view (gate_a p (mkEnv M Pi H1 O1 c t) u1))) =
         HiQSpec.shape (conv_v_T (ViewSpecW8T.view (gate_a p (mkEnv M Pi H2 O2 c t) u2)))).
Proof.
  intro S. apply mutant_tail_by_decision_refuted. intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  rewrite <- !view_x_by_decision, <- !link_view_T. exact (S p M Pi c t H1 H2 O1 O2 u1 u2 D).
Qed.

Lemma inl_M : forall x, ViewSpecW8M.inl_of x = inl_of x.
Proof.
  intro x. destruct (ViewSpecW8M.inl_of x) eqn:A, (inl_of x) eqn:B; try reflexivity.
  - apply ViewSpecW8M.inl_of_spec, inl_of_spec in A. congruence.
  - apply inl_of_spec, ViewSpecW8M.inl_of_spec in B. congruence.
Qed.
Definition conv_b_M (b : ViewSpecW8M.Block) : Block :=
  match b with
  | ViewSpecW8M.QB q => QB (mkQBlock (ViewSpecW8M.qb_pid q) (ViewSpecW8M.qb_txt q)
      (ViewSpecW8M.qb_rev q) (ViewSpecW8M.qb_obj q) (ViewSpecW8M.qb_orig q)
      (ViewSpecW8M.qb_aoff q) (ViewSpecW8M.qb_len q) (ViewSpecW8M.qb_page q)
      (ViewSpecW8M.qb_vu q) FoundFragment IsoBlock (ViewSpecW8M.qb_inl q))
  | ViewSpecW8M.TB t => TB (mkTBlock (ViewSpecW8M.tb_pid t) (ViewSpecW8M.tb_qref t)
      (ViewSpecW8M.tb_tlang t) (ViewSpecW8M.tb_segs t)
      (match ViewSpecW8M.tb_label t with
       | ViewSpecW8M.MachineUnreviewed => MachineUnreviewed
       | ViewSpecW8M.ReviewedBy l => ReviewedBy l end)
      (ViewSpecW8M.tb_prov t) (ViewSpecW8M.tb_mver t) (ViewSpecW8M.tb_gl t)
      (ViewSpecW8M.tb_vu t) IsoBlock)
  | ViewSpecW8M.WB p k w => WB p k w
  | ViewSpecW8M.XB p k => XB p k
  end.
Definition conv_v_M (V : ViewSpecW8M.View) : View :=
  (fst V, map (fun g => mkGroup (conv_b_M (ViewSpecW8M.head g))
    (map conv_b_M (ViewSpecW8M.tail g))) (snd V)).
Lemma blk_M : forall i, conv_b_M (ViewSpecW8M.blk i) = blk i.
Proof.
  intros [p k [q|tr|w]]; cbn; [rewrite inl_M|unfold TB_of; destruct (tr_st tr)|]; reflexivity.
Qed.
Lemma link_view_M : forall U, conv_v_M (ViewSpecW8M.view U) = view_with_x tl_negated ord_id blk U.
Proof.
  intros [h items|w]; [|reflexivity]. unfold conv_v_M. cbn [fst snd ViewSpecW8M.view
    ViewSpecW8M.view_with view_with_x ord_id]. f_equal. rewrite map_map. apply map_ext.
  intro i. cbn [ViewSpecW8M.head ViewSpecW8M.tail]. rewrite blk_M, map_map. f_equal.
  apply map_ext. exact blk_M.
Qed.
(* On the items of the W5 reviewer the (f2) mutant gives exactly V_mis. *)
Example f2_mutant_view_is_V_mis :
  view_with_x tl_negated ord_id blk (UnitOk ExamplesW4.header0 IndependentW5Final.items2) =
    IndependentW5Final.V_mis.
Proof. vm_compute. reflexivity. Qed.
(* T5_f2_list with the (f2) mutant in place of view is false (W5-R-01). *)
Lemma T5_f2_M_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> T5View.TBases items ->
       T5View.T5_f2 items (conv_v_M (ViewSpecW8M.view (UnitOk h items)))).
Proof.
  intro S. destruct IndependentW5Final.items2_premises as (N & _ & _ & T).
  apply IndependentW5Final.independent_mis_not_f2.
  rewrite <- f2_mutant_view_is_V_mis, <- link_view_M. exact (S _ _ N T).
Qed.

Lemma inl_R : forall x, ViewSpecW8R.inl_of x = inl_of x.
Proof.
  intro x. destruct (ViewSpecW8R.inl_of x) eqn:A, (inl_of x) eqn:B; try reflexivity.
  - apply ViewSpecW8R.inl_of_spec, inl_of_spec in A. congruence.
  - apply inl_of_spec, ViewSpecW8R.inl_of_spec in B. congruence.
Qed.
Definition conv_b_R (b : ViewSpecW8R.Block) : Block :=
  match b with
  | ViewSpecW8R.QB q => QB (mkQBlock (ViewSpecW8R.qb_pid q) (ViewSpecW8R.qb_txt q)
      (ViewSpecW8R.qb_rev q) (ViewSpecW8R.qb_obj q) (ViewSpecW8R.qb_orig q)
      (ViewSpecW8R.qb_aoff q) (ViewSpecW8R.qb_len q) (ViewSpecW8R.qb_page q)
      (ViewSpecW8R.qb_vu q) FoundFragment IsoBlock (ViewSpecW8R.qb_inl q))
  | ViewSpecW8R.TB t => TB (mkTBlock (ViewSpecW8R.tb_pid t) (ViewSpecW8R.tb_qref t)
      (ViewSpecW8R.tb_tlang t) (ViewSpecW8R.tb_segs t)
      (match ViewSpecW8R.tb_label t with
       | ViewSpecW8R.MachineUnreviewed => MachineUnreviewed
       | ViewSpecW8R.ReviewedBy l => ReviewedBy l end)
      (ViewSpecW8R.tb_prov t) (ViewSpecW8R.tb_mver t) (ViewSpecW8R.tb_gl t)
      (ViewSpecW8R.tb_vu t) IsoBlock)
  | ViewSpecW8R.WB p k w => WB p k w
  | ViewSpecW8R.XB p k => XB p k
  end.
Definition conv_v_R (V : ViewSpecW8R.View) : View :=
  (fst V, map (fun g => mkGroup (conv_b_R (ViewSpecW8R.head g))
    (map conv_b_R (ViewSpecW8R.tail g))) (snd V)).
Lemma blk_R : forall i, conv_b_R (ViewSpecW8R.blk i) = blk i.
Proof.
  intros [p k [q|tr|w]]; cbn; [rewrite inl_R|unfold TB_of; destruct (tr_st tr)|]; reflexivity.
Qed.
Lemma link_view_R : forall U, conv_v_R (ViewSpecW8R.view U) = view_with_x refers_to ord_rev blk U.
Proof.
  intros [h items|w]; [|reflexivity]. unfold conv_v_R. cbn [fst snd ViewSpecW8R.view
    ViewSpecW8R.view_with view_with_x ord_rev]. f_equal. rewrite map_map. apply map_ext.
  intro i. cbn [ViewSpecW8R.head ViewSpecW8R.tail]. rewrite blk_R, map_map. f_equal.
  apply map_ext. exact blk_R.
Qed.
(* On the items of the W5 reviewer the (f5) mutant gives exactly V_rev. *)
Example f5_mutant_view_is_V_rev :
  view_with_x refers_to ord_rev blk (UnitOk ExamplesW4.header0 IndependentW5Final.items2) =
    IndependentW5Final.V_rev.
Proof. vm_compute. reflexivity. Qed.
(* T5_f5_list with the (f5) mutant in place of view is false (W5-R-01). *)
Lemma T5_f5_R_refuted :
  ~ (forall h items, T5View.T5_f5 items (conv_v_R (ViewSpecW8R.view (UnitOk h items)))).
Proof.
  intro S. apply IndependentW5Final.independent_rev_not_f5.
  rewrite <- f5_mutant_view_is_V_rev, <- link_view_R. exact (S _ _).
Qed.

Print Assumptions link_O.
Print Assumptions link_P.
Print Assumptions link_N.
Print Assumptions link_H.
Print Assumptions release_x_withholdH.
Print Assumptions T7_O_refuted.
Print Assumptions T7_P_refuted.
Print Assumptions L13_4_1_N_refuted.
Print Assumptions T7_H_refuted.
Print Assumptions link_hiQ.
Print Assumptions T7_K_refuted.
Print Assumptions link_view_T.
Print Assumptions T7_view_T_refuted.
Print Assumptions link_view_M.
Print Assumptions f2_mutant_view_is_V_mis.
Print Assumptions T5_f2_M_refuted.
Print Assumptions link_view_R.
Print Assumptions f5_mutant_view_is_V_rev.
Print Assumptions T5_f5_R_refuted.
