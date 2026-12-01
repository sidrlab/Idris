(* A1-r5 §11, §13.2. Proof-only bridges to accepted W0–W2.
   Candidate scripts; not a machine result until compilation and audit. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec
  AdmissibleA ManifestAlg ManifestRefl TextAlg TextRefl BoundaryAlg BoundaryRefl
  PolicyAlg PolicyRefl PageAlg PageRefl InputAlg InputRefl PepAlg PepRefl
  LookupRefl GateA GateARefl.
Import ListNotations.

Lemma preflight_sound : forall p m pi c t sk,
  preflight p m pi c t sk = None -> AdmUnit p m pi c t sk.
Proof.
  intros p m pi c t sk H. unfold preflight in H.
  destruct (wf_K (gp_scheme p) (gp_gbw p) m) eqn:K; cbn [negb] in H; try discriminate.
  destruct (wf_policy (gp_scheme p) pi) eqn:P; cbn [negb] in H; try discriminate.
  destruct (fresh pi t) eqn:F; cbn [negb] in H; try discriminate.
  destruct (wf_c (gp_scheme p) c) eqn:C; cbn [negb] in H; try discriminate.
  destruct (wf_unit (gp_scheme p) (gp_nmax p) sk) eqn:S; cbn [negb] in H; try discriminate.
  apply L3_5 in K. apply L5_4 in P. apply L5_6 in F.
  apply L6_1 in C. apply L7_1 in S.
  exact (conj K (conj P (conj F (conj C S)))).
Qed.

Lemma boundary_failure_none : forall l r,
  boundary_failure l r = None -> l = BYes /\ r = BYes.
Proof. destruct l, r; simpl; intros H; try discriminate; auto. Qed.

Lemma permission_none : forall pi rq,
  permission_reason (eval pi rq) = None -> Permitted pi rq.
Proof. intros pi rq H. apply release_result_ref in H. exact H. Qed.

Lemma page_claim_sound : forall m pi t rv start len pr pg,
  page_claim m pi t rv start len pr = Some pg ->
  PageOK m pi t pr rv start len pg.
Proof.
  intros m pi t rv start len [pr|] pg H.
  - cbn [page_claim] in H. cbn [PageOK].
    destruct (cover m pi t rv (requested_fac pr) start len) as [[ps ids]|] eqn:E.
    + injection H as <-. apply L10_2_some in E.
      destruct E as (C & P & R & S).
      left. exists ps, ids. exact (conj eq_refl (conj (conj C P) (conj R S))).
    + destruct (fallback pr) eqn:F; try discriminate.
      injection H as <-. apply L10_2_none in E.
      right. exact (conj eq_refl (conj eq_refl E)).
  - cbn [page_claim] in H. injection H as <-. reflexivity.
Qed.

Lemma quote_lease_anchors_spec : forall m pi t rv start len pr x,
  In x (quote_lease_anchors m pi t rv start len pr) <->
  QuoteAnchorSet m pi t pr rv start len x.
Proof.
  intros m pi t rv start len [pr|] x.
  - cbn [quote_lease_anchors QuoteAnchorSet].
    exact (proj2 (used_ref m pi t rv (requested_fac pr) start len) x).
  - reflexivity.
Qed.

Lemma admitQ_sound : forall p m pi c t id ev off len pr q,
  K1 m ->
  admitQ p m pi c t id ev off len pr = DQ q ->
  AdmQ p m pi c t (SQ id ev off len pr) q.
Proof.
  intros p m pi c t id ev off len pr q K H.
  unfold admitQ in H.
  destruct (lookup ev m) as [src|] eqn:E; try discriminate.
  destruct (revEb pi (eid src) t) eqn:R; try discriminate.
  destruct ((len =? 0) || (length (txt src) <? off + len)) eqn:B; try discriminate.
  destruct (boundary_failure (bstat (gp_gbw p) src off)
    (bstat (gp_gbw p) src (off+len))) as [why|] eqn:BD; try discriminate.
  destruct (negb (opt_b (id_eqb (erev src)) (c_sel c))) eqn:S; try discriminate.
  destruct (permission_reason (eval pi (release_req c (erev src) citation None t)))
    as [why|] eqn:P; try discriminate.
  destruct (page_claim m pi t (erev src) (base src + off) len pr)
    as [pg|] eqn:PG; try discriminate.
  injection H as <-.
  destruct (proj1 (L10_3 m ev src K) E) as (I & ID & U).
  assert (L : 1 <= len /\ off + len <= length (txt src)).
  { apply orb_false_iff in B. destruct B as [N M].
    apply Nat.eqb_neq in N. apply Nat.ltb_ge in M. lia. }
  destruct (boundary_failure_none _ _ BD) as [BL BR].
  apply L4_1 in BL. apply L4_1 in BR.
  apply negb_false_iff in S.
  assert (Sel : c_sel c = None \/ c_sel c = Some (erev src)).
  { destruct (c_sel c) as [rv|] eqn:SE; [right|left; reflexivity].
    pose proof ((proj1 (opt_b_spec RevId (id_eqb (erev src))
      (fun x => erev src = x) (Some rv) (id_eqb_spec _ (erev src)))) S) as HS.
    specialize (HS rv eq_refl). congruence. }
  apply permission_none in P.
  apply page_claim_sound in PG.
  cbn [AdmQ]. exists src.
  split.
  { unfold AQ1. refine (conj I (conj ID (conj U _))).
    rewrite <- ID. exact (proj1 (false_ref _ _ (revEb_ref pi (eid src) t)) R). }
  split; [exact L|].
  split.
  { unfold AQ3; cbn.
    destruct (L2_2 (txt src) off len (proj2 L)) as (LT & (y & z & EQ & LY) & _).
    exists y,z; auto. }
  split; [exact (conj BL BR)|].
  split; [exact Sel|].
  split; [exact P|].
  split; [unfold AQ7; cbn; repeat split; reflexivity|].
  split; [exact PG|].
  unfold AQ9; cbn [q_aoff q_vu].
  rewrite <- ID.
  apply (proj2 (L5_7 pi (citation_req c (erev src) t) (eid src)
    (quote_lease_anchors m pi t (erev src) (base src+off) len pr)
    (QuoteAnchorSet m pi t pr (erev src) (base src+off) len)
    (leaseQ pi (release_req c (erev src) citation None t) (eid src)
      (quote_lease_anchors m pi t (erev src) (base src+off) len pr))
    (quote_lease_anchors_spec m pi t (erev src) (base src+off) len pr))).
  reflexivity.
Qed.

Lemma admitQ_no_T : forall p m pi c t id ev off len pr tr,
  admitQ p m pi c t id ev off len pr <> DT tr.
Proof.
  intros. unfold admitQ.
  destruct (lookup ev m) as [src|]; try discriminate.
  destruct (revEb pi (eid src) t),
    ((len =? 0) || (length (txt src) <? off+len)); try discriminate.
  destruct (boundary_failure _ _) as [why|]; try discriminate.
  destruct (negb (opt_b (id_eqb (erev src)) (c_sel c))); try discriminate.
  destruct (permission_reason (eval _ _)) as [why|]; try discriminate.
  destruct (page_claim _ _ _ _ _ _ _) as [pg|]; discriminate.
Qed.

Lemma finishT_sound : forall p e id qr q tp r tr,
  K1 (env_m e) -> finishT p e id qr q tp r = DT tr ->
  exists src vT vD, AT4 p e q tp r /\ AT5 p r tr /\
    AT6 p e q src tr /\ AT7 e q r vT vD /\ AT8 id qr q r vT vD tr.
Proof.
  intros p e id qr q tp r tr K H.
  unfold finishT in H.
  destruct (negb (rec_matchb r (env_c e) q (env_t e) tp)) eqn:RM; try discriminate.
  destruct (negb (rec_polb (gp_scheme p) (env_h e) r)) eqn:RP; try discriminate.
  destruct (gp_parseT p (rec_resp r)) as [gs|] eqn:PAR; try discriminate.
  destruct (negb (segmentsb p (env_m e) q gs)) eqn:SEG; try discriminate.
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) translation None (env_t e)))) as [why|] eqn:PT; try discriminate.
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e))))
    as [why|] eqn:PD; try discriminate.
  injection H as <-.
  apply negb_false_iff in RM, RP, SEG.
  apply L8_1_match in RM. destruct RM as [RB LANG].
  apply L8_1_pol in RP. apply segments_ref in SEG.
  destruct SEG as (src & LU & PART & BND).
  destruct (proj1 (L10_3 (env_m e) (q_ev q) src K) LU) as (I & ID & _).
  apply permission_none in PT, PD.
  exists src,
    (lease (env_policy e) (translation_req (env_c e) (q_rev q) (env_t e))),
    (lease (env_policy e) (display_req (env_c e) (q_rev q) (rec_prov r) (env_t e))).
  split; [exact (conj (conj RB RP) LANG)|].
  split; [exact PAR|].
  split; [exact (conj PART (conj I (conj ID BND)))|].
  split.
  - exact (conj PT (conj (lease_sound _ _) (conj PD (lease_sound _ _)))).
  - reflexivity.
Qed.

Lemma finishT_no_Q : forall p e id qr q tp r q',
  finishT p e id qr q tp r <> DQ q'.
Proof.
  intros p e id qr q tp r q'. unfold finishT.
  destruct (negb (rec_matchb r (env_c e) q (env_t e) tp)); try discriminate.
  destruct (negb (rec_polb (gp_scheme p) (env_h e) r)); try discriminate.
  destruct (gp_parseT p (rec_resp r)) as [gs|]; try discriminate.
  destruct (negb (segmentsb p (env_m e) q gs)); try discriminate.
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) translation None (env_t e)))) as [why|]; try discriminate.
  destruct (permission_reason (eval (env_policy e)
    (release_req (env_c e) (q_rev q) derived_display (Some (rec_prov r)) (env_t e)))) as [why|]; discriminate.
Qed.

Lemma admitT_no_Q : forall p e payload qs id qr q',
  admitT p e payload qs id qr <> DQ q'.
Proof.
  intros. unfold admitT.
  destruct (find_basis qr qs) as [q|]; try discriminate.
  destruct (payload_rows id payload) as [|[id' b] [|row rows]]; try discriminate.
  destruct (gp_dec_tp p b) as [tp|]; try discriminate.
  destruct (record_rows (tp_proc tp) (env_o e)) as [|r [|r' rs]]; try discriminate.
  apply finishT_no_Q.
Qed.

Lemma admitT_sound : forall p e payload qs items i id qr tr,
  K1 (env_m e) ->
  (forall q, find_basis qr qs = Some q -> exists j, AT1 items i j qr q) ->
  admitT p e payload qs id qr = DT tr ->
  AdmT_a p e payload items i (ST id qr) tr.
Proof.
  intros p e payload qs items i id qr tr K BASIS H.
  unfold admitT in H.
  destruct (find_basis qr qs) as [q|] eqn:Q; try discriminate.
  destruct (payload_rows id payload) as [|[id' b] [|row rows]] eqn:PAY; try discriminate.
  destruct (gp_dec_tp p b) as [tp|] eqn:DEC; try discriminate.
  destruct (record_rows (tp_proc tp) (env_o e)) as [|r [|r' rs]] eqn:REC; try discriminate.
  apply L10_4_payload in PAY; cbn in PAY. destruct PAY as (NP & IP & EQ).
  subst id'.
  apply L10_4_record in REC. destruct REC as (NR & IR & ER).
  assert (B : exists j, AT1 items i j qr q).
  { apply BASIS. first [reflexivity | exact Q]. }
  destruct B as [j J].
  destruct (finishT_sound p e id qr q tp r tr K H) as (src & vT & vD & R4 & R5 & R6 & R7 & R8).
  cbn [AdmT_a]. exists j,q,b,tp,r,src,vT,vD.
  exact (conj J (conj (conj NP (conj IP DEC)) (conj (conj NR (conj IR ER))
    (conj R4 (conj R5 (conj R6 (conj R7 R8))))))).
Qed.

Lemma find_basis_in : forall qr qs q,
  find_basis qr qs = Some q -> In (qr,DQ q) qs.
Proof.
  intros qr qs q H. unfold find_basis in H.
  destruct (find (fun x => id_eqb (fst x) qr) qs) as [[id d]|] eqn:F; try discriminate.
  destruct d as [q'|tr|why]; try discriminate.
  injection H as <-. apply find_some in F. destruct F as [I E].
  cbn in E. apply id_eqb_spec in E. now subst id.
Qed.

Lemma qr_row_sound : forall p m pi c t ss qr q,
  In (qr,DQ q) (flat_map qr_row (map (plan_item p m pi c t) ss)) ->
  exists ev off len pr, In (SQ qr ev off len pr) ss /\
    admitQ p m pi c t qr ev off len pr = DQ q.
Proof.
  intros p m pi c t ss qr q H.
  apply in_flat_map in H. destruct H as [pl [I J]].
  apply in_map_iff in I. destruct I as [s [E I]].
  subst pl. destruct s as [id ev off len pr|id base|id tag bytes]; simpl in J; try contradiction.
  destruct J as [E|[]]. injection E as E1 E2. subst id.
  exists ev,off,len,pr; auto.
Qed.

Lemma earlier_basis_sound : forall p e payload ss i id qr q,
  NoDup (map pid ss) -> EarlierQ ss ->
  nth_error ss i = Some (ST id qr) ->
  find_basis qr (flat_map qr_row
    (map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e)) ss)) = Some q ->
  exists j, AT1
    (map (release_item p e payload
      (flat_map qr_row (map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e)) ss)))
      (map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e)) ss))
    i j qr q.
Proof.
  intros p e payload ss i id qr q ND EAR AT F.
  apply find_basis_in in F. apply qr_row_sound in F.
  destruct F as (ev & off & len & pr & IN & D).
  destruct (EAR i id qr AT) as (j & ev' & off' & len' & pr' & LT & J).
  assert (E : SQ qr ev off len pr = SQ qr ev' off' len' pr').
  { eapply nodup_map_unique with (f:=pid) (l:=ss).
    - exact ND.
    - exact IN.
    - eapply nth_error_In; exact J.
    - reflexivity. }
  rewrite <- E in J. exists j. split; [exact LT|].
  rewrite !nth_error_map, J. cbn [option_map plan_item release_item].
  now rewrite D.
Qed.

Lemma release_alignment : forall p e payload qs ss,
  map (fun x => (item_pid x,item_kind x))
    (map (release_item p e payload qs)
      (map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e)) ss)) =
  map (fun s => (pid s, kind s)) ss.
Proof.
  intros p e payload qs ss. induction ss as [|s ss IH]; simpl; auto.
  destruct s; simpl; now rewrite IH.
Qed.

Theorem T4 : forall p e u, Admissible_a p e u (gate_a p e u).
Proof.
  intros p e u h items OUT. unfold gate_a in OUT.
  destruct (gp_dec_sk p (sb u)) as [sk|] eqn:DEC; try discriminate.
  destruct (preflight p (env_m e) (env_policy e) (env_c e) (env_t e) sk)
    as [why|] eqn:PRE; try discriminate.
  injection OUT as EH EI. subst h; subst items.
  apply preflight_sound in PRE.
  assert (K : K1 (env_m e)) by (exact (proj1 (proj1 PRE))).
  assert (WF : WF_unit (gp_scheme p) (gp_nmax p) sk) by (exact (proj2 (proj2 (proj2 (proj2 PRE))))).
  destruct WF as (ND & _ & _ & EAR).
  exists sk.
  split; [first [exact DEC | reflexivity]|]. split; [exact PRE|]. split; [reflexivity|].
  split; [apply release_alignment|].
  intros i item s HI HS.
  rewrite !nth_error_map, HS in HI.
  injection HI as <-.
  destruct s as [id ev off len pr|id qr|id tag bytes]; cbn [plan_item release_item item_dec].
  - split.
    + intros q H. eapply admitQ_sound; eauto.
    + split.
      * intros tr H. exfalso. eapply admitQ_no_T; exact H.
      * intros ? ? ? H; discriminate.
  - split.
    + intros q H. exfalso. eapply admitT_no_Q; exact H.
    + split.
      * intros tr H. eapply admitT_sound; [exact K| |exact H].
        intros q F. eapply earlier_basis_sound; eauto.
      * intros ? ? ? H; discriminate.
  - split; [intros q H; discriminate|].
    split; [intros tr H; discriminate|intros; reflexivity].
Qed.
