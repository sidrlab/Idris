(* A1-r5 §§10–11, 13.2. T4c, completeness of the E0a gate. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec InputSpec
  AdmissibleA AdmissibleAUnique ManifestAlg ManifestRefl LookupRefl
  BoundaryRefl PolicyAlg PolicyRefl PageRefl InputAlg InputRefl PepAlg PepRefl
  GateA GateARefl GateASound TheoremsT7.
Import ListNotations.

(* G2–G6. L5_4 includes the representation bounds on auth (DECISION §10.1). *)
Lemma preflight_complete : forall p m pi c t sk,
  AdmUnit p m pi c t sk -> preflight p m pi c t sk = None.
Proof.
  intros p m pi c t sk (K & P & F & C & S).
  apply L3_5 in K. apply L5_4 in P. apply L5_6 in F.
  apply L6_1 in C. apply L7_1 in S.
  unfold preflight. now rewrite K, P, F, C, S.
Qed.

(* G1–G9. The same output list carries all positions, including KT and KX. *)
Theorem T4c_unit : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    gate_a p e u = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk).
Proof.
  intros p e u sk DEC ADM. apply preflight_complete in ADM.
  unfold gate_a. rewrite DEC, ADM.
  eexists. eexists. split; [reflexivity|].
  split; [reflexivity|apply release_alignment].
Qed.

Corollary T4c_empty : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  sk_items sk = [] ->
  gate_a p e u =
    UnitOk (mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e)) [].
Proof.
  intros p e u sk DEC ADM EMPTY.
  destruct (T4c_unit p e u sk DEC ADM) as (h & items & OUT & -> & AL).
  rewrite EMPTY in AL. destruct items; [exact OUT|discriminate AL].
Qed.

(* QS6. For a requested facsimile, TextOnly requires both fallback and
   failure of the joint coverage and coherence condition. *)
Lemma page_claim_complete : forall m pi t rv start len pr pg,
  PageOK m pi t pr rv start len pg ->
  page_claim m pi t rv start len pr = Some pg.
Proof.
  intros m pi t rv start len [pr|] pg OK.
  - cbn [PageOK] in OK. cbn [page_claim].
    destruct OK as [(ps & ids & -> & [C P] & R & S) | (-> & F & N)].
    + rewrite (proj2 (L10_2_some m pi t rv (requested_fac pr) start len ps ids)
        (conj C (conj P (conj R S)))). reflexivity.
    + rewrite (proj2 (L10_2_none m pi t rv (requested_fac pr) start len) N), F.
      reflexivity.
  - cbn [PageOK] in OK. now subst pg.
Qed.

Lemma admitQ_complete : forall p m pi c t id ev off len pr q,
  K1 m ->
  AdmQ p m pi c t (SQ id ev off len pr) q ->
  admitQ p m pi c t id ev off len pr = DQ q.
Proof.
  intros p m pi c t id ev off len pr q K AQ.
  (* QS7. Soundness supplies AQ3 and AQ9 for the computed value, including
     the requested anchors even for TextOnly. L11.2 identifies all fields. *)
  enough (exists q', admitQ p m pi c t id ev off len pr = DQ q') as [q' EQ].
  { rewrite EQ. f_equal.
    exact (L11_2_Q p m pi c t _ q' q
      (admitQ_sound p m pi c t id ev off len pr q' K EQ) AQ). }
  cbn [AdmQ] in AQ.
  destruct AQ as (src & (I & ID & U & REV) & (L & B) & _ & (BL & BR) &
    SEL & PERM & FIELDS & PAGE & _).
  (* QS1–QS5 *)
  assert (LOOK : lookup ev m = Some src).
  { apply (L10_3 m ev src K). exact (conj I (conj ID U)). }
  assert (LIVE : revEb pi (eid src) t = false).
  { rewrite ID. apply (false_ref _ _ (revEb_ref pi ev t)). exact REV. }
  assert (NZ : (len =? 0) = false) by (apply Nat.eqb_neq; lia).
  apply Nat.ltb_ge in B. apply L4_1 in BL, BR.
  assert (MATCH : opt_b (id_eqb (erev src)) (c_sel c) = true).
  { destruct SEL as [-> | ->]; [reflexivity|apply id_eqb_spec; reflexivity]. }
  assert (ALLOW : eval pi (release_req c (erev src) citation None t) = Allow).
  { apply L5_1. exact PERM. }
  (* AQ8 uses the absolute start from AQ7. *)
  destruct FIELDS as (_ & _ & _ & _ & _ & _ & _ & START & _).
  unfold AQ8 in PAGE. rewrite START in PAGE. apply page_claim_complete in PAGE.
  unfold admitQ. rewrite LOOK, LIVE, NZ, B, BL, BR, MATCH, ALLOW, PAGE.
  eexists. reflexivity.
Qed.

(* The output position is fixed before choosing q. No T need refer to it. *)
Theorem T4c_Q : forall p e u sk h items i id ev off len pr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  exists x, nth_error items i = Some x /\
    forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e)
      (SQ id ev off len pr) q -> item_dec x = DQ q.
Proof.
  intros p [m pi hs os c t] u sk h items i id ev off len pr DEC ADM OUT POS.
  destruct (L13_4_1 p m pi hs os c t u h items sk i id ev off len pr OUT DEC POS)
    as (x & AT & D).
  exists x. split; [exact AT|]. intros q AQ. rewrite D.
  apply admitQ_complete; [exact (proj1 (proj1 ADM))|exact AQ].
Qed.

(* G7. Only SQ contributes a row, so its index in QR need not be its
   skeleton index. No earlier row with the same pid can hide it, even DW. *)
Lemma find_qr_row : forall p m pi c t ss qr ev off len pr,
  NoDup (map pid ss) ->
  In (SQ qr ev off len pr) ss ->
  find (fun x => id_eqb (fst x) qr)
    (flat_map qr_row (map (plan_item p m pi c t) ss)) =
  Some (qr, admitQ p m pi c t qr ev off len pr).
Proof.
  intros p m pi c t ss qr ev off len pr.
  induction ss as [|s ss IH]; intros ND IN; [contradiction|].
  destruct IN as [->|IN].
  - cbn [map flat_map plan_item qr_row app find fst].
    now rewrite (proj2 (id_eqb_spec _ qr qr) eq_refl).
  - apply NoDup_cons_iff in ND as [FRESH ND]. specialize (IH ND IN).
    destruct s as [id ev' off' len' pr'|id base|id tag bytes]; [|exact IH|exact IH].
    cbn [map flat_map plan_item qr_row app find fst].
    destruct (id_eqb id qr) eqn:E; [|exact IH].
    apply id_eqb_spec in E. subst id. exfalso.
    apply FRESH. exact (in_map pid _ _ IN).
Qed.

(* G7–G8. Recover the entire list used by AT1 from this gate result. *)
Lemma gate_items : forall p e u sk h items,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  let planned := map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e))
    (sk_items sk) in
  items = map (release_item p e (pay u) (flat_map qr_row planned)) planned.
Proof.
  intros p e u sk h items DEC ADM OUT. apply preflight_complete in ADM.
  unfold gate_a in OUT. rewrite DEC, ADM in OUT. now injection OUT.
Qed.

(* TS1 iff AT1, independently of the decision at the translation slot. *)
Theorem T4c_basis : forall p e u sk h items i id qr q,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  let planned := map (plan_item p (env_m e) (env_policy e) (env_c e) (env_t e))
    (sk_items sk) in
  find_basis qr (flat_map qr_row planned) = Some q <->
    exists j, AT1 items i j qr q.
Proof.
  intros p e u sk h items i id qr q DEC ADM OUT POS.
  rewrite (gate_items p e u sk h items DEC ADM OUT).
  destruct ADM as (_ & _ & _ & _ & ND & _ & _ & EAR).
  split.
  - exact (earlier_basis_sound p e (pay u) (sk_items sk) i id qr q ND EAR POS).
  - intros (j & _ & AT). rewrite !nth_error_map in AT.
    destruct (nth_error (sk_items sk) j) as [[key ev off len pr| |]|] eqn:J;
      try discriminate AT.
    cbn [option_map plan_item release_item] in AT. injection AT as -> D.
    apply nth_error_In in J. unfold find_basis.
    erewrite find_qr_row by eassumption. now rewrite D.
Qed.

Lemma finishT_complete : forall p e id qr q tp r src vT vD tr,
  K1 (env_m e) ->
  AT4 p e q tp r -> AT5 p r tr -> AT6 p e q src tr ->
  AT7 e q r vT vD -> AT8 id qr q r vT vD tr ->
  finishT p e id qr q tp r = DT tr.
Proof.
  intros p e id qr q tp r src vT vD tr K [[BIND POL] LANG] PAR
    (PART & IN & ID & BOUND) (PT & LT & PD & LD) FIELDS.
  (* TS5. RecPol includes WF_Policy for the historical policy. *)
  assert (MATCH : rec_matchb r (env_c e) q (env_t e) tp = true).
  { apply L8_1_match. exact (conj BIND LANG). }
  apply L8_1_pol in POL.
  (* TS6–TS7. K1 makes the AT6 witness the entry used at q.off + g.off. *)
  unfold AT5 in PAR.
  assert (SEG : segmentsb p (env_m e) q (tr_segs tr) = true).
  { apply segments_ref. exists src. split; [|exact (conj PART BOUND)].
    apply (L10_3 _ _ _ K). split; [exact IN|]. split; [exact ID|].
    intros src' IN' ID'.
    apply (nodup_map_unique _ _ eid _ _ _ (proj1 K) IN' IN).
    now rewrite ID', ID. }
  (* TS8–TS9. Both rights and both leases use the requests from AT7.
     AT8 fixes all fields, including Unreviewed and the cap from q.vu. *)
  apply L5_1 in PT, PD. apply L5_3 in LT, LD. subst vT vD.
  unfold translation_req in PT. unfold display_req in PD.
  unfold finishT, release_req. rewrite MATCH, POL, PAR, SEG, PT, PD.
  exact (f_equal DT (eq_sym FIELDS)).
Qed.

(* TS1–TS4. The only link needed from the output to QR is the earlier DQ. *)
Lemma admitT_complete : forall p e payload qs items i id qr tr,
  K1 (env_m e) ->
  (forall q, (exists j, AT1 items i j qr q) -> find_basis qr qs = Some q) ->
  AdmT_a p e payload items i (ST id qr) tr ->
  admitT p e payload qs id qr = DT tr.
Proof.
  intros p e payload qs items i id qr tr K BASIS AT.
  cbn [AdmT_a] in AT.
  destruct AT as (j & q & b & tp & r & src & vT & vD & J & (N & IN & DEC) &
    REC & R4 & R5 & R6 & R7 & R8).
  assert (PAY : payload_rows id payload = [(id,b)]).
  { apply L10_4_payload. exact (conj N (conj IN eq_refl)). }
  apply L10_4_record in REC.
  unfold admitT. rewrite (BASIS q (ex_intro _ j J)), PAY, DEC, REC.
  exact (finishT_complete p e id qr q tp r src vT vD tr K R4 R5 R6 R7 R8).
Qed.

(* G8 fixes the slot before tr is chosen. AT1 reads the same items as OUT. *)
Theorem T4c_T : forall p e u sk h items i id qr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  exists x, nth_error items i = Some x /\
    forall tr, AdmT_a p e (pay u) items i (ST id qr) tr -> item_dec x = DT tr.
Proof.
  intros p e u sk h items i id qr DEC ADM OUT POS.
  eexists. split.
  - rewrite (gate_items p e u sk h items DEC ADM OUT), !nth_error_map, POS.
    reflexivity.
  - intros tr AT. cbn [option_map plan_item release_item item_dec].
    apply (admitT_complete p e (pay u) _ items i id qr tr).
    + exact (proj1 (proj1 ADM)).
    + intro q. exact (proj2 (T4c_basis p e u sk h items i id qr q DEC ADM OUT POS)).
    + exact AT.
Qed.

(* §13.2. Fix the header and the whole list before quantifying over positions.
   Each successful nth_error on the skeleton also fixes the output slot. *)
Theorem T4c : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h items,
    gate_a p e u = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    (forall i id ev off len pr,
      nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error items i = Some x /\
        forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e)
          (SQ id ev off len pr) q -> item_dec x = DQ q) /\
    (forall i id qr,
      nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error items i = Some x /\
        forall tr, AdmT_a p e (pay u) items i (ST id qr) tr -> item_dec x = DT tr).
Proof.
  intros p e u sk DEC ADM.
  destruct (T4c_unit p e u sk DEC ADM) as (h & items & OUT & HDR & AL).
  exists h, items. split; [exact OUT|]. split; [exact HDR|]. split; [exact AL|].
  split.
  - intros i id ev off len pr.
    exact (T4c_Q p e u sk h items i id ev off len pr DEC ADM OUT).
  - intros i id qr. exact (T4c_T p e u sk h items i id qr DEC ADM OUT).
Qed.

Corollary T4c_unit_iff : forall p e u,
  (exists h items, gate_a p e u = UnitOk h items) <->
  exists sk, gp_dec_sk p (sb u) = Some sk /\
    AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk.
Proof.
  intros p e u. split.
  - intros (h & items & OUT).
    destruct (T4 p e u h items OUT) as (sk & DEC & ADM & _).
    exists sk. exact (conj DEC ADM).
  - intros (sk & DEC & ADM).
    destruct (T4c p e u sk DEC ADM) as (h & items & OUT & _).
    exists h, items. exact OUT.
Qed.

(* T4 and §11.2 give uniqueness of an issued value (DECISION §49).
   For T, both witnesses refer to the same payload, list and index. *)
Lemma T4_issued_unique : forall p e u sk h items i s x,
  gp_dec_sk p (sb u) = Some sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some s ->
  nth_error items i = Some x ->
  (forall q, item_dec x = DQ q ->
    unique (AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s) q) /\
  (forall tr, item_dec x = DT tr -> unique (AdmT_a p e (pay u) items i s) tr).
Proof.
  intros p e u sk h items i s x DEC OUT POS AT.
  pose proof (T4 p e u) as A. rewrite OUT in A.
  destruct (A h items eq_refl) as (sk' & DEC' & _ & _ & _ & CHECK).
  rewrite DEC in DEC'. injection DEC' as <-.
  destruct (CHECK i x s AT POS) as (Q & T & _). split.
  - intros q D. specialize (Q q D). split; [exact Q|].
    intros q' Q'. exact (L11_2_Q p _ _ _ _ s q q' Q Q').
  - intros tr D. specialize (T tr D). split; [exact T|].
    intros tr' T'. exact (L11_2_T p e (pay u) items i s tr tr'
      (admissible_items_nodup p e u h items A) T T').
Qed.

Corollary T4c_Q_iff : forall p e u sk h items i id ev off len pr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
  exists x, nth_error items i = Some x /\
    forall q, item_dec x = DQ q <-> AdmQ p (env_m e) (env_policy e) (env_c e)
      (env_t e) (SQ id ev off len pr) q.
Proof.
  intros p e u sk h items i id ev off len pr DEC ADM OUT POS.
  destruct (T4c_Q p e u sk h items i id ev off len pr DEC ADM OUT POS) as (x & AT & Q).
  exists x. split; [exact AT|]. intro q. split; [|exact (Q q)].
  destruct (T4_issued_unique p e u sk h items i _ x DEC OUT POS AT) as [ISSUED _].
  intro D. exact (proj1 (ISSUED q D)).
Qed.

Corollary T4c_T_iff : forall p e u sk h items i id qr,
  gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  gate_a p e u = UnitOk h items ->
  nth_error (sk_items sk) i = Some (ST id qr) ->
  exists x, nth_error items i = Some x /\
    forall tr, item_dec x = DT tr <-> AdmT_a p e (pay u) items i (ST id qr) tr.
Proof.
  intros p e u sk h items i id qr DEC ADM OUT POS.
  destruct (T4c_T p e u sk h items i id qr DEC ADM OUT POS) as (x & AT & T).
  exists x. split; [exact AT|]. intro tr. split; [|exact (T tr)].
  destruct (T4_issued_unique p e u sk h items i _ x DEC OUT POS AT) as [_ ISSUED].
  intro D. exact (proj1 (ISSUED tr D)).
Qed.
