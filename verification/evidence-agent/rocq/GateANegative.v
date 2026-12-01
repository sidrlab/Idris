(* A1-r5 §13.2: negative consequences of T4, not refusal-code completeness. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types ManifestSpec TextSpec
  BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec
  AdmissibleA GateA GateASound.
Import ListNotations.

(* Proof-layer relation. This is deliberately not a dependency of AdmissibleA. *)
Definition GateAt (p : GateParams) (e : Env) (u : RawUnit)
    (items : list Item) (i : nat) (s : SItem) (d : Decision) : Prop :=
  exists sk h item, gp_dec_sk p (sb u) = Some sk /\
    gate_a p e u = UnitOk h items /\ nth_error (sk_items sk) i = Some s /\
    nth_error items i = Some item /\ item_dec item = d.

Lemma GateAt_semantics : forall p e u items i s d,
  GateAt p e u items i s d ->
  (forall q, d = DQ q ->
    AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q) /\
  (forall tr, d = DT tr -> AdmT_a p e (pay u) items i s tr) /\
  (forall id tag bytes, s = SX id tag bytes -> d = DW unsupported_type).
Proof.
  intros p e u items i s d (sk & h & item & D & G & S & I & E).
  destruct (T4 p e u h items G) as (sk' & D' & A & H & M & R).
  assert (sk' = sk) by congruence. subst sk'.
  rewrite <- E. exact (R i item s I S).
Qed.

Theorem N_U : forall p e u,
  ~ (exists sk, gp_dec_sk p (sb u) = Some sk /\
    AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk) ->
  forall h items, gate_a p e u <> UnitOk h items.
Proof.
  intros p e u N h items G. apply N.
  destruct (T4 p e u h items G) as (sk & D & A & _).
  exists sk; auto.
Qed.

Lemma N_U_decode : forall p e u,
  gp_dec_sk p (sb u) = None -> forall h items, gate_a p e u <> UnitOk h items.
Proof.
  intros p e u D. apply N_U. intros (sk & S & _); congruence.
Qed.

Lemma N_U_invalid : forall p e u sk,
  gp_dec_sk p (sb u) = Some sk ->
  (~ WF_K (gp_scheme p) (gp_gbw p) (env_m e) \/
   ~ WF_Policy (gp_scheme p) (env_policy e) \/
   ~ Fresh (env_policy e) (env_t e) \/
   ~ WF_c (gp_scheme p) (env_c e) \/
   ~ WF_unit (gp_scheme p) (gp_nmax p) sk) ->
  forall h items, gate_a p e u <> UnitOk h items.
Proof.
  intros p e u sk D N. apply N_U.
  intros (sk' & D' & A). assert (sk' = sk) by congruence. subst sk'.
  unfold AdmUnit in A. tauto.
Qed.

Theorem N_Q : forall p e u items i s q,
  ~ AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q ->
  ~ GateAt p e u items i s (DQ q).
Proof.
  intros p e u items i s q N G.
  exact (N (proj1 (GateAt_semantics _ _ _ _ _ _ _ G) q eq_refl)).
Qed.

Theorem N_X : forall p e u items i id tag bytes d,
  GateAt p e u items i (SX id tag bytes) d -> d = DW unsupported_type.
Proof.
  intros p e u items i id tag bytes d G.
  exact (proj2 (proj2 (GateAt_semantics _ _ _ _ _ _ _ G)) id tag bytes eq_refl).
Qed.

Theorem N_T : forall p e u items i s tr,
  ~ AdmT_a p e (pay u) items i s tr -> ~ GateAt p e u items i s (DT tr).
Proof.
  intros p e u items i s tr N G.
  exact (N (proj1 (proj2 (GateAt_semantics _ _ _ _ _ _ _ G)) tr eq_refl)).
Qed.

Lemma N_Q_missing : forall p e u items i id ev off len pr q,
  (forall src, In src (entries (env_m e)) -> eid src <> ev) ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q H; apply N_Q.
  intros (src & (I & E & _) & _). exact (H src I E).
Qed.

Lemma N_Q_revoked : forall p e u items i id ev off len pr q,
  RevE (env_policy e) ev (env_t e) ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q H; apply N_Q.
  intros (src & (_ & _ & _ & N) & _). exact (N H).
Qed.

Lemma N_Q_span : forall p e u items i id ev off len pr q src,
  In src (entries (env_m e)) -> eid src = ev ->
  (len = 0 \/ length (txt src) < off+len) ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q src I E H; apply N_Q.
  intros (src' & (_ & _ & U & _) & (L & R) & _).
  assert (src = src') by (apply U; assumption). subst src'. lia.
Qed.

Lemma N_Q_boundary : forall p e u items i id ev off len pr q src,
  In src (entries (env_m e)) -> eid src = ev ->
  (~ BoundaryOK (gp_gbw p) src off \/ ~ BoundaryOK (gp_gbw p) src (off+len)) ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q src I E H; apply N_Q.
  intros (src' & (_ & _ & U & _) & _ & _ & B & _).
  assert (src = src') by (apply U; assumption). subst src'.
  unfold AQ4 in B; tauto.
Qed.

Lemma N_Q_selection : forall p e u items i id ev off len pr q src,
  In src (entries (env_m e)) -> eid src = ev ->
  ~ AQ5 (env_c e) src ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q src I E H; apply N_Q.
  intros (src' & (_ & _ & U & _) & _ & _ & _ & B & _).
  assert (src = src') by (apply U; assumption). subst src'. exact (H B).
Qed.

(* Precisely the negation of Permitted: not the loss of an arbitrary Allow. *)
Lemma N_Q_permission : forall p e u items i id ev off len pr q src,
  In src (entries (env_m e)) -> eid src = ev ->
  ~ Permitted (env_policy e) (citation_req (env_c e) (erev src) (env_t e)) ->
  ~ GateAt p e u items i (SQ id ev off len pr) (DQ q).
Proof.
  intros p e u items i id ev off len pr q src I E H; apply N_Q.
  intros (src' & (_ & _ & U & _) & _ & _ & _ & _ & B & _).
  assert (src = src') by (apply U; assumption). subst src'. exact (H B).
Qed.

Lemma N_Q_required_page : forall p e u items i id ev off len pr q src,
  In src (entries (env_m e)) -> eid src = ev -> fallback pr = false ->
  ~ (Covered (env_m e) (env_policy e) (env_t e) (erev src) (requested_fac pr) (base src+off) len /\
    PgCoh (env_m e) (env_policy e) (env_t e) (erev src) (requested_fac pr) (base src+off) len) ->
  ~ GateAt p e u items i (SQ id ev off len (Some pr)) (DQ q).
Proof.
  intros p e u items i id ev off len pr q src I E F H; apply N_Q.
  intros (src' & (_ & _ & U & _) & _ & _ & _ & _ & _ & B & P & _).
  assert (src = src') by (apply U; assumption). subst src'.
  unfold AQ7 in B. decompose [and] B.
  unfold AQ8 in P. cbn [PageOK] in P.
  assert (S : q_aoff q = base src+off) by assumption.
  rewrite S in P.
  destruct P as [(_ & _ & _ & C & _)|(_ & FB & _)]; [exact (H C)|congruence].
Qed.

Lemma N_T_no_basis : forall p e u items i id qr tr,
  (forall j q, j < i -> nth_error items j <> Some (mkItem qr KQ (DQ q))) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & (L & E) & _).
  exact (N j q L E).
Qed.

Lemma N_T_payload_count : forall p e u items i id qr tr,
  key_count fst id (pay u) <> 1 -> ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & (C & _) & _).
  exact (N C).
Qed.

Lemma N_T_payload_decode : forall p e u items i id qr tr,
  (forall b, In (id,b) (pay u) -> gp_dec_tp p b = None) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & (_ & I & D) & _).
  specialize (N b I); congruence.
Qed.

Lemma N_T_record_count : forall p e u items i id qr tr,
  (forall b tp, AT2 p (pay u) id b tp ->
    key_count rec_id (tp_proc tp) (env_o e) <> 1) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & A & (C & _) & _).
  exact (N b tp A C).
Qed.

Lemma N_T_record_bind : forall p e u items i id qr tr,
  (forall j q b tp r, AT1 items i j qr q -> AT2 p (pay u) id b tp ->
    AT3 e tp r -> ~ RecBind r (env_c e) q (env_t e)) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & A & B & C & ((R & _) & _) & _).
  exact (N j q b tp r A B C R).
Qed.

Lemma N_T_history : forall p e u items i id qr tr,
  (forall b tp r, AT2 p (pay u) id b tp -> AT3 e tp r ->
    ~ RecPol (gp_scheme p) (env_h e) r) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & B & C & ((_ & R) & _) & _).
  exact (N b tp r B C R).
Qed.

Lemma N_T_language : forall p e u items i id qr tr,
  (forall b tp r, AT2 p (pay u) id b tp -> AT3 e tp r ->
    rec_tlang r <> tp_tlang tp) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & B & C & (_ & L) & _).
  exact (N b tp r B C L).
Qed.

Lemma N_T_response : forall p e u items i id qr tr,
  (forall b tp r, AT2 p (pay u) id b tp -> AT3 e tp r ->
    gp_parseT p (rec_resp r) = None) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & _ & B & C & _ & D & _).
  specialize (N b tp r B C). unfold AT5 in D; congruence.
Qed.

Lemma N_T_partition : forall p e u items i id qr tr,
  (forall j q, AT1 items i j qr q -> ~ Partition (tr_segs tr) (q_len q)) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & A & _ & _ & _ & _ & (P & _) & _).
  exact (N j q A P).
Qed.

Lemma N_T_segment : forall p e u items i id qr tr,
  (forall j q src, AT1 items i j qr q ->
    In src (entries (env_m e)) -> eid src = q_ev q ->
    exists g, In g (tr_segs tr) /\
      (~ BoundaryOK (gp_gbw p) src (q_off q + seg_off g) \/
       seg_tgt g = [] \/ ~ valid (seg_tgt g) \/ bidi_ctrl (seg_tgt g))) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & A & _ & _ & _ & _ & (_ & I & E & B) & _).
  destruct (N j q src A I E) as (g & G & BAD).
  specialize (B g G); tauto.
Qed.

Lemma N_T_rights : forall p e u items i id qr tr,
  (forall j q b tp r, AT1 items i j qr q -> AT2 p (pay u) id b tp -> AT3 e tp r ->
    (~ Permitted (env_policy e) (translation_req (env_c e) (q_rev q) (env_t e)) \/
     ~ Permitted (env_policy e) (display_req (env_c e) (q_rev q) (rec_prov r) (env_t e)))) ->
  ~ GateAt p e u items i (ST id qr) (DT tr).
Proof.
  intros p e u items i id qr tr N; apply N_T.
  intros (j & q & b & tp & r & src & vT & vD & A & B & C & _ & _ & _ & D & _).
  specialize (N j q b tp r A B C). unfold AT7 in D; tauto.
Qed.

(* T4 itself says nothing about UnitW's reason or the existence of DQ/DT. *)

Lemma not_permitted_cases : forall pi rq,
  (RevO pi (rq_obj rq) (rq_t rq) \/
   (exists r, LiveDeny pi r rq) \/ ~ (exists r, LiveAllow pi r rq)) ->
  ~ Permitted pi rq.
Proof. intros pi rq H; unfold Permitted; tauto. Qed.

Lemma PageOK_verified_facts : forall m pi t pr rv start len f ps ids,
  PageOK m pi t pr rv start len (Verified f ps ids) ->
  exists req, pr = Some req /\ f = requested_fac req /\
    Covered m pi t rv f start len /\ PgCoh m pi t rv f start len /\
    PagesRel m pi t rv f start len ps /\
    CanonSet AnchorLt ids (UsedSet m pi t rv f start len).
Proof.
  intros m pi t [pr|] rv start len f ps ids H.
  - cbn [PageOK] in H.
    destruct H as [(ps' & ids' & E & (C & P) & R & S)| (E & _)].
    + injection E as EF EP EA. subst f; subst ps'; subst ids'.
      exists pr. exact (conj eq_refl (conj eq_refl (conj C (conj P (conj R S))))).
    + discriminate.
  - discriminate.
Qed.

Lemma N_Q_verified_facts : forall p e u items i id ev off len pr q f ps ids,
  GateAt p e u items i (SQ id ev off len pr) (DQ q) ->
  q_page q = Verified f ps ids ->
  exists src req, In src (entries (env_m e)) /\ eid src = ev /\
    pr = Some req /\ f = requested_fac req /\
    Covered (env_m e) (env_policy e) (env_t e) (erev src) f (base src+off) len /\
    PgCoh (env_m e) (env_policy e) (env_t e) (erev src) f (base src+off) len /\
    PagesRel (env_m e) (env_policy e) (env_t e) (erev src) f (base src+off) len ps /\
    CanonSet AnchorLt ids (UsedSet (env_m e) (env_policy e) (env_t e)
      (erev src) f (base src+off) len).
Proof.
  intros p e u items i id ev off len pr q f ps ids G E.
  pose proof (proj1 (GateAt_semantics _ _ _ _ _ _ _ G) q eq_refl) as A.
  destruct A as (src & (I & ID & _) & _ & _ & _ & _ & _ & B & P & _).
  unfold AQ7 in B. decompose [and] B.
  assert (S : q_aoff q = base src+off) by assumption.
  unfold AQ8 in P. rewrite S, E in P.
  apply PageOK_verified_facts in P.
  destruct P as (req & R). exists src,req. exact (conj I (conj ID R)).
Qed.
