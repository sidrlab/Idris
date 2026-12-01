(* Frozen A1-r5 §11; DECISION §10.1–10.2. Declarative layer.
   No algorithm or reflection dependencies. Draft until machine-checked. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec.
Import ListNotations.

Definition AdmUnit (p : GateParams) (m : Manifest) (pi : Policy)
    (c : RequestContext) (t : Time) (sk : Sk) : Prop :=
  WF_K (gp_scheme p) (gp_gbw p) m /\
  WF_Policy (gp_scheme p) pi /\ Fresh pi t /\
  WF_c (gp_scheme p) c /\ WF_unit (gp_scheme p) (gp_nmax p) sk.

(* Request constructors are repeated here rather than importing GateA. *)
Definition citation_req (c : RequestContext) (rv : RevId) (t : Time) : Req :=
  mkReq (c_subj c) rv citation (c_ter c) (c_pur c) None t.
Definition translation_req (c : RequestContext) (rv : RevId) (t : Time) : Req :=
  mkReq (c_subj c) rv translation (c_ter c) (c_pur c) None t.
Definition display_req (c : RequestContext) (rv : RevId) (v : ProvId)
    (t : Time) : Req :=
  mkReq (c_subj c) rv derived_display (c_ter c) (c_pur c) (Some v) t.

Definition AnchorLt (x y : AnchorId) : Prop := id_nat x < id_nat y.
Definition PageOK (m : Manifest) (pi : Policy) (t : Time)
    (preq : option PageRequest) (rv : RevId) (s n : nat) (pg : PageSt) : Prop :=
  match preq with
  | None => pg = NoClaim
  | Some pr =>
    let f := requested_fac pr in
    let C := Covered m pi t rv f s n /\ PgCoh m pi t rv f s n in
    (exists ps ids, pg = Verified f ps ids /\ C /\
       PagesRel m pi t rv f s n ps /\
       CanonSet AnchorLt ids (UsedSet m pi t rv f s n)) \/
    (pg = TextOnly f /\ fallback pr = true /\ ~ C)
  end.

(* The relevant anchors depend on the request, not on the resulting page
   status. In particular TextOnly does not erase the lease dependency. *)
Definition QuoteAnchorSet (m : Manifest) (pi : Policy) (t : Time)
    (preq : option PageRequest) (rv : RevId) (s n : nat) : AnchorId -> Prop :=
  match preq with
  | None => fun _ => False
  | Some pr => UsedSet m pi t rv (requested_fac pr) s n
  end.

Definition AQ1 (m : Manifest) (pi : Policy) (t : Time) (ev : EvId)
    (e : Entry) : Prop :=
  In e (entries m) /\ eid e = ev /\
  (forall e', In e' (entries m) -> eid e' = ev -> e' = e) /\ ~ RevE pi ev t.
Definition AQ2 (e : Entry) (off len : nat) : Prop :=
  1 <= len /\ off + len <= length (txt e).
Definition AQ3 (e : Entry) (off len : nat) (q : QuoteOut) : Prop :=
  exists y z, txt e = y ++ q_txt q ++ z /\ length y = off /\ length (q_txt q) = len.
Definition AQ4 (p : GateParams) (e : Entry) (off len : nat) : Prop :=
  BoundaryOK (gp_gbw p) e off /\ BoundaryOK (gp_gbw p) e (off + len).
Definition AQ5 (c : RequestContext) (e : Entry) : Prop :=
  c_sel c = None \/ c_sel c = Some (erev e).
Definition AQ6 (pi : Policy) (c : RequestContext) (t : Time) (e : Entry) : Prop :=
  Permitted pi (citation_req c (erev e) t).
Definition AQ7 (p : GateParams) (m : Manifest) (pi : Policy) (id : PropId)
    (ev : EvId) (off len : nat) (e : Entry) (q : QuoteOut) : Prop :=
  q_pid q = id /\ q_ev q = ev /\ q_off q = off /\ q_len q = len /\
  q_rev q = erev e /\ q_obj q = eobj e /\ q_orig q = orig e /\
  q_aoff q = base e + off /\ q_kid q = gp_kid p m /\ q_ppid q = policy_id pi.
Definition AQ8 (m : Manifest) (pi : Policy) (t : Time) (preq : option PageRequest)
    (e : Entry) (len : nat) (q : QuoteOut) : Prop :=
  PageOK m pi t preq (erev e) (q_aoff q) len (q_page q).
Definition AQ9 (m : Manifest) (pi : Policy) (c : RequestContext) (t : Time)
    (ev : EvId) (preq : option PageRequest) (e : Entry) (len : nat)
    (q : QuoteOut) : Prop :=
  LeaseQOK pi (citation_req c (erev e) t) ev
    (QuoteAnchorSet m pi t preq (erev e) (q_aoff q) len) (q_vu q).

Definition AdmQ (p : GateParams) (m : Manifest) (pi : Policy)
    (c : RequestContext) (t : Time) (s : SItem) (q : QuoteOut) : Prop :=
  match s with
  | SQ id ev off len preq =>
    exists e, AQ1 m pi t ev e /\ AQ2 e off len /\ AQ3 e off len q /\
      AQ4 p e off len /\ AQ5 c e /\ AQ6 pi c t e /\
      AQ7 p m pi id ev off len e q /\ AQ8 m pi t preq e len q /\
      AQ9 m pi c t ev preq e len q
  | _ => False
  end.

Definition AT1 (items : list Item) (i j : nat) (qr : PropId) (q : QuoteOut) : Prop :=
  j < i /\ nth_error items j = Some (mkItem qr KQ (DQ q)).
Definition AT2 (p : GateParams) (payload : Payload) (id : PropId)
    (b : Bytes) (tp : TP) : Prop :=
  key_count fst id payload = 1 /\ In (id,b) payload /\ gp_dec_tp p b = Some tp.
Definition AT3 (e : Env) (tp : TP) (r : PepRecord) : Prop :=
  key_count rec_id (tp_proc tp) (env_o e) = 1 /\ In r (env_o e) /\
  rec_id r = tp_proc tp.
Definition AT4 (p : GateParams) (e : Env) (q : QuoteOut) (tp : TP)
    (r : PepRecord) : Prop :=
  RecOK (gp_scheme p) (env_h e) r (env_c e) q (env_t e) /\
  rec_tlang r = tp_tlang tp.
Definition AT5 (p : GateParams) (r : PepRecord) (tr : TransOut) : Prop :=
  gp_parseT p (rec_resp r) = Some (tr_segs tr).
Definition AT6 (p : GateParams) (e : Env) (q : QuoteOut) (src : Entry)
    (tr : TransOut) : Prop :=
  Partition (tr_segs tr) (q_len q) /\ In src (entries (env_m e)) /\
  eid src = q_ev q /\
  (forall g, In g (tr_segs tr) ->
    BoundaryOK (gp_gbw p) src (q_off q + seg_off g) /\
    seg_tgt g <> [] /\ valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g)).
Definition AT7 (e : Env) (q : QuoteOut) (r : PepRecord) (vT vD : Time) : Prop :=
  let rqT := translation_req (env_c e) (q_rev q) (env_t e) in
  let rqD := display_req (env_c e) (q_rev q) (rec_prov r) (env_t e) in
  Permitted (env_policy e) rqT /\ LeaseOK (env_policy e) rqT vT /\
  Permitted (env_policy e) rqD /\ LeaseOK (env_policy e) rqD vD.
Definition AT8 (id qr : PropId) (q : QuoteOut) (r : PepRecord)
    (vT vD : Time) (tr : TransOut) : Prop :=
  tr = mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r)
    (tr_segs tr) Unreviewed (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r)
    (Nat.min (Nat.min vT vD) (q_vu q)).

Definition AdmT_a (p : GateParams) (e : Env) (payload : Payload)
    (items : list Item) (i : nat) (s : SItem) (tr : TransOut) : Prop :=
  match s with
  | ST id qr =>
    exists j q b tp r src vT vD,
      AT1 items i j qr q /\ AT2 p payload id b tp /\ AT3 e tp r /\
      AT4 p e q tp r /\ AT5 p r tr /\ AT6 p e q src tr /\
      AT7 e q r vT vD /\ AT8 id qr q r vT vD tr
  | _ => False
  end.

Definition Admissible_a (p : GateParams) (e : Env) (u : RawUnit) (out : Unit) : Prop :=
  forall h items, out = UnitOk h items ->
  exists sk, gp_dec_sk p (sb u) = Some sk /\
    AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
      (env_c e) (env_t e) /\
    map (fun item => (item_pid item, item_kind item)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    (forall i item s, nth_error items i = Some item ->
      nth_error (sk_items sk) i = Some s ->
      (forall q, item_dec item = DQ q ->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q) /\
      (forall tr, item_dec item = DT tr -> AdmT_a p e (pay u) items i s tr) /\
      (forall id tag body, s = SX id tag body -> item_dec item = DW unsupported_type)).
