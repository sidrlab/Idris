(* W13, T4r. First failure at release, A1-r5 §§9.2, 10.
   Row order and witnesses follow research/evidence-agent/T4R.md
   at f2a22e54f3bda6df878f4c7d63aed42b68da1e9d (DECISION §54). *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  BoundarySpec PolicySpec PageSpec InputSpec PepSpec SegSpec AdmissibleA.
Import ListNotations.

(* Only successful rows extend the witness. In particular TS2 supplies
   the bytes for TS3, and TS6 supplies the segments for TS7. *)
Inductive PrefixData :=
| Start
| GSk (sk : Sk)
| QEntry (x : Entry)
| TBasis (j : nat) (q : QuoteOut)
| TBytes (j : nat) (q : QuoteOut) (b : Bytes)
| TPayload (j : nat) (q : QuoteOut) (b : Bytes) (tp : TP)
| TRecord (j : nat) (q : QuoteOut) (b : Bytes) (tp : TP) (r : PepRecord)
| TSegments (j : nat) (q : QuoteOut) (b : Bytes) (tp : TP) (r : PepRecord)
    (gs : list Seg).

Record Row := mkRow {
  row_pass : PrefixData -> Prop;
  row_fail : Reason -> Prop
}.
Record Chain := mkChain {
  row_count : nat;
  row_at : nat -> PrefixData -> Row
}.

Definition Pass (C : Chain) (k : nat) (w w' : PrefixData) : Prop :=
  row_pass (row_at C k w) w'.
Definition Fail (C : Chain) (k : nat) (w : PrefixData) (why : Reason) : Prop :=
  row_fail (row_at C k w) why.

Fixpoint Prefix (C : Chain) (k : nat) (w : PrefixData) : Prop :=
  match k with
  | 0 => w = Start
  | S j => j < row_count C /\ exists v, Prefix C j v /\ Pass C j v w
  end.
Definition First (C : Chain) (why : Reason) : Prop :=
  exists k, k < row_count C /\ exists w, Prefix C k w /\ Fail C k w why.
Definition Success (C : Chain) : Prop :=
  exists w, Prefix C (row_count C) w.

(* Out-of-range index or wrong witness shape. *)
Definition no_row : Row := mkRow (fun _ => False) (fun _ => False).

(* Rows which preserve all the prefix data. *)
Definition keep (w : PrefixData) (ok bad : Prop) (code : Reason) : Row :=
  mkRow (fun w' => ok /\ w' = w) (fun why => bad /\ why = code).
Definition require_row (w : PrefixData) (ok : Prop) (code : Reason) : Row :=
  keep w ok (~ ok) code.
Definition exclude_row (w : PrefixData) (bad : Prop) (code : Reason) : Row :=
  keep w (~ bad) bad code.

(* G1–G6. WF_Policy includes the representation bounds on auth, both
   here and in the historical RecPol at TS5b (DECISION §10.1). *)
Definition G (p : GateParams) (e : Env) (u : RawUnit) : Chain :=
  mkChain 6 (fun k w =>
    match k, w with
    | 0, Start =>
        mkRow (fun w' => exists sk, gp_dec_sk p (sb u) = Some sk /\ w' = GSk sk)
              (fun why => gp_dec_sk p (sb u) = None /\ why = malformed_unit)
    | 1, GSk _ => require_row w (WF_K (gp_scheme p) (gp_gbw p) (env_m e)) invalid_snapshot
    | 2, GSk _ => require_row w (WF_Policy (gp_scheme p) (env_policy e)) invalid_policy
    | 3, GSk _ => require_row w (Fresh (env_policy e) (env_t e)) stale_policy
    | 4, GSk _ => require_row w (WF_c (gp_scheme p) (env_c e)) invalid_context
    | 5, GSk sk => require_row w (WF_unit (gp_scheme p) (gp_nmax p) sk) invalid_unit
    | _, _ => no_row
    end).

Definition G_ok (p : GateParams) (e : Env) (u : RawUnit) (sk : Sk) : Prop :=
  gp_dec_sk p (sb u) = Some sk /\
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk.

(* QS5, TS8a and TS8b. Each request occupies one row. *)
Definition permission_row (w : PrefixData) (pi : Policy) (rq : Req) : Row :=
  mkRow (fun w' => EvalResult pi rq Allow /\ w' = w)
        (fun why =>
          (EvalResult pi rq (Deny Revoked) /\ why = permission_revoked) \/
          (EvalResult pi rq (Deny RuleDenied) /\ why = permission_denied) \/
          (EvalResult pi rq Unknown /\ why = permission_unknown)).

Definition EntryAt (m : Manifest) (ev : EvId) (x : Entry) : Prop :=
  In x (entries m) /\ eid x = ev.

(* QS3a and QS3b check both endpoints a relative to txt x.
   boundary_oracle passes length (cl x) + a to gbw for the window.
   Attestations use the absolute position base x + a. *)
Definition NoEndpoint (p : GateParams) (x : Entry) (off len : nat) : Prop :=
  exists a, In a [off; off + len] /\ boundary_oracle (gp_gbw p) x a = Some false.
Definition UnknownEndpoint (p : GateParams) (x : Entry) (off len : nat) : Prop :=
  exists a, In a [off; off + len] /\
    boundary_oracle (gp_gbw p) x a = None /\ ~ In (base x + a) (att x).

(* QS6. Both predicates concern the requested range (DECISION §10.2). *)
Definition PageRange (e : Env) (x : Entry) (off len : nat) (f : FacId) : Prop :=
  let start := base x + off in
  Covered (env_m e) (env_policy e) (env_t e) (erev x) f start len /\
  PgCoh (env_m e) (env_policy e) (env_t e) (erev x) f start len.

Definition QS (p : GateParams) (e : Env) (ev : EvId) (off len : nat)
    (preq : option PageRequest) : Chain :=
  mkChain 8 (fun k w =>
    match k, w with
    | 0, Start => (* QS1a *)
        mkRow (fun w' => exists x, EntryAt (env_m e) ev x /\ w' = QEntry x)
              (fun why => ~ (exists x, EntryAt (env_m e) ev x) /\ why = missing_entry)
    | 1, QEntry _ => (* QS1b *)
        exclude_row w (RevE (env_policy e) ev (env_t e)) evidence_revoked
    | 2, QEntry x => (* QS2 *)
        keep w (AQ2 x off len) (len = 0 \/ off + len > length (txt x)) bad_span
    | 3, QEntry x => (* QS3a *)
        exclude_row w (NoEndpoint p x off len) bad_span
    | 4, QEntry x => (* QS3b *)
        exclude_row w (UnknownEndpoint p x off len) unverified_boundary
    | 5, QEntry x => (* QS4 *)
        keep w (AQ5 (env_c e) x)
          (exists rv, c_sel (env_c e) = Some rv /\ rv <> erev x) context_mismatch
    | 6, QEntry x => (* QS5 *)
        permission_row w (env_policy e) (citation_req (env_c e) (erev x) (env_t e))
    | 7, QEntry x => (* QS6 *)
        keep w (preq = None \/ exists f fb, preq = Some (mkPageRequest f fb) /\
                  (PageRange e x off len f \/ fb = true))
          (exists f, preq = Some (mkPageRequest f false) /\ ~ PageRange e x off len f)
          unverified_page
    | _, _ => no_row
    end).

(* TS2 and TS4 count all occurrences of a key, including identical rows. *)
Definition CountFailure (n : nat) (missing ambiguous why : Reason) : Prop :=
  (n = 0 /\ why = missing) \/ (2 <= n /\ why = ambiguous).

Definition Bind (e : Env) (q : QuoteOut) (tp : TP) (r : PepRecord) : Prop :=
  RecBind r (env_c e) q (env_t e) /\ rec_tlang r = tp_tlang tp.

Definition SegOK (p : GateParams) (m : Manifest) (q : QuoteOut) (gs : list Seg) : Prop :=
  Partition gs (q_len q) /\ exists x, EntryAt m (q_ev q) x /\
    forall g, In g gs ->
      BoundaryOK (gp_gbw p) x (q_off q + seg_off g) /\
      seg_tgt g <> [] /\ valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g).

Definition TS (p : GateParams) (e : Env) (payload : Payload)
    (items : list Item) (i : nat) (id qr : PropId) : Chain :=
  mkChain 10 (fun k w =>
    match k, w with
    | 0, Start => (* TS1. Only AT1 reads items, at j < i. *)
        mkRow (fun w' => exists j q, AT1 items i j qr q /\ w' = TBasis j q)
              (fun why => ~ (exists j q, AT1 items i j qr q) /\ why = missing_basis)
    | 1, TBasis j q => (* TS2 *)
        let n := key_count fst id payload in
        mkRow (fun w' => n = 1 /\ exists b, In (id,b) payload /\ w' = TBytes j q b)
              (CountFailure n missing_payload ambiguous_payload)
    | 2, TBytes j q b => (* TS3 *)
        mkRow (fun w' => exists tp, gp_dec_tp p b = Some tp /\ w' = TPayload j q b tp)
              (fun why => gp_dec_tp p b = None /\ why = malformed_payload)
    | 3, TPayload j q b tp => (* TS4. AT3 includes the count of one. *)
        mkRow (fun w' => exists r, AT3 e tp r /\ w' = TRecord j q b tp r)
              (CountFailure (key_count rec_id (tp_proc tp) (env_o e))
                 missing_record ambiguous_record)
    | 4, TRecord _ q _ tp r => (* TS5a *)
        require_row w (Bind e q tp r) record_mismatch
    | 5, TRecord _ _ _ _ r => (* TS5b *)
        require_row w (RecPol (gp_scheme p) (env_h e) r) invalid_record
    | 6, TRecord j q b tp r => (* TS6 *)
        mkRow (fun w' => exists gs, gp_parseT p (rec_resp r) = Some gs /\
                 w' = TSegments j q b tp r gs)
              (fun why => gp_parseT p (rec_resp r) = None /\ why = malformed_response)
    | 7, TSegments _ q _ _ _ gs => (* TS7 *)
        require_row w (SegOK p (env_m e) q gs) bad_segmentation
    | 8, TSegments _ q _ _ _ _ => (* TS8a *)
        permission_row w (env_policy e) (translation_req (env_c e) (q_rev q) (env_t e))
    | 9, TSegments _ q _ _ r _ => (* TS8b *)
        permission_row w (env_policy e)
          (display_req (env_c e) (q_rev q) (rec_prov r) (env_t e))
    | _, _ => no_row
    end).

Definition SXChain : Chain :=
  mkChain 1 (fun k w =>
    match k, w with
    | 0, Start => mkRow (fun _ => False) (fun why => why = unsupported_type)
    | _, _ => no_row
    end).

(* The skeleton fixes the chain independently of the observed decision.
   All reasons are in scope, including those of a different level. *)
Definition ItemChain (p : GateParams) (e : Env) (payload : Payload)
    (items : list Item) (i : nat) (s : SItem) : Chain :=
  match s with
  | SQ _ ev off len preq => QS p e ev off len preq
  | ST id qr => TS p e payload items i id qr
  | SX _ _ _ => SXChain
  end.

Definition UnitObservation (C : Chain) (V : Unit) : Prop :=
  forall why : Reason, V = UnitW why <-> First C why.
Definition ItemObservation (C : Chain) (d : Decision) : Prop :=
  forall why : Reason, d = DW why <-> First C why.

(* nth_error selects exactly the indices below the skeleton length.
   One header and one aligned list serve every position and every code. *)
Definition R (p : GateParams) (e : Env) (u : RawUnit) (V : Unit) : Prop :=
  UnitObservation (G p e u) V /\
  forall sk, G_ok p e u sk -> exists h items,
    V = UnitOk h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e))
          (env_c e) (env_t e) /\
    map (fun x => (item_pid x, item_kind x)) items =
      map (fun s => (pid s, kind s)) (sk_items sk) /\
    forall i s, nth_error (sk_items sk) i = Some s ->
      exists x, nth_error items i = Some x /\
        ItemObservation (ItemChain p e (pay u) items i s) (item_dec x).
