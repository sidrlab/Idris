(* A1-r5 §§9–10. All whole-unit checks and the Q pass precede T processing. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg TextAlg
  BoundaryAlg PolicyAlg PageAlg SegAlg InputAlg PepAlg.
Import ListNotations.

Definition permission_reason (d : PolicyDecision) : option Reason :=
  match d with
  | Allow => None
  | Deny RuleDenied => Some permission_denied
  | Deny Revoked => Some permission_revoked
  | Unknown => Some permission_unknown
  end.

Definition release_req (c : RequestContext) (rv : RevId) (op : Op)
  (provider : option ProvId) (t : Time) : Req :=
  mkReq (c_subj c) rv op (c_ter c) (c_pur c) provider t.

Definition boundary_failure (l r : BoundarySpec.BoundaryStatus) : option Reason :=
  match l, r with
  | BoundarySpec.BNo, _ | _, BoundarySpec.BNo => Some bad_span
  | BoundarySpec.BUnk, _ | _, BoundarySpec.BUnk => Some unverified_boundary
  | _, _ => None
  end.

Definition page_claim (m : Manifest) (pi : Policy) (t : Time) (rv : RevId)
  (start len : nat) (preq : option PageRequest) : option PageSt :=
  match preq with
  | None => Some NoClaim
  | Some p =>
      let f := requested_fac p in
      match cover m pi t rv f start len with
      | Some (ps, ids) => Some (Verified f ps ids)
      | None => if fallback p then Some (TextOnly f) else None
      end
  end.

Definition quote_lease_anchors (m : Manifest) (pi : Policy) (t : Time)
  (rv : RevId) (start len : nat) (preq : option PageRequest) : list AnchorId :=
  match preq with
  | None => []
  | Some p => used m pi t rv (requested_fac p) start len
  end.

Definition admitQ (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (id : PropId) (ev : EvId)
  (off len : nat) (preq : option PageRequest) : Decision :=
  (* QS1–QS2 *)
  match lookup ev m with
  | None => DW missing_entry
  | Some e =>
      if revEb pi (eid e) t then DW evidence_revoked
      else if (len =? 0) || (length (txt e) <? off + len) then DW bad_span
      (* QS3–QS4 *)
      else match boundary_failure (bstat (gp_gbw p) e off) (bstat (gp_gbw p) e (off + len)) with
      | Some why => DW why
      | None =>
          if negb (opt_b (id_eqb (erev e)) (c_sel c)) then DW context_mismatch
          (* QS5 *)
          else let rq := release_req c (erev e) citation None t in
          match permission_reason (eval pi rq) with
          | Some why => DW why
          | None =>
              (* QS6–QS7 *)
              let start := base e + off in
              match page_claim m pi t (erev e) start len preq with
              | None => DW unverified_page
              | Some pg =>
                  let ids := quote_lease_anchors m pi t (erev e) start len preq in
                  DQ (mkQuote id (slice (txt e) off len) ev off len (erev e) (eobj e)
                    (orig e) start (gp_kid p m) (policy_id pi) pg (leaseQ pi rq (eid e) ids))
              end
          end
      end
  end.

Definition segmentb (gbw : gbw_type) (e : Entry) (off : nat) (g : Seg) : bool :=
  match bstat gbw e (off + seg_off g), seg_tgt g with
  | BoundarySpec.BYes, _ :: _ => validb (seg_tgt g) && negb (bidi_ctrlb (seg_tgt g))
  | _, _ => false
  end.

Definition segmentsb (p : GateParams) (m : Manifest) (q : QuoteOut) (gs : list Seg) : bool :=
  match lookup (q_ev q) m with
  | Some e => part gs (q_len q) && forallb (segmentb (gp_gbw p) e (q_off q)) gs
  | None => false
  end.

Definition finishT (p : GateParams) (e : Env) (id qr : PropId)
  (q : QuoteOut) (tp : TP) (r : PepRecord) : Decision :=
  let c := env_c e in
  let t := env_t e in
  let pi := env_policy e in
  (* TS5 *)
  if negb (rec_matchb r c q t tp) then DW record_mismatch
  else if negb (rec_polb (gp_scheme p) (env_h e) r) then DW invalid_record
  (* TS6–TS7 *)
  else match gp_parseT p (rec_resp r) with
  | None => DW malformed_response
  | Some gs =>
      if negb (segmentsb p (env_m e) q gs) then DW bad_segmentation
      (* TS8: translation first, followed by provider-scoped derived_display. *)
      else let rqT := release_req c (q_rev q) translation None t in
      match permission_reason (eval pi rqT) with
      | Some why => DW why
      | None =>
          let rqD := release_req c (q_rev q) derived_display (Some (rec_prov r)) t in
          match permission_reason (eval pi rqD) with
          | Some why => DW why
          | None =>
              (* TS9 *)
              DT (mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) gs Unreviewed
                (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r)
                (Nat.min (Nat.min (lease pi rqT) (lease pi rqD)) (q_vu q)))
          end
      end
  end.

Definition QR := list (PropId * Decision).
Definition find_basis (qr : PropId) (qs : QR) : option QuoteOut :=
  match find (fun x => id_eqb (fst x) qr) qs with
  | Some (_, DQ q) => Some q
  | _ => None
  end.

Definition admitT (p : GateParams) (e : Env) (payload : Payload)
  (qs : QR) (id qr : PropId) : Decision :=
  (* TS1 *)
  match find_basis qr qs with
  | None => DW missing_basis
  | Some q =>
      (* TS2 *)
      match payload_rows id payload with
      | [] => DW missing_payload
      | [(_, bytes)] =>
          (* TS3 *)
          match gp_dec_tp p bytes with
          | None => DW malformed_payload
          | Some tp =>
              (* TS4 *)
              match record_rows (tp_proc tp) (env_o e) with
              | [] => DW missing_record
              | [r] => finishT p e id qr q tp r
              | _ => DW ambiguous_record
              end
          end
      | _ => DW ambiguous_payload
      end
  end.

(* A prepared Q slot holds its own QR row. The G8 map can read it directly,
   which is a key lookup with a unique result after G6. *)
Inductive PlannedItem :=
| PlannedQ (id : PropId) (d : Decision)
| PlannedT (id qr : PropId)
| PlannedX (id : PropId) (tag : nat).

Definition plan_item (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (s : SItem) : PlannedItem :=
  match s with
  | SQ id ev off len preq => PlannedQ id (admitQ p m pi c t id ev off len preq)
  | ST id qr => PlannedT id qr
  | SX id tag _ => PlannedX id tag
  end.
Definition qr_row (s : PlannedItem) : QR :=
  match s with PlannedQ id d => [(id,d)] | _ => [] end.
Definition release_item (p : GateParams) (e : Env) (payload : Payload)
  (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ d
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Definition preflight (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (sk : Sk) : option Reason :=
  if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot
  else if negb (wf_policy (gp_scheme p) pi) then Some invalid_policy
  else if negb (fresh pi t) then Some stale_policy
  else if negb (wf_c (gp_scheme p) c) then Some invalid_context
  else if negb (wf_unit (gp_scheme p) (gp_nmax p) sk) then Some invalid_unit
  else None.

Definition gate_a (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  (* G1 *)
  match gp_dec_sk p (sb u) with
  | None => UnitW malformed_unit
  | Some sk =>
      let m := env_m e in
      let pi := env_policy e in
      let c := env_c e in
      let t := env_t e in
      (* G2–G6 *)
      match preflight p m pi c t sk with
      | Some why => UnitW why
      | None =>
          (* G7–G9 *)
          let planned := map (plan_item p m pi c t) (sk_items sk) in
          let qs := flat_map qr_row planned in
          UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
            (map (release_item p e (pay u) qs) planned)
      end
  end.
