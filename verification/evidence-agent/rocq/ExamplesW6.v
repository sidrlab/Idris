(* Synthetic examples of W6 (A1-r5 §12.1, §13.4, §13.6, §13.1(f)) on the W2
   fixtures of ExamplesA, and a refutation of every mutated statement that
   reviews/w6/reproduce.sh rejects, so a rejected mutant is a false statement,
   not only a broken script (W3-I-04). Each mutant is copied below; the copy
   without the mutation is the original definition (the _id lemmas, by
   reflexivity). These are examples, not the W7 non-vacuity theorems. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg BoundarySpec BoundaryAlg
  PolicySpec PolicyAlg ManifestAlg SegAlg
  PageAlg InputAlg PepAlg GateA ExamplesA ViewSpec HiQSpec TheoremsT7 StabA TheoremsW6.
Import ListNotations.

Definition u0 := mkRawUnit [] body.
Definition u_empty := mkRawUnit [] [].
Definition run_at m pi h o t u := gate_a p0 (mkEnv m pi h o ctx t) u.
Definition header_at t := mkHeader (mkId 7) (mkId 5) (mkId 2) ctx t.
Definition result_at t q tr :=
  UnitOk (header_at t)
    [mkItem qid KQ q; mkItem tid (KT qid) tr; mkItem xid (KX 99) (DW unsupported_type)].
Definition dt0 := DT (trans0 test_provider 14).

(* ---------- T7 and T7-view: payload, O and H vary ---------- *)

(* Two runs with one skeleton and different payload, O and H: the T decision
   is DT in the first and DW in the second. *)
Example t7_runs :
  run_at manifest current [old_policy] [record0] 10 u0 = result_at 10 ok_quote dt0 /\
  run_at manifest current [] [] 10 u_empty = result_at 10 ok_quote (DW W2Types.missing_payload).
Proof. vm_compute. split; reflexivity. Qed.

Example t7_positive :
  hiQ (run_at manifest current [old_policy] [record0] 10 u0) =
  hiQ (run_at manifest current [] [] 10 u_empty).
Proof. vm_compute. reflexivity. Qed.

Example t7_positive_by_theorem :
  hiQ (run_at manifest current [old_policy] [record0] 10 u0) =
  hiQ (run_at manifest current [] [] 10 u_empty).
Proof. exact (T7 p0 manifest current ctx 10 [old_policy] [] [record0] [] u0 u_empty eq_refl). Qed.

Example t7_view_positive :
  map head (snd (view (run_at manifest current [old_policy] [record0] 10 u0))) =
    map head (snd (view (run_at manifest current [] [] 10 u_empty))) /\
  HiQSpec.shape (view (run_at manifest current [old_policy] [record0] 10 u0)) =
    HiQSpec.shape (view (run_at manifest current [] [] 10 u_empty)) /\
  HiQSpec.shape (view (run_at manifest current [] [] 10 u_empty)) =
    [(Some qid, [Some tid]); (Some xid, [])].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* T7 includes UnitW: a stale Π gives the same UnitW for any payload, O and H. *)
Example t7_unitw :
  hiQ (run_at manifest current [old_policy] [record0] 38 u0) = HW stale_policy /\
  hiQ (run_at manifest current [] [] 38 u_empty) = HW stale_policy.
Proof. vm_compute. split; reflexivity. Qed.

(* ---------- STAB_a: Q and T on [t, vu) ---------- *)

(* At t = 10 the Q has vu = 28 and the T has vu = 14 (TS8: derived_display ends
   at 14). The element keeps its decision for every t′ checked below; the T
   after its vu is withheld while the Q is not. *)
Example stab_positive :
  run_at manifest current [old_policy] [record0] 11 u0 = result_at 11 ok_quote dt0 /\
  run_at manifest current [old_policy] [record0] 13 u0 = result_at 13 ok_quote dt0 /\
  run_at manifest current [old_policy] [record0] 14 u0 =
    result_at 14 ok_quote (DW permission_unknown) /\
  run_at manifest current [old_policy] [record0] 20 u0 =
    result_at 20 ok_quote (DW permission_unknown) /\
  run_at manifest current [old_policy] [record0] 27 u0 =
    result_at 27 ok_quote (DW permission_unknown).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example stab_by_theorem_T :
  exists h' items', run_at manifest current [old_policy] [record0] 13 u0 = UnitOk h' items' /\
    h' = header_at 13 /\ nth_error items' 1 = Some (mkItem tid (KT qid) dt0).
Proof.
  destruct (STAB_a p0 manifest current [old_policy] [record0] ctx 10 u0 (header_at 10)
    [mkItem qid KQ ok_quote; mkItem tid (KT qid) dt0; mkItem xid (KX 99) (DW unsupported_type)]
    1 (mkItem tid (KT qid) dt0) 14 (proj1 t7_runs) eq_refl
    (or_intror (ex_intro _ _ (conj eq_refl eq_refl))) 13 ltac:(lia))
    as (h' & items' & G & E & N).
  exists h', items'. split; [exact G|]. split; [exact E|]. exact N.
Qed.

(* ---------- Negative: at t′ = vu the decision changes ---------- *)

(* Expiry of a rule: the citation rule ends at 28 = q.vu; derived_display at 14 = τ.vu. *)
Example stab_boundary_rule_expiry :
  run_at manifest current [old_policy] [record0] 28 u0 =
    result_at 28 (DW permission_unknown) (DW missing_basis) /\
  run_at manifest current [old_policy] [record0] 14 u0 =
    result_at 14 ok_quote (DW permission_unknown).
Proof. vm_compute. split; reflexivity. Qed.

(* Revocation of a used Anchor at 20: q.vu = 20; at 20 the page is uncovered. *)
Definition rva_pol := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [] [(mkId 1, 20)] [].
Example stab_boundary_anchor_revocation :
  run_at manifest rva_pol [old_policy] [record0] 10 u0 =
    result_at 10 (DQ (quote0 verified0 20)) dt0 /\
  run_at manifest rva_pol [old_policy] [record0] 19 u0 =
    result_at 19 (DQ (quote0 verified0 20)) (DW permission_unknown) /\
  run_at manifest rva_pol [old_policy] [record0] 20 u0 =
    result_at 20 (DW unverified_page) (DW missing_basis).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Revocation of the entry at 22: q.vu = 22; at 22 the Q is evidence_revoked. *)
Definition rve_pol := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [(eid entry, 22)] [] [].
Example stab_boundary_entry_revocation :
  run_at manifest rve_pol [old_policy] [record0] 10 u0 =
    result_at 10 (DQ (quote0 verified0 22)) dt0 /\
  run_at manifest rve_pol [old_policy] [record0] 21 u0 =
    result_at 21 (DQ (quote0 verified0 22)) (DW permission_unknown) /\
  run_at manifest rve_pol [old_policy] [record0] 22 u0 =
    result_at 22 (DW evidence_revoked) (DW missing_basis).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---------- Conflicting: withheld elements and TextOnly ---------- *)

(* A citation rule that comes into force at 15: DW at 10, DQ at 15. Hence STAB_a
   claims nothing for DW: the statement extended to withheld elements is false. *)
Definition late_cite :=
  mkRule (mkId 1) AllowRule Any (OneOf [test_rev]) Any Any citation Any (mkId 1) 15 28.
Definition late_pol := new_policy [late_cite; trans; display].
Example withheld_then_admitted :
  run_at manifest late_pol [old_policy] [record0] 10 u0 =
    result_at 10 (DW permission_unknown) (DW missing_basis) /\
  run_at manifest late_pol [old_policy] [record0] 15 u0 =
    result_at 15 ok_quote (DW permission_unknown).
Proof. vm_compute. split; reflexivity. Qed.

Example stab_for_withheld_refuted :
  ~ (forall p M Pi H O c t u h items i it w,
       gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it -> item_dec it = DW w ->
       forall t', t <= t' < iss Pi + ttl Pi ->
         exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest late_pol [old_policy] [record0] ctx 10 u0 (header_at 10) _ 0 _
    permission_unknown (proj1 withheld_then_admitted) eq_refl eq_refl 15 ltac:(vm_compute; lia))
    as (h' & items' & G & N).
  change (run_at manifest late_pol [old_policy] [record0] 15 u0 = UnitOk h' items') in G.
  rewrite (proj2 withheld_then_admitted) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

(* TextOnly on the interval: with a conflicting verified Anchor and fallback the
   Q is TextOnly with q.vu = 20, the revocation of the conflicting Anchor; it
   stays TextOnly up to 19 and becomes Verified at 20. *)
Definition sk_fb :=
  mkSk (mkId 7) [quote_item (Some (mkPageRequest test_fac true)); translation_item; unknown_item].
Definition p_fb := params all_boundaries sk_fb provider_parse.
Definition conflict := snapshot [left_anchor; right_anchor; conflicting].
Definition text_only vu := DQ (quote0 (TextOnly test_fac) vu).
Example textonly_on_interval :
  gate_a p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 10) u0 =
    result_at 10 (text_only 20) dt0 /\
  gate_a p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 15) u0 =
    result_at 15 (text_only 20) (DW permission_unknown) /\
  gate_a p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 19) u0 =
    result_at 19 (text_only 20) (DW permission_unknown) /\
  gate_a p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 20) u0 =
    result_at 20 ok_quote (DW permission_unknown).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---------- Mutants of hiQ, gate_a and view (targets in TheoremsT7) ---------- *)

(* hi does not erase the decision of T (target T7). *)
Definition hi_item_keeps (i : Item) : HiItem :=
  match i with
  | mkItem pid KQ d => mkHiItem pid KQ (Some d)
  | mkItem pid (KT qr) d => mkHiItem pid (KT qr) (Some d)
  | mkItem pid (KX g) d => mkHiItem pid (KX g) (Some d)
  end.
Definition hiQ_keeps (U : Unit) : HiUnit :=
  match U with UnitW w => HW w | UnitOk h items => HOk h (map hi_item_keeps items) end.

Example mutant_projection_keeps_T_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ_keeps (gate_a p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ_keeps (gate_a p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. pose proof (S p0 manifest current ctx 10 [old_policy] [] [record0] [] u0 u_empty
    eq_refl) as E.
  change (hiQ_keeps (run_at manifest current [old_policy] [record0] 10 u0) =
          hiQ_keeps (run_at manifest current [] [] 10 u_empty)) in E.
  rewrite (proj1 t7_runs), (proj2 t7_runs) in E. vm_compute in E. discriminate E.
Qed.

(* gate_a with the release step as a parameter; with release_item it is gate_a. *)
Definition gate_rel (rel : GateParams -> Env -> Payload -> QR -> PlannedItem -> Item)
    (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  match gp_dec_sk p (sb u) with
  | None => UnitW malformed_unit
  | Some sk =>
      let m := env_m e in
      let pi := env_policy e in
      let c := env_c e in
      let t := env_t e in
      match preflight p m pi c t sk with
      | Some why => UnitW why
      | None =>
          let planned := map (plan_item p m pi c t) (sk_items sk) in
          let qs := flat_map qr_row planned in
          UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
            (map (rel p e (pay u) qs) planned)
      end
  end.
Lemma gate_rel_id : forall p e u, gate_rel release_item p e u = gate_a p e u.
Proof. reflexivity. Qed.

(* gate_a withholds Q by the content of a response in O (A1-F05; target T7). *)
Definition release_withholdO (p : GateParams) (e : Env) (payload : Payload)
    (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ (if existsb (fun r => match rec_resp r with [] => false | _ => true end) (env_o e) then DW permission_denied else d)
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Example mutant_withhold_by_response_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (gate_rel release_withholdO p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (gate_rel release_withholdO p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. pose proof (S p0 manifest current ctx 10 [old_policy] [old_policy] [record0] []
    u0 u0 eq_refl) as E.
  vm_compute in E. discriminate E.
Qed.

(* T7 with one fixed O lets this mutant through (A1_ANALYSIS §4.4, A1-F05):
   the quantifier over O₁, O₂ is necessary. *)
Theorem T7_fixed_O_admits_withhold_by_response : forall p M Pi c t H1 H2 O u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ (gate_rel release_withholdO p (mkEnv M Pi H1 O c t) u1) =
  hiQ (gate_rel release_withholdO p (mkEnv M Pi H2 O c t) u2).
Proof.
  intros p M Pi c t H1 H2 O u1 u2 D.
  unfold gate_rel. rewrite D. cbn [env_m env_policy env_c env_t].
  destruct (gp_dec_sk p (sb u2)) as [sk|]; [|reflexivity].
  destruct (preflight p M Pi c t sk) as [w|]; [reflexivity|].
  unfold hiQ. f_equal. rewrite !map_map. apply map_ext.
  intros [id ev off len preq|id qr|id tag body]; reflexivity.
Qed.

(* The decision of Q depends on the payload (target T7). *)
Definition release_payloadQ (p : GateParams) (e : Env) (payload : Payload)
    (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ (match payload with [] => d | _ => DW malformed_payload end)
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Example mutant_quote_reads_payload_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (gate_rel release_payloadQ p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (gate_rel release_payloadQ p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. pose proof (S p0 manifest current ctx 10 [old_policy] [old_policy] [record0]
    [record0] u0 u_empty eq_refl) as E.
  vm_compute in E. discriminate E.
Qed.

(* The decision of Q depends on another element of the unit: Q is withheld when
   the first Q of the unit is (target L13_4_1). T7 still holds for it, so the
   locality of Q is a separate statement. *)
Definition release_neighbor (p : GateParams) (e : Env) (payload : Payload)
    (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ (match qs with (_, DW w) :: _ => DW w | _ => d end)
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Definition sk_two := mkSk (mkId 7) [SQ qid (mkId 40) 0 1 None; SQ (mkId 4) (eid entry) 0 4 None].
Definition p_two := params all_boundaries sk_two provider_parse.
Example two_quotes :
  gate_a p_two (mkEnv manifest current [] [] ctx 10) u_empty =
    UnitOk (header_at 10) [mkItem qid KQ (DW missing_entry);
      mkItem (mkId 4) KQ (admitQ p_two manifest current ctx 10 (mkId 4) (eid entry) 0 4 None)] /\
  admitQ p_two manifest current ctx 10 (mkId 4) (eid entry) 0 4 None =
    DQ (mkQuote (mkId 4) source (eid entry) 0 4 test_rev (eobj entry) (orig entry)
      3 (mkId 5) (mkId 2) NoClaim 28) /\
  gate_rel release_neighbor p_two (mkEnv manifest current [] [] ctx 10) u_empty =
    UnitOk (header_at 10) [mkItem qid KQ (DW missing_entry); mkItem (mkId 4) KQ (DW missing_entry)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mutant_quote_reads_neighbor_refuted :
  ~ (forall p M Pi H O c t u h items sk i id ev off len preq,
       gate_rel release_neighbor p (mkEnv M Pi H O c t) u = UnitOk h items ->
       gp_dec_sk p (sb u) = Some sk ->
       nth_error (sk_items sk) i = Some (SQ id ev off len preq) ->
       exists it, nth_error items i = Some it /\
         item_dec it = admitQ p M Pi c t id ev off len preq).
Proof.
  intro S.
  destruct (S p_two manifest current [] [] ctx 10 u_empty _ _ sk_two 1 (mkId 4) (eid entry) 0 4
    None (proj2 (proj2 two_quotes)) eq_refl eq_refl) as (it & N & D).
  cbn in N. injection N as <-. rewrite (proj1 (proj2 two_quotes)) in D. discriminate D.
Qed.

Theorem T7_admits_quote_reading_neighbor : forall p M Pi c t H1 H2 O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ (gate_rel release_neighbor p (mkEnv M Pi H1 O1 c t) u1) =
  hiQ (gate_rel release_neighbor p (mkEnv M Pi H2 O2 c t) u2).
Proof.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  unfold gate_rel. rewrite D. cbn [env_m env_policy env_c env_t].
  destruct (gp_dec_sk p (sb u2)) as [sk|]; [|reflexivity].
  destruct (preflight p M Pi c t sk) as [w|]; [reflexivity|].
  unfold hiQ. f_equal. rewrite !map_map. apply map_ext.
  intros [id ev off len preq|id qr|id tag body]; reflexivity.
Qed.

(* The tail of a group follows the decision of T, not the kind (target T7_view). *)
Definition view_tail_by_decision (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (blk i) (map blk (filter (fun j => refers_to (item_pid i) j && match item_dec j with DT _ => true | _ => false end) items)))
                   (filter is_head items))
  end.

Example mutant_tail_by_decision_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       map head (snd (view_tail_by_decision (gate_a p (mkEnv M Pi H1 O1 c t) u1))) =
         map head (snd (view_tail_by_decision (gate_a p (mkEnv M Pi H2 O2 c t) u2))) /\
       HiQSpec.shape (view_tail_by_decision (gate_a p (mkEnv M Pi H1 O1 c t) u1)) =
         HiQSpec.shape (view_tail_by_decision (gate_a p (mkEnv M Pi H2 O2 c t) u2))).
Proof.
  intro S. destruct (S p0 manifest current ctx 10 [old_policy] [] [record0] [] u0 u_empty
    eq_refl) as (_ & E).
  change (HiQSpec.shape (view_tail_by_decision (run_at manifest current [old_policy] [record0] 10 u0)) =
          HiQSpec.shape (view_tail_by_decision (run_at manifest current [] [] 10 u_empty))) in E.
  rewrite (proj1 t7_runs), (proj2 t7_runs) in E. vm_compute in E. discriminate E.
Qed.

(* ---------- Mutants of leaseQ and of τ.vu (targets in StabA) ---------- *)

(* admitQ with the deadline of Q as a parameter lq t pi rq ev ids; with leaseQ
   it is admitQ. *)
Definition admitQ_lq (lq : Time -> Policy -> Req -> EvId -> list AnchorId -> Time)
  (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (id : PropId) (ev : EvId)
  (off len : nat) (preq : option PageRequest) : Decision :=
  match lookup ev m with
  | None => DW missing_entry
  | Some e =>
      if revEb pi (eid e) t then DW evidence_revoked
      else if (len =? 0) || (length (txt e) <? off + len) then DW bad_span
      else match boundary_failure (bstat (gp_gbw p) e off) (bstat (gp_gbw p) e (off + len)) with
      | Some why => DW why
      | None =>
          if negb (opt_b (id_eqb (erev e)) (c_sel c)) then DW context_mismatch
          else let rq := release_req c (erev e) citation None t in
          match permission_reason (eval pi rq) with
          | Some why => DW why
          | None =>
              let start := base e + off in
              match page_claim m pi t (erev e) start len preq with
              | None => DW unverified_page
              | Some pg =>
                  let ids := quote_lease_anchors m pi t (erev e) start len preq in
                  DQ (mkQuote id (slice (txt e) off len) ev off len (erev e) (eobj e)
                    (orig e) start (gp_kid p m) (policy_id pi) pg (lq t pi rq (eid e) ids))
              end
          end
      end
  end.
Definition lq_id (t : Time) (pi : Policy) (rq : Req) (ev : EvId) (ids : list AnchorId) :=
  leaseQ pi rq ev ids.
Lemma admitQ_lq_id : forall p m pi c t id ev off len preq,
  admitQ_lq lq_id p m pi c t id ev off len preq = admitQ p m pi c t id ev off len preq.
Proof. reflexivity. Qed.

Definition plan_item_lq lq (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (s : SItem) : PlannedItem :=
  match s with
  | SQ id ev off len preq => PlannedQ id (admitQ_lq lq p m pi c t id ev off len preq)
  | ST id qr => PlannedT id qr
  | SX id tag _ => PlannedX id tag
  end.
Definition gate_lq lq (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  match gp_dec_sk p (sb u) with
  | None => UnitW malformed_unit
  | Some sk =>
      let m := env_m e in
      let pi := env_policy e in
      let c := env_c e in
      let t := env_t e in
      match preflight p m pi c t sk with
      | Some why => UnitW why
      | None =>
          let planned := map (plan_item_lq lq p m pi c t) (sk_items sk) in
          let qs := flat_map qr_row planned in
          UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
            (map (release_item p e (pay u) qs) planned)
      end
  end.
Lemma gate_lq_id : forall p e u, gate_lq lq_id p e u = gate_a p e u.
Proof. reflexivity. Qed.

(* leaseQ without the revocations of the Anchor in as (target STAB_a_Q). *)
Definition lq_no_anchor (t : Time) (pi : Policy) (rq : Req) (ev : EvId) (ids : list AnchorId) :=
  future_min t (lease pi rq) (times_for ev (rve pi)).

Example no_anchor_outputs :
  admitQ_lq lq_no_anchor p_fb conflict (anchor_revocation 3 20) ctx 10 qid (eid entry) 0 4
    (Some (mkPageRequest test_fac true)) = text_only 28 /\
  admitQ_lq lq_no_anchor p_fb conflict (anchor_revocation 3 20) ctx 20 qid (eid entry) 0 4
    (Some (mkPageRequest test_fac true)) = ok_quote /\
  gate_lq lq_no_anchor p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 10) u0 =
    result_at 10 (text_only 28) dt0 /\
  gate_lq lq_no_anchor p_fb (mkEnv conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 20) u0 =
    result_at 20 ok_quote (DW permission_unknown).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mutant_lease_without_anchor_revocation_refuted :
  ~ (forall p m pi c t t' id ev off len preq q,
       Fresh pi t ->
       admitQ_lq lq_no_anchor p m pi c t id ev off len preq = DQ q ->
       t <= t' < q_vu q ->
       admitQ_lq lq_no_anchor p m pi c t' id ev off len preq = DQ q).
Proof.
  intro S. pose proof (S p_fb conflict (anchor_revocation 3 20) ctx 10 20 qid (eid entry) 0 4
    (Some (mkPageRequest test_fac true)) _ ltac:(vm_compute; lia) (proj1 no_anchor_outputs)
    ltac:(vm_compute; lia)) as E.
  rewrite (proj1 (proj2 no_anchor_outputs)) in E. vm_compute in E. discriminate E.
Qed.

Example mutant_lease_without_anchor_revocation_gate_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_lq lq_no_anchor p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' < vu ->
         exists h' items', gate_lq lq_no_anchor p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p_fb conflict (anchor_revocation 3 20) [old_policy] [record0] ctx 10 u0 _ _ 0 _ 28
    (proj1 (proj2 (proj2 no_anchor_outputs))) eq_refl
    (or_introl (ex_intro _ _ (conj eq_refl eq_refl))) 20 ltac:(lia)) as (h' & items' & G & _ & N).
  rewrite (proj2 (proj2 (proj2 no_anchor_outputs))) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

(* leaseQ without the revocation of the entry (target STAB_a_Q). *)
Definition lq_no_entry (t : Time) (pi : Policy) (rq : Req) (ev : EvId) (ids : list AnchorId) :=
  future_min t (lease pi rq) (flat_map (fun a => times_for a (rva pi)) ids).

Example no_entry_outputs :
  admitQ_lq lq_no_entry p0 manifest rve_pol ctx 10 qid (eid entry) 0 4 page_request =
    ok_quote /\
  admitQ_lq lq_no_entry p0 manifest rve_pol ctx 22 qid (eid entry) 0 4 page_request =
    DW evidence_revoked /\
  gate_lq lq_no_entry p0 (mkEnv manifest rve_pol [old_policy] [record0] ctx 10) u0 =
    result_at 10 ok_quote dt0 /\
  gate_lq lq_no_entry p0 (mkEnv manifest rve_pol [old_policy] [record0] ctx 22) u0 =
    result_at 22 (DW evidence_revoked) (DW missing_basis).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mutant_lease_without_entry_revocation_refuted :
  ~ (forall p m pi c t t' id ev off len preq q,
       Fresh pi t ->
       admitQ_lq lq_no_entry p m pi c t id ev off len preq = DQ q ->
       t <= t' < q_vu q ->
       admitQ_lq lq_no_entry p m pi c t' id ev off len preq = DQ q).
Proof.
  intro S. pose proof (S p0 manifest rve_pol ctx 10 22 qid (eid entry) 0 4 page_request _
    ltac:(vm_compute; lia) (proj1 no_entry_outputs) ltac:(vm_compute; lia)) as E.
  rewrite (proj1 (proj2 no_entry_outputs)) in E. discriminate E.
Qed.

Example mutant_lease_without_entry_revocation_gate_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_lq lq_no_entry p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' < vu ->
         exists h' items', gate_lq lq_no_entry p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest rve_pol [old_policy] [record0] ctx 10 u0 _ _ 0 _ 28
    (proj1 (proj2 (proj2 no_entry_outputs))) eq_refl
    (or_introl (ex_intro _ _ (conj eq_refl eq_refl))) 22 ltac:(lia)) as (h' & items' & G & _ & N).
  rewrite (proj2 (proj2 (proj2 no_entry_outputs))) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

(* finishT, admitT and release with the deadline of T as a parameter
   vu lease(rqT) lease(rqD) q.vu; with the TS9 minimum they are the originals. *)
Definition finishT_vu (vu : Time -> Time -> Time -> Time) (p : GateParams) (e : Env)
  (id qr : PropId) (q : QuoteOut) (tp : TP) (r : PepRecord) : Decision :=
  let c := env_c e in
  let t := env_t e in
  let pi := env_policy e in
  if negb (rec_matchb r c q t tp) then DW record_mismatch
  else if negb (rec_polb (gp_scheme p) (env_h e) r) then DW invalid_record
  else match gp_parseT p (rec_resp r) with
  | None => DW malformed_response
  | Some gs =>
      if negb (segmentsb p (env_m e) q gs) then DW bad_segmentation
      else let rqT := release_req c (q_rev q) translation None t in
      match permission_reason (eval pi rqT) with
      | Some why => DW why
      | None =>
          let rqD := release_req c (q_rev q) derived_display (Some (rec_prov r)) t in
          match permission_reason (eval pi rqD) with
          | Some why => DW why
          | None =>
              DT (mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) gs Unreviewed
                (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r)
                (vu (lease pi rqT) (lease pi rqD) (q_vu q)))
          end
      end
  end.
Definition admitT_vu vu (p : GateParams) (e : Env) (payload : Payload)
  (qs : QR) (id qr : PropId) : Decision :=
  match find_basis qr qs with
  | None => DW missing_basis
  | Some q =>
      match payload_rows id payload with
      | [] => DW W2Types.missing_payload
      | [(_, bytes)] =>
          match gp_dec_tp p bytes with
          | None => DW malformed_payload
          | Some tp =>
              match record_rows (tp_proc tp) (env_o e) with
              | [] => DW W2Types.missing_record
              | [r] => finishT_vu vu p e id qr q tp r
              | _ => DW ambiguous_record
              end
          end
      | _ => DW ambiguous_payload
      end
  end.
Definition release_vu vu (p : GateParams) (e : Env) (payload : Payload)
  (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ d
  | PlannedT id qr => mkItem id (KT qr) (admitT_vu vu p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.
Definition vu_id (vT vD vq : Time) := Nat.min (Nat.min vT vD) vq.
Lemma finishT_vu_id : forall p e id qr q tp r,
  finishT_vu vu_id p e id qr q tp r = finishT p e id qr q tp r.
Proof. reflexivity. Qed.
Lemma gate_vu_id : forall p e u, gate_rel (release_vu vu_id) p e u = gate_a p e u.
Proof. reflexivity. Qed.

(* τ.vu without vD: min vT q.vu (target STAB_a_T). *)
Definition vu_no_display (vT vD vq : Time) := Nat.min vT vq.
Definition tp0 := mkTP (mkId 9) (mkId 4).

Example no_display_outputs :
  finishT_vu vu_no_display p0 (mkEnv manifest current [old_policy] [record0] ctx 10) tid qid
    (quote0 verified0 28) tp0 record0 = DT (trans0 test_provider 19) /\
  finishT_vu vu_no_display p0 (mkEnv manifest current [old_policy] [record0] ctx 14) tid qid
    (quote0 verified0 28) tp0 record0 = DW permission_unknown /\
  gate_rel (release_vu vu_no_display) p0 (mkEnv manifest current [old_policy] [record0] ctx 10) u0 =
    result_at 10 ok_quote (DT (trans0 test_provider 19)) /\
  gate_rel (release_vu vu_no_display) p0 (mkEnv manifest current [old_policy] [record0] ctx 14) u0 =
    result_at 14 ok_quote (DW permission_unknown).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example mutant_trans_lease_without_display_refuted :
  ~ (forall p M Pi H O c t t' id qr q tp r tr,
       Fresh Pi t ->
       finishT_vu vu_no_display p (mkEnv M Pi H O c t) id qr q tp r = DT tr ->
       t <= t' < tr_vu tr ->
       finishT_vu vu_no_display p (mkEnv M Pi H O c t') id qr q tp r = DT tr).
Proof.
  intro S. pose proof (S p0 manifest current [old_policy] [record0] ctx 10 14 tid qid
    (quote0 verified0 28) tp0 record0 _ ltac:(vm_compute; lia) (proj1 no_display_outputs)
    ltac:(vm_compute; lia)) as E.
  rewrite (proj1 (proj2 no_display_outputs)) in E. discriminate E.
Qed.

Example mutant_trans_lease_without_display_gate_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_rel (release_vu vu_no_display) p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' < vu ->
         exists h' items',
           gate_rel (release_vu vu_no_display) p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest current [old_policy] [record0] ctx 10 u0 _ _ 1 _ 19
    (proj1 (proj2 (proj2 no_display_outputs))) eq_refl
    (or_intror (ex_intro _ _ (conj eq_refl eq_refl))) 14 ltac:(lia)) as (h' & items' & G & _ & N).
  rewrite (proj2 (proj2 (proj2 no_display_outputs))) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

(* STAB_a on the closed interval t ≤ t′ ≤ vu (target STAB_a): at t′ = q.vu the
   citation rule has ended. *)
Example mutant_stab_closed_interval_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' <= vu ->
         exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest current [old_policy] [record0] ctx 10 u0 _ _ 0 _ 28
    (proj1 t7_runs) eq_refl (or_introl (ex_intro _ _ (conj eq_refl eq_refl))) 28 ltac:(lia))
    as (h' & items' & G & _ & N).
  change (run_at manifest current [old_policy] [record0] 28 u0 = UnitOk h' items') in G.
  rewrite (proj1 stab_boundary_rule_expiry) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.
