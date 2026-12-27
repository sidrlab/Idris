(* The statements of the section "Теоремы" of ../E0B.md over the accepted types, clause by clause.
   The clauses of T1′ and T5 that read neither a decision nor a status are the accepted ones. No gate
   is imported, the variable gate stands for gate_b with its parameters and registry. They check the
   formulas of the specification and are not a result of W9. *)
From Stdlib Require Import List Arith Bool Permutation.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec GenericSpec AdmissibleA
  T1Admissible T5Admissible ViewSpec FirstFailureSpec E0bReview E0bGate.
Import ListNotations.

Definition at_time (e : Env) (t : Time) : Env :=
  mkEnv (env_m e) (env_policy e) (env_h e) (env_o e) (env_c e) t.
(* ccOf(q,τ), read from the unit. *)
Definition cc_b (q : QuoteOut) (tr : TransOutB) : CC :=
  mkCC (trb_rev tr) (trb_aoff tr) (trb_len tr) (q_txt q) (trb_tlang tr) (trb_segs tr)
    (trb_prov tr) (trb_mver tr) (trb_gl tr).

(* ---------- T1′_b and STAB_b ---------- *)
Section Gate.
Variable gate : Env -> RawUnit -> UnitB.
(* On [t, vu) the unit is released with the header of the new time and the element i is the same. *)
Definition Stays (e : Env) (u : RawUnit) (h : Header) (items : list ItemB) (i : nat) (vu : Time)
    : Prop := forall t', env_t e <= t' < vu -> exists h' items',
  gate (at_time e t') u = UnitOkB h' items' /\
  h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\ nth_error items' i = nth_error items i.
(* (a)–(g) of T1′ for items[i] = ⟨id, k, DQ q⟩, the last part of (f) is about gate. *)
Definition T1_of (p : GateParams) (e : Env) (u : RawUnit) (h : Header) (items : list ItemB) (i : nat)
    (id : PropId) (k : Kind) (q : QuoteOut) : Prop := k = KQ /\ exists sk ev off len preq,
  gp_dec_sk p (sb u) = Some sk /\ nth_error (sk_items sk) i = Some (SQ id ev off len preq) /\
  exists x, In x (entries (env_m e)) /\ T1_a (env_m e) (env_policy e) (env_t e) ev x /\
    T1_b x off len q /\ T1_c x off len q /\
    T1_d p (env_m e) (env_policy e) (env_c e) (env_t e) sk h ev off len x q /\
    T1_e p (env_m e) off len x q /\
    T1_f p (env_m e) (env_policy e) (env_c e) (env_t e) x q /\
    (forall t', env_t e <= t' < q_vu q -> Fresh (env_policy e) t' /\
       Permitted (env_policy e) (citation_req (env_c e) (erev x) t')) /\
    Stays e u h items i (q_vu q) /\
    T1_g (env_m e) (env_policy e) (env_t e) preq x len q.

(* ---------- T5_b ---------- *)
Definition is_fact_b (d : DecisionB) : Prop := exists q, d = DQb q.
Definition T5b_b (p : GateParams) (e : Env) (u : RawUnit) (h : Header) (items : list ItemB) : Prop :=
  forall i id k d, nth_error items i = Some (mkItemB id k d) -> is_fact_b d ->
    exists q, d = DQb q /\ T1_of p e u h items i id k q.
End Gate.

(* (c) for items[i] = ⟨pid, κ, DT τ⟩ with the basis items[j] = ⟨τ.qref, KQ, DQ q⟩. *)
Definition T5b_c (rp : ReviewParams) (e : Env) (rv : option Registry) (items : list ItemB) (i : nat)
    (k : Kind) (tr : TransOutB) (j : nat) (q : QuoteOut) : Prop :=
  k = KT (trb_qref tr) /\ j < i /\ nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) /\
  (trb_rev tr, trb_aoff tr, trb_len tr) = (q_rev q, q_aoff q, q_len q) /\
  Status rp (env_policy e) rv (cc_b q tr) (env_t e) (Admitted_as (trb_st tr)) /\
  env_t e < trb_vu tr <= q_vu q /\ ~ is_fact_b (DTb tr).
(* (e) The origin of every field, st and vu also depend on the reviews. *)
Definition T5b_e (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit)
    (i : nat) (id : PropId) (tr : TransOutB) (q : QuoteOut) : Prop := exists b tp r,
  key_count fst id (pay u) = 1 /\ In (id, b) (pay u) /\ gp_dec_tp p b = Some tp /\
  key_count rec_id (tp_proc tp) (env_o e) = 1 /\ In r (env_o e) /\
  rec_id r = tp_proc tp /\ tp_proc tp = trb_rid tr /\
  gp_parseT p (rec_resp r) = Some (trb_segs tr) /\
  (trb_prov tr, trb_mver tr, trb_gl tr, trb_tlang tr) =
    (rec_prov r, rec_mver r, rec_gl r, rec_tlang r) /\
  exists sk vT vD, gp_dec_sk p (sb u) = Some sk /\
    nth_error (sk_items sk) i = Some (ST id (trb_qref tr)) /\
    LeaseOK (env_policy e) (translation_req (env_c e) (q_rev q) (env_t e)) vT /\
    LeaseOK (env_policy e) (display_req (env_c e) (q_rev q) (rec_prov r) (env_t e)) vD /\
    AT8b rp rv e id (trb_qref tr) q r vT vD tr.
Definition T5b_cde p rp e rv u items : Prop :=
  forall i id k tr, nth_error items i = Some (mkItemB id k (DTb tr)) -> exists j q,
    T5b_c rp e rv items i k tr j q /\ T5_d p (env_m e) (as_a tr) q /\ T5b_e p rp e rv u i id tr q.

(* (f) for V = view(U), U = UnitOk⟨h, items⟩. *)
Definition flat_b (V : ViewB) : list BlockB := concat (map (fun g => fst g :: snd g) (snd V)).
Definition pid_of_b (b : BlockB) : option PropId := match b with
  | QBb b => Some (qb_pid b) | TBb b => Some (tb_pid b) | WBb p _ _ => p | XBb p _ => Some p end.
Definition shape_b (V : ViewB) : list (option PropId * list (option PropId)) :=
  map (fun g => (pid_of_b (fst g), map pid_of_b (snd g))) (snd V).
Definition protocols (V : list (ProtoId * ReportId)) : list ProtoId :=
  compress (fun x y => if id_eq_dec x y then true else false) (map fst V).
(* (f0) Every element is shown by exactly one block, the image of its decision. *)
Definition T5b_f0 (items : list ItemB) (V : ViewB) : Prop :=
  Permutation (flat_b V) (map blk_b items) /\
  (forall i, In i items ->
    (forall q, ib_dec i = DQb q -> blk_b i = QBb (QB_of q)) /\
    (forall tr, ib_dec i = DTb tr ->
      blk_b i = TBb (TB_of_b tr) /\ tb_label (TB_of_b tr) = lab_b (trb_st tr)) /\
    (forall w, ib_dec i = DWb w -> blk_b i = WBb (Some (ib_pid i)) (Some (ib_kind i)) w)) /\
  (forall i, In i items -> exists k, nth_error (flat_b V) k = Some (blk_b i) /\
    forall k' b, nth_error (flat_b V) k' = Some b -> pid_of_b b = Some (ib_pid i) -> k' = k).
Definition T5b_f1 (items : list ItemB) (V : ViewB) : Prop :=
  Permutation (map pid_of_b (flat_b V)) (map (fun i => Some (ib_pid i)) items).
(* (f2) A TB stands only in the tail of the group of its quote. *)
Definition T5b_f2 (items : list ItemB) (V : ViewB) : Prop :=
  (forall g tb, In g (snd V) -> fst g <> TBb tb) /\
  (forall tb, In (TBb tb) (flat_b V) -> exists g, In g (snd V) /\ In (TBb tb) (snd g)) /\
  (forall g tb, In g (snd V) -> In (TBb tb) (snd g) ->
    exists i q, In i items /\ ib_pid i = tb_qref tb /\ ib_kind i = KQ /\ ib_dec i = DQb q /\
      fst g = blk_b i /\ fst g = QBb (QB_of q)).
(* (f3) The label of a TB tells the status and, for Reviewed, the protocols of V. *)
Definition T5b_f3 (items : list ItemB) (V : ViewB) : Prop := forall b, In b (flat_b V) ->
  (forall qb, b = QBb qb -> qb_label qb = FoundFragment /\ qb_iso qb = IsoBlock) /\
  (forall tb, b = TBb tb -> tb_iso tb = IsoBlock /\
    exists i tr, In i items /\ ib_dec i = DTb tr /\ tb = TB_of_b tr /\
      (tb_label tb = MachineUnreviewed <-> trb_st tr = Unreviewed_b) /\
      (forall l, tb_label tb = ReviewedBy l <-> exists S, trb_st tr = Reviewed S /\ l = protocols S)).
Definition T5b_f4 (items : list ItemB) (V : ViewB) : Prop := forall qb, In (QBb qb) (flat_b V) ->
  exists i q, In i items /\ ib_dec i = DQb q /\ blk_b i = QBb qb /\ qb_txt qb = q_txt q.
Definition T5b_f5 (items : list ItemB) (V : ViewB) : Prop :=
  map fst (snd V) = map blk_b (filter is_head_b items).
(* (f6) Only the blocks past their end change, to XB, and a T block never outlives its Q block. *)
Definition T5b_f6 (items : list ItemB) (V : ViewB) (VT : Time -> ViewB) : Prop := forall td,
  fst (VT td) = fst V /\ shape_b (VT td) = shape_b V /\
  (forall i, In i items -> exists k,
    nth_error (flat_b V) k = Some (blk_b i) /\
    (forall k' b, nth_error (flat_b (VT td)) k' = Some b -> pid_of_b b = Some (ib_pid i) -> k' = k) /\
    (forall w, ib_dec i = DWb w -> nth_error (flat_b (VT td)) k = Some (blk_b i)) /\
    (forall v, (exists q, ib_dec i = DQb q /\ v = q_vu q) \/
               (exists tr, ib_dec i = DTb tr /\ v = trb_vu tr) ->
      (td < v -> nth_error (flat_b (VT td)) k = Some (blk_b i)) /\
      (v <= td -> nth_error (flat_b (VT td)) k = Some (XBb (ib_pid i) (ib_kind i))))) /\
  (forall j tr, In j items -> ib_dec j = DTb tr -> exists i q, In i items /\
    ib_pid i = trb_qref tr /\ ib_dec i = DQb q /\ (td < trb_vu tr -> td < q_vu q)).
Definition T5b_f (h : Header) (items : list ItemB) : Prop :=
  let V := view_b (UnitOkB h items) in fst V = Some h /\ T5b_f0 items V /\ T5b_f1 items V /\
  T5b_f2 items V /\ T5b_f3 items V /\ T5b_f4 items V /\ T5b_f5 items V /\
  T5b_f6 items V (view_t_b (UnitOkB h items)).

(* ---------- T4r_b: the reasons ---------- *)
(* The rows of E0a read the elements only through the quotes of AT1. *)
Definition quotes_of (items : list ItemB) : list Item := map (fun i => mkItem (ib_pid i) (ib_kind i)
  match ib_dec i with DQb q => DQ q | _ => DW missing_basis end) items.
(* The row TS9b after the ten rows of TS. *)
Definition TS9b_fail (rp : ReviewParams) (e : Env) (rv : option Registry) (w : PrefixData)
    (why : ReviewReason) : Prop := match w with
  | TSegments _ q _ _ r gs =>
      Status rp (env_policy e) rv (canonT q r gs) (env_t e) (Withheld why)
  | _ => False end.
Definition First_b (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (payload : Payload) (items : list ItemB) (i : nat) (s : SItem) (why : ReasonB) : Prop :=
  match why with
  | Known_a w => First (ItemChain p e payload (quotes_of items) i s) w
  | By_review w => match s with
      | ST id qr => exists x, Prefix (TS p e payload (quotes_of items) i id qr) 10 x /\
          TS9b_fail rp e rv x w
      | _ => False end end.
Definition Reasons (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (U : UnitB) : Prop :=
  (forall why, U = UnitWB why <-> exists w, why = Known_a w /\ First (FirstFailureSpec.G p e u) w) /\
  forall sk, G_ok p e u sk -> exists h items, U = UnitOkB h items /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e)) (env_c e) (env_t e) /\
    map (fun x => (ib_pid x, ib_kind x)) items = map (fun s => (pid s, kind s)) (sk_items sk) /\
    forall i s, nth_error (sk_items sk) i = Some s -> exists x, nth_error items i = Some x /\
      forall why, ib_dec x = DWb why <-> First_b p rp e rv (pay u) items i s why.

(* ---------- DET: what T4_b, T4c_b and T4r_b ask of a unit U ---------- *)
Definition Complete (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) (U : UnitB) : Prop := forall sk, G_ok p e u sk ->
  exists h items, U = UnitOkB h items /\
    (forall i id ev off len pr, nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error items i = Some x /\ forall q, ib_dec x = DQb q <->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q) /\
    (forall i id qr, nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error items i = Some x /\ forall tr, ib_dec x = DTb tr <->
        AdmT_b p rp e rv (pay u) items i (ST id qr) tr).
Definition Allowed p rp e rv u (U : UnitB) : Prop :=
  Admissible_b p rp e rv u U /\ Reasons p rp e rv u U /\ Complete p rp e rv u U.

(* ---------- CONS ---------- *)
(* The registry has no report on a translation of the unit of gate_a. *)
Definition NoReports (rp : ReviewParams) (g : Registry) (U : Unit) : Prop :=
  forall h items i j x tr q, U = UnitOk h items -> nth_error items i = Some x -> item_dec x = DT tr ->
    nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) ->
    forall w r, In (RowR w r) (reg_rows g) -> rc_claim (rep_core r) <> rv_claim rp (cc_of q tr).
(* CONS (4) for the units of gate_a and gate_b. *)
Definition OnlyTranslations (Ua : Unit) (Ub : UnitB) : Prop :=
  (forall why, Ub = UnitWB why <-> exists w, why = Known_a w /\ Ua = UnitW w) /\
  (forall h itemsb, Ub = UnitOkB h itemsb -> exists items, Ua = UnitOk h items /\
    length items = length itemsb /\
    forall i y, nth_error itemsb i = Some y -> exists x, nth_error items i = Some x /\
      ib_pid y = item_pid x /\ ib_kind y = item_kind x /\
      (forall q, ib_dec y = DQb q <-> item_dec x = DQ q) /\
      (forall tr, ib_dec y = DTb tr -> exists ta, item_dec x = DT ta /\
         tr = with_status ta (trb_st tr) (trb_vu tr) /\ trb_vu tr <= tr_vu ta) /\
      (forall w, ib_dec y = DWb (Known_a w) <-> item_dec x = DW w) /\
      (forall w, ib_dec y = DWb (By_review w) -> exists ta, item_dec x = DT ta)).
