(* W9. T1′_b (a)-(h′) and T5_b (b)-(f), clause by clause. Formulas follow A1-r5 §§13.1, 13.3 with the
   replacements of the section on the theorems of research/evidence-agent/E0B.md at the tag e0b-frozen
   (DECISION §63). The clauses that read neither a decision nor a status are the accepted ones of
   T1Admissible.v and T5Admissible.v. T5_b (a) is the types of AdmissibleB.v.
   gate stands for gate_b with its parameters and registry, no GateA* and no GateB* is imported. *)
From Stdlib Require Import List Arith Permutation.
From Idris Require Import Types PolicyTypes PolicySpec W2Types ManifestSpec InputSpec AdmissibleA
  T1Admissible T5Admissible ViewSpec ReviewSpec AdmissibleB ViewSpecB StatementsB.
Import ListNotations.

(* ---------- T1′_b ---------- *)
Section Gate.
Variable gate : Env -> RawUnit -> UnitB.
(* (a)-(g) for items[i] = ⟨id, k, DQ q⟩. T1_f ends at t < q.vu, the two conditions after it are the rest
   of (f): Fresh and Permitted on [t, q.vu), and the decision on q that gate does not change there. *)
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
    Stays gate e u h items i (q_vu q) /\
    T1_g (env_m e) (env_policy e) (env_t e) preq x len q.
(* T5_b (b) *)
Definition T5b_b (p : GateParams) (e : Env) (u : RawUnit) (h : Header) (items : list ItemB) : Prop :=
  forall i id k d, nth_error items i = Some (mkItemB id k d) -> is_fact_b d ->
    exists q, d = DQb q /\ T1_of p e u h items i id k q.
End Gate.
(* (h) and (h′) for the quotes q1 and q2 of two units, released at e1 and e2. *)
Definition T1b_h (e1 e2 : Env) (q1 q2 : QuoteOut) : Prop :=
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  (env_m e1 = env_m e2 -> q_txt q1 = q_txt q2 /\
    (env_policy e1 = env_policy e2 -> env_t e1 = env_t e2 -> forall f ps1 ids1 ps2 ids2,
      q_page q1 = Verified f ps1 ids1 -> q_page q2 = Verified f ps2 ids2 -> ps1 = ps2)) /\
  (forall mu, entries mu = entries (env_m e1) ++ entries (env_m e2) -> K4 mu -> q_txt q1 = q_txt q2).

(* ---------- T5_b (c)-(e) for items[i] = ⟨id, k, DT τ⟩ ---------- *)
(* (c) with the basis items[j] = ⟨τ.qref, KQ, DQ q⟩. *)
Definition T5b_c (pb : ReviewParams) (e : Env) (rv : option Registry) (items : list ItemB) (i : nat)
    (k : Kind) (tr : TransOutB) (j : nat) (q : QuoteOut) : Prop :=
  k = KT (trb_qref tr) /\ j < i /\ nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) /\
  (trb_rev tr, trb_aoff tr, trb_len tr) = (q_rev q, q_aoff q, q_len q) /\
  Status pb (env_policy e) rv (cc_b q tr) (env_t e) (Admitted_as (trb_st tr)) /\
  env_t e < trb_vu tr <= q_vu q /\ ~ is_fact_b (DTb tr).
(* (e) The origin of every field. AT8b gives the status and the end. *)
Definition T5b_e (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit)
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
    AT8b pb rv e id (trb_qref tr) q r vT vD tr.
(* (d) is the accepted clause on the segments. *)
Definition T5b_cde (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit)
    (items : list ItemB) : Prop :=
  forall i id k tr, nth_error items i = Some (mkItemB id k (DTb tr)) -> exists j q,
    T5b_c pb e rv items i k tr j q /\ T5_d p (env_m e) (as_a tr) q /\ T5b_e p pb e rv u i id tr q.

(* ---------- T5_b (f) for V = view(U), U = UnitOk⟨h, items⟩ ---------- *)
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
    (forall v, HasEnd (ib_dec i) v ->
      (td < v -> nth_error (flat_b (VT td)) k = Some (blk_b i)) /\
      (v <= td -> nth_error (flat_b (VT td)) k = Some (XBb (ib_pid i) (ib_kind i))))) /\
  (forall j tr, In j items -> ib_dec j = DTb tr -> exists i q, In i items /\
    ib_pid i = trb_qref tr /\ ib_dec i = DQb q /\ (td < trb_vu tr -> td < q_vu q)).
Definition T5b_f (h : Header) (items : list ItemB) : Prop :=
  let V := view_b (UnitOkB h items) in fst V = Some h /\ T5b_f0 items V /\ T5b_f1 items V /\
  T5b_f2 items V /\ T5b_f3 items V /\ T5b_f4 items V /\ T5b_f5 items V /\
  T5b_f6 items V (view_t_b (UnitOkB h items)).
