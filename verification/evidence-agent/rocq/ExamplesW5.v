(* Synthetic W5 examples for view and T5 (A1-r5 §§12.2, 13.3). The positive case
   computes view and view_t on a gate_a run with Q, T and X elements; the
   negative and conflict cases quantify over every unit u where they say so.
   The last section refutes each mutated statement of reviews/w5/reproduce.sh,
   so a rejected mutant is a false statement, not only a broken script
   (W3-I-04). These are examples, not the W7 non-vacuity theorems. *)
From Stdlib Require Import List Arith Lia Permutation.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextRefl ManifestSpec
  BoundarySpec BoundaryAlg BoundaryRefl PolicySpec InputSpec SegSpec SegAlg SegRefl
  AdmissibleA GateA GateASound ExamplesA ExamplesW4 T1Admissible TheoremsA
  ViewSpec T5View T5Admissible TheoremsT5.
Import ListNotations.

Definition env0 := env manifest current [old_policy] [record0].
Definition u0 := mkRawUnit [] body.
Definition q0 := quote0 verified0 28.
Definition t0 := trans0 test_provider 14.
Definition U0 := UnitOk header0 positive_items.

(* Positive: the W2 assembled run (Q Verified, T, X), its view and view_t. *)
Definition QB0 :=
  mkQBlock qid source test_rev (mkId 7) (mkId 9) 3 4 verified0 28
    FoundFragment IsoBlock true.
Definition TB0 :=
  mkTBlock tid qid (mkId 4) translated MachineUnreviewed test_provider (mkId 7)
    (Some (mkId 13)) 14 IsoBlock.
Definition WB0 := WB (Some xid) (Some (KX 99)) unsupported_type.

Example positive_view :
  gate_a p0 env0 u0 = U0 /\
  view U0 = (Some header0, [mkGroup (QB QB0) [TB TB0]; mkGroup WB0 []]).
Proof. split; [exact positive_run|vm_compute; reflexivity]. Qed.

Example positive_view_t :
  view_t U0 13 = view U0 /\
  view_t U0 14 = (Some header0, [mkGroup (QB QB0) [XB tid (KT qid)]; mkGroup WB0 []]) /\
  view_t U0 28 =
    (Some header0, [mkGroup (XB qid KQ) [XB tid (KT qid)]; mkGroup WB0 []]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma positive_T5 :
  T5_b p0 env0 u0 header0 positive_items /\ T5_cde p0 env0 u0 positive_items /\
  T5_f header0 positive_items.
Proof. exact (T5 _ _ _ _ _ positive_run). Qed.

(* Positive: (c)–(e) for the T element of the run, read off T5. *)
Example positive_translation_facts :
  exists q, nth_error positive_items 0 = Some (mkItem qid KQ (DQ q)) /\
    tr_vu t0 <= q_vu q /\ Partition (tr_segs t0) (tr_len t0) /\
    gp_parseT p0 (rec_resp record0) = Some (tr_segs t0).
Proof.
  destruct positive_T5 as (_ & C & _).
  destruct (C 1 tid (KT qid) t0 eq_refl)
    as (j & q & (_ & J & NJ & _ & _ & L & _) & (P & _) & E).
  destruct E as (b & tp & r & _ & _ & _ & _ & I & _ & _ & R & _).
  destruct I as [<-|[]].
  destruct j as [|j]; [|lia]. exists q. exact (conj NJ (conj L (conj P R))).
Qed.

Lemma positive_premises :
  NoDup (map item_pid positive_items) /\ RefsEarlierQ positive_items /\
  DecPids positive_items /\ TBases positive_items.
Proof. exact (admissible_view_premises _ _ _ _ _ _ (T4 p0 env0 u0) positive_run). Qed.

(* Negative: without a released Q basis no T is released, for any unit. *)
Definition withheld_basis :=
  UnitOk header0 [mkItem qid KQ (DW evidence_revoked);
    mkItem tid (KT qid) (DW missing_basis); mkItem xid (KX 99) (DW unsupported_type)].

Example withheld_basis_run :
  gate_a p0 (mkEnv manifest revoking [old_policy] [record0] ctx 10) u0 = withheld_basis /\
  view withheld_basis =
    (Some header0, [mkGroup (WB (Some qid) (Some KQ) evidence_revoked)
       [WB (Some tid) (Some (KT qid)) missing_basis]; mkGroup WB0 []]).
Proof. split; vm_compute; reflexivity. Qed.

Example translation_without_basis_never_released : forall p hs os u h items i id k tr,
  gate_a p (mkEnv manifest revoking hs os ctx 10) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DT tr)) -> False.
Proof.
  intros p hs os u h items i id k tr G N.
  destruct (T5 _ _ _ _ _ G) as (_ & C & _).
  destruct (C _ _ _ _ N) as (j & q & (_ & _ & NJ & _) & _).
  exact (revoked_entry_never_quoted _ _ _ _ _ _ _ _ _ _ G NJ).
Qed.

(* Negative, view: no TB is shown outside a group headed by its QB. *)
Example translation_block_only_under_quote : forall p env u h items g tb,
  gate_a p env u = UnitOk h items -> In g (snd (view (UnitOk h items))) ->
  In (TB tb) (head g :: tail g) -> exists q, head g = QB (QB_of q).
Proof.
  intros p env u h items g tb G I B.
  destruct (T5 _ _ _ _ _ G) as (_ & _ & _ & _ & _ & (NH & _ & HQ) & _).
  destruct B as [B|B]; [exfalso; exact (NH g tb I B)|].
  destruct (HQ g tb I B) as (i & q & _ & _ & _ & _ & _ & E). exists q. exact E.
Qed.

(* Conflict: T withheld while its Q is released. *)
Definition deny_display := assume_deny 4 derived_display (OneOf [test_provider]) 19.

Example withheld_translation_under_live_quote :
  gate_a p0 (env manifest (new_policy [cite; trans; display; deny_display])
    [old_policy] [record0]) u0 = fails_t permission_denied /\
  view (fails_t permission_denied) =
    (Some header0, [mkGroup (QB QB0) [WB (Some tid) (Some (KT qid)) permission_denied];
       mkGroup WB0 []]).
Proof. split; vm_compute; reflexivity. Qed.

(* Conflict: T expires before Q. At t_d = 14 the T block is XB, the Q block is
   still shown (positive_view_t); in every gate_a run the T block never outlives
   its Q block. *)
Example translation_never_outlives_quote : forall p env u h items j tr td,
  gate_a p env u = UnitOk h items -> In j items -> item_dec j = DT tr ->
  exists i q, In i items /\ item_pid i = tr_qref tr /\ item_dec i = DQ q /\
    (td < tr_vu tr -> td < q_vu q).
Proof.
  intros p env u h items j tr td G J E.
  destruct (T5 _ _ _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & F6).
  exact (proj2 (proj2 (proj2 (F6 td))) j tr J E).
Qed.

(* Refutations of the mutated statements in reviews/w5/reproduce.sh. Each
   definition below copies one mutant; each example shows that the mutated
   statement of the target lemma is false. *)

(* view loses the X groups: is_head without KX (target T5_f0_list). *)
Definition is_head_loses (i : Item) : bool :=
  match item_kind i with KQ => true | KX _ | KT _ => false end.
Definition view_loses (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (blk i) (map blk (filter (refers_to (item_pid i)) items))) (filter is_head_loses items))
  end.

Example mutant_view_loses_block_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       T5_f0 items (view_loses (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & _).
  destruct (H header0 positive_items N R D) as (P & _).
  apply Permutation_length in P. vm_compute in P. discriminate P.
Qed.

(* view duplicates every head into its own tail (target T5_f0_list). *)
Definition view_duplicates (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (blk i) (map blk (i :: filter (refers_to (item_pid i)) items))) (filter is_head items))
  end.

Example mutant_view_duplicates_block_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       T5_f0 items (view_duplicates (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & _).
  destruct (H header0 positive_items N R D) as (P & _).
  apply Permutation_length in P. vm_compute in P. discriminate P.
Qed.

(* view shows WB with the same pid instead of the TB of an admitted T
   (A1R-01; target T5_f0_list). (f1) still holds for it. *)
Definition view_substitutes (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (blk i) (map (fun j => match item_dec j with DT _ => WB (Some (item_pid j)) (Some (item_kind j)) invalid_record | _ => blk j end) (filter (refers_to (item_pid i)) items))) (filter is_head items))
  end.

Example mutant_view_substitutes_block_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       T5_f0 items (view_substitutes (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & _).
  destruct (H header0 positive_items N R D) as (P & _).
  assert (I : In (TB (TB_of t0)) (flat (view_substitutes U0))).
  { apply (Permutation_in _ (Permutation_sym P)). right. left. reflexivity. }
  vm_compute in I. destruct I as [I|[I|[I|[]]]]; discriminate I.
Qed.

Example substituting_view_keeps_pids : T5_f1 positive_items (view_substitutes U0).
Proof. unfold T5_f1. vm_compute. apply Permutation_refl. Qed.

(* view makes T elements heads of their own groups (target T5_f0_list). *)
Definition is_head_t (i : Item) : bool :=
  match item_kind i with KQ | KX _ | KT _ => true end.
Definition view_t_heads (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (blk i) (map blk (filter (refers_to (item_pid i)) items))) (filter is_head_t items))
  end.

Example mutant_translation_head_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       T5_f0 items (view_t_heads (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & _).
  destruct (H header0 positive_items N R D) as (P & _).
  apply Permutation_length in P. vm_compute in P. discriminate P.
Qed.

(* (f0) without unique pids: one T block shown in two groups. *)
Definition dup_items :=
  [mkItem qid KQ (DW missing_entry); mkItem qid KQ (DW missing_entry);
   mkItem tid (KT qid) (DW missing_basis)].

Lemma withheld_pids : forall items,
  (forall i, In i items -> exists w, item_dec i = DW w) -> DecPids items.
Proof.
  intros items W i I. destruct (W i I) as (w & E).
  split; intros x X; rewrite E in X; discriminate X.
Qed.

Example mutant_f0_without_nodup_refuted :
  ~ (forall h items, RefsEarlierQ items -> DecPids items ->
       T5_f0 items (view (UnitOk h items))).
Proof.
  intro H.
  assert (R : RefsEarlierQ dup_items).
  { intros i p qr d E.
    destruct i as [|[|[|i]]]; cbn in E; try discriminate E.
    - injection E as <- <- <-. exists 0, (DW missing_entry). split; [lia|reflexivity].
    - destruct i; discriminate E. }
  assert (D : DecPids dup_items).
  { apply withheld_pids. intros i [<-|[<-|[<-|[]]]]; eexists; reflexivity. }
  destruct (H header0 dup_items R D) as (P & _).
  apply Permutation_length in P. vm_compute in P. discriminate P.
Qed.

(* (f0) without references to earlier KQ elements: a T element is lost. *)
Definition orphan_items := [mkItem tid (KT qid) (DW missing_basis)].

Example mutant_f0_without_basis_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> DecPids items ->
       T5_f0 items (view (UnitOk h items))).
Proof.
  intro H.
  assert (N : NoDup (map item_pid orphan_items)) by (repeat constructor; intros []).
  assert (D : DecPids orphan_items).
  { apply withheld_pids. intros i [<-|[]]. eexists. reflexivity. }
  destruct (H header0 orphan_items N D) as (P & _).
  apply Permutation_length in P. vm_compute in P. discriminate P.
Qed.

(* lab(Unreviewed) := ReviewedBy ⟨⟩ (target T5_f3_list). *)
Definition lab_reviewed (st : TStA) : TLabel :=
  match st with Unreviewed => ReviewedBy [] end.
Definition TB_reviewed (tr : TransOut) : TBlock :=
  mkTBlock (tr_pid tr) (tr_qref tr) (tr_tlang tr) (tr_segs tr) (lab_reviewed (tr_st tr))
    (tr_prov tr) (tr_mver tr) (tr_gl tr) (tr_vu tr) IsoBlock.
Definition blk_reviewed (i : Item) : Block :=
  match item_dec i with
  | DQ q => QB (QB_of q)
  | DT tr => TB (TB_reviewed tr)
  | DW w => WB (Some (item_pid i)) (Some (item_kind i)) w
  end.

Example mutant_reviewed_label_refuted :
  ~ (forall h items, T5_f3 (view_with blk_reviewed (UnitOk h items))).
Proof.
  intro H.
  destruct (H header0 positive_items (TB (TB_reviewed t0))) as (_ & L);
    [vm_compute; right; left; reflexivity|].
  destruct (L _ eq_refl) as (_ & E). discriminate E.
Qed.

(* QB without the text of its element (target T5_f4_list). *)
Definition QB_of_empty (q : QuoteOut) : QBlock :=
  mkQBlock (q_pid q) [] (q_rev q) (q_obj q) (q_orig q) (q_aoff q) (q_len q)
    (q_page q) (q_vu q) FoundFragment IsoBlock (inl_of (q_txt q)).
Definition blk_empty (i : Item) : Block :=
  match item_dec i with
  | DQ q => QB (QB_of_empty q)
  | DT tr => TB (TB_of tr)
  | DW w => WB (Some (item_pid i)) (Some (item_kind i)) w
  end.
Definition T5_f4_empty (items : list Item) (V : View) : Prop :=
  forall qb, In (QB qb) (flat V) ->
    exists i q, In i items /\ item_dec i = DQ q /\ blk_empty i = QB qb /\ qb_txt qb = q_txt q.

Example mutant_quote_text_refuted :
  ~ (forall h items, T5_f4_empty items (view_with blk_empty (UnitOk h items))).
Proof.
  intro H.
  destruct (H header0 positive_items (QB_of_empty q0)) as (i & q & I & E & _ & T);
    [vm_compute; left; reflexivity|].
  destruct I as [<-|[<-|[<-|[]]]]; cbn in E; try discriminate E.
  injection E as <-. discriminate T.
Qed.

(* view_t deletes an expired block instead of XB (target T5_f6_list). *)
Definition view_t_deletes (U : Unit) (td : Time) : View := view_with (blk_t td) (match U with UnitOk h items => UnitOk h (filter (fun i => match blk_t td i with XB _ _ => false | _ => true end) items) | _ => U end).

Example mutant_view_t_deletes_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       TBases items ->
       T5_f6 items (view (UnitOk h items)) (view_t_deletes (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & T).
  destruct (H header0 positive_items N R D T 14) as (_ & S & _).
  vm_compute in S. discriminate S.
Qed.

(* view_t replaces a TB only when vu < t_d (target T5_f6_list). *)
Definition blk_t_strict (td : Time) (i : Item) : Block :=
  match blk i with
  | QB b => if qb_vu b <=? td then XB (item_pid i) (item_kind i) else QB b
  | TB b => if tb_vu b <? td then XB (item_pid i) (item_kind i) else TB b
  | WB _ _ _ | XB _ _ => blk i
  end.

Example mutant_view_t_strict_refuted :
  ~ (forall h items, NoDup (map item_pid items) -> RefsEarlierQ items -> DecPids items ->
       TBases items ->
       T5_f6 items (view (UnitOk h items)) (fun td => view_with (blk_t_strict td) (UnitOk h items))).
Proof.
  intro H. destruct positive_premises as (N & R & D & T).
  destruct (H header0 positive_items N R D T 14) as (_ & _ & E & _).
  destruct (E (mkItem tid (KT qid) (DT t0)) (or_intror (or_introl eq_refl)))
    as (k & K & _ & _ & _ & X).
  destruct (X t0 eq_refl) as (_ & X'). specialize (X' (le_n 14)).
  destruct k as [|[|[|k]]]; vm_compute in K; try discriminate K.
  - vm_compute in X'. discriminate X'.
  - destruct k; discriminate K.
Qed.

(* AdmissibleA mutants: copies of the weakened AT conditions. *)

(* AT8 without q.vu in τ.vu (target T5_c_of_AT). *)
Definition AT8_no_qvu (id qr : PropId) (q : QuoteOut) (r : PepRecord)
    (vT vD : Time) (tr : TransOut) : Prop :=
  tr = mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r)
    (tr_segs tr) Unreviewed (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r)
    (Nat.min vT vD).

Example mutant_translation_outlives_quote_refuted :
  ~ (forall items i j id qr k q r vT vD tr,
       k = KT qr -> AT1 items i j qr q -> AT8_no_qvu id qr q r vT vD tr ->
       T5_c items i k tr j q).
Proof.
  intro H.
  set (tr := mkTrans tid qid (q_rev q0) (q_aoff q0) (q_len q0) (rec_tlang record0)
    translated Unreviewed (rec_id record0) (rec_prov record0) (rec_mver record0)
    (rec_gl record0) (Nat.min 40 40)).
  destruct (H [mkItem qid KQ (DQ q0)] 1 0 tid qid (KT qid) q0 record0 40 40 tr
    eq_refl (conj (le_n 1) eq_refl) eq_refl) as (_ & _ & _ & _ & _ & L & _).
  vm_compute in L. lia.
Qed.

(* AT1 without j < i (target T5_c_of_AT). *)
Definition AT1_no_order (items : list Item) (i j : nat) (qr : PropId) (q : QuoteOut) : Prop :=
  nth_error items j = Some (mkItem qr KQ (DQ q)).

Example mutant_basis_not_earlier_refuted :
  ~ (forall items i j id qr k q r vT vD tr,
       k = KT qr -> AT1_no_order items i j qr q -> AT8 id qr q r vT vD tr ->
       T5_c items i k tr j q).
Proof.
  intro H.
  destruct (H [mkItem qid KQ (DQ q0)] 0 0 tid qid (KT qid) q0 record0 14 14 t0
    eq_refl eq_refl ltac:(vm_compute; reflexivity)) as (_ & L & _).
  lia.
Qed.

(* AT6 without BoundaryOK at the left ends of segments (target T5_d_of_AT). *)
Definition AT6_no_left (p : GateParams) (e : Env) (q : QuoteOut) (src : Entry)
    (tr : TransOut) : Prop :=
  Partition (tr_segs tr) (q_len q) /\ In src (entries (env_m e)) /\
  eid src = q_ev q /\
  (forall g, In g (tr_segs tr) ->
    True /\
    seg_tgt g <> [] /\ valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g)).

Definition cluster_quote :=
  mkQuote qid [1576; 1614] (mkId 2) 0 2 test_rev (mkId 7) (mkId 9) 0
    (mkId 5) (mkId 2) NoClaim 28.
Definition split_segments := [mkSeg 0 1 [97]; mkSeg 1 1 [98]].
Definition split_trans :=
  mkTrans tid qid test_rev 0 2 (rec_tlang record0) split_segments Unreviewed
    (rec_id record0) (rec_prov record0) (rec_mver record0) (rec_gl record0)
    (Nat.min (Nat.min 14 14) 28).

Example mutant_inner_segment_boundary_refuted :
  ~ (forall p env sk h ev off len e q src id qr r vT vD tr,
       In e (entries (env_m env)) -> T1_a (env_m env) (env_policy env) (env_t env) ev e ->
       T1_d p (env_m env) (env_policy env) (env_c env) (env_t env) sk h ev off len e q ->
       T1_e p (env_m env) off len e q ->
       AT6_no_left p env q src tr -> AT8 id qr q r vT vD tr -> T5_d p (env_m env) tr q).
Proof.
  intro H. destruct cluster_runs as (G & _).
  destruct (T1' _ _ _ _ _ 0 qid KQ cluster_quote G eq_refl)
    as (_ & sk & ev & off & len & preq & _ & _ & e & I & Ta & _ & _ & Td & Te & _).
  assert (A6 : AT6_no_left (cluster_sq 0 2) (env cluster_manifest current [] [])
    cluster_quote cluster_entry split_trans).
  { split; [apply L10_1; vm_compute; reflexivity|].
    split; [left; reflexivity|]. split; [reflexivity|].
    intros g [<-|[<-|[]]]; (split; [exact Logic.I|]); (split; [discriminate|]);
      (split; [apply validb_spec; vm_compute; reflexivity|]);
      intro B; apply bidi_ctrlb_ref in B; vm_compute in B; discriminate B. }
  destruct (H _ _ sk _ ev off len e _ _ tid qid record0 14 14 split_trans I Ta Td Te A6
    ltac:(vm_compute; reflexivity)) as (_ & (e' & I' & _ & _ & B) & _).
  destruct I' as [<-|[]].
  destruct (B (mkSeg 1 1 [98]) (or_intror (or_introl eq_refl))) as (L & _).
  exact (cluster_no_inner L).
Qed.

(* AT3 without the uniqueness of the record (target T5_e_of_AT). *)
Definition AT3_no_count (e : Env) (tp : TP) (r : PepRecord) : Prop :=
  In r (env_o e) /\
  rec_id r = tp_proc tp.

Example mutant_ambiguous_record_refuted :
  ~ (forall p env u sk i id qr q b tp r vT vD tr,
       gp_dec_sk p (sb u) = Some sk -> nth_error (sk_items sk) i = Some (ST id qr) ->
       AT2 p (pay u) id b tp -> AT3_no_count env tp r -> AT5 p r tr -> AT7 env q r vT vD ->
       AT8 id qr q r vT vD tr -> T5_e p env u i id tr q).
Proof.
  intro H.
  destruct (T4 p0 env0 u0 header0 positive_items positive_run)
    as (sk & DEC & _ & _ & _ & IT).
  cbn in DEC. injection DEC as <-.
  destruct (IT 1 _ (ST tid qid) eq_refl eq_refl) as (_ & TT & _).
  destruct (TT t0 eq_refl)
    as (j & q & b & tp & r & src & vT & vD & _ & A2 & A3 & _ & A5 & _ & A7 & A8).
  destruct A3 as (_ & IR & RI). destruct IR as [<-|[]].
  set (env_dup := env manifest current [old_policy] [record0; record0]).
  destruct (H p0 env_dup u0 skeleton 1 tid qid q b tp record0 vT vD t0 eq_refl eq_refl
    A2 (conj (or_introl eq_refl) RI) A5 A7 A8)
    as (b' & tp' & r' & _ & _ & _ & C & I' & R' & _).
  destruct I' as [<-|[<-|[]]]; rewrite <- R' in C; vm_compute in C; discriminate C.
Qed.
