(* A1-r5 §13.3, T5 (W5), for every output accepted by the independent relation
   Admissible_a (AdmissibleA.v). (b) is T1′ in the W4 scope (DECISION §15);
   (c)–(e) come from AdmT_a (AT1–AT8) and T1′ for the Q basis; (f) is
   T5View.T5_f_list with its premises taken from AdmUnit (WF_unit), the
   alignment of (pid, kind) pairs with the skeleton, AQ7 and AT1, AT8.
   No gate algorithm is imported: TheoremsT5.v instantiates the result with
   gate_a through T4. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec
  PolicySpec PageSpec InputSpec SegSpec SegAlg SegRefl AdmissibleA T1Admissible
  ViewSpec T5View.
Import ListNotations.

(* Clauses of §13.3 (b)–(e) for U = UnitOk⟨h, items⟩. *)

(* The conclusion of T1′ (§13.1, W4 scope; TheoremsA.T1') for items[i] = ⟨id, k, DQ q⟩. *)
Definition T1'_holds (p : GateParams) (env : Env) (u : RawUnit) (h : Header) (i : nat)
    (id : PropId) (k : Kind) (q : QuoteOut) : Prop :=
  k = KQ /\
  exists sk ev off len preq,
    gp_dec_sk p (sb u) = Some sk /\
    nth_error (sk_items sk) i = Some (SQ id ev off len preq) /\
    exists e, In e (entries (env_m env)) /\
      T1_a (env_m env) (env_policy env) (env_t env) ev e /\
      T1_b e off len q /\ T1_c e off len q /\
      T1_d p (env_m env) (env_policy env) (env_c env) (env_t env) sk h ev off len e q /\
      T1_e p (env_m env) off len e q /\
      T1_f p (env_m env) (env_policy env) (env_c env) (env_t env) e q /\
      T1_g (env_m env) (env_policy env) (env_t env) preq e len q.

(* (b) is_fact(items[i].d) ⇒ items[i].d = DQ q and T1′ holds for q. *)
Definition T5_b (p : GateParams) (env : Env) (u : RawUnit) (h : Header)
    (items : list Item) : Prop :=
  forall i id k d, nth_error items i = Some (mkItem id k d) -> is_fact d ->
    exists q, d = DQ q /\ T1'_holds p env u h i id k q.

(* (c) for items[i] = ⟨pid, κ, DT τ⟩ with the Q basis items[j] = ⟨τ.qref, KQ, DQ q⟩;
   the last conjunct is the remark of (c): is_fact(DT _) is false. *)
Definition T5_c (items : list Item) (i : nat) (k : Kind) (tr : TransOut) (j : nat)
    (q : QuoteOut) : Prop :=
  k = KT (tr_qref tr) /\
  j < i /\ nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\
  (tr_rev tr, tr_aoff tr, tr_len tr) = (q_rev q, q_aoff q, q_len q) /\
  tr_st tr = Unreviewed /\ tr_vu tr <= q_vu q /\ ~ is_fact (DT tr).

(* (d) Partition(τ.segs, τ.len); both ends of every segment satisfy BoundaryOK
   relative to the entry of q, the only entry of M with id q.ev (T1′(a)); every
   tgt is nonempty, valid and free of directional controls. *)
Definition T5_d (p : GateParams) (m : Manifest) (tr : TransOut) (q : QuoteOut) : Prop :=
  Partition (tr_segs tr) (tr_len tr) /\
  (exists e, In e (entries m) /\ eid e = q_ev q /\
    (forall e', In e' (entries m) -> eid e' = q_ev q -> e' = e) /\
    forall g, In g (tr_segs tr) ->
      BoundaryOK (gp_gbw p) e (q_off q + seg_off g) /\
      BoundaryOK (gp_gbw p) e (q_off q + (seg_off g + seg_len g))) /\
  (forall g, In g (tr_segs tr) ->
    seg_tgt g <> [] /\ valid (seg_tgt g) /\ ~ bidi_ctrl (seg_tgt g)).

(* (e) Observable provenance, then the provenance of every field of τ (PROOF_PLAN
   §3): rev, aoff, len from q; tlang, segs, rid, prov, mver, gl from r; pid and
   qref from the skeleton; st and vu also from Π, c and t (leases for rqT and
   rqD, q.vu). *)
Definition T5_e (p : GateParams) (env : Env) (u : RawUnit) (i : nat) (id : PropId)
    (tr : TransOut) (q : QuoteOut) : Prop :=
  exists b tp r,
    key_count fst id (pay u) = 1 /\ In (id, b) (pay u) /\ gp_dec_tp p b = Some tp /\
    key_count rec_id (tp_proc tp) (env_o env) = 1 /\ In r (env_o env) /\
    rec_id r = tp_proc tp /\ tp_proc tp = tr_rid tr /\
    gp_parseT p (rec_resp r) = Some (tr_segs tr) /\
    (tr_prov tr, tr_mver tr, tr_gl tr, tr_tlang tr) =
      (rec_prov r, rec_mver r, rec_gl r, rec_tlang r) /\
    exists sk vT vD,
      gp_dec_sk p (sb u) = Some sk /\
      nth_error (sk_items sk) i = Some (ST id (tr_qref tr)) /\
      LeaseOK (env_policy env) (translation_req (env_c env) (q_rev q) (env_t env)) vT /\
      LeaseOK (env_policy env)
        (display_req (env_c env) (q_rev q) (rec_prov r) (env_t env)) vD /\
      tr = mkTrans id (tr_qref tr) (q_rev q) (q_aoff q) (q_len q) (rec_tlang r)
        (tr_segs tr) Unreviewed (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r)
        (Nat.min (Nat.min vT vD) (q_vu q)).

Definition T5_cde (p : GateParams) (env : Env) (u : RawUnit) (items : list Item) : Prop :=
  forall i id k tr, nth_error items i = Some (mkItem id k (DT tr)) ->
    exists j q, T5_c items i k tr j q /\ T5_d p (env_m env) tr q /\ T5_e p env u i id tr q.

(* Clause lemmas. Each takes only the AT conditions it needs, so a weakened AT
   makes exactly the corresponding lemma fail (reviews/w5/reproduce.sh). *)

Lemma T5_c_of_AT : forall items i j id qr k q r vT vD tr,
  k = KT qr -> AT1 items i j qr q -> AT8 id qr q r vT vD tr -> T5_c items i k tr j q.
Proof.
  intros items i j id qr k q r vT vD tr K A1 A8.
  unfold AT1 in A1. destruct A1 as (J & N). unfold AT8 in A8.
  rewrite A8. unfold T5_c. cbn [tr_qref tr_rev tr_aoff tr_len tr_st tr_vu].
  split; [exact K|]. split; [exact J|]. split; [exact N|]. split; [reflexivity|].
  split; [reflexivity|]. split; [apply Nat.le_min_r|].
  intros (q' & E). discriminate E.
Qed.

(* Consecutive segments of a chain: each right end is the stop or the left end of
   a segment of the list. *)
Lemma chain_ends : forall gs start stop, chainb gs start stop = true ->
  forall g, In g gs ->
    seg_off g + seg_len g = stop \/ exists h, In h gs /\ seg_off h = seg_off g + seg_len g.
Proof.
  induction gs as [|g gs IH]; intros start stop C x X; [contradiction|].
  cbn [chainb] in C. apply andb_prop in C. destruct C as (_ & C).
  apply andb_prop in C. destruct C as (_ & C).
  destruct X as [<-|X].
  - destruct gs as [|h hs].
    + left. apply Nat.eqb_eq. exact C.
    + right. exists h. split; [right; left; reflexivity|].
      cbn [chainb] in C. apply andb_prop in C. destruct C as (O & _).
      apply Nat.eqb_eq. exact O.
  - destruct (IH _ _ C x X) as [E|(h & H & E)]; [left; exact E|].
    right. exists h. split; [right; exact H|exact E].
Qed.

Lemma partition_ends : forall gs n, Partition gs n -> forall g, In g gs ->
  seg_off g + seg_len g = n \/ exists h, In h gs /\ seg_off h = seg_off g + seg_len g.
Proof.
  intros gs n P. apply L10_1 in P. unfold part in P.
  destruct gs as [|g0 gs0]; [discriminate P|]. exact (chain_ends _ 0 n P).
Qed.

(* Left ends from AT6; the right end of a segment is the left end of the next one
   or the right end of q, which T1′(e) gives. AT6 and T1′ name the same entry
   by T1′(a). *)
Lemma T5_d_of_AT : forall p env sk h ev off len e q src id qr r vT vD tr,
  In e (entries (env_m env)) -> T1_a (env_m env) (env_policy env) (env_t env) ev e ->
  T1_d p (env_m env) (env_policy env) (env_c env) (env_t env) sk h ev off len e q ->
  T1_e p (env_m env) off len e q ->
  AT6 p env q src tr -> AT8 id qr q r vT vD tr -> T5_d p (env_m env) tr q.
Proof.
  intros p env sk h ev off len e q src id qr r vT vD tr I Ta Td Te A6 A8.
  destruct Ta as (Ee & U & _). destruct Td as ((Ev & Eo & El) & _).
  destruct Te as ((_ & R) & _).
  unfold AT6 in A6. destruct A6 as (P & IS & ES & G).
  assert (L : tr_len tr = q_len q) by (rewrite A8; reflexivity).
  assert (S : src = e) by (apply U; [exact IS|congruence]).
  subst src. unfold T5_d. rewrite L.
  split; [exact P|]. split.
  - exists e. split; [exact I|]. split; [congruence|].
    split; [intros e' I' E'; apply U; [exact I'|congruence]|].
    intros g X. split; [exact (proj1 (G g X))|].
    destruct (partition_ends _ _ P g X) as [E|(h' & H' & E)].
    + rewrite E, Eo, El. exact R.
    + rewrite <- E. exact (proj1 (G h' H')).
  - intros g X. exact (proj2 (G g X)).
Qed.

Lemma T5_e_of_AT : forall p env u sk i id qr q b tp r vT vD tr,
  gp_dec_sk p (sb u) = Some sk -> nth_error (sk_items sk) i = Some (ST id qr) ->
  AT2 p (pay u) id b tp -> AT3 env tp r -> AT5 p r tr -> AT7 env q r vT vD ->
  AT8 id qr q r vT vD tr -> T5_e p env u i id tr q.
Proof.
  intros p env u sk i id qr q b tp r vT vD tr D S A2 A3 A5 A7 A8.
  destruct A2 as (C2 & I2 & T2). destruct A3 as (C3 & I3 & R3).
  destruct A7 as (_ & LT & _ & LD). unfold AT5 in A5. unfold AT8 in A8.
  assert (Q : tr_qref tr = qr) by (rewrite A8; reflexivity).
  exists b, tp, r.
  split; [exact C2|]. split; [exact I2|]. split; [exact T2|].
  split; [exact C3|]. split; [exact I3|]. split; [exact R3|].
  split; [rewrite A8; cbn; exact (eq_sym R3)|]. split; [exact A5|].
  split; [rewrite A8; reflexivity|].
  exists sk, vT, vD. rewrite Q.
  split; [exact D|]. split; [exact S|]. split; [exact LT|]. split; [exact LD|].
  exact A8.
Qed.

(* Alignment of (pid, kind) pairs in both directions. *)
Lemma aligned_index_back : forall items ss j s,
  map (fun x => (item_pid x, item_kind x)) items = map (fun s => (pid s, kind s)) ss ->
  nth_error ss j = Some s ->
  exists item, nth_error items j = Some item /\ item_pid item = pid s /\
    item_kind item = kind s.
Proof.
  intros items ss j s M N.
  assert (E := f_equal (fun l => nth_error l j) M). cbn beta in E.
  rewrite !nth_error_map, N in E. cbn [option_map] in E.
  destruct (nth_error items j) as [item|]; cbn [option_map] in E; [|discriminate E].
  injection E as P K. exists item. auto.
Qed.

Lemma aligned_pids : forall items ss,
  map (fun x => (item_pid x, item_kind x)) items = map (fun s => (pid s, kind s)) ss ->
  map item_pid items = map pid ss.
Proof.
  intros items ss M. assert (E := f_equal (map fst) M). rewrite !map_map in E. exact E.
Qed.

(* The premises of T5_f_list for an accepted output. *)
Lemma admissible_view_premises : forall p env u out h items,
  Admissible_a p env u out -> out = UnitOk h items ->
  NoDup (map item_pid items) /\ RefsEarlierQ items /\ DecPids items /\ TBases items.
Proof.
  intros p env u out h items ADM OUT.
  destruct (ADM h items OUT) as (sk & _ & AU & _ & AL & IT).
  destruct AU as (_ & _ & _ & _ & (ND & _ & _ & EQ)).
  split; [rewrite (aligned_pids _ _ AL); exact ND|]. split; [|split].
  - intros n p' qr d N.
    destruct (aligned_index items (sk_items sk) n _ AL N) as (s & S & SP & SK).
    destruct s as [id ev off len preq|id qr'|id tag body]; cbn in SP, SK; try discriminate SK.
    injection SK as E. subst qr'.
    destruct (EQ n id qr S) as (j & ev & off & len & preq & J & SJ).
    destruct (aligned_index_back items (sk_items sk) j _ AL SJ) as ([pj kj dj] & NJ & PJ & KJ).
    cbn in PJ, KJ. subst pj kj. exists j, dj. exact (conj J NJ).
  - intros i I. apply In_nth_error in I. destruct I as (n & N).
    destruct (aligned_index items (sk_items sk) n _ AL N) as (s & S & SP & _).
    destruct (IT n i s N S) as (QQ & TT & _). split.
    + intros q E. specialize (QQ q E).
      destruct s as [id ev off len preq| |]; cbn [AdmQ] in QQ; try contradiction.
      destruct QQ as (e & _ & _ & _ & _ & _ & _ & A7 & _).
      cbn in SP. rewrite <- SP. exact (proj1 A7).
    + intros tr E. specialize (TT tr E).
      destruct s as [|id qr|]; cbn [AdmT_a] in TT; try contradiction.
      destruct TT as (j & q & b & tp & r & src & vT & vD & _ & _ & _ & _ & _ & _ & _ & A8).
      cbn in SP. rewrite <- SP. unfold AT8 in A8. rewrite A8. reflexivity.
  - intros n id k tr N.
    destruct (aligned_index items (sk_items sk) n _ AL N) as (s & S & _ & SK).
    destruct (IT n _ s N S) as (_ & TT & _). specialize (TT tr eq_refl).
    destruct s as [|id' qr|]; cbn [AdmT_a] in TT; try contradiction.
    destruct TT as (j & q & b & tp & r & src & vT & vD & A1 & _ & _ & _ & _ & _ & _ & A8).
    destruct (T5_c_of_AT items n j id' qr k q r vT vD tr (eq_sym SK) A1 A8)
      as (K & J & NJ & _ & _ & L & _).
    split; [exact K|]. exists j, q. exact (conj J (conj NJ L)).
Qed.

(* T5 for every output accepted by the independent relation. *)
Theorem T5_admissible : forall p env u out h items,
  Admissible_a p env u out -> out = UnitOk h items ->
  T5_b p env u h items /\ T5_cde p env u items /\ T5_f h items.
Proof.
  intros p env u out h items ADM OUT.
  destruct (admissible_view_premises p env u out h items ADM OUT) as (N & R & D & T).
  split; [|split; [|exact (T5_f_list h items N R D T)]].
  - intros i id k d N' (q & ->). exists q. split; [reflexivity|].
    exact (T1_admissible p env u out h items i id k q ADM OUT N').
  - intros i id k tr N'.
    destruct (ADM h items OUT) as (sk & DEC & _ & _ & AL & IT).
    destruct (aligned_index items (sk_items sk) i _ AL N') as (s & S & SP & SK).
    destruct (IT i _ s N' S) as (_ & TT & _). specialize (TT tr eq_refl).
    destruct s as [|id' qr|]; cbn [AdmT_a] in TT; try contradiction.
    cbn in SP, SK. subst id'.
    destruct TT as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    exists j, q.
    split; [exact (T5_c_of_AT items i j id qr k q r vT vD tr (eq_sym SK) A1 A8)|].
    split; [|exact (T5_e_of_AT p env u sk i id qr q b tp r vT vD tr DEC S A2 A3 A5 A7 A8)].
    destruct A1 as (_ & NJ).
    destruct (T1_admissible p env u out h items j qr KQ q ADM OUT NJ)
      as (_ & sk' & ev & off & len & preq & _ & _ & e & I & Ta & _ & _ & Td & Te & _).
    exact (T5_d_of_AT p env sk' h ev off len e q src id qr r vT vD tr I Ta Td Te A6 A8).
Qed.
