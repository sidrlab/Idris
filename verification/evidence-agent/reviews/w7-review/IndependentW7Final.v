(* Independent final review of W7 (A1-r5 §13.5), candidate 2b549c3.
   Built on top of the candidate library in a temporary directory outside the
   repository; changes nothing in the candidate. Checks:
   1. the proved theorems NV_a_i_holds … NV_a_iv_holds imply a second
      transcription of §13.5 written here from the spec text: own NV-GB,
      NV-FR, NV-DEC, the object Idris.GateA.gate_a fully qualified, and for
      (iii) the strongest reading «for THE entry e of the quote» (every e′ of
      M.E with e′.id = q.ev), not only «for some e»;
   2. NV_sat in the stronger order ∃𝒫 ∀C ∃sig_ok, and the combined sentence of
      §13.5 «NV_sat with NV_a in the domain gives a concrete E0a input with a
      nonempty release»: one 𝒫 with ℓ_H ≥ 1, N_max ≥ 2, NV-GB, NV-FR, NV-DEC
      and all four conclusions;
   3. the statements mutated by the GateA mutants of reviews/w7/reproduce.sh
      are false, not only their proofs broken. gate_x is a copy of gate_a
      parameterized by preflight, the QS3 boundary test and page_claim; at the
      pristine arguments it is gate_a (reflexivity). At the mutant arguments:
      mutants 2–5 falsify the target conclusion for every 𝒫, Env and u;
      mutant 1 falsifies (i) at 𝒫₀. That gate_x at these arguments is the
      text mutant of the script is checked by IndependentW7FinalLink.v
      (reproduce-independent-final.sh). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import TextSpec ManifestSpec BoundarySpec ManifestRefl LookupRefl
  InputSpec InputRefl GateASound NonVacuitySpec NonVacuityA ExamplesW7.
(* The modules of GateA last, so that the copy below resolves every name as
   GateA does; gate_x_id checks it. *)
From Idris Require Import Types PolicyTypes W2Types ManifestAlg TextAlg
  BoundaryAlg PolicyAlg PageAlg SegAlg InputAlg PepAlg GateA.
Import ListNotations.

(* ---------- 1. Second transcription of §13.5 ---------- *)

(* Scalars: U+0628, U+0062, U+0031. *)
Example rv_scalars : 0x628 = 1576 /\ 0x62 = 98 /\ 0x31 = 49.
Proof. repeat split. Qed.

(* 𝒲 as in the spec text (SQ⟨pid, ev, off, len, preq⟩, ST⟨pid, qref⟩). *)
Example rv_W :
  NonVacuitySpec.sk1 = mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 None; ST (mkId 2) (mkId 1)] /\
  NonVacuitySpec.sk2 = mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 (Some (mkPageRequest (mkId 40) false));
                                      ST (mkId 2) (mkId 1)] /\
  NonVacuitySpec.sk3 = mkSk (mkId 1) [SQ (mkId 1) (mkId 3) 0 1 None] /\
  NonVacuitySpec.sk4 = mkSk (mkId 1) [SQ (mkId 1) (mkId 4) 0 2 (Some (mkPageRequest (mkId 40) false))] /\
  NonVacuitySpec.tp0 = mkTP (mkId 9) (mkId 2) /\
  NonVacuitySpec.gs0 = [mkSeg 0 1 [0x62]].
Proof. repeat split. Qed.

Definition rv_GB (p : GateParams) : Prop :=
  forall W : Text, W <> [] -> Idris.TextSpec.valid W ->
    (forall be, gp_gbw p W true be 0 = Some true) /\
    (forall bs, gp_gbw p W bs true (length W) = Some true).
Definition rv_FR (p : GateParams) : Prop := gp_gbw p [0x628] false true 0 = None.
Definition rv_DEC (p : GateParams) : Prop :=
  (exists b, gp_dec_sk p b = Some NonVacuitySpec.sk1) /\
  (exists b, gp_dec_sk p b = Some NonVacuitySpec.sk2) /\
  (exists b, gp_dec_sk p b = Some NonVacuitySpec.sk3) /\
  (exists b, gp_dec_sk p b = Some NonVacuitySpec.sk4) /\
  (exists b, gp_dec_tp p b = Some NonVacuitySpec.tp0) /\
  (exists b, gp_parseT p b = Some NonVacuitySpec.gs0).

Lemma rv_GB_to : forall p, rv_GB p -> NV_GB p.
Proof. intros p H. split; intros W x N V; apply (H W N V). Qed.
Lemma rv_FR_to : forall p, rv_FR p -> NV_FR p.
Proof. intros p H. exact H. Qed.
Lemma rv_DEC_to : forall p, rv_DEC p -> NV_DEC p.
Proof.
  intros p (A1 & A2 & A3 & A4 & B & C). split; [|split; assumption].
  intros x [<-|[<-|[<-|[<-|[]]]]]; assumption.
Qed.
Lemma rv_GB_of : forall p, NV_GB p -> rv_GB p.
Proof. intros p [A B] W N V. split; intros; [apply A | apply B]; assumption. Qed.
Lemma rv_DEC_of : forall p, NV_DEC p -> rv_DEC p.
Proof. intros p (A & B & C). repeat split; try assumption; apply A; cbn; tauto. Qed.

(* «gate_a contains DQ q»: released unit, some item with decision DQ q. *)
Definition rv_contains (U : Unit) (q : QuoteOut) : Prop :=
  exists h items it, U = UnitOk h items /\ In it items /\ item_dec it = DQ q.

(* ---------- 3a. gate_a parameterized by the mutated places ---------- *)
(* (Placed before part 1 conclusions: the strong (iii) uses dq_origin.) *)

Definition PF := GateParams -> Manifest -> Policy -> RequestContext -> Time -> Sk -> option Reason.
Definition BND := gbw_type -> Entry -> nat -> nat -> option Reason.
Definition PC := Manifest -> Policy -> Time -> RevId -> nat -> nat -> option PageRequest -> option PageSt.

Definition bnd0 : BND := fun g e off len =>
  boundary_failure (bstat g e off) (bstat g e (off + len)).

Definition admitQ_x (bnd : BND) (pc : PC) (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (id : PropId) (ev : EvId)
  (off len : nat) (preq : option PageRequest) : Decision :=
  match lookup ev m with
  | None => DW missing_entry
  | Some e =>
      if revEb pi (eid e) t then DW evidence_revoked
      else if (len =? 0) || (length (txt e) <? off + len) then DW bad_span
      else match bnd (gp_gbw p) e off len with
      | Some why => DW why
      | None =>
          if negb (opt_b (id_eqb (erev e)) (c_sel c)) then DW context_mismatch
          else let rq := release_req c (erev e) citation None t in
          match permission_reason (eval pi rq) with
          | Some why => DW why
          | None =>
              let start := base e + off in
              match pc m pi t (erev e) start len preq with
              | None => DW unverified_page
              | Some pg =>
                  let ids := quote_lease_anchors m pi t (erev e) start len preq in
                  DQ (mkQuote id (slice (txt e) off len) ev off len (erev e) (eobj e)
                    (orig e) start (gp_kid p m) (policy_id pi) pg (leaseQ pi rq (eid e) ids))
              end
          end
      end
  end.

Definition plan_item_x (bnd : BND) (pc : PC) (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (s : SItem) : PlannedItem :=
  match s with
  | SQ id ev off len preq => PlannedQ id (admitQ_x bnd pc p m pi c t id ev off len preq)
  | ST id qr => PlannedT id qr
  | SX id tag _ => PlannedX id tag
  end.

Definition gate_x (pf : PF) (bnd : BND) (pc : PC) (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  match gp_dec_sk p (sb u) with
  | None => UnitW malformed_unit
  | Some sk =>
      let m := env_m e in
      let pi := env_policy e in
      let c := env_c e in
      let t := env_t e in
      match pf p m pi c t sk with
      | Some why => UnitW why
      | None =>
          let planned := map (plan_item_x bnd pc p m pi c t) (sk_items sk) in
          let qs := flat_map qr_row planned in
          UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
            (map (release_item p e (pay u) qs) planned)
      end
  end.

Lemma gate_x_id : forall p e u, gate_x preflight bnd0 page_claim p e u = Idris.GateA.gate_a p e u.
Proof. reflexivity. Qed.

(* Every released DQ q comes from an SQ slot: preflight passed, QS1 found e,
   QS3 passed, QS6 gave q.page, and q.aoff = e.base + q.off. *)
Lemma dq_origin : forall pf bnd pc p E u h items it q,
  gate_x pf bnd pc p E u = UnitOk h items -> In it items -> item_dec it = DQ q ->
  exists sk e preq,
    pf p (env_m E) (env_policy E) (env_c E) (env_t E) sk = None /\
    lookup (q_ev q) (env_m E) = Some e /\
    bnd (gp_gbw p) e (q_off q) (q_len q) = None /\
    pc (env_m E) (env_policy E) (env_t E) (erev e) (base e + q_off q) (q_len q) preq
      = Some (q_page q) /\
    q_aoff q = base e + q_off q.
Proof.
  intros pf bnd pc p E u h items it q G I D.
  unfold gate_x in G. cbv zeta in G.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|discriminate].
  destruct (pf p (env_m E) (env_policy E) (env_c E) (env_t E) sk) eqn:F; [discriminate|].
  injection G as _ G. subst items.
  apply in_map_iff in I as [s [Rs Is]].
  apply in_map_iff in Is as [si [Ps _]].
  subst it s. exists sk.
  destruct si as [id ev off len preq | id qr | id tag body].
  - change (admitQ_x bnd pc p (env_m E) (env_policy E) (env_c E) (env_t E) id ev off len preq
              = DQ q) in D.
    unfold admitQ_x in D. cbv zeta in D.
    destruct (lookup ev (env_m E)) as [e|] eqn:L; [|discriminate].
    destruct (revEb (env_policy E) (eid e) (env_t E)); [discriminate|].
    destruct ((len =? 0) || (length (txt e) <? off + len)); [discriminate|].
    destruct (bnd (gp_gbw p) e off len) eqn:B; [discriminate|].
    destruct (negb (opt_b (id_eqb (erev e)) (c_sel (env_c E)))); [discriminate|].
    destruct (permission_reason (eval (env_policy E)
      (release_req (env_c E) (erev e) citation None (env_t E)))); [discriminate|].
    destruct (pc (env_m E) (env_policy E) (env_t E) (erev e) (base e + off) len preq)
      as [pg|] eqn:P; [|discriminate].
    injection D as <-. exists e, preq. cbn. repeat split; assumption.
  - exfalso. exact (admitT_no_Q _ _ _ _ _ _ _ D).
  - discriminate D.
Qed.

(* Under the pristine preflight the manifest of a released unit has K1, so
   «the entry of the quote» is unique and equal to the QS1 lookup. *)
Lemma released_entry_unique : forall bnd pc p E u h items it q e,
  gate_x preflight bnd pc p E u = UnitOk h items -> In it items -> item_dec it = DQ q ->
  lookup (q_ev q) (env_m E) = Some e ->
  forall e', In e' (entries (env_m E)) -> eid e' = q_ev q -> e' = e.
Proof.
  intros bnd pc p E u h items it q e G I D L e' I' E'.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e0 & preq & F & _).
  unfold preflight in F.
  destruct (wf_K (gp_scheme p) (gp_gbw p) (env_m E)) eqn:K; [|discriminate].
  apply L3_5 in K. destruct K as [K1 _].
  apply (proj1 (L10_3 (env_m E) (q_ev q) e K1)) in L as (_ & _ & U).
  exact (U e' I' E').
Qed.

(* ---------- 1 (cont.). The theorems imply the second transcription ---------- *)

Theorem rv_NV_a_i : forall p : GateParams,
  1 <= hash_bytes (gp_scheme p) -> 2 <= gp_nmax p -> rv_GB p -> rv_DEC p ->
  exists (E : Env) (u : RawUnit) (h : Header) (q : QuoteOut) (tau : TransOut),
    Idris.GateA.gate_a p E u =
      UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
    tr_st tau = Unreviewed.
Proof.
  intros p Hs Hn GB DEC.
  exact (NV_a_i_holds p Hs (rv_GB_to p GB) (rv_DEC_to p DEC) Hn).
Qed.

Lemma rv_contains_of : forall U q, HasQuote U q -> rv_contains U q.
Proof. intros U q (h & items & G & it & I & D). exists h, items, it. auto. Qed.

Theorem rv_NV_a_ii : forall p : GateParams,
  1 <= hash_bytes (gp_scheme p) -> 2 <= gp_nmax p -> rv_GB p -> rv_DEC p ->
  exists (E : Env) (u : RawUnit) (q : QuoteOut) f g ids,
    rv_contains (Idris.GateA.gate_a p E u) q /\ q_page q = Verified f [g] ids.
Proof.
  intros p Hs Hn GB DEC.
  destruct (NV_a_ii_holds p Hs (rv_GB_to p GB) (rv_DEC_to p DEC) Hn)
    as (E & u & q & f & g & ids & H & Pg).
  exists E, u, q, f, g, ids. split; [apply rv_contains_of; exact H | exact Pg].
Qed.

(* (iii), strongest reading: the entry exists, and EVERY e′ ∈ M.E with
   e′.id = q.ev satisfies both conditions. *)
Theorem rv_NV_a_iii : forall p : GateParams,
  1 <= hash_bytes (gp_scheme p) -> 2 <= gp_nmax p -> rv_GB p -> rv_DEC p -> rv_FR p ->
  exists (E : Env) (u : RawUnit) (q : QuoteOut),
    rv_contains (Idris.GateA.gate_a p E u) q /\ q_aoff q <> q_off q /\
    (exists e, In e (entries (env_m E)) /\ eid e = q_ev q) /\
    forall e, In e (entries (env_m E)) -> eid e = q_ev q ->
      gp_gbw p (Idris.ManifestSpec.win e) (Idris.ManifestSpec.sotb e)
        (Idris.ManifestSpec.eotb e) (length (cl e) + q_off q) = None /\
      In (base e + q_off q) (att e).
Proof.
  intros p Hs Hn GB DEC FR.
  destruct (NV_a_iii_holds p Hs (rv_GB_to p GB) (rv_DEC_to p DEC) Hn (rv_FR_to p FR))
    as (E & u & q & H & Ne & e & Ie & Ee & O & A).
  apply rv_contains_of in H.
  exists E, u, q. split; [exact H|]. split; [exact Ne|]. split; [exists e; auto|].
  destruct H as (h & items & it & G & I & D).
  rewrite <- gate_x_id in G.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e0 & preq & _ & L & _).
  pose proof (released_entry_unique _ _ _ _ _ _ _ _ _ _ G I D L) as U.
  intros e' I' E'. rewrite (U e' I' E'). rewrite <- (U e Ie Ee). split; assumption.
Qed.

Theorem rv_NV_a_iv : forall p : GateParams,
  1 <= hash_bytes (gp_scheme p) -> 2 <= gp_nmax p -> rv_GB p -> rv_DEC p ->
  exists (E : Env) (u : RawUnit) (q : QuoteOut) f g1 g2 ids,
    rv_contains (Idris.GateA.gate_a p E u) q /\ q_page q = Verified f [g1; g2] ids /\ g1 <> g2.
Proof.
  intros p Hs Hn GB DEC.
  destruct (NV_a_iv_holds p Hs (rv_GB_to p GB) (rv_DEC_to p DEC) Hn)
    as (E & u & q & f & g1 & g2 & ids & H & Pg & Ne).
  exists E, u, q, f, g1, g2, ids. split; [apply rv_contains_of; exact H | auto].
Qed.

(* ---------- 2. NV_sat, stronger order, and the combined sentence ---------- *)

Theorem rv_NV_sat_strong : exists p : GateParams,
  rv_GB p /\ rv_FR p /\ rv_DEC p /\
  forall C : Type, exists sig_ok : KeyId -> C -> Bytes -> bool,
    exists k, forall c : C, exists s, sig_ok k c s = true.
Proof.
  exists P0. split; [exact (rv_GB_of P0 P0_NV_GB)|].
  split; [exact P0_NV_FR|]. split; [exact (rv_DEC_of P0 P0_NV_DEC)|].
  intro C. exists (@sig_ok0 C). exact (sig_ok0_NV_SIG C).
Qed.

Theorem rv_nonempty_release : exists p : GateParams,
  1 <= hash_bytes (gp_scheme p) /\ 2 <= gp_nmax p /\ rv_GB p /\ rv_FR p /\ rv_DEC p /\
  (exists E u h q tau,
     Idris.GateA.gate_a p E u =
       UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
     tr_st tau = Unreviewed) /\
  (exists E u q f g ids, rv_contains (Idris.GateA.gate_a p E u) q /\
     q_page q = Verified f [g] ids) /\
  (exists E u q, rv_contains (Idris.GateA.gate_a p E u) q /\ q_aoff q <> q_off q /\
     exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\
       gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
       In (base e + q_off q) (att e)) /\
  (exists E u q f g1 g2 ids, rv_contains (Idris.GateA.gate_a p E u) q /\
     q_page q = Verified f [g1; g2] ids /\ g1 <> g2).
Proof.
  destruct P0_domain as [Hs Hn].
  pose proof (rv_GB_of P0 P0_NV_GB) as GB. pose proof (rv_DEC_of P0 P0_NV_DEC) as DEC.
  exists P0. do 5 (split; [assumption || exact P0_NV_FR|]).
  split; [exact (rv_NV_a_i P0 Hs Hn GB DEC)|].
  split; [exact (rv_NV_a_ii P0 Hs Hn GB DEC)|].
  split; [|exact (rv_NV_a_iv P0 Hs Hn GB DEC)].
  destruct (rv_NV_a_iii P0 Hs Hn GB DEC P0_NV_FR) as (E & u & q & H & Ne & (e & Ie & Ee) & All).
  exists E, u, q. split; [exact H|]. split; [exact Ne|].
  exists e. split; [exact Ie|]. split; [exact Ee|]. exact (All e Ie Ee).
Qed.

(* ---------- 3b. The mutated statements are false ---------- *)

(* Mutant 1: N_max shifted by one in preflight. *)
Definition pf1 : PF := fun p m pi c t sk =>
  if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot
  else if negb (wf_policy (gp_scheme p) pi) then Some invalid_policy
  else if negb (fresh pi t) then Some stale_policy
  else if negb (wf_c (gp_scheme p) c) then Some invalid_context
  else if negb (wf_unit (gp_scheme p) (pred (gp_nmax p)) sk) then Some invalid_unit
  else None.
(* Mutant 2: QS3 by the oracle only, att ignored. *)
Definition oracle_st (g : gbw_type) (e : Entry) (i : nat) : BoundarySpec.BoundaryStatus :=
  match BoundarySpec.boundary_oracle g e i with
  | Some true => BoundarySpec.BYes | Some false => BoundarySpec.BNo | None => BoundarySpec.BUnk
  end.
Definition bnd2 : BND := fun g e off len =>
  boundary_failure (oracle_st g e off) (oracle_st g e (off + len)).
(* Mutant 3: preflight rejects a snapshot with a nonempty att. *)
Definition pf3 : PF := fun p m pi c t sk =>
  if negb (wf_K (gp_scheme p) (gp_gbw p) m &&
           forallb (fun e => match att e with [] => true | _ => false end) (entries m))
  then Some invalid_snapshot
  else if negb (wf_policy (gp_scheme p) pi) then Some invalid_policy
  else if negb (fresh pi t) then Some stale_policy
  else if negb (wf_c (gp_scheme p) c) then Some invalid_context
  else if negb (wf_unit (gp_scheme p) (gp_nmax p) sk) then Some invalid_unit
  else None.
(* Mutant 4: page_claim keeps only the first page. *)
Definition pc4 : PC := fun m pi t rv start len preq =>
  match preq with
  | None => Some NoClaim
  | Some p =>
      let f := requested_fac p in
      match cover m pi t rv f start len with
      | Some (ps, ids) => Some (Verified f (firstn 1 ps) ids)
      | None => if fallback p then Some (TextOnly f) else None
      end
  end.
(* Mutant 5: page_claim ignores the page request. *)
Definition pc5 : PC := fun m pi t rv start len preq =>
  let preq := @None PageRequest in
  match preq with
  | None => Some NoClaim
  | Some p =>
      let f := requested_fac p in
      match cover m pi t rv f start len with
      | Some (ps, ids) => Some (Verified f ps ids)
      | None => if fallback p then Some (TextOnly f) else None
      end
  end.

Definition G1 := gate_x pf1 bnd0 page_claim.
Definition G2 := gate_x preflight bnd2 page_claim.
Definition G3 := gate_x pf3 bnd0 page_claim.
Definition G4 := gate_x preflight bnd0 pc4.
Definition G5 := gate_x preflight bnd0 pc5.

Definition dom (p : GateParams) : Prop :=
  1 <= hash_bytes (gp_scheme p) /\ 2 <= gp_nmax p /\ rv_GB p /\ rv_DEC p.
Lemma P0_dom : dom P0.
Proof.
  destruct P0_domain as [Hs Hn].
  exact (conj Hs (conj Hn (conj (rv_GB_of P0 P0_NV_GB) (rv_DEC_of P0 P0_NV_DEC)))).
Qed.

(* Mutant 1: G1 at p is gate_a at N_max := pred N_max; at 𝒫₀ that is 1. *)
Lemma G1_pred : forall p e u, G1 p e u = gate_a (with_nmax p (pred (gp_nmax p))) e u.
Proof. reflexivity. Qed.
Theorem mutant1_statement_false : ~ (forall p, dom p -> exists E u h q tau,
  G1 p E u = UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
  tr_st tau = Unreviewed).
Proof.
  intro H. destruct (H P0 P0_dom) as (E & u & h & q & tau & G & _).
  rewrite G1_pred in G. apply gate_items_le_nmax in G. cbn in G. lia.
Qed.

Lemma oracle_st_yes : forall g e i, oracle_st g e i = BoundarySpec.BYes ->
  BoundarySpec.boundary_oracle g e i = Some true.
Proof.
  intros g e i. unfold oracle_st.
  destruct (BoundarySpec.boundary_oracle g e i) as [[|]|]; congruence.
Qed.
Lemma boundary_failure_none : forall l r, boundary_failure l r = None ->
  l = BoundarySpec.BYes /\ r = BoundarySpec.BYes.
Proof. intros [| |] [| |]; cbn; try discriminate; auto. Qed.

(* Mutant 2: every released quote has its start boundary decided Some true by
   the oracle, so «gbw(…, |e.cl| + q.off) = None» fails for the entry of the
   quote, for every 𝒫, Env and u. *)
Theorem mutant2_iii_false : forall p E u q,
  rv_contains (G2 p E u) q ->
  forall e, In e (entries (env_m E)) -> eid e = q_ev q ->
    gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) <> None.
Proof.
  intros p E u q (h & items & it & G & I & D) e' I' E'.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e & preq & _ & L & B & _).
  rewrite (released_entry_unique _ _ _ _ _ _ _ _ _ _ G I D L e' I' E').
  apply boundary_failure_none in B as [B _]. apply oracle_st_yes in B.
  unfold BoundarySpec.boundary_oracle in B. rewrite B. discriminate.
Qed.
Theorem mutant2_statement_false : ~ (forall p, dom p -> rv_FR p -> exists E u q,
  rv_contains (G2 p E u) q /\ q_aoff q <> q_off q /\
  exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\
    gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
    In (base e + q_off q) (att e)).
Proof.
  intro H. destruct (H P0 P0_dom P0_NV_FR) as (E & u & q & C & _ & e & I & Ee & O & _).
  exact (mutant2_iii_false P0 E u q C e I Ee O).
Qed.

(* Mutant 3: a released unit has att = [] for every entry. *)
Theorem mutant3_iii_false : forall p E u q,
  rv_contains (G3 p E u) q ->
  forall e, In e (entries (env_m E)) -> ~ In (base e + q_off q) (att e).
Proof.
  intros p E u q (h & items & it & G & I & D) e Ie A.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e0 & preq & F & _).
  unfold pf3 in F.
  destruct (wf_K (gp_scheme p) (gp_gbw p) (env_m E) &&
            forallb (fun e => match att e with [] => true | _ => false end) (entries (env_m E)))
    eqn:K; [|discriminate].
  apply andb_true_iff in K as [_ K]. rewrite forallb_forall in K.
  specialize (K e Ie). destruct (att e); [destruct A | discriminate].
Qed.
Theorem mutant3_statement_false : ~ (forall p, dom p -> rv_FR p -> exists E u q,
  rv_contains (G3 p E u) q /\ q_aoff q <> q_off q /\
  exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\
    gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
    In (base e + q_off q) (att e)).
Proof.
  intro H. destruct (H P0 P0_dom P0_NV_FR) as (E & u & q & C & _ & e & I & _ & _ & A).
  exact (mutant3_iii_false P0 E u q C e I A).
Qed.

(* Mutant 4: at most one page in every released quote. *)
Theorem mutant4_iv_false : forall p E u q f g1 g2 ids,
  rv_contains (G4 p E u) q -> q_page q <> Verified f [g1; g2] ids.
Proof.
  intros p E u q f g1 g2 ids (h & items & it & G & I & D) Pg.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e & preq & _ & _ & _ & P & _).
  rewrite Pg in P. unfold pc4 in P. cbv zeta in P.
  destruct preq as [r|]; [|discriminate].
  destruct (cover (env_m E) (env_policy E) (env_t E) (erev e) (requested_fac r)
              (base e + q_off q) (q_len q)) as [[ps ids']|].
  - destruct ps as [|x ps]; cbn in P; inversion P.
  - destruct (fallback r); discriminate.
Qed.
Theorem mutant4_statement_false : ~ (forall p, dom p -> exists E u q f g1 g2 ids,
  rv_contains (G4 p E u) q /\ q_page q = Verified f [g1; g2] ids /\ g1 <> g2).
Proof.
  intro H. destruct (H P0 P0_dom) as (E & u & q & f & g1 & g2 & ids & C & Pg & _).
  exact (mutant4_iv_false P0 E u q f g1 g2 ids C Pg).
Qed.

(* Mutant 5: every released quote has NoClaim. *)
Theorem mutant5_ii_false : forall p E u q f g ids,
  rv_contains (G5 p E u) q -> q_page q <> Verified f [g] ids.
Proof.
  intros p E u q f g ids (h & items & it & G & I & D) Pg.
  destruct (dq_origin _ _ _ _ _ _ _ _ _ _ G I D) as (sk & e & preq & _ & _ & _ & P & _).
  rewrite Pg in P. discriminate P.
Qed.
Theorem mutant5_statement_false : ~ (forall p, dom p -> exists E u q f g ids,
  rv_contains (G5 p E u) q /\ q_page q = Verified f [g] ids).
Proof.
  intro H. destruct (H P0 P0_dom) as (E & u & q & f & g & ids & C & Pg).
  exact (mutant5_ii_false P0 E u q f g ids C Pg).
Qed.

(* ---------- Audit ---------- *)
Print Assumptions rv_W.
Print Assumptions gate_x_id.
Print Assumptions dq_origin.
Print Assumptions released_entry_unique.
Print Assumptions rv_NV_a_i.
Print Assumptions rv_NV_a_ii.
Print Assumptions rv_NV_a_iii.
Print Assumptions rv_NV_a_iv.
Print Assumptions rv_NV_sat_strong.
Print Assumptions rv_nonempty_release.
Print Assumptions mutant1_statement_false.
Print Assumptions mutant2_statement_false.
Print Assumptions mutant3_statement_false.
Print Assumptions mutant4_statement_false.
Print Assumptions mutant5_statement_false.
