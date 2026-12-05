(* Independent final review of W6 (A1-r5 §12.1, §13.1(f), §13.3(b), §13.4, §13.6).
   Review-only, synthetic. Built on top of the candidate modules at
   cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655; no candidate source is changed.

   Part 1 restates Lemma 13.4.1, T7, T7-view, STAB_a, the third clause of
   T1′(f) and T5(b) from the frozen text in the reviewer's own words (hi as a
   plain triple, the pid of a block by cases, the header field by field,
   items[i] through nth_error) and derives each restatement from the candidate
   theorems: the candidate statements are at least as strong as this reading.

   Part 2 goes beyond the mutants required by the stage brief. Each mutated
   statement is refuted on the W2 fixtures:
   - the quantifier over H (A1R-15): a gate that withholds Q when H is not
     empty is refuted by T7, while T7 with one fixed H admits it;
   - a unit-level check that reads the payload (Decision 7.2);
   - the deadline of T without q.vu, min(vT, vD);
   - the deadline of Q without the lease of the citation request. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types PolicySpec PolicyAlg ManifestSpec
  InputSpec InputAlg PepAlg GateA ExamplesA ViewSpec HiQSpec TheoremsT7 StabA
  T1Admissible TheoremsW6 ExamplesW6.
Import ListNotations.

(* ---------- Part 1: restatements from the frozen text ---------- *)

(* §12.1 with hi as a triple ⟨pid, κ, Option Decision⟩. *)
Definition rv_hi (i : Item) : PropId * Kind * option Decision :=
  (item_pid i, item_kind i,
   match item_kind i with KT _ => None | KQ | KX _ => Some (item_dec i) end).
Inductive rv_HiUnit :=
| rv_HW (w : Reason)
| rv_HOk (h : Header) (l : list (PropId * Kind * option Decision)).
Definition rv_hiQ (U : Unit) : rv_HiUnit :=
  match U with
  | UnitW w => rv_HW w
  | UnitOk h items => rv_HOk h (map rv_hi items)
  end.

Lemma rv_hi_item : forall i1 i2, hi_item i1 = hi_item i2 -> rv_hi i1 = rv_hi i2.
Proof.
  intros [p1 k1 d1] [p2 k2 d2] E.
  destruct k1, k2; cbn in E; inversion E; subst; reflexivity.
Qed.

Lemma rv_map_hi : forall l1 l2, map hi_item l1 = map hi_item l2 -> map rv_hi l1 = map rv_hi l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] E; try discriminate E; [reflexivity|].
  cbn [map] in E |- *. injection E as E1 E2.
  f_equal; [apply rv_hi_item; exact E1|apply IH; exact E2].
Qed.

(* T7: for all 𝒫, M, Π, c, t, H₁, H₂, O₁, O₂, u₁, u₂. *)
Theorem rv_T7 : forall p M Pi c t H1 H2 O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  rv_hiQ (gate_a p (mkEnv M Pi H1 O1 c t) u1) = rv_hiQ (gate_a p (mkEnv M Pi H2 O2 c t) u2).
Proof.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  pose proof (T7 p M Pi c t H1 H2 O1 O2 u1 u2 D) as E.
  destruct (gate_a p (mkEnv M Pi H1 O1 c t) u1) as [h1 l1|w1];
    destruct (gate_a p (mkEnv M Pi H2 O2 c t) u2) as [h2 l2|w2];
    cbn [hiQ rv_hiQ] in E |- *; try discriminate E.
  - injection E as <- E. f_equal. apply rv_map_hi. exact E.
  - injection E as <-. reflexivity.
Qed.

(* Lemma 13.4.1: items[i].d = admitQ(M, Π, c, t, sk.items[i]) for SQ. *)
Theorem rv_L13_4_1 : forall p M Pi H O c t u h items sk i s,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  gp_dec_sk p (sb u) = Some sk ->
  nth_error (sk_items sk) i = Some s ->
  match s with
  | SQ id ev off len preq =>
      option_map item_dec (nth_error items i) = Some (admitQ p M Pi c t id ev off len preq)
  | _ => True
  end.
Proof.
  intros p M Pi H O c t u h items sk i [id ev off len preq|id qr|id tag body] G D S; trivial.
  destruct (L13_4_1 p M Pi H O c t u h items sk i id ev off len preq G D S) as (it & N & E).
  rewrite N. cbn. now rewrite E.
Qed.

(* T7-view: the heads of the groups as blocks, and the shape with the pid of a
   block read off each constructor. *)
Definition rv_pid (b : Block) : option PropId :=
  match b with
  | QB x => Some (qb_pid x)
  | TB x => Some (tb_pid x)
  | WB p _ _ => p
  | XB p _ => Some p
  end.
Fixpoint rv_shape (G : list Group) : list (option PropId * list (option PropId)) :=
  match G with
  | [] => []
  | g :: rest => (rv_pid (head g), map rv_pid (tail g)) :: rv_shape rest
  end.

Lemma rv_shape_eq : forall V, rv_shape (snd V) = HiQSpec.shape V.
Proof.
  intros [o G]. unfold HiQSpec.shape. cbn [snd].
  induction G as [|g G IH]; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Theorem rv_T7_view : forall p M Pi c t H1 H2 O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  map head (snd (view (gate_a p (mkEnv M Pi H1 O1 c t) u1))) =
    map head (snd (view (gate_a p (mkEnv M Pi H2 O2 c t) u2))) /\
  rv_shape (snd (view (gate_a p (mkEnv M Pi H1 O1 c t) u1))) =
    rv_shape (snd (view (gate_a p (mkEnv M Pi H2 O2 c t) u2))).
Proof.
  intros p M Pi c t H1 H2 O1 O2 u1 u2 D.
  destruct (T7_view p M Pi c t H1 H2 O1 O2 u1 u2 D) as [Hd Sh].
  split; [exact Hd|]. rewrite !rv_shape_eq. exact Sh.
Qed.

(* STAB_a: h′ agrees with h in uid, kid, ppid and c and has the time t′. *)
Theorem rv_STAB_a : forall p M Pi H O c t u h items i d vu,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  option_map item_dec (nth_error items i) = Some d ->
  ((exists q, d = DQ q /\ q_vu q = vu) \/ (exists tr, d = DT tr /\ tr_vu tr = vu)) ->
  forall t', t <= t' -> t' < vu ->
  exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
    h_uid h' = h_uid h /\ h_kid h' = h_kid h /\ h_ppid h' = h_ppid h /\
    h_c h' = h_c h /\ h_t h' = t' /\
    nth_error items' i = nth_error items i.
Proof.
  intros p M Pi H O c t u h items i d vu G N D t' T1 T2.
  destruct (nth_error items i) as [it|] eqn:Ni; [|discriminate N].
  injection N as N.
  assert (D' : (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
               (exists tr, item_dec it = DT tr /\ vu = tr_vu tr)).
  { rewrite N. destruct D as [(q & -> & V)|(tr & -> & V)];
      [left; exists q|right; exists tr]; split; auto. }
  destruct (STAB_a p M Pi H O c t u h items i it vu G Ni D' t' (conj T1 T2))
    as (h' & items' & G' & -> & E).
  exists (mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t'), items'.
  rewrite E. repeat split; assumption.
Qed.

(* T1′(f), third clause, for the witness entry e of (a)–(g): Fresh and Permitted
   at every t′ ∈ [t, q.vu), and the decision of Q at t′ is DQ q again. *)
Theorem rv_T1_f_third : forall p M Pi H O c t u h items i id k q,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k (DQ q)) ->
  exists sk ev off len preq e,
    gp_dec_sk p (sb u) = Some sk /\
    nth_error (sk_items sk) i = Some (SQ id ev off len preq) /\
    In e (entries M) /\ eid e = ev /\ q_rev q = erev e /\
    forall t', t <= t' -> t' < q_vu q ->
      Fresh Pi t' /\
      Permitted Pi (mkReq (c_subj c) (erev e) citation (c_ter c) (c_pur c) None t') /\
      exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
        nth_error items' i = Some (mkItem id k (DQ q)).
Proof.
  intros p M Pi H O c t u h items i id k q G N.
  destruct (T1'_full p (mkEnv M Pi H O c t) u h items i id k q G N)
    as (_ & sk & ev & off & len & preq & D & S & e & I & A & _ & _ & Dd & _ & _ & F & _).
  exists sk, ev, off, len, preq, e.
  destruct A as (Ae & _ & _). destruct Dd as (_ & (R & _ & _) & _).
  split; [exact D|]. split; [exact S|]. split; [exact I|]. split; [exact Ae|].
  split; [exact R|].
  intros t' T1 T2. destruct (F t' (conj T1 T2)) as (Fr & Pm & h' & items' & G' & _ & E).
  split; [exact Fr|]. split; [exact Pm|]. exists h', items'. split; [exact G'|].
  rewrite E. exact N.
Qed.

(* T5(b): is_fact(items[i].d) ⇒ items[i].d = DQ q and the third clause holds. *)
Theorem rv_T5_b : forall p M Pi H O c t u h items i id k d,
  gate_a p (mkEnv M Pi H O c t) u = UnitOk h items ->
  nth_error items i = Some (mkItem id k d) -> is_fact d ->
  exists q, d = DQ q /\ k = KQ /\
    forall t', t <= t' -> t' < q_vu q ->
      Fresh Pi t' /\
      exists h' items', gate_a p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
        nth_error items' i = Some (mkItem id k (DQ q)).
Proof.
  intros p M Pi H O c t u h items i id k d G N F.
  destruct (T5_b_full_gate p (mkEnv M Pi H O c t) u h items G i id k d N F)
    as (q & -> & K & _).
  exists q. split; [reflexivity|]. split; [exact K|].
  intros t' T1 T2.
  destruct (rv_T1_f_third p M Pi H O c t u h items i id k q G N)
    as (sk & ev & off & len & preq & e & _ & _ & _ & _ & _ & X).
  destruct (X t' T1 T2) as (Fr & _ & R). exact (conj Fr R).
Qed.

(* ---------- Part 2: further mutants ---------- *)

(* (a) Q is withheld when the history H is not empty (A1R-15). *)
Definition release_withholdH (p : GateParams) (e : Env) (payload : Payload)
    (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ (match env_h e with [] => d | _ => DW permission_denied end)
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Example rv_mutant_withhold_by_history_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (gate_rel release_withholdH p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (gate_rel release_withholdH p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. pose proof (S p0 manifest current ctx 10 [old_policy] [] [record0] [record0]
    u0 u0 eq_refl) as E.
  vm_compute in E. discriminate E.
Qed.

Theorem rv_T7_fixed_H_admits_withhold_by_history : forall p M Pi c t H O1 O2 u1 u2,
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ (gate_rel release_withholdH p (mkEnv M Pi H O1 c t) u1) =
  hiQ (gate_rel release_withholdH p (mkEnv M Pi H O2 c t) u2).
Proof.
  intros p M Pi c t H O1 O2 u1 u2 D.
  unfold gate_rel. rewrite D. cbn [env_m env_policy env_c env_t].
  destruct (gp_dec_sk p (sb u2)) as [sk|]; [|reflexivity].
  destruct (preflight p M Pi c t sk) as [w|]; [reflexivity|].
  unfold hiQ. f_equal. rewrite !map_map. apply map_ext.
  intros [id ev off len preq|id qr|id tag body]; reflexivity.
Qed.

(* (b) A unit-level check that reads the payload: UnitW invalid_unit when the
   payload is not empty (Decision 7.2: G2–G6 read only M, Π, c, t, sk). *)
Definition gate_unit_pay (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  match pay u with
  | [] => gate_a p e u
  | _ => match gate_a p e u with UnitOk _ _ => UnitW invalid_unit | U => U end
  end.

Example rv_mutant_unit_reads_payload_refuted :
  ~ (forall p M Pi c t H1 H2 O1 O2 u1 u2,
       gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
       hiQ (gate_unit_pay p (mkEnv M Pi H1 O1 c t) u1) =
       hiQ (gate_unit_pay p (mkEnv M Pi H2 O2 c t) u2)).
Proof.
  intro S. pose proof (S p0 manifest current ctx 10 [old_policy] [old_policy] [record0]
    [record0] u0 u_empty eq_refl) as E.
  vm_compute in E. discriminate E.
Qed.

(* (c) The deadline of T without q.vu: min(vT, vD). The entry is revoked at 12,
   so q.vu = 12 < 14 = min(vT, vD); at t′ = 12 the Q basis is withheld and the
   T is missing_basis. The candidate gate gives τ.vu = 12 (TS9, T5(c)). *)
Definition rve12 := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [(eid entry, 12)] [] [].
Definition vu_no_quote (vT vD vq : Time) := Nat.min vT vD.

Example rv_no_quote_outputs :
  gate_a p0 (mkEnv manifest rve12 [old_policy] [record0] ctx 10) u0 =
    result_at 10 (DQ (quote0 verified0 12)) (DT (trans0 test_provider 12)) /\
  gate_rel (release_vu vu_no_quote) p0 (mkEnv manifest rve12 [old_policy] [record0] ctx 10) u0 =
    result_at 10 (DQ (quote0 verified0 12)) (DT (trans0 test_provider 14)) /\
  gate_rel (release_vu vu_no_quote) p0 (mkEnv manifest rve12 [old_policy] [record0] ctx 12) u0 =
    result_at 12 (DW evidence_revoked) (DW missing_basis).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example rv_mutant_trans_lease_without_quote_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_rel (release_vu vu_no_quote) p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' < vu ->
         exists h' items',
           gate_rel (release_vu vu_no_quote) p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest rve12 [old_policy] [record0] ctx 10 u0 _ _ 1 _ 14
    (proj1 (proj2 rv_no_quote_outputs)) eq_refl
    (or_intror (ex_intro _ _ (conj eq_refl eq_refl))) 12 ltac:(lia)) as (h' & items' & G & _ & N).
  rewrite (proj2 (proj2 rv_no_quote_outputs)) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

(* (d) The deadline of Q without the lease of the citation request: the cap is
   iss + ttl = 38, while the citation rule ends at 28. *)
Definition lq_no_lease (t : Time) (pi : Policy) (rq : Req) (ev : EvId) (ids : list AnchorId) :=
  future_min t (iss pi + ttl pi) (chgk_times pi ev ids).

Example rv_no_lease_outputs :
  gate_lq lq_no_lease p0 (mkEnv manifest current [old_policy] [record0] ctx 10) u0 =
    result_at 10 (DQ (quote0 verified0 38)) dt0 /\
  gate_lq lq_no_lease p0 (mkEnv manifest current [old_policy] [record0] ctx 28) u0 =
    result_at 28 (DW permission_unknown) (DW missing_basis).
Proof. vm_compute. split; reflexivity. Qed.

Example rv_mutant_quote_lease_without_citation_lease_refuted :
  ~ (forall p M Pi H O c t u h items i it vu,
       gate_lq lq_no_lease p (mkEnv M Pi H O c t) u = UnitOk h items ->
       nth_error items i = Some it ->
       (exists q, item_dec it = DQ q /\ vu = q_vu q) \/
       (exists tr, item_dec it = DT tr /\ vu = tr_vu tr) ->
       forall t', t <= t' < vu ->
         exists h' items', gate_lq lq_no_lease p (mkEnv M Pi H O c t') u = UnitOk h' items' /\
           h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
           nth_error items' i = nth_error items i).
Proof.
  intro S.
  destruct (S p0 manifest current [old_policy] [record0] ctx 10 u0 _ _ 0 _ 38
    (proj1 rv_no_lease_outputs) eq_refl
    (or_introl (ex_intro _ _ (conj eq_refl eq_refl))) 28 ltac:(lia)) as (h' & items' & G & _ & N).
  rewrite (proj2 rv_no_lease_outputs) in G. injection G as <- <-.
  vm_compute in N. discriminate N.
Qed.

Print Assumptions rv_T7.
Print Assumptions rv_L13_4_1.
Print Assumptions rv_shape_eq.
Print Assumptions rv_T7_view.
Print Assumptions rv_STAB_a.
Print Assumptions rv_T1_f_third.
Print Assumptions rv_T5_b.
Print Assumptions rv_mutant_withhold_by_history_refuted.
Print Assumptions rv_T7_fixed_H_admits_withhold_by_history.
Print Assumptions rv_mutant_unit_reads_payload_refuted.
Print Assumptions rv_no_quote_outputs.
Print Assumptions rv_mutant_trans_lease_without_quote_refuted.
Print Assumptions rv_no_lease_outputs.
Print Assumptions rv_mutant_quote_lease_without_citation_lease_refuted.
