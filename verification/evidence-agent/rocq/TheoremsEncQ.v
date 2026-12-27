(* W11. ENC of CodecSpec, second part: the quotes. Each field of a released quote
   is a copy of an input checked by the gate or is bounded by such inputs: the
   text by txt(e), aoff by hi(e), the pages by the length of the quote, the
   anchors by M.A, the lease by iss + Δ. Only kid(M) is left to a premise. The
   bounds are exact, see TheoremsExact.v. *)
From Stdlib Require Import List Arith Bool FinFun Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec GenericRefl
  ManifestSpec ManifestAlg ManifestRefl LookupRefl PolicySpec PolicyAlg PageSpec InputSpec
  AdmissibleA GateA GateASound GateAComplete T1Admissible NonVacuityA CodecSpec
  CodecTypesRefl TheoremsArea TheoremsEnc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- Texts and lists ---------- *)
Lemma utf8len_app x y : utf8len (x ++ y) = utf8len x + utf8len y.
Proof. induction x as [|c x IH]; [reflexivity|]. cbn [app utf8len]. rewrite IH. lia. Qed.
(* A scalar takes at most four bytes; at least one by length_utf8len. *)
Lemma utf8len_max x : utf8len x <= 4 * length x.
Proof.
  induction x as [|c x IH]; cbn [length utf8len]; [lia|].
  assert (u8 c <= 4) by (unfold u8; do 3 (destruct (_ <? _); [lia|]); lia). lia.
Qed.
Lemma compress_two {A} (f : A -> A -> bool) x y l : compress f (x :: y :: l) =
  if f x y then compress f (y :: l) else x :: compress f (y :: l).
Proof. reflexivity. Qed.
Lemma compress_sub {A} (f : A -> A -> bool) l :
  length (compress f l) <= length l /\ incl (compress f l) l.
Proof.
  induction l as [|x [|y l] [IL II]];
    [split; [apply le_n|intros z []]|split; [apply le_n|intros z H; exact H]|].
  rewrite compress_two. destruct (f x y); cbn [length] in *; split; try lia; intros z H.
  - right. now apply II.
  - destruct H as [<-|H]; [now left|right; now apply II].
Qed.
Lemma compress_some {A} (f : A -> A -> bool) l : forall x, 1 <= length (compress f (x :: l)).
Proof.
  induction l as [|y l IH]; intro x; [apply le_n|]. rewrite compress_two.
  destruct (f x y); [apply IH|cbn [length]; lia].
Qed.
Lemma sorted_nodup l : StrictlySorted AnchorLt l -> NoDup l.
Proof.
  intro H. apply (adjacent_strong AnchorLt) in H; [|unfold AnchorLt; lia].
  induction H as [|a l F S IH]; constructor; [|exact IH].
  intro I. rewrite Forall_forall in F. exact (Nat.lt_irrefl _ (F a I)).
Qed.
(* There are 2^(8·ℓ) digests. *)
Lemma digests_count s tag (l : list (Id tag)) :
  NoDup l -> Forall (Enc (did s)) l -> length l <= 2 ^ (8 * hash_bytes s).
Proof.
  intros N F. rewrite Forall_forall in F.
  rewrite <- (length_map id_nat l), <- (length_seq (2 ^ (8 * hash_bytes s)) 0).
  apply NoDup_incl_length.
  - apply Injective_map_NoDup; [|exact N]. intros [x] [y] E. cbn in E. now subst.
  - intros x I. apply in_map_iff in I as (i & <- & I). apply in_seq.
    split; [apply Nat.le_0_l|exact (F i I)].
Qed.

(* ---------- aoff ---------- *)
(* Read off the gate itself and not off T4: the mutant of the task changes only
   the gate, and it has to fail at this bound. *)
Lemma admitQ_aoff : forall p m pi c t id ev off len pr q, K1 m -> K3 m ->
  admitQ p m pi c t id ev off len pr = DQ q -> bounded (q_aoff q + len).
Proof.
  intros p m pi c t id ev off len pr q U W H. unfold admitQ in H.
  destruct (lookup ev m) as [e|] eqn:E; [|discriminate H].
  apply (L10_3 m ev e U) in E as [I _]. destruct (W e I) as (_ & B & _).
  destruct (revEb pi (eid e) t); [discriminate H|].
  destruct ((len =? 0) || (length (txt e) <? off + len)) eqn:S; [discriminate H|].
  apply orb_false_iff in S as [_ S]. apply Nat.ltb_ge in S.
  destruct (boundary_failure _ _); [discriminate H|].
  destruct (negb _); [discriminate H|].
  destruct (permission_reason _); [discriminate H|].
  destruct (page_claim _ _ _ _ _ _ _); [|discriminate H].
  injection H as <-. cbn [q_aoff]. refine (le_u64 _ (hi e) _ B). unfold hi. lia.
Qed.

(* ---------- Pages and anchors ---------- *)
Section Range.
Variables (m : Manifest) (pi : Policy) (t : Time) (rv : RevId) (f : FacId).
Hypothesis U : NoDup (map aid (anchors m)).
(* Every page of the list has an anchor of its own: an anchor that covers the
   last position of a run of one page does not reach the next run. *)
Lemma runs_used : forall gs s, PgCoh m pi t rv f s (length gs) ->
  (forall k g, nth_error gs k = Some g -> PageAt m pi t rv f (s + k) g) ->
  exists l, length l = length (compress_pages gs) /\ NoDup l /\
    forall x, In x l -> UsedSet m pi t rv f s (length gs) x.
Proof.
  induction gs as [|g gs IH]; intros s C P.
  - exists []. split; [reflexivity|]. split; [constructor|intros x []].
  - destruct (IH (S s)) as (l & L & N & D).
    { intros p g1 g2 I. apply C. unfold InSpan in *. cbn [length]. lia. }
    { intros k g' E. replace (S s + k) with (s + S k) by lia. exact (P (S k) g' E). }
    assert (W : forall x, In x l -> UsedSet m pi t rv f s (length (g :: gs)) x).
    { intros x I. destruct (D x I) as (a & La & Ea & p & Ia & Ip).
      exists a. split; [exact La|]. split; [exact Ea|]. exists p. split; [exact Ia|].
      unfold InSpan in *. cbn [length]. lia. }
    destruct (P 0 g eq_refl) as (a & La & Ia & Pa). rewrite Nat.add_0_r in Ia.
    assert (A : UsedSet m pi t rv f s (length (g :: gs)) (aid a)).
    { exists a. split; [exact La|]. split; [reflexivity|]. exists s. split; [exact Ia|].
      unfold InSpan. cbn [length]. lia. }
    destruct gs as [|g' gs].
    + exists [aid a]. split; [reflexivity|]. split; [repeat constructor; intros []|].
      intros x [<-|[]]. exact A.
    + unfold compress_pages in *. rewrite compress_two.
      destruct (id_nat g =? id_nat g') eqn:E; [now exists l|].
      exists (aid a :: l). split; [cbn [length]; now rewrite L|]. split.
      * constructor; [|exact N]. intro I. destruct (D _ I) as (b & Lb & Eb & p & Ib & Ip).
        assert (b = a) by exact (nodup_map_unique _ _ aid _ _ _ U (proj1 Lb) (proj1 La) Eb).
        subst b. apply Nat.eqb_neq in E. apply E. f_equal.
        apply (C (S s)); [unfold InSpan; cbn [length]; lia| |].
        -- exists a. split; [exact La|]. split; [|exact Pa]. unfold InSpan in *. lia.
        -- replace (S s) with (s + 1) by lia. exact (P 1 g' eq_refl).
      * intros x [<-|I]; [exact A|now apply W].
Qed.
End Range.

(* ---------- The fields of a released quote ---------- *)
Section Quote.
Variables (p : GateParams) (e : Env) (u : RawUnit) (q : QuoteOut).
Local Abbreviation s := (gp_scheme p).
Hypothesis OUT : HasQuote (gate_a p e u) q.

(* The item of the skeleton it comes from, with G2–G6 and AQ1–AQ9. *)
Lemma quote_source : exists sk id ev off len pr,
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk /\
  bounded_item s (SQ id ev off len pr) /\
  AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q.
Proof.
  destruct OUT as (h & l & G & it & I & D).
  destruct (T4 p e u h l G) as (sk & _ & AU & _ & AL & Each).
  apply In_nth_error in I as [i N].
  apply (f_equal (fun x => nth_error x i)) in AL. rewrite !nth_error_map, N in AL.
  destruct (nth_error (sk_items sk) i) as [x|] eqn:N'; [|discriminate AL]. clear AL.
  destruct (Each i it x N N') as (Q & _). specialize (Q q D).
  destruct x as [id ev off len pr|id qr|id g b]; [|destruct Q|destruct Q].
  exists sk, id, ev, off, len, pr. split; [exact AU|]. split; [|exact Q].
  destruct AU as (_ & _ & _ & _ & (_ & _ & (_ & _ & F) & _)).
  rewrite Forall_forall in F. exact (F _ (nth_error_In _ _ N')).
Qed.

(* A slice of txt(e). The scalars before it take at least a byte each, so the
   offset and the bytes of the slice fit together into utf8len(txt(e)). *)
Theorem quote_text : valid (q_txt q) /\ length (q_txt q) = q_len q /\ 1 <= q_len q /\
  bounded (q_off q + utf8len (q_txt q)).
Proof.
  destruct quote_source as (sk & id & ev & off & len & pr & AU & _ & A).
  destruct AU as ((_ & V & _ & _ & _ & _ & _ & (_ & _ & _ & W & _)) & _).
  destruct A as (x & (I & _) & (L & _) & (y & z & T & Ly & Lq) & _ & _ & _ & F & _).
  destruct F as (_ & _ & -> & -> & _). destruct (V x I) as (Vx & _).
  rewrite Forall_forall in W. destruct (W x I) as (_ & _ & _ & _ & _ & (_ & B & _) & _).
  rewrite T in Vx, B. apply Forall_app in Vx as [_ Vx]. apply Forall_app in Vx as [Vx _].
  split; [exact Vx|]. split; [exact Lq|]. split; [exact L|].
  rewrite !utf8len_app in B. pose proof (length_utf8len y).
  refine (le_u64 _ _ _ B). lia.
Qed.

(* aoff = base(e) + off, and the quote ends inside of the window of e. *)
Theorem quote_span : q_off q <= q_aoff q /\ bounded (q_aoff q + q_len q).
Proof.
  destruct quote_source as (sk & id & ev & off & len & pr & ((U & _ & W & _) & _) & _ & A).
  pose proof (admitQ_complete _ _ _ _ _ _ _ _ _ _ _ U A) as G.
  apply (admitQ_aoff _ _ _ _ _ _ _ _ _ _ _ U W) in G.
  destruct A as (x & _ & _ & _ & _ & _ & _ & F & _).
  destruct F as (_ & _ & -> & -> & _ & _ & _ & E & _). split; [lia|exact G].
Qed.

(* The lease ends after the time of the request and not after the policy. *)
Theorem quote_time : env_t e < q_vu q /\
  q_vu q <= iss (env_policy e) + ttl (env_policy e) /\
  bounded (iss (env_policy e) + ttl (env_policy e)).
Proof.
  destruct quote_source as (sk & id & ev & off & len & pr & (_ & W & F & _) & _ & A).
  destruct A as (x & _ & _ & _ & _ & _ & _ & _ & _ & V).
  split; [exact (LeaseQOK_future _ (citation_req (env_c e) (erev x) (env_t e)) _ _ _ F V)|].
  destruct V as (v0 & (V0 & _) & (V & _)). split; [exact (Nat.le_trans _ _ _ V V0)|].
  destruct W as (_ & _ & _ & _ & B). exact B.
Qed.

(* The pages are at most one for a position and one for an anchor. The anchors
   increase strictly, so they are not more than M.A and than the digests. *)
Theorem quote_page : Enc (fPageSt s) (q_page q) /\
  forall f ps ids, q_page q = Verified f ps ids ->
    1 <= length ps /\ length ps <= q_len q /\ length ps <= length ids /\
    length ids <= length (anchors (env_m e)) /\ length ids <= 2 ^ (8 * hash_bytes s).
Proof.
  destruct quote_source as (sk & id & ev & off & len & pr & AU & BI & A).
  destruct AU as (((_ & U) & _ & _ & _ & _ & _ & _ & (_ & _ & BA & _ & W)) & _).
  destruct BI as (_ & _ & _ & BL & BF). rewrite Forall_forall in W.
  destruct A as (x & _ & (L & _) & _ & _ & _ & _ & F & P & _).
  destruct F as (_ & _ & _ & -> & _). unfold AQ8, PageOK in P.
  destruct pr as [pr|]; [|rewrite P; split; [exact I|discriminate]].
  destruct P as [(ps & ids & -> & (_ & C) & (gs & Lg & PG & ->) & (SS & US))|(-> & _)];
    [|split; [exact BF|discriminate]].
  assert (Live_in : forall y, In y ids ->
    exists a, In a (anchors (env_m e)) /\ aid a = y).
  { intros y Y. apply US in Y as (a & (Ia & _) & E & _). eauto. }
  assert (N : NoDup ids) by now apply sorted_nodup.
  assert (D : Forall (Enc (did s)) ids).
  { apply Forall_forall. intros y Y. destruct (Live_in y Y) as (a & Ia & <-).
    exact (proj1 (W a Ia)). }
  assert (M : length ids <= length (anchors (env_m e))).
  { rewrite <- (length_map aid). apply (NoDup_incl_length N). intros y Y.
    destruct (Live_in y Y) as (a & Ia & <-). now apply in_map. }
  destruct (compress_sub (fun x y : PageIdx => id_nat x =? id_nat y) gs) as [CL CI].
  fold (compress_pages gs) in CL, CI.
  split.
  - split; [exact BF|]. split; [split|split; [split; [exact (le_u64 _ _ M BA)|exact D]|exact SS]].
    + refine (le_u64 _ _ CL _). now rewrite Lg.
    + apply Forall_forall. intros g G. apply CI, In_nth_error in G as [k G].
      destruct (PG k g G) as (a & (Ia & _) & _ & <-).
      now destruct (W a Ia) as (_ & _ & _ & _ & _ & B & _).
  - intros f ps ids' E. injection E as <- <- <-. rewrite <- Lg in C, L, US.
    destruct (runs_used _ _ _ _ _ U gs _ C PG) as (l & El & Nl & Ul).
    split; [|split; [now rewrite <- Lg|split; [|split; [exact M|now apply digests_count]]]].
    + destruct gs as [|g gs]; [cbn in L; lia|apply compress_some].
    + rewrite <- El. apply (NoDup_incl_length Nl). intros y Y. now apply US, Ul.
Qed.

(* The whole quote. An equivalence: every other field is in its width. *)
Theorem quote_enc : Enc (fQuoteOut s) q <-> Enc (did s) (gp_kid p (env_m e)).
Proof.
  destruct quote_text as (V & _ & _ & BT). destruct quote_span as (_ & BS).
  destruct quote_time as (_ & VU & BV). destruct quote_page as (PG & _).
  destruct quote_source as (sk & id & ev & off & len & pr & AU & BI & A).
  destruct AU as ((_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & W & _)) &
    (_ & _ & _ & (BP & _) & _) & _).
  destruct BI as (Bid & Bev & _). rewrite Forall_forall in W.
  destruct A as (x & (I & _) & _ & _ & _ & _ & _ & F & _).
  destruct (W x I) as (_ & Brev & _ & Bobj & _ & _ & _ & _ & _ & _ & Borig).
  destruct F as (E1 & E2 & _ & _ & E5 & E6 & E7 & _ & E9 & E10).
  assert (H : Enc (fQuoteOut s) q <->
    bounded (id_nat (q_pid q)) /\ (valid (q_txt q) /\ bounded (utf8len (q_txt q))) /\
    bounded_digest s (id_nat (q_ev q)) /\ bounded (q_off q) /\ bounded (q_len q) /\
    bounded_digest s (id_nat (q_rev q)) /\ bounded_digest s (id_nat (q_obj q)) /\
    bounded_digest s (id_nat (q_orig q)) /\ bounded (q_aoff q) /\
    Enc (did s) (q_kid q) /\ bounded_digest s (id_nat (q_ppid q)) /\
    Enc (fPageSt s) (q_page q) /\ bounded (q_vu q)) by reflexivity.
  assert (B1 : bounded (utf8len (q_txt q))) by (refine (le_u64 _ _ _ BT); lia).
  assert (B2 : bounded (q_off q)) by (refine (le_u64 _ _ _ BT); lia).
  assert (B3 : bounded (q_len q)) by (refine (le_u64 _ _ _ BS); lia).
  assert (B4 : bounded (q_aoff q)) by (refine (le_u64 _ _ _ BS); lia).
  assert (B5 : bounded (q_vu q)) by exact (le_u64 _ _ VU BV).
  rewrite H, E1, E2, E5, E6, E7, E9, E10. cbn [pid] in Bid. tauto.
Qed.
End Quote.

(* ---------- The whole Unit ---------- *)
(* The quotes are done, only the translations are left. *)
Theorem unit_reduced_trans : forall p e u h l, gate_a p e u = UnitOk h l ->
  (Enc (fUnit (gp_scheme p)) (gate_a p e u) <->
   Enc (did (gp_scheme p)) (gp_kid p (env_m e)) /\
   forall it tr, In it l -> item_dec it = DT tr -> Enc (fTransOut (gp_scheme p)) tr).
Proof.
  intros p e u h l OUT. rewrite (unit_reduced p e u h l OUT), Forall_forall.
  split; intros [K H]; (split; [exact K|]).
  - intros it tr I D. specialize (H it I). rewrite D in H. exact H.
  - intros it I. destruct (item_dec it) as [q|tr|w] eqn:D.
    + apply (quote_enc p e u q); [|exact K].
      exists h, l. split; [exact OUT|]. now exists it.
    + exact (H it tr I D).
    + apply dw_enc.
Qed.
Corollary enc_by_trans : forall p e u,
  Enc (did (gp_scheme p)) (gp_kid p (env_m e)) ->
  (forall h l it tr, gate_a p e u = UnitOk h l -> In it l -> item_dec it = DT tr ->
     Enc (fTransOut (gp_scheme p)) tr) ->
  Enc (fUnit (gp_scheme p)) (gate_a p e u).
Proof.
  intros p e u K H. destruct (gate_a p e u) as [h l|w] eqn:OUT; [|apply unitw_enc].
  rewrite <- OUT. apply (unit_reduced_trans p e u h l OUT). split; [exact K|].
  intros it tr. exact (H h l it tr eq_refl).
Qed.
(* An output without translations. *)
Corollary enc_without_trans : forall p e u,
  Enc (did (gp_scheme p)) (gp_kid p (env_m e)) ->
  (forall h l it tr, gate_a p e u = UnitOk h l -> In it l -> item_dec it <> DT tr) ->
  Enc (fUnit (gp_scheme p)) (gate_a p e u).
Proof.
  intros p e u K N. apply (enc_by_trans p e u K). intros h l it tr OUT I D.
  destruct (N h l it tr OUT I D).
Qed.
