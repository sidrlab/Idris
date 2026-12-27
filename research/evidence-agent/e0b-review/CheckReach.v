(* NV_b of ../E0B.md: a translation of gate_a can be Reviewed exactly when somebody has signed an
   encodable Accept of it, and an answered objection opens it again. For every registry and every
   parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types InputSpec
  GenericSpec TextSpec ManifestAlg ManifestRefl PageAlg InputAlg PepAlg AdmissibleA AdmissibleAUnique
  GateA GateASound NonVacuitySpec NonVacuityA CodecSpec CodecAlg CodecRefl TheoremsCodec
  E0bReview E0bGate E0bCodec CheckForce CheckAuthority CheckStatus CheckGate CheckChange CheckCodec
  E0bReach CheckRows.
Import ListNotations.
Local Opaque Nat.pow.

(* ---------- gate_a does not read pid and auth of the policy ---------- *)
Definition stamp_q (id : PolicyId) (q : QuoteOut) : QuoteOut :=
  mkQuote (q_pid q) (q_txt q) (q_ev q) (q_off q) (q_len q) (q_rev q) (q_obj q) (q_orig q)
    (q_aoff q) (q_kid q) id (q_page q) (q_vu q).
Definition stamp_d (id : PolicyId) (d : Decision) : Decision :=
  match d with DQ q => DQ (stamp_q id q) | _ => d end.
Definition stamp (id : PolicyId) (x : Item) : Item :=
  mkItem (item_pid x) (item_kind x) (stamp_d id (item_dec x)).

Lemma admitQ_reissued p M pi id L c t i ev off len pr :
  admitQ p M (reissue pi id L) c t i ev off len pr = stamp_d id (admitQ p M pi c t i ev off len pr).
Proof.
  unfold admitQ. destruct (lookup ev M) as [e|]; [|reflexivity].
  change (revEb (reissue pi id L)) with (revEb pi).
  destruct (revEb pi (eid e) t); [reflexivity|].
  destruct ((len =? 0) || (length (txt e) <? off + len)); [reflexivity|].
  destruct (boundary_failure _ _); [reflexivity|]. destruct (negb _); [reflexivity|].
  change (eval (reissue pi id L)) with (eval pi).
  destruct (permission_reason _); [reflexivity|].
  change (page_claim M (reissue pi id L)) with (page_claim M pi).
  destruct (page_claim _ _ _ _ _ _ _); reflexivity.
Qed.
Lemma finishT_reissued p M pi id L H O c t i qr q tp r :
  finishT p (mkEnv M (reissue pi id L) H O c t) i qr (stamp_q id q) tp r =
  finishT p (mkEnv M pi H O c t) i qr q tp r.
Proof. reflexivity. Qed.
Definition stamp_row (id : PolicyId) (x : PropId * Decision) := (fst x, stamp_d id (snd x)).
Lemma basis_reissued id qr qs :
  find_basis qr (map (stamp_row id) qs) = option_map (stamp_q id) (find_basis qr qs).
Proof.
  unfold find_basis. induction qs as [|[i d] qs IH]; [reflexivity|]. cbn [map find stamp_row fst snd].
  destruct (id_eqb i qr); [now destruct d|exact IH].
Qed.
Lemma admitT_reissued p M pi id L H O c t pl qs i qr :
  admitT p (mkEnv M (reissue pi id L) H O c t) pl (map (stamp_row id) qs) i qr =
  admitT p (mkEnv M pi H O c t) pl qs i qr.
Proof. unfold admitT. rewrite basis_reissued. now destruct (find_basis qr qs). Qed.
Lemma admitT_no_quote p e pl qs i qr q : admitT p e pl qs i qr <> DQ q.
Proof.
  unfold admitT. destruct (find_basis qr qs); [|easy].
  destruct (payload_rows i pl) as [|[? b] [|? ?]]; try easy. destruct (gp_dec_tp p b); [|easy].
  destruct (record_rows _ _) as [|r [|? ?]]; try easy. unfold finishT. cbv zeta.
  repeat match goal with
  | |- (if ?b then _ else _) <> _ => destruct b; [easy|]
  | |- match ?x with _ => _ end <> _ => destruct x; try easy end.
Qed.

Theorem gate_a_reissued p e u id L h items :
  WF_Policy (gp_scheme p) (reissue (env_policy e) id L) -> gate_a p e u = UnitOk h items ->
  gate_a p (with_policy e (reissue (env_policy e) id L)) u =
    UnitOk (mkHeader (h_uid h) (h_kid h) id (h_c h) (h_t h)) (map (stamp id) items).
Proof.
  destruct e as [M pi H O c t]. unfold gate_a, with_policy.
  cbn [env_m env_policy env_h env_o env_c env_t]. set (pi' := reissue pi id L). intro W.
  destruct (gp_dec_sk p (sb u)) as [sk|]; [|discriminate].
  assert (preflight p M pi c t sk = None -> preflight p M pi' c t sk = None) as PF.
  { unfold preflight. apply L5_4 in W. rewrite W. change (fresh pi' t) with (fresh pi t).
    destruct (negb (wf_K _ _ _)); [easy|]. now destruct (negb (wf_policy _ pi)). }
  destruct (preflight p M pi c t sk) as [w|]; [discriminate|]. rewrite (PF eq_refl).
  intro E. injection E as <- <-. cbn [h_uid h_kid h_c h_t]. f_equal.
  set (row := fun x => match x with
    | PlannedQ i d => PlannedQ i (stamp_d id d) | PlannedT i q => PlannedT i q
    | PlannedX i g => PlannedX i g end).
  assert (map (plan_item p M pi' c t) (sk_items sk) = map row (map (plan_item p M pi c t) (sk_items sk)))
    as ->.
  { rewrite map_map. apply map_ext. intros [i ev off len pr|i qr|i g b]; [|reflexivity|reflexivity].
    cbn [plan_item row]. unfold pi'. now rewrite admitQ_reissued. }
  set (l := map (plan_item p M pi c t) (sk_items sk)).
  assert (flat_map qr_row (map row l) = map (stamp_row id) (flat_map qr_row l)) as ->.
  { induction l as [|[i d|i qr|i g] l IH]; [reflexivity| | |]; cbn [map flat_map row qr_row app];
      now rewrite IH. }
  rewrite !map_map. apply map_ext. intros [i d|i qr|i g]; [reflexivity| |reflexivity].
  cbn [row release_item]. unfold pi', stamp. cbn [item_pid item_kind item_dec].
  rewrite admitT_reissued.
  destruct (admitT _ _ _ _ _ _) as [q|tr|w] eqn:D; [|reflexivity|reflexivity].
  now apply admitT_no_quote in D.
Qed.
Lemma wf_reissued s pi id L : WF_Policy s pi -> bounded_digest s (id_nat id) ->
  bounded_list (bounded_auth s) L -> WF_Policy s (reissue pi id L).
Proof.
  intros (A & B & C & (_ & D2 & D3 & D4 & D5 & D6 & D7 & D8 & _) & E) I K.
  exact (conj A (conj B (conj C (conj (conj I (conj D2 (conj D3 (conj D4 (conj D5 (conj D6
    (conj D7 (conj D8 K)))))))) E)))).
Qed.

(* ---------- The place i of the two gates ---------- *)
(* gate_a releases the translation tr at the place i, cc is its claim. *)
Definition Releases (p : GateParams) (e : Env) (u : RawUnit) (i : nat) (tr : TransOut) (cc : CC)
    : Prop := exists h items x j q, gate_a p e u = UnitOk h items /\ nth_error items i = Some x /\
  item_dec x = DT tr /\ nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\ cc = cc_of q tr.

Lemma releases_reissued p e u i tr cc id L :
  WF_Policy (gp_scheme p) (reissue (env_policy e) id L) -> Releases p e u i tr cc ->
  Releases p (with_policy e (reissue (env_policy e) id L)) u i tr cc.
Proof.
  intros W (h & items & x & j & q & G & I & D & J & ->).
  exists (mkHeader (h_uid h) (h_kid h) id (h_c h) (h_t h)), (map (stamp id) items), (stamp id x), j,
    (stamp_q id q).
  split; [now apply gate_a_reissued|]. rewrite !nth_error_map, I, J.
  split; [reflexivity|]. split; [cbn; now rewrite D|]. now split.
Qed.
(* At most one translation stands at a place. *)
Lemma releases_one p e u i tr tr' cc cc' : Releases p e u i tr cc -> Releases p e u i tr' cc' ->
  tr = tr' /\ cc = cc'.
Proof.
  intros (h & items & x & j & q & G & I & D & J & ->)
    (h' & items' & x' & j' & q' & G' & I' & D' & J' & ->).
  rewrite G in G'. injection G' as <- <-. rewrite I in I'. injection I' as <-.
  rewrite D in D'. injection D' as <-. split; [reflexivity|]. f_equal.
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (admissible_items_nodup p e u h items T) as ND.
  pose proof (basis_found items j _ q ND J) as B. rewrite (basis_found items j' _ q' ND J') in B.
  now injection B.
Qed.
Lemma gate_b_at p rp e rv u i tr cc : Releases p e u i tr cc ->
  at_b (gate_b p rp e rv u) i = Some (match st_b rp (env_policy e) rv cc (env_t e) with
    | Withheld w => DWb (By_review w)
    | Admitted_as st => DTb (with_status tr st
        (future_min (env_t e) (tr_vu tr) (ends rp (env_policy e) rv cc (env_t e)))) end).
Proof.
  intros (h & items & x & j & q & G & I & D & J & ->).
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (basis_found items j _ q (admissible_items_nodup p e u h items T) J) as B.
  unfold gate_b, at_b. rewrite G. cbn [review]. rewrite on_items_nth, I. cbn [option_map ib_dec].
  rewrite D. cbn [review_dec]. now rewrite B.
Qed.
Lemma released_from_a p rp e rv u i tr' : at_b (gate_b p rp e rv u) i = Some (DTb tr') ->
  exists tr cc, Releases p e u i tr cc.
Proof.
  unfold gate_b, at_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|discriminate].
  cbn [review]. rewrite on_items_nth. destruct (nth_error items i) as [x|] eqn:I; [|discriminate].
  cbn [option_map ib_dec]. destruct (item_dec x) as [q|tr|w] eqn:D; [discriminate| |discriminate].
  intros _. destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & _).
  exists tr, (cc_of q tr), h, items, x, j, q. now repeat split.
Qed.

(* ---------- Reviewed needs an Accept signed by a key that fits the policy ---------- *)
Theorem reviewed_is_signed p rp e rv u i tr' V :
  at_b (gate_b p rp e rv u) i = Some (DTb tr') -> trb_st tr' = Reviewed V ->
  exists tr cc g w a, Releases p e u i tr cc /\ rv = Some g /\ In (RowR w a) (reg_rows g) /\
    let c := rep_core a in
    rc_claim c = rv_claim rp cc /\ Accepts (cc_tlang cc) a /\ env_t e < rc_exp c /\
    rv_sig_ok rp (rc_key c) (BodyR c) (rep_sig a) = true /\
    bounded_digest (gp_scheme p) (id_nat (rc_key c)) /\
    bounded_digest (gp_scheme p) (id_nat (rc_proto c)).
Proof.
  intros A S. destruct (released_from_a p rp e rv u i tr' A) as (tr & cc & R).
  rewrite (gate_b_at p rp e rv u i tr cc R) in A.
  destruct (st_b rp (env_policy e) rv cc (env_t e)) as [w|st] eqn:B; [discriminate|].
  injection A as <-. cbn [with_status trb_st] in S. subst st. symmetry in B. apply status_ref in B.
  apply reviewed_is_held in B. destruct B as (g & [-> _] & N & H).
  destruct V as [|[pr id] V]; [easy|]. destruct (proj1 (H pr id) (or_introl eq_refl))
    as (w & a & _ & _ & [I C] & [Ac Lg] & [Sg [b [Gr _]]] & X & _).
  assert (bounded_auth (gp_scheme p) b) as W.
  { destruct R as (h & items & _ & _ & _ & G & _). destruct (T4 p e u h items G) as (sk & _ & AU & _).
    destruct AU as (_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & [_ F]) & _) & _).
    rewrite Forall_forall in F. apply F.
    assert (In b (grants (auth (env_policy e)) (rc_reviewer (rep_core a)) (rc_proto (rep_core a))
      (rc_key (rep_core a)))) as J by (rewrite Gr; now left). now apply in_grants in J. }
  assert (Holds (rc_reviewer (rep_core a)) (rc_proto (rep_core a)) (rc_key (rep_core a)) b)
    as (_ & E1 & E2).
  { apply (in_grants (auth (env_policy e))). rewrite Gr. now left. }
  destruct W as (_ & K & P & _). rewrite E2 in K. rewrite E1 in P. exists tr, cc, g, w, a.
  now repeat split.
Qed.

(* ---------- One Accept in force and no objection in force ---------- *)
Lemma only_accept rp pi g cc t cap a : reg_ppid g = policy_id pi ->
  (forall r, ~ Neg rp pi cc g r) -> AccOn rp pi g (rv_claim rp cc) (cc_tlang cc) a ->
  (forall r, AccOn rp pi g (rv_claim rp cc) (cc_tlang cc) r -> r = a) -> t < rc_exp (rep_core a) ->
  st_b rp pi (Some g) cc t = Admitted_as (Reviewed [entry_of a]) /\
  future_min t cap (ends rp pi (Some g) cc t) = Nat.min cap (rc_exp (rep_core a)).
Proof.
  intros P N A One X. assert (Has pi (Some g) g) as Hg by now split.
  assert (ValidAcc rp pi cc t g a) as Va by now split. split.
  - symmetry. apply status_ref. exists g. split; [exact Hg|]. split; [intros [r Q]; exact (N r Q)|].
    split; [discriminate|]. split; [exact I|]. intro x. cbn [In]. split.
    + intros [<-|[]]. now exists a.
    + intros [r [[Ar _] ->]]. left. now rewrite (One r Ar).
  - apply (end_unique rp pi (Some g) cc t cap); [apply end_ok|]. split; [apply Nat.le_min_l|]. split.
    + intros b [g' [r [[E _] [[Ar _] ->]]]] _. injection E as <-. rewrite (One r Ar). apply Nat.le_min_r.
    + destruct (Nat.min_spec cap (rc_exp (rep_core a))) as [[_ ->]|[_ ->]]; [now left|right].
      split; [now exists g, a|exact X].
Qed.

(* ---------- The lists of the witnesses ---------- *)
(* One entry for every signer, any language, from 0 up to u. *)
Definition seat (who : ReviewerId) (k : KeyId) (pr : ProtoId) (u : Time) : AuthEntry :=
  mkAuthEntry who k pr Any 0 u None.
Definition seat_of (rp : Report) (u : Time) : AuthEntry :=
  seat (rc_reviewer (rep_core rp)) (rc_key (rep_core rp)) (rc_proto (rep_core rp)) u.
Lemma seat_wf s who k pr u : bounded (id_nat who) -> bounded_digest s (id_nat k) ->
  bounded_digest s (id_nat pr) -> bounded u -> bounded_auth s (seat who k pr u).
Proof. intros. repeat split; try assumption. exact (small_u64 0 (Nat.le_0_l 32)). Qed.
Lemma grant_one who k pr u : grants [seat who k pr u] who pr k = [seat who k pr u].
Proof.
  unfold grants. cbn [filter]. destruct (holds_dec who pr k (seat who k pr u)) as [H|H]; [reflexivity|].
  exfalso. apply H. now repeat split.
Qed.
Lemma none_revoked pi g k : (forall b, In b (auth pi ++ reg_editors g) -> auth_revoked b = None) ->
  ~ RevK pi g k.
Proof. intros H [b [I [_ R]]]. now apply R, H. Qed.
Lemma seated pi g L who k pr u w l : (forall k', ~ RevK pi g k') -> w < u ->
  grants L who pr k = [seat who k pr u] -> Trusted pi g L who pr k l w.
Proof.
  intros V W G. exists (seat who k pr u). split; [exact G|]. split; [exact I|].
  split; [cbn; lia|apply V].
Qed.
Lemma signed_fields s Hash n rp a : SignedR s Hash n rp a -> let c := rep_core a in
  bounded_digest s (id_nat (repid a)) /\ bounded (id_nat (rc_reviewer c)) /\
  bounded_digest s (id_nat (rc_proto c)) /\ bounded_digest s (id_nat (rc_key c)) /\
  bounded (rc_iss c) /\ bounded (rc_exp c).
Proof.
  intros [(R & (_ & _ & B & P & K & _ & I & X & _) & _) _]. now repeat split.
Qed.

Section Witness.
Variables (p : GateParams) (rp : ReviewParams) (Hash : Bytes -> Bytes) (n : nat).
Variables (e : Env) (u : RawUnit) (i : nat) (tr : TransOut) (cc : CC) (a : Report) (id : PolicyId).
Local Abbreviation s := (gp_scheme p).
Local Abbreviation U := (rc_exp (rep_core a)).
Local Abbreviation w := (rc_iss (rep_core a)).
Hypothesis released : Releases p e u i tr cc.
Hypothesis signed : SignedAccept s Hash n rp cc (env_t e) a.
Hypothesis id_fits : bounded_digest s (id_nat id).
Lemma policy_wf L : bounded_list (bounded_auth s) L -> WF_Policy s (reissue (env_policy e) id L).
Proof.
  intro K. destruct released as (h & items & _ & _ & _ & G & _).
  destruct (T4 p e u h items G) as (sk & _ & (_ & W & _) & _). now apply wf_reissued.
Qed.

(* ---------- One row: the Accept ---------- *)
Definition policy1 : Policy := reissue (env_policy e) id [seat_of a U].
Definition registry1 : Registry := mkRegistry id [] [RowR w a].
Theorem accept_opens : Published s Hash n rp policy1 registry1 /\ Enc (fRegistry s) registry1 /\
  By (env_t e) registry1 /\
  at_b (gate_b p rp (with_policy e policy1) (Some registry1) u) i =
    Some (DTb (with_status tr (Reviewed [entry_of a]) (Nat.min (tr_vu tr) U))).
Proof.
  destruct signed as (Sg & Cl & [Ac Lg] & Wn). pose proof Sg as (Ea & Ad & Ok).
  pose proof (signed_fields _ _ _ _ _ Sg) as (_ & B1 & B2 & B3 & B4 & B5).
  pose proof (seat_wf s _ _ _ _ B1 B3 B2 B5) as Bs.
  assert (forall g, reg_editors g = [] -> forall k, ~ RevK policy1 g k) as V.
  { intros g E k. apply none_revoked. rewrite E. now intros b [<-|[]]. }
  pose proof (grant_one (rc_reviewer (rep_core a)) (rc_key (rep_core a)) (rc_proto (rep_core a)) U) as G.
  assert (forall g l, reg_editors g = [] -> TrustR rp policy1 g w a l) as Tr
    by (intros g l E; split; [exact Ok|]; apply (seated _ _ _ _ _ _ U); [now apply V|lia|exact G]).
  split; [|split; [|split]].
  - apply (published_row s Hash n rp policy1 (mkRegistry id [] []) (RowR w a)).
    + apply published_empty; [reflexivity| |reflexivity]. now intros b c [<-|[]] [<-|[]].
    + split; [easy|]. split; [split; [exact Ad|]; intros _; lia|]. split; [now apply Tr|].
      now intros _ (w' & o & [] & _).
  - split; [exact id_fits|]. split; [split; [exact (small_u64 0 (Nat.le_0_l 32))|constructor]|].
    split; [apply (small_u64 1); cbn; lia|]. constructor; [now split|constructor].
  - intros x [<-|[]]. exact (proj1 Wn).
  - rewrite (gate_b_at _ _ _ _ _ _ tr cc).
    2: { apply releases_reissued; [|exact released]. apply policy_wf.
         split; [apply (small_u64 1); cbn; lia|]. constructor; [exact Bs|constructor]. }
    cbn [with_policy env_policy env_t].
    destruct (only_accept rp policy1 registry1 cc (env_t e) (tr_vu tr) a) as [-> ->]; try easy.
    + intros r [[w' [[[Q|[]] _] [O _]]] _]. injection Q as _ <-. now apply O.
    + exists w. split; [now split; [left|]|]. split; [now split|]. split; [now apply Tr|]. split.
      * intros [w' [x [[[Q|[]] _] _]]]. discriminate Q.
      * intros (w' & o & [Q|[]] & _ & _ & O & _). injection Q as _ <-. now apply O.
    + intros r [w' [[[Q|[]] _] _]]. now injection Q.
Qed.

(* ---------- An objection, an Accept by another reviewer and the answer to the objection ---------- *)
Lemma grant_two who1 k1 pr1 who2 k2 pr2 v : who1 <> who2 ->
  let L := [seat who1 k1 pr1 v; seat who2 k2 pr2 v] in
  grants L who1 pr1 k1 = [seat who1 k1 pr1 v] /\ grants L who2 pr2 k2 = [seat who2 k2 pr2 v].
Proof.
  intros N L. unfold L, grants. cbn [filter].
  destruct (holds_dec who1 pr1 k1 (seat who1 k1 pr1 v)) as [_|H]; [|exfalso; apply H; now repeat split].
  destruct (holds_dec who1 pr1 k1 (seat who2 k2 pr2 v)) as [[H _]|_]; [cbn in H; congruence|].
  destruct (holds_dec who2 pr2 k2 (seat who1 k1 pr1 v)) as [[H _]|_]; [cbn in H; congruence|].
  destruct (holds_dec who2 pr2 k2 (seat who2 k2 pr2 v)) as [_|H]; [now split|].
  exfalso. apply H. now repeat split.
Qed.
Variables (r : Report) (x : Event).
Hypothesis signed_r : SignedR s Hash n rp r.
Hypothesis same_claim : rc_claim (rep_core r) = rv_claim rp cc.
Hypothesis objects : rc_verdict (rep_core r) <> Accept.
Hypothesis other_person : rc_reviewer (rep_core a) <> rc_reviewer (rep_core r).
Hypothesis other_address : repid r <> repid a.
Hypothesis signed_x : SignedE s rp x.
Hypothesis names_r : ec_target (ev_core x) = repid r.
Hypothesis answer : ec_act (ev_core x) = Withdraw \/ ec_act (ev_core x) = Supersede (repid a).
(* One key belongs to one person. *)
Hypothesis owners : rc_key (rep_core r) <> rc_key (rep_core a) /\
  (ec_key (ev_core x) = rc_key (rep_core a) -> ec_actor (ev_core x) = rc_reviewer (rep_core a)) /\
  (ec_key (ev_core x) = rc_key (rep_core r) -> ec_actor (ev_core x) = rc_reviewer (rep_core r)).
Definition policy2 : Policy := reissue (env_policy e) id [seat_of a U; seat_of r U].
Definition editors2 : list AuthEntry :=
  [seat (ec_actor (ev_core x)) (ec_key (ev_core x)) (rc_proto (rep_core r)) U].
Definition registry2 (k : nat) : Registry :=
  mkRegistry id editors2 (firstn k [RowR w r; RowR w a; RowE w x]).
Definition decision2 (k : nat) : option DecisionB :=
  at_b (gate_b p rp (with_policy e policy2) (Some (registry2 k)) u) i.
Lemma not_revoked2 k key : ~ RevK policy2 (registry2 k) key.
Proof. apply none_revoked. now intros b [<-|[<-|[<-|[]]]]. Qed.
Lemma one_owner2 k : OneOwner policy2 (registry2 k).
Proof.
  destruct owners as (K1 & K2 & K3).
  intros b c [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]]; cbn; intro E; try congruence;
    first [now apply K2|now apply K3|symmetry; now apply K2|symmetry; now apply K3].
Qed.
(* The three rows are trusted, whatever language is asked for. *)
Lemma seats2 k l : TrustR rp policy2 (registry2 k) w a l /\ TrustR rp policy2 (registry2 k) w r l /\
  TrustE rp policy2 (registry2 k) w x r l.
Proof.
  destruct signed as ((_ & _ & Ok) & _ & _ & Wn), signed_r as (_ & _ & Okr), signed_x as [_ Okx].
  destruct (grant_two _ (rc_key (rep_core a)) (rc_proto (rep_core a)) _ (rc_key (rep_core r))
    (rc_proto (rep_core r)) U other_person) as [Ga Gr].
  assert (w < U) as W by lia. split; [|split].
  - split; [exact Ok|]. exact (seated _ _ _ _ _ _ U w l (not_revoked2 k) W Ga).
  - split; [exact Okr|]. exact (seated _ _ _ _ _ _ U w l (not_revoked2 k) W Gr).
  - split; [exact Okx|]. exists editors2. split; [now right|].
    apply (seated _ _ _ _ _ _ U); [apply not_revoked2|exact W|apply grant_one].
Qed.
Theorem history_is_published k : Published s Hash n rp policy2 (registry2 k) /\
  Enc (fRegistry s) (registry2 k) /\ By (env_t e) (registry2 k).
Proof.
  destruct signed as (Sg & Cl & [Ac Lg] & Wn). pose proof Sg as (Ea & Ad & Ok).
  pose proof signed_r as (Er & Adr & Okr). pose proof signed_x as (Ex & Okx).
  pose proof (signed_fields _ _ _ _ _ Sg) as (_ & _ & _ & _ & B4 & B5).
  pose proof (signed_fields _ _ _ _ _ signed_r) as (_ & _ & P2 & _). split; [|split].
  - assert (Published s Hash n rp policy2 (registry2 0)) as S0
      by (apply published_empty; [reflexivity|apply one_owner2|reflexivity]).
    assert (Published s Hash n rp policy2 (registry2 1)) as S1.
    { apply (published_row _ _ _ _ _ _ (RowR w r) S0). split; [easy|]. split; [split; [exact Adr|easy]|].
      split; [apply (seats2 0)|easy]. }
    assert (Published s Hash n rp policy2 (registry2 2)) as S2.
    { apply (published_row _ _ _ _ _ _ (RowR w a) S1). split.
      { intros y [<-|[]]. split; [apply Nat.le_refl|]. cbn. congruence. }
      split; [split; [exact Ad|]; intros _; lia|]. split; [apply (seats2 1)|].
      intros _ (w' & o & [Q|[]] & _ & E & _). injection Q as _ <-. congruence. }
    assert (Published s Hash n rp policy2 (registry2 3)) as S3.
    { apply (published_row _ _ _ _ _ _ (RowE w x) S2). split.
      { intros y [<-|[<-|[]]]; (split; [apply Nat.le_refl|easy]). }
      exists r. split; [|apply (seats2 2)]. split; [exists w; now left|]. split; [now symmetry|].
      intros new A. assert (new = repid a) as -> by (destruct answer; congruence).
      split; [congruence|]. exists w, a. split; [now right; left|]. split; [reflexivity|].
      split; [congruence|]. intros _. lia. }
    destruct k as [|[|[|k]]]; try assumption. unfold registry2. cbn [firstn]. rewrite firstn_nil. exact S3.
  - assert (Forall (Enc (fRowOf s)) [RowR w r; RowR w a; RowE w x]) as F.
    { apply Forall_cons; [now split|]. apply Forall_cons; [now split|].
      apply Forall_cons; [now split|apply Forall_nil]. }
    split; [exact id_fits|]. split; [split|split].
    + apply (small_u64 1); cbn; lia.
    + constructor; [|constructor]. destruct Ex as ((_ & _ & X3 & X4 & _) & _).
      exact (seat_wf s _ _ _ _ X3 X4 P2 B5).
    + assert (length (firstn k [RowR w r; RowR w a; RowE w x]) <= 32) as L
        by (rewrite length_firstn; cbn [length]; lia). exact (small_u64 _ L).
    + rewrite <- (firstn_skipn k) in F. apply Forall_app in F. exact (proj1 F).
  - intros y J. cbn [reg_rows registry2] in J.
    assert (In y [RowR w r; RowR w a; RowE w x]) as I
      by (rewrite <- (firstn_skipn k); apply in_or_app; now left).
    destruct I as [<-|[<-|[<-|[]]]]; exact (proj1 Wn).
Qed.
Lemma rows2_in k y : In y (reg_rows (registry2 k)) -> y = RowR w r \/ y = RowR w a \/ y = RowE w x.
Proof.
  intro J. cbn [reg_rows registry2] in J.
  assert (In y [RowR w r; RowR w a; RowE w x]) as I
    by (rewrite <- (firstn_skipn k); apply in_or_app; now left).
  destruct I as [<-|[<-|[<-|[]]]]; tauto.
Qed.
Local Abbreviation d := (rv_claim rp cc).
Local Abbreviation l := (cc_tlang cc).
Lemma objection2 k w' r' : Objection rp policy2 (registry2 k) d l w' r' -> r' = r.
Proof.
  destruct signed as (_ & _ & [Ac _] & _). intros [[I _] [V _]].
  apply rows2_in in I. destruct I as [I|[I|I]]; [now injection I|injection I as _ ->; easy|discriminate I].
Qed.
Lemma objects2 k : 1 <= k -> Objection rp policy2 (registry2 k) d l w r.
Proof.
  intro K. destruct (seats2 k l) as (_ & T & _).
  split; [|split; [exact objects|exact (trustR_known _ _ _ _ _ _ T)]]. split; [|exact same_claim].
  destruct k as [|k]; [lia|]. now left.
Qed.
Lemma accept2 : AccOn rp policy2 (registry2 3) d l a.
Proof.
  destruct signed as (_ & Cl & Ac & _). exists w.
  split; [split; [now right; left|exact Cl]|]. split; [exact Ac|]. split; [apply (seats2 3)|]. split.
  - intros [w' [x' [[I E] _]]]. apply rows2_in in I. destruct I as [I|[I|I]]; try discriminate I.
    injection I as _ ->. congruence.
  - intros (w' & o & I & _ & E & V & _). apply rows2_in in I.
    destruct I as [I|[I|I]]; [injection I as _ ->; congruence|injection I as _ ->; exact (V (proj1 Ac))|discriminate I].
Qed.
Lemma answered2 : Answered rp policy2 (registry2 3) d l r.
Proof.
  exists w, x. split; [split; [now right; right; left|exact names_r]|]. split.
  - apply (seats2 3).
  - destruct answer as [A|A]; [now left|right]. exists a. split; [exact A|exact accept2].
Qed.
Lemma decision2_at k : decision2 k = Some (match st_b rp policy2 (Some (registry2 k)) cc (env_t e) with
  | Withheld v => DWb (By_review v)
  | Admitted_as st => DTb (with_status tr st
      (future_min (env_t e) (tr_vu tr) (ends rp policy2 (Some (registry2 k)) cc (env_t e)))) end).
Proof.
  unfold decision2. rewrite (gate_b_at _ _ _ _ _ _ tr cc); [reflexivity|].
  apply releases_reissued; [|exact released]. apply policy_wf.
  destruct signed as (Sg & _). pose proof (signed_fields _ _ _ _ _ Sg) as (_ & B1 & B2 & B3 & _ & B5).
  pose proof (signed_fields _ _ _ _ _ signed_r) as (_ & P1 & P2 & P3 & _).
  split; [apply (small_u64 2); cbn; lia|].
  apply Forall_cons; [exact (seat_wf s _ _ _ _ B1 B3 B2 B5)|].
  apply Forall_cons; [exact (seat_wf s _ _ _ _ P1 P3 P2 B5)|apply Forall_nil].
Qed.
Theorem objection_and_answer :
  decision2 0 = Some (DTb (with_status tr Unreviewed_b (tr_vu tr))) /\
  decision2 1 = Some (DWb (By_review review_negative)) /\
  decision2 2 = Some (DWb (By_review review_negative)) /\
  decision2 3 = Some (DTb (with_status tr (Reviewed [entry_of a]) (Nat.min (tr_vu tr) U))).
Proof.
  assert (forall k, Has policy2 (Some (registry2 k)) (registry2 k)) as Hg by (intro k; now split).
  assert (forall k, 1 <= k <= 2 -> decision2 k = Some (DWb (By_review review_negative))) as Neg2.
  { intros k K. rewrite decision2_at.
    assert (Status rp policy2 (Some (registry2 k)) cc (env_t e) (Withheld review_negative)) as S.
    { exists (registry2 k). split; [apply Hg|]. exists r. split; [exists w; apply objects2; lia|].
      intros [w' [x' [[I _] _]]].
      destruct k as [|[|[|k]]]; [lia| | |lia]; cbn in I; intuition discriminate. }
    apply status_ref in S. now rewrite <- S. }
  split; [|split; [apply Neg2; lia|split; [apply Neg2; lia|]]].
  - rewrite decision2_at.
    assert (Status rp policy2 (Some (registry2 0)) cc (env_t e) (Admitted_as Unreviewed_b)) as S.
    { exists (registry2 0). split; [apply Hg|]. split.
      - intros [r' [[w' [[I _] _]] _]]. destruct I.
      - intros [r' [[w' [[I _] _]] _]]. destruct I. }
    pose proof (end_unreviewed _ _ _ _ _ (tr_vu tr) _ S (end_ok _ _ _ _ _ _)) as E.
    apply status_ref in S. now rewrite <- S, E.
  - rewrite decision2_at. destruct signed as (_ & _ & [Ac _] & T).
    destruct (only_accept rp policy2 (registry2 3) cc (env_t e) (tr_vu tr) a) as [-> ->]; try easy.
    + intros r' [[w' O] N]. apply objection2 in O. subst r'. exact (N answered2).
    + exact accept2.
    + intros r' [w' [[I _] [[V _] _]]]. apply rows2_in in I. destruct I as [I|[I|I]];
        [injection I as _ ->; easy|now injection I|discriminate I].
Qed.
End Witness.

(* ---------- NV_b (1): Reviewed is reachable exactly when somebody has signed an Accept ---------- *)
Theorem reviewed_is_reachable p rp Hash n e u i tr cc : let s := gp_scheme p in
  Releases p e u i tr cc ->
  ((exists id L g tr' V, let pi' := reissue (env_policy e) id L in
      Published s Hash n rp pi' g /\ Enc (fRegistry s) g /\ By (env_t e) g /\
      at_b (gate_b p rp (with_policy e pi') (Some g) u) i = Some (DTb tr') /\ trb_st tr' = Reviewed V) <->
   exists a, SignedAccept s Hash n rp cc (env_t e) a).
Proof.
  intros s R. split.
  - intros (id & L & g & tr' & V & P & K & B & A & S).
    destruct (reviewed_is_signed p rp _ _ u i tr' V A S) as (tr1 & cc1 & g' & w & a & R1 & E & I & F).
    injection E as <-. destruct F as (Cl & Ac & T & Ok & _).
    assert (WF_Policy s (reissue (env_policy e) id L)) as W.
    { destruct R1 as (h & items & _ & _ & _ & G & _).
      destruct (T4 p _ u h items G) as (sk & _ & (_ & W & _) & _). exact W. }
    destruct (releases_one _ _ _ _ _ _ _ _ R1 (releases_reissued p e u i tr cc id L W R)) as [_ ->].
    destruct (published_is_received _ _ _ _ _ _ _ P B) as (_ & _ & _ & Rows & _).
    destruct (Rows _ I) as [[Ad Wn] _]. specialize (Wn (proj1 Ac)).
    specialize (B _ I). cbn [row_w] in B. cbn [with_policy env_t] in T.
    exists a. split; [split; [exact (report_enc s g w a K I)|now split]|].
    split; [exact Cl|]. split; [exact Ac|]. lia.
  - intros [a A]. assert (bounded_digest s (id_nat (@mkId PolicyTag 0))) as B.
    { unfold bounded_digest, bounded_width. cbn [id_nat].
      apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. }
    destruct (accept_opens p rp Hash n e u i tr cc a (mkId 0) R A B) as (P & K & T & D).
    exists (mkId 0). do 4 eexists. split; [exact P|]. split; [exact K|]. split; [exact T|].
    split; [exact D|reflexivity].
Qed.

(* ---------- NV_b (3): the translation of NV_a(i) ---------- *)
Definition tr_w : TransOut := mkTrans (mkId 2) (mkId 1) (mkId 10) 0 1 (mkId 2) gs0 Unreviewed
  (mkId 9) (mkId 3) (mkId 4) None 100.
Definition q_w (kid : Digest) : QuoteOut := mkQuote (mkId 1) [1576] (mkId 1) 0 1 (mkId 10) (mkId 20)
  (mkId 30) 0 kid (mkId 1) NoClaim 100.
Definition cc_w : CC := mkCC (mkId 10) 0 1 [1576] (mkId 2) gs0 (mkId 3) (mkId 4) None.
Theorem NV_a_i_releases p : 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  exists br bs bp, Releases p (env_i br) (unit_T bs bp) 1 tr_w cc_w.
Proof.
  destruct p as [s nmax g dsk dtp prs kid]. intros Hs [GB1 GB2] [Dsk [[bp Dtp] [br Prs]]] Hn.
  cbn [gp_scheme gp_nmax gp_gbw gp_dec_sk gp_dec_tp gp_parseT] in *.
  destruct nmax as [|[|k]]; [lia|lia|].
  destruct (Dsk sk1 ltac:(cbn; tauto)) as [b1 D1].
  assert (G0 : g [1576] true true 0 = Some true) by (apply GB1; [discriminate | exact valid_w1]).
  assert (G1 : g [1576] true true 1 = Some true)
    by (apply (GB2 [1576] true); [discriminate | exact valid_w1]).
  assert (PF : preflight (mkGateParams s (S (S k)) g dsk dtp prs kid) M1 Pi_w c_w t_w sk1 = None).
  { unfold preflight. cbv -[dig_b]. nv_dig Hs. cbv.
    destruct (g [1576] true true 0) as [[|]|], (g [1576] true true 1) as [[|]|]; reflexivity. }
  exists br, b1, bp, (mkHeader (mkId 1) (kid M1) (mkId 1) c_w t_w),
    [mkItem (mkId 1) KQ (DQ (q_w (kid M1))); mkItem (mkId 2) (KT (mkId 1)) (DT tr_w)],
    (mkItem (mkId 2) (KT (mkId 1)) (DT tr_w)), 0, (q_w (kid M1)).
  split; [|now repeat split].
  unfold env_i. rewrite (gate_unfold (mkGateParams s (S (S k)) g dsk dtp prs kid)
    M1 Pi_w [Pi_w] [r_w br] c_w t_w (unit_T b1 bp) sk1 D1 PF).
  cbv -[admitT dig_b]. rewrite G0, G1. cbv -[admitT dig_b].
  unfold admitT. cbv -[finishT dig_b]. rewrite Dtp. cbv -[finishT dig_b].
  unfold finishT. cbv -[dig_b segmentsb]. nv_dig Hs. rewrite Prs.
  cbv -[dig_b]. rewrite G0. cbv. reflexivity.
Qed.

Print Assumptions gate_a_reissued.
Print Assumptions reviewed_is_signed.
Print Assumptions accept_opens.
Print Assumptions history_is_published.
Print Assumptions objection_and_answer.
Print Assumptions reviewed_is_reachable.
Print Assumptions NV_a_i_releases.
