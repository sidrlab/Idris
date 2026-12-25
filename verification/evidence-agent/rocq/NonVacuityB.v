(* W9. Non-vacuity of E0b, the section on it in research/evidence-agent/E0B.md at the tag e0b-frozen
   (DECISION §63): NV_b (1)-(3), SIGN, NV_sat_b with its witness, and the countermodel KR-03 of the
   former NV_b. The scheme of NV_b is the scheme of the parameters, s := gp_scheme p. *)
From Stdlib Require Import String List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types InputSpec
  GenericSpec TextSpec TextRefl ManifestSpec ManifestAlg ManifestRefl PageAlg InputAlg PepAlg
  AdmissibleA AdmissibleAUnique
  GateA GateASound NonVacuitySpec NonVacuityA CodecSpec CodecAlg CodecTypesAlg CodecRefl
  CodecTypesRefl TheoremsCodec TheoremsEnc GenericAlg OrderInstances ReviewSpec AdmissibleB
  ViewSpecB CodecSpecB RegistrySpec StatementsB CodecTypesAlgB CodecTypesReflB ReviewAlg ReviewRefl
  GateB TheoremsEncB TheoremsForce TheoremsStatus GateBSound TheoremsCons TheoremsRegistry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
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
Lemma releases_reissued p e u i tr cc id L :
  WF_Policy (gp_scheme p) (reissue (env_policy e) id L) -> Releases (gate_a p e u) i tr cc ->
  Releases (gate_a p (with_policy e (reissue (env_policy e) id L)) u) i tr cc.
Proof.
  intros W (h & items & x & j & q & G & I & D & J & ->).
  exists (mkHeader (h_uid h) (h_kid h) id (h_c h) (h_t h)), (map (stamp id) items), (stamp id x), j,
    (stamp_q id q).
  split; [now apply gate_a_reissued|]. rewrite !nth_error_map, I, J.
  split; [reflexivity|]. split; [cbn; now rewrite D|]. now split.
Qed.
(* At most one translation stands at a place. *)
Lemma releases_one p e u i tr tr' cc cc' :
  Releases (gate_a p e u) i tr cc -> Releases (gate_a p e u) i tr' cc' ->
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
Lemma gate_b_at p pb e rv u i tr cc : Releases (gate_a p e u) i tr cc ->
  at_b (gate_b p pb e rv u) i = Some (match st_b pb (env_policy e) rv cc (env_t e) with
    | Withheld w => DWb (By_review w)
    | Admitted_as st => DTb (with_status tr st
        (end_b pb (env_policy e) rv cc (env_t e) (tr_vu tr))) end).
Proof.
  intros (h & items & x & j & q & G & I & D & J & ->).
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (basis_found items j _ q (admissible_items_nodup p e u h items T) J) as B.
  unfold gate_b, at_b. rewrite G. cbn [review]. rewrite on_items_nth, I. cbn [option_map ib_dec].
  rewrite D. cbn [dec_b]. now rewrite B.
Qed.
Lemma released_from_a p pb e rv u i tr' : at_b (gate_b p pb e rv u) i = Some (DTb tr') ->
  exists tr cc, Releases (gate_a p e u) i tr cc.
Proof.
  unfold gate_b, at_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|discriminate].
  cbn [review]. rewrite on_items_nth. destruct (nth_error items i) as [x|] eqn:I; [|discriminate].
  cbn [option_map ib_dec]. destruct (item_dec x) as [q|tr|w] eqn:D; [discriminate| |discriminate].
  intros _. destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & _).
  exists tr, (cc_of q tr), h, items, x, j, q. now repeat split.
Qed.

(* ---------- Reviewed needs an Accept signed by a key that fits the policy ---------- *)
Theorem reviewed_is_signed p pb e rv u i tr' V :
  at_b (gate_b p pb e rv u) i = Some (DTb tr') -> trb_st tr' = Reviewed V ->
  exists tr cc g w a, Releases (gate_a p e u) i tr cc /\ rv = Some g /\ In (RowR w a) (reg_rows g) /\
    let c := rep_core a in
    rc_claim c = rv_claim pb cc /\ Accepts (cc_tlang cc) a /\ env_t e < rc_exp c /\
    rv_sig_ok pb (rc_key c) (BodyR c) (rep_sig a) = true /\
    bounded_digest (gp_scheme p) (id_nat (rc_key c)) /\
    bounded_digest (gp_scheme p) (id_nat (rc_proto c)).
Proof.
  intros A S. destruct (released_from_a p pb e rv u i tr' A) as (tr & cc & R).
  rewrite (gate_b_at p pb e rv u i tr cc R) in A.
  destruct (st_b pb (env_policy e) rv cc (env_t e)) as [w|st] eqn:B; [discriminate|].
  injection A as <-. cbn [with_status trb_st] in S. subst st. symmetry in B. apply status_ref in B.
  apply reviewed_is_held in B. destruct B as (g & [-> _] & N & H).
  destruct V as [|[pr id] V]; [easy|]. destruct (proj1 (H pr id) (or_introl eq_refl))
    as (w & a & _ & _ & [I C] & Ac & Lg & [Sg [b [Gr _]]] & X & _).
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
Lemma only_accept pb pi g cc t cap a : reg_ppid g = policy_id pi ->
  (forall r, ~ Neg pb pi cc g r) -> AccOn pb pi g (rv_claim pb cc) (cc_tlang cc) a ->
  (forall r, AccOn pb pi g (rv_claim pb cc) (cc_tlang cc) r -> r = a) -> t < rc_exp (rep_core a) ->
  st_b pb pi (Some g) cc t = Admitted_as (Reviewed [entry_of a]) /\
  end_b pb pi (Some g) cc t cap = Nat.min cap (rc_exp (rep_core a)).
Proof.
  intros P N A One X. assert (Has pi (Some g) g) as Hg by now split.
  assert (ValidAcc pb pi cc t g a) as Va by now split. split.
  - symmetry. apply status_ref. exists g. split; [exact Hg|]. split; [intros [r Q]; exact (N r Q)|].
    split; [discriminate|]. split; [exact I|]. intro x. cbn [In]. split.
    + intros [<-|[]]. now exists a.
    + intros [r [[Ar _] ->]]. left. now rewrite (One r Ar).
  - apply (end_unique pb pi (Some g) cc t cap); [apply end_ok|]. split; [apply Nat.le_min_l|]. split.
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
Lemma signed_fields s Hash n pb a : SignedR s Hash n pb a -> let c := rep_core a in
  bounded_digest s (id_nat (repid a)) /\ bounded (id_nat (rc_reviewer c)) /\
  bounded_digest s (id_nat (rc_proto c)) /\ bounded_digest s (id_nat (rc_key c)) /\
  bounded (rc_iss c) /\ bounded (rc_exp c).
Proof.
  intros [(R & (_ & _ & B & P & K & _ & I & X & _) & _) _]. now repeat split.
Qed.

Section Witness.
Variables (p : GateParams) (pb : ReviewParams) (Hash : Bytes -> Bytes) (n : nat).
Variables (e : Env) (u : RawUnit) (i : nat) (tr : TransOut) (cc : CC) (a : Report) (id : PolicyId).
Local Abbreviation s := (gp_scheme p).
Local Abbreviation U := (rc_exp (rep_core a)).
Local Abbreviation w := (rc_iss (rep_core a)).
Hypothesis released : Releases (gate_a p e u) i tr cc.
Hypothesis signed : SignedAccept s Hash n pb cc (env_t e) a.
Hypothesis id_fits : bounded_digest s (id_nat id).
Lemma policy_wf L : bounded_list (bounded_auth s) L -> WF_Policy s (reissue (env_policy e) id L).
Proof.
  intro K. destruct released as (h & items & _ & _ & _ & G & _).
  destruct (T4 p e u h items G) as (sk & _ & (_ & W & _) & _). now apply wf_reissued.
Qed.

(* ---------- One row: the Accept ---------- *)
Definition policy1 : Policy := reissue (env_policy e) id [seat_of a U].
Definition registry1 : Registry := mkRegistry id [] [RowR w a].
Theorem accept_opens : PublishedBy s Hash n pb (env_t e) policy1 registry1 /\
  at_b (gate_b p pb (with_policy e policy1) (Some registry1) u) i =
    Some (DTb (with_status tr (Reviewed [entry_of a]) (Nat.min (tr_vu tr) U))).
Proof.
  destruct signed as (Sg & Cl & [Ac Lg] & Wn). pose proof Sg as (Ea & Ad & Ok).
  pose proof (signed_fields _ _ _ _ _ Sg) as (_ & B1 & B2 & B3 & B4 & B5).
  pose proof (seat_wf s _ _ _ _ B1 B3 B2 B5) as Bs.
  assert (forall g, reg_editors g = [] -> forall k, ~ RevK policy1 g k) as V.
  { intros g E k. apply none_revoked. rewrite E. now intros b [<-|[]]. }
  pose proof (grant_one (rc_reviewer (rep_core a)) (rc_key (rep_core a)) (rc_proto (rep_core a)) U) as G.
  assert (forall g l, reg_editors g = [] -> TrustR pb policy1 g w a l) as Tr
    by (intros g l E; split; [exact Ok|]; apply (seated _ _ _ _ _ _ U); [now apply V|lia|exact G]).
  split; [split; [|split]|].
  - apply (published_row s Hash n pb policy1 (mkRegistry id [] []) (RowR w a)).
    + apply published_empty; [reflexivity| |reflexivity]. now intros b c [<-|[]] [<-|[]].
    + split; [easy|]. split; [split; [exact Ad|]; intros _; lia|]. split; [now apply Tr|].
      now intros _ (w' & o & [] & _).
  - intros x [<-|[]]. exact (proj1 Wn).
  - split; [exact id_fits|]. split; [split; [exact (small_u64 0 (Nat.le_0_l 32))|constructor]|].
    split; [apply (small_u64 1); cbn; lia|]. constructor; [now split|constructor].
  - rewrite (gate_b_at _ _ _ _ _ _ tr cc).
    2: { apply releases_reissued; [|exact released]. apply policy_wf.
         split; [apply (small_u64 1); cbn; lia|]. constructor; [exact Bs|constructor]. }
    cbn [with_policy env_policy env_t].
    destruct (only_accept pb policy1 registry1 cc (env_t e) (tr_vu tr) a) as [-> ->]; try easy.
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
Hypothesis signed_r : SignedR s Hash n pb r.
Hypothesis same_claim : rc_claim (rep_core r) = rv_claim pb cc.
Hypothesis objects : rc_verdict (rep_core r) <> Accept.
Hypothesis other_person : rc_reviewer (rep_core a) <> rc_reviewer (rep_core r).
Hypothesis other_address : repid r <> repid a.
Hypothesis signed_x : SignedE s pb x.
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
  at_b (gate_b p pb (with_policy e policy2) (Some (registry2 k)) u) i.
Lemma not_revoked2 k key : ~ RevK policy2 (registry2 k) key.
Proof. apply none_revoked. now intros b [<-|[<-|[<-|[]]]]. Qed.
Lemma one_owner2 k : Owned policy2 (registry2 k).
Proof.
  destruct owners as (K1 & K2 & K3).
  intros b c [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]]; cbn; intro E; try congruence;
    first [now apply K2|now apply K3|symmetry; now apply K2|symmetry; now apply K3].
Qed.
(* The three rows are trusted, whatever language is asked for. *)
Lemma seats2 k l : TrustR pb policy2 (registry2 k) w a l /\ TrustR pb policy2 (registry2 k) w r l /\
  TrustE pb policy2 (registry2 k) w x r l.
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
Lemma history_is_published k : PublishedBy s Hash n pb (env_t e) policy2 (registry2 k).
Proof.
  destruct signed as (Sg & Cl & [Ac Lg] & Wn). pose proof Sg as (Ea & Ad & Ok).
  pose proof signed_r as (Er & Adr & Okr). pose proof signed_x as (Ex & Okx).
  pose proof (signed_fields _ _ _ _ _ Sg) as (_ & _ & _ & _ & B4 & B5).
  pose proof (signed_fields _ _ _ _ _ signed_r) as (_ & _ & P2 & _). split; [|split].
  - assert (Published s Hash n pb policy2 (registry2 0)) as S0
      by (apply published_empty; [reflexivity|apply one_owner2|reflexivity]).
    assert (Published s Hash n pb policy2 (registry2 1)) as S1.
    { apply (published_row _ _ _ _ _ _ (RowR w r) S0). split; [easy|]. split; [split; [exact Adr|easy]|].
      split; [apply (seats2 0)|easy]. }
    assert (Published s Hash n pb policy2 (registry2 2)) as S2.
    { apply (published_row _ _ _ _ _ _ (RowR w a) S1). split.
      { intros y [<-|[]]. split; [apply Nat.le_refl|]. cbn. congruence. }
      split; [split; [exact Ad|]; intros _; lia|]. split; [apply (seats2 1)|].
      intros _ (w' & o & [Q|[]] & _ & E & _). injection Q as _ <-. congruence. }
    assert (Published s Hash n pb policy2 (registry2 3)) as S3.
    { apply (published_row _ _ _ _ _ _ (RowE w x) S2). split.
      { intros y [<-|[<-|[]]]; (split; [apply Nat.le_refl|easy]). }
      exists r. split; [|apply (seats2 2)]. split; [exists w; now left|]. split; [now symmetry|].
      intros new A. assert (new = repid a) as -> by (destruct answer; congruence).
      split; [congruence|]. exists w, a. split; [now right; left|]. split; [reflexivity|].
      split; [congruence|]. intros _. lia. }
    destruct k as [|[|[|k]]]; try assumption. unfold registry2. cbn [firstn]. rewrite firstn_nil. exact S3.
  - intros y J. cbn [reg_rows registry2] in J.
    assert (In y [RowR w r; RowR w a; RowE w x]) as I
      by (rewrite <- (firstn_skipn k); apply in_or_app; now left).
    destruct I as [<-|[<-|[<-|[]]]]; exact (proj1 Wn).
  - assert (Forall (Enc (fRegRow s)) [RowR w r; RowR w a; RowE w x]) as F.
    { apply Forall_cons; [now split|]. apply Forall_cons; [now split|].
      apply Forall_cons; [now split|apply Forall_nil]. }
    split; [exact id_fits|]. split; [split|split].
    + apply (small_u64 1); cbn; lia.
    + constructor; [|constructor]. destruct Ex as ((_ & _ & X3 & X4 & _) & _).
      exact (seat_wf s _ _ _ _ X3 X4 P2 B5).
    + assert (length (firstn k [RowR w r; RowR w a; RowE w x]) <= 32) as L
        by (rewrite length_firstn; cbn [length]; lia). exact (small_u64 _ L).
    + rewrite <- (firstn_skipn k) in F. apply Forall_app in F. exact (proj1 F).
Qed.
Lemma rows2_in k y : In y (reg_rows (registry2 k)) -> y = RowR w r \/ y = RowR w a \/ y = RowE w x.
Proof.
  intro J. cbn [reg_rows registry2] in J.
  assert (In y [RowR w r; RowR w a; RowE w x]) as I
    by (rewrite <- (firstn_skipn k); apply in_or_app; now left).
  destruct I as [<-|[<-|[<-|[]]]]; tauto.
Qed.
Local Abbreviation d := (rv_claim pb cc).
Local Abbreviation l := (cc_tlang cc).
Lemma objection2 k w' r' : Objection pb policy2 (registry2 k) d l w' r' -> r' = r.
Proof.
  destruct signed as (_ & _ & [Ac _] & _). intros [[I _] [V _]].
  apply rows2_in in I. destruct I as [I|[I|I]]; [now injection I|injection I as _ ->; easy|discriminate I].
Qed.
Lemma objects2 k : 1 <= k -> Objection pb policy2 (registry2 k) d l w r.
Proof.
  intro K. destruct (seats2 k l) as (_ & T & _).
  split; [|split; [exact objects|exact (trustR_known _ _ _ _ _ _ T)]]. split; [|exact same_claim].
  destruct k as [|k]; [lia|]. now left.
Qed.
Lemma accept2 : AccOn pb policy2 (registry2 3) d l a.
Proof.
  destruct signed as (_ & Cl & Ac & _). exists w.
  split; [split; [now right; left|exact Cl]|]. split; [exact Ac|]. split; [apply (seats2 3)|]. split.
  - intros [w' [x' [[I E] _]]]. apply rows2_in in I. destruct I as [I|[I|I]]; try discriminate I.
    injection I as _ ->. congruence.
  - intros (w' & o & I & _ & E & V & _). apply rows2_in in I.
    destruct I as [I|[I|I]]; [injection I as _ ->; congruence|injection I as _ ->; exact (V (proj1 Ac))|
      discriminate I].
Qed.
Lemma answered2 : Answered pb policy2 (registry2 3) d l r.
Proof.
  exists w, x. split; [split; [now right; right; left|exact names_r]|]. split.
  - apply (seats2 3).
  - destruct answer as [A|A]; [now left|right]. exists a. split; [exact A|exact accept2].
Qed.
Lemma decision2_at k : decision2 k = Some (match st_b pb policy2 (Some (registry2 k)) cc (env_t e) with
  | Withheld v => DWb (By_review v)
  | Admitted_as st => DTb (with_status tr st
      (end_b pb policy2 (Some (registry2 k)) cc (env_t e) (tr_vu tr))) end).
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
    assert (Status pb policy2 (Some (registry2 k)) cc (env_t e) (Withheld review_negative)) as S.
    { exists (registry2 k). split; [apply Hg|]. exists r. split; [exists w; apply objects2; lia|].
      intros [w' [x' [[I _] _]]].
      destruct k as [|[|[|k]]]; [lia| | |lia]; cbn in I; intuition discriminate. }
    apply status_ref in S. now rewrite <- S. }
  split; [|split; [apply Neg2; lia|split; [apply Neg2; lia|]]].
  - rewrite decision2_at.
    assert (Status pb policy2 (Some (registry2 0)) cc (env_t e) (Admitted_as Unreviewed_b)) as S.
    { exists (registry2 0). split; [apply Hg|]. split.
      - intros [r' [[w' [[I _] _]] _]]. destruct I.
      - intros [r' [[w' [[I _] _]] _]]. destruct I. }
    pose proof (end_unreviewed _ _ _ _ _ (tr_vu tr) _ S (end_ok _ _ _ _ _ _)) as E.
    apply status_ref in S. now rewrite <- S, E.
  - rewrite decision2_at. destruct signed as (_ & _ & [Ac _] & T).
    destruct (only_accept pb policy2 (registry2 3) cc (env_t e) (tr_vu tr) a) as [-> ->]; try easy.
    + intros r' [[w' O] N]. apply objection2 in O. subst r'. exact (N answered2).
    + exact accept2.
    + intros r' [w' [[I _] [[V _] _]]]. apply rows2_in in I. destruct I as [I|[I|I]];
        [injection I as _ ->; easy|now injection I|discriminate I].
Qed.
End Witness.

(* ---------- NV_b (1): Reviewed is reachable exactly when somebody has signed an Accept ---------- *)
(* Every Accept of Acc(cc,t) opens the translation, with any pid that fits. *)
Theorem reviewed_is_reachable p pb Hash n e u i tr cc : let s := gp_scheme p in let t := env_t e in
  Releases (gate_a p e u) i tr cc ->
  ((exists id L g tr' V, let pi' := reissue (env_policy e) id L in
      PublishedBy s Hash n pb t pi' g /\
      at_b (gate_b p pb (with_policy e pi') (Some g) u) i = Some (DTb tr') /\ trb_st tr' = Reviewed V) <->
   exists a, SignedAccept s Hash n pb cc t a) /\
  forall a id, SignedAccept s Hash n pb cc t a -> bounded_digest s (id_nat id) ->
    exists L g, let pi' := reissue (env_policy e) id L in
      PublishedBy s Hash n pb t pi' g /\
      at_b (gate_b p pb (with_policy e pi') (Some g) u) i = Some (DTb (with_status tr
        (Reviewed [(rc_proto (rep_core a), repid a)]) (Nat.min (tr_vu tr) (rc_exp (rep_core a))))).
Proof.
  intros s t R.
  assert (forall a id, SignedAccept s Hash n pb cc t a -> bounded_digest s (id_nat id) ->
    exists L g, let pi' := reissue (env_policy e) id L in PublishedBy s Hash n pb t pi' g /\
      at_b (gate_b p pb (with_policy e pi') (Some g) u) i = Some (DTb (with_status tr
        (Reviewed [entry_of a]) (Nat.min (tr_vu tr) (rc_exp (rep_core a)))))) as Opens.
  { intros a id A B. do 2 eexists. exact (accept_opens p pb Hash n e u i tr cc a id R A B). }
  split; [|exact Opens]. split.
  - intros (id & L & g & tr' & V & (P & B & K) & A & S).
    destruct (reviewed_is_signed p pb _ _ u i tr' V A S) as (tr1 & cc1 & g' & w & a & R1 & E & I & F).
    injection E as <-. destruct F as (Cl & Ac & T & Ok & _).
    assert (WF_Policy s (reissue (env_policy e) id L)) as W.
    { destruct R1 as (h & items & _ & _ & _ & G & _).
      destruct (T4 p _ u h items G) as (sk & _ & (_ & W & _) & _). exact W. }
    destruct (releases_one _ _ _ _ _ _ _ _ R1 (releases_reissued p e u i tr cc id L W R)) as [_ ->].
    destruct (published_is_received _ _ _ _ _ _ _ P B) as (_ & _ & _ & Rows & _).
    destruct (Rows _ I) as [[Ad Wn] _]. specialize (Wn (proj1 Ac)).
    specialize (B _ I). cbn [row_w] in B. cbn [with_policy env_t] in T. fold t in T.
    exists a. split; [split; [exact (report_enc s g w a K I)|now split]|].
    split; [exact Cl|]. split; [exact Ac|]. lia.
  - intros [a A]. destruct (Opens a (mkId 0) A (zero_fits _)) as (L & g & P & D).
    exists (mkId 0), L, g. do 2 eexists. split; [exact P|]. split; [exact D|reflexivity].
Qed.

(* ---------- NV_b (2): an objection withholds until the answer to it ---------- *)
(* One policy and one list of editors serve the four registries, all rows are admitted at one moment. *)
Theorem objection_is_answered p pb Hash n e u i tr cc a r x :
  let s := gp_scheme p in let t := env_t e in
  Releases (gate_a p e u) i tr cc -> SignedAccept s Hash n pb cc t a ->
  (* r is a signed negative report of another reviewer on the same translation. *)
  SignedR s Hash n pb r -> rc_claim (rep_core r) = rc_claim (rep_core a) ->
  rc_verdict (rep_core r) <> Accept -> rc_reviewer (rep_core r) <> rc_reviewer (rep_core a) ->
  repid r <> repid a ->
  (* x is a signed answer to it. *)
  SignedE s pb x -> ec_target (ev_core x) = repid r ->
  ec_act (ev_core x) = Withdraw \/ ec_act (ev_core x) = Supersede (repid a) ->
  (* A key belongs to one person. *)
  rc_key (rep_core r) <> rc_key (rep_core a) ->
  (ec_key (ev_core x) = rc_key (rep_core a) -> ec_actor (ev_core x) = rc_reviewer (rep_core a)) ->
  (ec_key (ev_core x) = rc_key (rep_core r) -> ec_actor (ev_core x) = rc_reviewer (rep_core r)) ->
  (* Some pid fits, and each one that fits will do. *)
  (exists id : PolicyId, bounded_digest s (id_nat id)) /\
  forall id, bounded_digest s (id_nat id) ->
  exists L editors w, let pi' := reissue (env_policy e) id L in
    let on rows d := let g := mkRegistry id editors rows in PublishedBy s Hash n pb t pi' g /\
      at_b (gate_b p pb (with_policy e pi') (Some g) u) i = Some d in
    on [] (DTb (with_status tr Unreviewed_b (tr_vu tr))) /\
    on [RowR w r] (DWb (By_review review_negative)) /\
    on [RowR w r; RowR w a] (DWb (By_review review_negative)) /\
    on [RowR w r; RowR w a; RowE w x] (DTb (with_status tr
      (Reviewed [(rc_proto (rep_core a), repid a)]) (Nat.min (tr_vu tr) (rc_exp (rep_core a))))).
Proof.
  intros s t R A Sr C V W D Sx N Act K1 K2 K3. split; [exists (mkId 0); apply zero_fits|]. intros id B.
  assert (rc_claim (rep_core r) = rv_claim pb cc) as C' by (rewrite C; apply A).
  assert (rc_reviewer (rep_core a) <> rc_reviewer (rep_core r)) as W' by congruence.
  pose proof (history_is_published p pb Hash n e cc a id A B r x Sr C' V W' D Sx N Act
    (conj K1 (conj K2 K3))) as H.
  destruct (objection_and_answer p pb Hash n e u i tr cc a id R A B r x Sr C' V W' D Sx N Act
    (conj K1 (conj K2 K3)))
    as (D0 & D1 & D2 & D3).
  exists [seat_of a (rc_exp (rep_core a)); seat_of r (rc_exp (rep_core a))], (editors2 a r x),
    (rc_iss (rep_core a)).
  exact (conj (conj (H 0) D0) (conj (conj (H 1) D1) (conj (conj (H 2) D2) (conj (H 3) D3)))).
Qed.

(* ---------- NV_b (3): the translation of NV_a (i) ---------- *)
Definition tr_w : TransOut := mkTrans (mkId 2) (mkId 1) (mkId 10) 0 1 (mkId 2) gs0 Unreviewed
  (mkId 9) (mkId 3) (mkId 4) None 100.
Definition q_w (kid : Digest) : QuoteOut := mkQuote (mkId 1) [1576] (mkId 1) 0 1 (mkId 10) (mkId 20)
  (mkId 30) 0 kid (mkId 1) NoClaim 100.
Theorem NV_a_i_releases p : 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  exists br bs bp, Releases (gate_a p (env_i br) (unit_T bs bp)) 1 tr_w cc0.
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

Theorem NV_b_holds p pb Hash n : let s := gp_scheme p in
  1 <= hash_bytes s -> 2 <= gp_nmax p -> NV_GB p -> NV_DEC p -> NV_SIG_b s Hash n pb ->
  exists e g u i tr V, PublishedBy s Hash n pb (env_t e) (env_policy e) g /\
    at_b (gate_b p pb e (Some g) u) i = Some (DTb tr) /\ trb_st tr = Reviewed V.
Proof.
  intros s L N G D [a A]. destruct (NV_a_i_releases p L G D N) as (br & bs & bp & R).
  destruct (proj2 (reviewed_is_reachable p pb Hash n _ _ _ _ _ R) a (mkId 0) A (zero_fits _))
    as (l & g & P & At).
  exists (with_policy (env_i br) (reissue (env_policy (env_i br)) (mkId 0) l)), g, (unit_T bs bp), 1.
  do 2 eexists. split; [exact P|]. split; [exact At|reflexivity].
Qed.

(* ---------- The releases of NV_a (i)-(iv) stay with a registry without reports ---------- *)
Theorem NV_a_with_reviews p pb : 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  let quiet e g := reg_ppid g = policy_id (env_policy e) /\
    forall w rp, ~ In (RowR w rp) (reg_rows g) in
  let quotes e u q := forall g, quiet e g -> exists h items x,
    gate_b p pb e (Some g) u = UnitOkB h items /\ In x items /\ ib_dec x = DQb q in
  (exists e u h q tau, trb_st tau = Unreviewed_b /\ forall g, quiet e g ->
    gate_b p pb e (Some g) u = UnitOkB h
      [mkItemB (mkId 1) KQ (DQb q); mkItemB (mkId 2) (KT (mkId 1)) (DTb tau)]) /\
  (exists e u q f a ids, quotes e u q /\ q_page q = Verified f [a] ids) /\
  (NV_FR p -> exists e u q, quotes e u q /\ q_aoff q <> q_off q /\
    exists en, In en (entries (env_m e)) /\ eid en = q_ev q /\
      gp_gbw p (win en) (sotb en) (eotb en) (length (cl en) + q_off q) = None /\
      In (base en + q_off q) (att en)) /\
  (exists e u q f a1 a2 ids, quotes e u q /\ q_page q = Verified f [a1; a2] ids /\ a1 <> a2).
Proof.
  intros L G D N quiet quotes.
  assert (forall e u q, HasQuote (gate_a p e u) q -> quotes e u q) as Q.
  { intros e u q (h & items & E & x & I & Dx) g [P R]. rewrite (CONS_1_no_reports p pb e g u P R), E.
    exists h, (on_items iota_dec items), (mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))).
    split; [reflexivity|]. split; [|cbn; now rewrite Dx].
    exact (in_map (fun y => mkItemB (item_pid y) (item_kind y) (iota_dec (item_dec y))) items x I). }
  split; [|split; [|split]].
  - destruct (NV_a_i_holds p L G D N) as (e & u & h & q & tau & E & S). exists e, u, h, q. eexists.
    split; [|intros g [P R]; rewrite (CONS_1_no_reports p pb e g u P R), E; reflexivity].
    cbn. now destruct (tr_st tau).
  - destruct (NV_a_ii_holds p L G D N) as (e & u & q & f & a & ids & H & E).
    exists e, u, q, f, a, ids. split; [now apply Q|exact E].
  - intro F. destruct (NV_a_iii_holds p L G D N F) as (e & u & q & H & E). exists e, u, q.
    split; [now apply Q|exact E].
  - destruct (NV_a_iv_holds p L G D N) as (e & u & q & f & a1 & a2 & ids & H & E).
    exists e, u, q, f, a1, a2, ids. split; [now apply Q|exact E].
Qed.

(* ---------- KR-03: the only key that signs does not fit the scheme ---------- *)
Definition kr03 (s : Scheme) (claim : CC -> Digest) : ReviewParams :=
  mkReviewParams claim (fun k _ _ => id_nat k =? 2 ^ (8 * hash_bytes s)).
Theorem kr03_meets_the_old_premise s claim : NV_SIG (rv_sig_ok (kr03 s claim)).
Proof. exists (mkId (2 ^ (8 * hash_bytes s))). intro b. exists []. apply Nat.eqb_refl. Qed.
Theorem kr03_is_never_reviewed p claim e rv u i tr V :
  at_b (gate_b p (kr03 (gp_scheme p) claim) e rv u) i = Some (DTb tr) -> trb_st tr <> Reviewed V.
Proof.
  intros A S. destruct (reviewed_is_signed p _ e rv u i tr V A S)
    as (_ & _ & _ & _ & a & _ & _ & _ & _ & _ & _ & Ok & K & _).
  apply Nat.eqb_eq in Ok. unfold bounded_digest, bounded_width in K. rewrite Ok in K. lia.
Qed.
Theorem kr03_has_no_signed_accept s Hash n claim cc t a :
  ~ SignedAccept s Hash n (kr03 s claim) cc t a.
Proof.
  intros [Sg _]. pose proof (signed_fields _ _ _ _ _ Sg) as (_ & _ & _ & K & _).
  destruct Sg as (_ & _ & Ok). apply Nat.eqb_eq in Ok.
  unfold bounded_digest, bounded_width in K. rewrite Ok in K. lia.
Qed.
Corollary kr03_refutes_NV_SIG_b s Hash n claim : ~ NV_SIG_b s Hash n (kr03 s claim).
Proof. intros [a A]. exact (kr03_has_no_signed_accept s Hash n claim cc0 1 a A). Qed.

(* ---------- SIGN: whoever has a key signs every encodable row that names it ---------- *)
Lemma digest_fits s Hash n m v : HashOk s Hash -> bounded_digest s (digestB s Hash n m v).
Proof.
  intro H. unfold digestB, bounded_digest, bounded_width. rewrite <- pow256, <- (H (objB s n m v)).
  apply be_value_bound.
Qed.
(* The address of a policy covers its authorities and not its pid, so the policy of NV_b can carry
   its own address. *)
Definition policy_address s Hash n (pi : Policy) : PolicyId :=
  mkId (digestB s Hash n (Old LPolicy) (tuple (policy_rest s) pi)).
Theorem policy_carries_its_address s Hash n pi L : HashOk s Hash ->
  let id := policy_address s Hash n (reissue pi (mkId 0) L) in
  policy_address s Hash n (reissue pi id L) = id /\ bounded_digest s (id_nat id).
Proof. intro H. split; [reflexivity|now apply digest_fits]. Qed.
(* verify is the check of a signature inside sig_ok, sign the signatures of the owner of the key pk. *)
Section Owner.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (verify : Bytes -> Bytes -> Bytes -> bool).
Variables (pb : ReviewParams) (pk : Bytes) (sign : Bytes -> Bytes).
Hypothesis hash_ok : HashOk s Hash.
Hypothesis sig_ok : SigOk s Hash n verify pb.
Hypothesis owner : forall m, verify pk m (sign m) = true.
Hypothesis pk_fits : bounded (length pk).
Hypothesis sig_fits : forall m, bounded (length (sig_bytes pk (sign m))).
Lemma owner_signs b :
  rv_sig_ok pb (key_id s Hash n pk) b (sig_bytes pk (sign (body_obj s n b))) = true.
Proof.
  apply sig_ok. exists pk, (sign (body_obj s n b)). split; [exact pk_fits|]. split; [|now repeat split].
  apply Nat.le_lt_trans with (2 := sig_fits (body_obj s n b)). unfold sig_bytes. cbn [enc fBytes].
  rewrite !length_app, !be_length. lia.
Qed.
Lemma owner_signs_any_row :
  (forall c, Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk ->
    exists rp, rep_core rp = c /\ SignedR s Hash n pb rp) /\
  (forall c, Enc (fEventCore s) c -> ec_key c = key_id s Hash n pk ->
    exists e, ev_core e = c /\ SignedE s pb e).
Proof.
  split; intros c E K.
  - exists (mkReport (report_id s Hash n c) c (sig_bytes pk (sign (body_obj s n (BodyR c))))).
    split; [reflexivity|]. pose proof (owner_signs (BodyR c)) as Ok. rewrite <- K in Ok.
    split; [|split; [reflexivity|exact Ok]].
    split; [now apply digest_fits|]. split; [exact E|apply sig_fits].
  - exists (mkEvent c (sig_bytes pk (sign (body_obj s n (BodyE c))))).
    split; [reflexivity|]. pose proof (owner_signs (BodyE c)) as Ok. rewrite <- K in Ok.
    split; [split; [exact E|apply sig_fits]|exact Ok].
Qed.
(* So the owner accepts any translation with an encodable claim, as any reviewer, under any protocol. *)
Lemma owner_accepts cc t (who : ReviewerId) (pr : ProtoId) i x (y : Digest) :
  bounded_digest s (id_nat (rv_claim pb cc)) -> bounded (id_nat (cc_tlang cc)) -> bounded (id_nat who) ->
  bounded_digest s (id_nat pr) -> bounded x -> bounded_digest s (id_nat y) -> i <= t < x ->
  exists a, SignedAccept s Hash n pb cc t a /\
    rep_core a = mkReportCore (rv_claim pb cc) (cc_tlang cc) who pr (key_id s Hash n pk) Accept i x y.
Proof.
  intros C Lg W P X Y I. destruct owner_signs_any_row as (R & _).
  destruct (R (mkReportCore (rv_claim pb cc) (cc_tlang cc) who pr (key_id s Hash n pk) Accept i x y))
    as (a & E & S).
  - repeat split; try assumption; [now apply digest_fits|].
    exact (Nat.lt_trans _ _ _ (Nat.le_lt_trans _ _ _ (proj1 I) (proj2 I)) X).
  - reflexivity.
  - exists a. split; [|exact E]. split; [exact S|]. unfold Accepts. rewrite E. now repeat split.
Qed.
End Owner.
Theorem SIGN_holds s Hash n verify pb pk sign : HashOk s Hash -> SigOk s Hash n verify pb ->
  (forall m, verify pk m (sign m) = true) ->
  bounded (length pk) -> (forall m, bounded (length (sig_bytes pk (sign m)))) ->
  (forall c, Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk ->
    exists rp, rep_core rp = c /\ SignedR s Hash n pb rp) /\
  (forall c, Enc (fEventCore s) c -> ec_key c = key_id s Hash n pk ->
    exists e, ev_core e = c /\ SignedE s pb e) /\
  (bounded_digest s (id_nat (rv_claim pb cc0)) -> NV_SIG_b s Hash n pb).
Proof.
  intros H S V B1 B2. destruct (owner_signs_any_row s Hash n verify pb pk sign H S V B1 B2) as [R E].
  split; [exact R|]. split; [exact E|]. intro C.
  destruct (owner_accepts s Hash n verify pb pk sign H S V B1 B2 cc0 1 (mkId 0) (mkId 0) 1 2 (mkId 0) C)
    as (a & A & _); [apply (small_u64 2)|apply (small_u64 0)|apply zero_fits|apply (small_u64 2)|
    apply zero_fits| |now exists a]; cbn; lia.
Qed.
(* NV_b (3) with the owner of a key in the place of NV-SIG_b. *)
Theorem reviewed_by_the_owner_of_a_key p pb Hash n verify pk sign : let s := gp_scheme p in
  1 <= hash_bytes s -> 2 <= gp_nmax p -> NV_GB p -> NV_DEC p ->
  HashOk s Hash -> SigOk s Hash n verify pb -> (forall m, verify pk m (sign m) = true) ->
  bounded (length pk) -> (forall m, bounded (length (sig_bytes pk (sign m)))) ->
  bounded_digest s (id_nat (rv_claim pb cc0)) ->
  exists e g u i tr V, PublishedBy s Hash n pb (env_t e) (env_policy e) g /\
    at_b (gate_b p pb e (Some g) u) i = Some (DTb tr) /\ trb_st tr = Reviewed V.
Proof.
  intros s L N G D H S V B1 B2 C. apply (NV_b_holds p pb Hash n L N G D).
  now apply (SIGN_holds s Hash n verify pb pk sign H S V B1 B2).
Qed.

(* ---------- sig_ok over any check of signatures ---------- *)
Definition sig_ok_of (s : Scheme) (Hash : Bytes -> Bytes) (n : nat)
    (verify : Bytes -> Bytes -> Bytes -> bool) (k : KeyId) (b : Body) (x : Bytes) : bool :=
  match dec (pPair pBytes pBytes) x with
  | Some (pk, sg) => id_eqb (key_id s Hash n pk) k && verify pk (body_obj s n b) sg
  | None => false end.
Theorem sig_ok_of_reads_the_field s Hash n verify claim :
  SigOk s Hash n verify (mkReviewParams claim (sig_ok_of s Hash n verify)).
Proof.
  intros k b x. cbn [rv_sig_ok]. unfold sig_ok_of.
  pose proof (laws_pair True _ _ _ _ (laws_bytes True) (laws_bytes True)) as [L1 L2]. split.
  - destruct (dec (pPair pBytes pBytes) x) as [[pk sg]|] eqn:E; [|discriminate].
    destruct (dec_c2 _ _ L2 _ _ E) as [[B1 B2] X]. intro H. apply andb_true_iff in H.
    destruct H as [K V]. apply id_eqb_spec in K. exists pk, sg. now repeat split.
  - intros (pk & sg & B1 & B2 & -> & K & V).
    assert (dec (pPair pBytes pBytes) (sig_bytes pk sg) = Some (pk, sg)) as ->
      by exact (dec_c1 (fPair fBytes fBytes) (pPair pBytes pBytes) (L1 Logic.I) (pk, sg) (conj B1 B2)).
    apply andb_true_iff. split; [now apply id_eqb_spec|exact V].
Qed.

(* ---------- The parameters ---------- *)
(* One byte: the sum of the bytes. *)
Definition sum_hash (b : Bytes) : Bytes :=
  [byte (fold_left (fun a x => (a + byte_nat x) mod 256) b 0)].
(* The signature_w of an object is the object itself. The key_w is bound by its address. *)
Definition same_object (pk m sg : Bytes) : bool := beqb m sg.

Section Hash.
Variable Hash : Bytes -> Bytes.
Definition rv_w : ReviewParams := mkReviewParams
  (fun cc => mkId (digestB scheme0 Hash 1 LClaim cc)) (sig_ok_of scheme0 Hash 1 same_object).
(* The person report_no who has the public key_w ⟨who⟩. *)
Definition key_w (who : nat) : KeyId := key_id scheme0 Hash 1 [byte who].
Definition signature_w (who : nat) (b : Body) : Bytes := sig_bytes [byte who] (body_obj scheme0 1 b).
Definition report_w (who : nat) (v : Verdict) : Report :=
  let c := mkReportCore (rv_claim rv_w cc0) (cc_tlang cc0) (mkId who) (mkId 50) (key_w who) v 1 40
    (mkId 0) in
  mkReport (report_id scheme0 Hash 1 c) c (signature_w who (BodyR c)).
(* 1 is the Reject of A, 2 the Accept of B, the editor 5 answer_w the first one. *)
Definition r_w1 : Report := report_w 1 Reject.
Definition a_w2 : Report := report_w 2 Accept.
Definition answer_w (act : Action) : Event :=
  let c := mkEventCore (repid r_w1) act (mkId 5) (key_w 5) 1 (mkId 0) in
  mkEvent c (signature_w 5 (BodyE c)).

(* ---------- The premises of NV_b (1) and (2) except the different addresses ---------- *)
Definition Premises2 : Prop :=
  (HashOk scheme0 Hash /\ NumberOk 1) /\
  SignedAccept scheme0 Hash 1 rv_w cc0 t_w a_w2 /\
  (SignedR scheme0 Hash 1 rv_w r_w1 /\ rc_claim (rep_core r_w1) = rv_claim rv_w cc0 /\
   rc_verdict (rep_core r_w1) <> Accept /\
   rc_reviewer (rep_core a_w2) <> rc_reviewer (rep_core r_w1)) /\
  (key_w 1 <> key_w 2 /\ key_w 5 <> key_w 2 /\ key_w 5 <> key_w 1) /\
  forall x, In x [answer_w Withdraw; answer_w (Supersede (repid a_w2))] ->
    SignedE scheme0 rv_w x /\ ec_target (ev_core x) = repid r_w1.

(* ---------- The decision on the translation of NV_a(i) ---------- *)
(* Π′ has the reviewers B and A, the registry the editor. *)
Definition env_w2 : Env := with_policy (env_i [byte 0]) (policy2 (env_i [byte 0]) a_w2 (mkId 0) r_w1).
Definition registry_w (rows : list RegRow) : Registry :=
  mkRegistry (mkId 0) (editors2 a_w2 r_w1 (answer_w Withdraw)) rows.
Definition decide_w (rows : option (list RegRow)) : option DecisionB :=
  at_b (gate_b P0 rv_w env_w2 (option_map registry_w rows) (unit_T [byte 1] [byte 0])) 1.
Definition report_no (x : ProtoId * ReportId) : nat :=
  if id_eq_dec (snd x) (repid a_w2) then 2 else if id_eq_dec (snd x) (repid r_w1) then 1 else 0.
Definition shown_w (d : option DecisionB) : string * (list nat * nat) := match d with
  | Some (DTb tr) => match trb_st tr with
    | Unreviewed_b => ("Unreviewed"%string, ([], trb_vu tr))
    | Reviewed V => ("Reviewed"%string, (map report_no V, trb_vu tr)) end
  | Some (DWb (By_review review_unavailable)) => ("review_unavailable"%string, ([], 0))
  | Some (DWb (By_review review_negative)) => ("review_negative"%string, ([], 0))
  | _ => ("another decision"%string, ([], 0)) end.
End Hash.


(* ---------- The premises ---------- *)
(* A value that the reader gives back is encodable, C2. *)
Lemma by_reading {A} (F : Format A) p v : Laws True F p -> dec p (enc F v) = Some v -> Enc F v.
Proof. intros [_ L] E. exact (proj1 (dec_c2 _ _ L _ _ E)). Qed.
Lemma P0_params : EncParams P0.
Proof.
  split; [intro k; apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate|].
  split; [|split]; intros b v E.
  - assert (In v [sk1; sk2; sk3; sk4]) as I.
    { revert E. cbn [gp_dec_sk P0]. unfold dec_sk0.
      destruct (map byte_nat b) as [|[|[|[|[|[|k]]]]] [|? ?]]; try discriminate;
        intro E; injection E as <-; cbn; tauto. }
    assert (forall x, dec (prs scheme0 RSk) (enc (fSk scheme0) x) = Some x -> Enc (fSk scheme0) x) as K
      by (intros x R; exact (proj1 (C2_holds scheme0 RSk _ _ R))).
    destruct I as [<-|[<-|[<-|[<-|[]]]]]; apply K; vm_compute; reflexivity.
  - assert (v = tp0) as ->.
    { revert E. cbn [gp_dec_tp P0]. unfold dec_tp0.
      destruct (map byte_nat b) as [|[|k] [|? ?]]; try discriminate. intro E. now injection E as <-. }
    refine (proj1 (C2_holds scheme0 RTP (enc (fTP scheme0) tp0) tp0 _)). vm_compute. reflexivity.
  - assert (v = gs0) as ->.
    { revert E. cbn [gp_parseT P0]. unfold parseT0.
      destruct (map byte_nat b) as [|[|k] [|? ?]]; try discriminate. intro E. now injection E as <-. }
    apply (by_reading _ (pList pSeg)); [apply laws_list, laws_seg|vm_compute; reflexivity].
Qed.
(* The same address for all reports: the length of their label, 16, stands in the eighth byte. *)
Definition report_hash (b : Bytes) : Bytes :=
  if byte_nat (nth 7 b (byte 0)) =? 16 then [byte 0] else sum_hash b.
Lemma rows_are_signed Hash : In Hash [sum_hash; report_hash] -> Premises2 Hash.
Proof.
  assert (forall s v, dec (pReport s) (enc (fReport s) v) = Some v -> Enc (fReport s) v) as R
    by (intros s v; apply by_reading, laws_report).
  assert (forall s v, dec (pEvent s) (enc (fEvent s) v) = Some v -> Enc (fEvent s) v) as E
    by (intros s v; apply by_reading, laws_event).
  intros [<-|[<-|[]]]; (split; [split; [|apply small_u64; now apply Nat.leb_le]|]);
    [now intro b| |intro b; unfold report_hash; now destruct (_ =? _)|]; (split; [|split; [|split]]).
  1, 5: split; [split; [apply R|split]; vm_compute; reflexivity|]; split; [reflexivity|];
    split; [now split|]; split; [apply Nat.leb_le|apply Nat.ltb_lt]; reflexivity.
  1, 4: split; [split; [apply R|split]; vm_compute; reflexivity|];
    split; [reflexivity|]; split; discriminate.
  1, 3: vm_compute; repeat split; discriminate.
  all: intros x [<-|[<-|[]]]; (split; [split; [apply E|]; vm_compute; reflexivity|reflexivity]).
Qed.
(* The cores and the addresses in numbers. *)
Example the_reports :
  let core who k v := mkReportCore (mkId 58) (mkId 2) (mkId who) (mkId 50) (mkId k) v 1 40 (mkId 0) in
  rep_core (r_w1 sum_hash) = core 1 165 Reject /\ repid (r_w1 sum_hash) = mkId 113 /\
  rep_core (a_w2 sum_hash) = core 2 166 Accept /\ repid (a_w2 sum_hash) = mkId 114 /\
  key_w sum_hash 5 = mkId 169.
Proof. vm_compute. repeat split. Qed.
(* A signature_w of the witness fits one key_w and one body. *)
Theorem one_signature_one_row s Hash n k k' b b' x : EncBody s b -> EncBody s b' ->
  sig_ok_of s Hash n same_object k b x = true -> sig_ok_of s Hash n same_object k' b' x = true ->
  k = k' /\ b = b'.
Proof.
  unfold sig_ok_of, same_object. intros E E'.
  destruct (dec (pPair pBytes pBytes) x) as [[pk sg]|]; [|discriminate].
  rewrite !andb_true_iff, !beqb_eq. intros [K O] [K' O']. apply id_eqb_spec in K, K'.
  split; [congruence|]. rewrite <- O' in O. clear - E E' O.
  set (body := fun v : {m : LabelB & LabelTyB m} => match v with
    | existT _ LReport c => Some (BodyR c) | existT _ LEvent c => Some (BodyE c) | _ => None end).
  destruct b as [c|c], b' as [c'|c'];
    match type of O with body_obj _ _ ?u = body_obj _ _ ?v =>
      let l := match u with BodyR _ => LReport | _ => LEvent end in
      let l' := match v with BodyR _ => LReport | _ => LEvent end in
      pose proof (f_equal body (C4_b s n l l' c c' E E' O)) as Q end; cbn in Q; congruence.
Qed.

(* ---------- The decisions ---------- *)
Definition registries_w : list (option (list RegRow)) :=
  let h := sum_hash in let r := RowR 1 (r_w1 h) in let a := RowR 1 (a_w2 h) in
  let off := RowE 1 (answer_w h Withdraw) in
  let new := RowE 1 (answer_w h (Supersede (repid (a_w2 h)))) in
  [None; Some []; Some [r]; Some [r; off]; Some [r; a]; Some [r; a; off]; Some [r; a; new]; Some [a]].
Definition witness_rows : list (nat * list (Time * (string * (list nat * nat)))) :=
  combine (seq 1 8) (map (fun x => [(t_w, shown_w sum_hash (decide_w sum_hash x))]) registries_w).
Example the_decisions : let at_1 x := (t_w, x) in witness_rows =
  [(1, [at_1 ("review_unavailable"%string, ([], 0))]); (2, [at_1 ("Unreviewed"%string, ([], 100))]);
   (3, [at_1 ("review_negative"%string, ([], 0))]); (4, [at_1 ("Unreviewed"%string, ([], 100))]);
   (5, [at_1 ("review_negative"%string, ([], 0))]); (6, [at_1 ("Reviewed"%string, ([2], 40))]);
   (7, [at_1 ("Reviewed"%string, ([2], 40))]); (8, [at_1 ("Reviewed"%string, ([2], 40))])].
Proof. vm_compute. reflexivity. Qed.
(* The premises of ENC_b hold on these inputs as well, so every output is encodable. *)
Theorem witness_is_encodable : Premises P0 (env_w2 sum_hash) (unit_T [byte 1] [byte 0]) /\
  forall x, In x registries_w -> let rv := option_map (registry_w sum_hash) x in
    match rv with Some g => Enc (fRegistry scheme0) g | None => True end /\
    Enc (fUnitB scheme0) (gate_b P0 (rv_w sum_hash) (env_w2 sum_hash) rv (unit_T [byte 1] [byte 0])).
Proof.
  assert (forall t v, dec (prs scheme0 t) (enc (fmt scheme0 t) v) = Some v -> Enc (fmt scheme0 t) v) as R
    by (intros t v E; exact (proj1 (C2_holds scheme0 t _ _ E))).
  assert (forall A (F : Format A) v, Enc F v -> Enc (fList F) [v]) as L
    by (intros A F v E; split; [apply (small_u64 1), Nat.leb_le; reflexivity|now constructor]).
  assert (Premises P0 (env_w2 sum_hash) (unit_T [byte 1] [byte 0])) as K.
  { split; [exact P0_params|]. split; [apply (R RManifest); vm_compute; reflexivity|].
    split; [apply (R RPolicy); vm_compute; reflexivity|].
    split; [apply L, (R RPolicy); vm_compute; reflexivity|].
    split; [apply L, (R RRecord); vm_compute; reflexivity|].
    split; [apply (R RContext); vm_compute; reflexivity|].
    split; [apply (small_u64 1), Nat.leb_le; reflexivity|apply (R RRawUnit); vm_compute; reflexivity]. }
  assert (forall rv, match rv with Some g => Enc (fRegistry scheme0) g | None => True end ->
    Enc (fUnitB scheme0) (gate_b P0 (rv_w sum_hash) (env_w2 sum_hash) rv (unit_T [byte 1] [byte 0]))) as EB.
  { intros rv H. destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
    apply (ENC_b P0 (rv_w sum_hash) (env_w2 sum_hash) rv (unit_T [byte 1] [byte 0])
      K1 K2 K3 K4 K5 K6 K7 K8). now destruct rv. }
  split; [exact K|]. intros x I rv. enough (match rv with Some g => Enc (fRegistry scheme0) g
    | None => True end) as Rv by exact (conj Rv (EB _ Rv)).
  repeat destruct I as [<-|I]; try exact Logic.I; try destruct I;
    apply (by_reading _ (pRegistry scheme0)); try apply laws_registry; vm_compute; reflexivity.
Qed.
(* Each of these registries is built by S8, row by row, and every row is admitted by the time 1. *)
Lemma witness_is_reached rows : In (Some rows) registries_w ->
  Published scheme0 sum_hash 1 (rv_w sum_hash) (env_policy (env_w2 sum_hash)) (registry_w sum_hash rows) /\
  By t_w (registry_w sum_hash rows).
Proof.
  destruct (rows_are_signed sum_hash (or_introl eq_refl)) as (_ & A & (R & C & V & W) & (K1 & K2 & K3) & X).
  assert (repid (r_w1 sum_hash) <> repid (a_w2 sum_hash)) as D by (vm_compute; discriminate).
  assert (bounded_digest scheme0 (id_nat (@mkId PolicyTag 0))) as Z by (apply Nat.ltb_lt; reflexivity).
  pose proof (fun x S N Q => history_is_published P0 (rv_w sum_hash) sum_hash 1 (env_i [byte 0]) cc0
    (a_w2 sum_hash) (mkId 0) A Z (r_w1 sum_hash) x R C V W D S N Q) as H.
  destruct (X _ (or_introl eq_refl)) as [S1 N1].
  pose proof (fun x (E : ec_key (ev_core x) = key_w sum_hash 5) => conj K1 (conj
    (fun Q => False_ind (ec_actor (ev_core x) = mkId 2) (K2 (eq_trans (eq_sym E) Q)))
    (fun Q => False_ind (ec_actor (ev_core x) = mkId 1) (K3 (eq_trans (eq_sym E) Q))))) as K.
  pose proof (H _ S1 N1 (or_introl eq_refl) (K (answer_w sum_hash Withdraw) eq_refl)) as H1.
  destruct (X _ (or_intror (or_introl eq_refl))) as [S2 N2].
  pose proof (H _ S2 N2 (or_intror eq_refl)
    (K (answer_w sum_hash (Supersede (repid (a_w2 sum_hash)))) eq_refl)) as H2.
  assert (forall k, By t_w (registry2 (a_w2 sum_hash) (mkId 0) (r_w1 sum_hash) (answer_w sum_hash Withdraw) k))
    as B1 by (intro k; exact (proj1 (proj2 (H1 k)))).
  pose proof (seats2 P0 (rv_w sum_hash) sum_hash 1 (env_i [byte 0]) cc0 (a_w2 sum_hash) (mkId 0) A
    (r_w1 sum_hash) (answer_w sum_hash Withdraw) R W S1) as Seats.
  intros [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; [discriminate E|injection E as <-..].
  - exact (conj (proj1 (H1 0)) (B1 0)).
  - exact (conj (proj1 (H1 1)) (B1 1)).
  - split; [|intros y [<-|[<-|[]]]; apply Nat.leb_le; reflexivity].
    refine (published_row _ _ _ _ _ (registry_w sum_hash [RowR 1 (r_w1 sum_hash)])
      (RowE 1 (answer_w sum_hash Withdraw)) (proj1 (H1 1)) _).
    split; [intros y [<-|[]]; (split; [apply Nat.le_refl|intro Q; discriminate Q])|]. exists (r_w1 sum_hash).
    split; [|exact (proj2 (proj2 (Seats 1 _)))]. split; [exists 1; now left|].
    split; [reflexivity|]. intros new Q. discriminate Q.
  - exact (conj (proj1 (H1 2)) (B1 2)).
  - exact (conj (proj1 (H1 3)) (B1 3)).
  - exact (conj (proj1 (H2 3)) (proj1 (proj2 (H2 3)))).
  - split; [|intros y [<-|[]]; apply Nat.leb_le; reflexivity].
    refine (published_row _ _ _ _ _ (registry_w sum_hash []) (RowR 1 (a_w2 sum_hash))
      (proj1 (H1 0)) _). split; [intros y []|].
    split; [split; [reflexivity|intros _; split; apply Nat.leb_le; reflexivity]|].
    split; [exact (proj1 (Seats 0 _))|]. intros _ (w' & o & [] & _).
Qed.
Theorem witness_is_published rows : In (Some rows) registries_w ->
  PublishedBy scheme0 sum_hash 1 (rv_w sum_hash) t_w (env_policy (env_w2 sum_hash))
    (registry_w sum_hash rows).
Proof.
  intro I. destruct (witness_is_reached rows I) as [P B].
  exact (conj P (conj B (proj1 (proj2 witness_is_encodable _ I)))).
Qed.

(* ---------- NV_sat_b ---------- *)
Lemma witness_releases :
  Releases (gate_a P0 (env_w2 sum_hash) (unit_T [byte 1] [byte 0])) 1 tr_w cc0.
Proof.
  exists (mkHeader (mkId 1) (mkId 0) (mkId 0) c_w t_w),
    [mkItem (mkId 1) KQ (DQ (stamp_q (mkId 0) (q_w (mkId 0)))); mkItem (mkId 2) (KT (mkId 1)) (DT tr_w)],
    (mkItem (mkId 2) (KT (mkId 1)) (DT tr_w)), 0, (stamp_q (mkId 0) (q_w (mkId 0))).
  split; [vm_compute; reflexivity|now repeat split].
Qed.
(* The premises hold together. e has the policy of NV_b (2), g is its last registry. *)
Theorem NV_sat_b : exists (p : GateParams) (pb : ReviewParams) (Hash : Bytes -> Bytes) (n : nat),
  let s := gp_scheme p in
  (p = P0 /\ Hash = sum_hash /\ n = 1 /\ (forall cc, rv_claim pb cc = claim_id s Hash n cc) /\
   SigOk s Hash n same_object pb) /\
  1 <= hash_bytes s /\ 2 <= gp_nmax p /\ HashOk s Hash /\ NumberOk n /\
  NV_GB p /\ NV_FR p /\ NV_DEC p /\ NV_SIG_b s Hash n pb /\
  exists e u i tr a r, let t := env_t e in
    (* The premises of NV_b (2). *)
    Releases (gate_a p e u) i tr cc0 /\ SignedAccept s Hash n pb cc0 t a /\
    SignedR s Hash n pb r /\ rc_claim (rep_core r) = rc_claim (rep_core a) /\
    rc_verdict (rep_core r) <> Accept /\ rc_reviewer (rep_core r) <> rc_reviewer (rep_core a) /\
    repid r <> repid a /\ rc_key (rep_core r) <> rc_key (rep_core a) /\
    forall act, act = Withdraw \/ act = Supersede (repid a) -> exists x g,
      SignedE s pb x /\ ec_target (ev_core x) = repid r /\ ec_act (ev_core x) = act /\
      (ec_key (ev_core x) = rc_key (rep_core a) -> ec_actor (ev_core x) = rc_reviewer (rep_core a)) /\
      (ec_key (ev_core x) = rc_key (rep_core r) -> ec_actor (ev_core x) = rc_reviewer (rep_core r)) /\
      (* The premises of ENC_b for a published registry with the three rows. *)
      map row_body (reg_rows g) = [BodyR (rep_core r); BodyR (rep_core a); BodyE (ev_core x)] /\
      PublishedBy s Hash n pb t (env_policy e) g /\ Premises p e u /\ Enc (fOption (fRegistry s)) (Some g).
Proof.
  destruct P0_domain as [D1 D2].
  destruct (rows_are_signed sum_hash (or_introl eq_refl))
    as ((Hh & Hn) & A & (R & C & V & W) & (K1 & K2 & K3) & X).
  assert (repid (r_w1 sum_hash) <> repid (a_w2 sum_hash)) as Ad by (vm_compute; discriminate).
  exists P0, (rv_w sum_hash), sum_hash, 1. cbv zeta. split.
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply sig_ok_of_reads_the_field. }
  split; [exact D1|]. split; [exact D2|]. split; [exact Hh|]. split; [exact Hn|].
  split; [exact P0_NV_GB|]. split; [exact P0_NV_FR|]. split; [exact P0_NV_DEC|].
  split; [exists (a_w2 sum_hash); exact A|].
  exists (env_w2 sum_hash), (unit_T [byte 1] [byte 0]), 1, tr_w, (a_w2 sum_hash), (r_w1 sum_hash).
  split; [exact witness_releases|]. split; [exact A|]. split; [exact R|]. split; [reflexivity|].
  split; [exact V|]. split; [intro Q; now apply W|]. split; [exact Ad|]. split; [exact K1|].
  intros act Act. exists (answer_w sum_hash act).
  assert (In act [Withdraw; Supersede (repid (a_w2 sum_hash))]) as Ia
    by (destruct Act as [-> | ->]; [now left|right; now left]).
  destruct (X (answer_w sum_hash act) (in_map (answer_w sum_hash) _ _ Ia)) as [S N].
  exists (registry_w sum_hash [RowR 1 (r_w1 sum_hash); RowR 1 (a_w2 sum_hash);
    RowE 1 (answer_w sum_hash act)]).
  assert (PublishedBy scheme0 sum_hash 1 (rv_w sum_hash) t_w (env_policy (env_w2 sum_hash))
    (registry_w sum_hash [RowR 1 (r_w1 sum_hash); RowR 1 (a_w2 sum_hash);
      RowE 1 (answer_w sum_hash act)])) as P.
  { apply witness_is_published. unfold registries_w. cbv zeta.
    destruct Act as [-> | ->]; [do 5 right; now left|do 6 right; now left]. }
  split; [exact S|]. split; [exact N|]. split; [reflexivity|].
  split; [intro Q; destruct (K2 Q)|]. split; [intro Q; destruct (K3 Q)|]. split; [reflexivity|].
  split; [exact P|]. split; [exact (proj1 witness_is_encodable)|exact (proj2 (proj2 P))].
Qed.
(* The addresses of the two reports must differ. With one address for all reports the other premises
   hold, but the event about the objection names the Accept as well. *)
Theorem one_address_is_not_enough : let h := report_hash in
  Premises2 h /\ repid (r_w1 h) = repid (a_w2 h) /\
  shown_w h (decide_w h (Some [RowR 1 (r_w1 h); RowR 1 (a_w2 h); RowE 1 (answer_w h Withdraw)])) =
    ("Unreviewed"%string, ([], 100)).
Proof. split; [apply rows_are_signed; right; now left|]. split; vm_compute; reflexivity. Qed.
