(* Independent W7 definitions review (A1-r5 §13.5), candidate 84628f8.
   Built on top of the candidate library in a temporary directory outside the
   repository; changes nothing in the candidate. Checks:
   1. types of every definition of NonVacuitySpec and NonVacuityA;
   2. 𝒲 against a second transcription of §13.5, field by field, and the
      scalar values U+0628, U+0062, U+0031;
   3. NV-GB, NV-FR, NV-DEC, NV-SIG against a second transcription of §13.5
      (logical equivalence, not just syntactic identity); sotb and eotb
      reflect sot and eot; the names in NV-GB and (iii) resolve to the
      declarative layer (fully qualified, by reflexivity);
   4. every branch of 𝒫₀ (gbw₀, dec_sk₀, dec_tp₀, parseT₀, kid₀, sig_ok₀);
   5. the hypotheses are jointly satisfiable inside the NV_a domain: 𝒫₀ has
      ℓ_H = 1, N_max = 2 and satisfies NV-GB, NV-FR, NV-DEC; NV_sat as stated
      is provable (so the statement is not false);
   6. the statements NV_a(i)–(iv) are not false: each holds at 𝒫₀ on the
      A1_ANALYSIS §4.5 witnesses, transcribed independently, by vm_compute;
   7. (iii): the existential «∃ e ∈ M.E, e.id = q.ev» is not weaker than «the
      entry e of the quote»: every released DQ q has K1 for its manifest (T4),
      so the property transfers to every e′ with e′.id = q.ev;
   8. the domain premises are needed (sanity of the statements, not the W7
      refutations): at ℓ_H = 0 or N_max = 1 the same witnesses are rejected;
      the planned conflict cases of (iii) behave as the assignment states.
   NV_sat and the statements at 𝒫₀ are proved here only as tests of the
   definitions; the universal NV_a(i)–(iv) of part 2 are not touched. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  ManifestRefl AdmissibleA GateA GateASound NonVacuitySpec NonVacuityA.
Import ListNotations.

(* ---------- 1. Types ---------- *)
Check (NV_GB : GateParams -> Prop).
Check (NV_FR : GateParams -> Prop).
Check (NV_DEC : GateParams -> Prop).
Check (@NV_SIG : forall C : Type, (KeyId -> C -> Bytes -> bool) -> Prop).
Check (sk1 : Sk). Check (sk2 : Sk). Check (sk3 : Sk). Check (sk4 : Sk).
Check (tp0 : TP). Check (gs0 : list Seg).
Check (gbw0 : Text -> bool -> bool -> nat -> option bool).
Check (dec_sk0 : Bytes -> option Sk).
Check (dec_tp0 : Bytes -> option TP).
Check (parseT0 : Bytes -> option (list Seg)).
Check (kid0 : Manifest -> Digest).
Check (@sig_ok0 : forall C : Type, KeyId -> C -> Bytes -> bool).
Check (P0 : GateParams).
Check (HasQuote : Unit -> QuoteOut -> Prop).
Check (NV_a_i : Prop). Check (NV_a_ii : Prop).
Check (NV_a_iii : Prop). Check (NV_a_iv : Prop). Check (NV_sat : Prop).

(* ---------- 2. 𝒲, second transcription of §13.5 ---------- *)
(* Scalars: U+0628 = 0x628, U+0062 = 0x62, U+0031 = 0x31. *)
Example scalars : 1576 = 6 * 256 + 2 * 16 + 8 /\ 98 = 6 * 16 + 2 /\ 49 = 3 * 16 + 1.
Proof. repeat split. Qed.

(* SQ⟨pid, ev, off, len, preq⟩ projected field by field. *)
Definition sq_fields (s : SItem) : option (nat * nat * nat * nat * option (nat * bool)) :=
  match s with
  | SQ pid ev off len preq =>
      Some (id_nat pid, id_nat ev, off, len,
            option_map (fun r => (id_nat (requested_fac r), fallback r)) preq)
  | _ => None
  end.
Definition st_fields (s : SItem) : option (nat * nat) :=
  match s with ST pid qr => Some (id_nat pid, id_nat qr) | _ => None end.

Example sk1_spec : id_nat (sk_uid sk1) = 1 /\ length (sk_items sk1) = 2 /\
  map sq_fields (sk_items sk1) = [Some (1, 1, 0, 1, None); None] /\
  map st_fields (sk_items sk1) = [None; Some (2, 1)].
Proof. repeat split. Qed.
Example sk2_spec : id_nat (sk_uid sk2) = 1 /\ length (sk_items sk2) = 2 /\
  map sq_fields (sk_items sk2) = [Some (1, 1, 0, 1, Some (40, false)); None] /\
  map st_fields (sk_items sk2) = [None; Some (2, 1)].
Proof. repeat split. Qed.
Example sk3_spec : id_nat (sk_uid sk3) = 1 /\
  map sq_fields (sk_items sk3) = [Some (1, 3, 0, 1, None)].
Proof. repeat split. Qed.
Example sk4_spec : id_nat (sk_uid sk4) = 1 /\
  map sq_fields (sk_items sk4) = [Some (1, 4, 0, 2, Some (40, false))].
Proof. repeat split. Qed.
Example tp0_spec : id_nat (tp_proc tp0) = 9 /\ id_nat (tp_tlang tp0) = 2.
Proof. split; reflexivity. Qed.
Example gs0_spec : map (fun g => (seg_off g, seg_len g, seg_tgt g)) gs0 = [(0, 1, [98])].
Proof. reflexivity. Qed.

(* ---------- 3. Hypotheses, second transcription ---------- *)
Definition NV_GB' (p : GateParams) : Prop :=
  forall W, W <> [] -> Forall scalar W ->
    (forall be, gp_gbw p W true be 0 = Some true) /\
    (forall bs, gp_gbw p W bs true (length W) = Some true).
Lemma NV_GB_iff : forall p, NV_GB p <-> NV_GB' p.
Proof.
  intros p; split.
  - intros [A B] W N V. split; intros; [apply A | apply B]; assumption.
  - intros H. split; intros W x N V; apply (H W N V).
Qed.

Definition NV_FR' (p : GateParams) : Prop := gp_gbw p [6 * 256 + 2 * 16 + 8] false true 0 = None.
Lemma NV_FR_iff : forall p, NV_FR p <-> NV_FR' p.
Proof. reflexivity. Qed.

Definition NV_DEC' (p : GateParams) : Prop :=
  (exists b, gp_dec_sk p b = Some sk1) /\ (exists b, gp_dec_sk p b = Some sk2) /\
  (exists b, gp_dec_sk p b = Some sk3) /\ (exists b, gp_dec_sk p b = Some sk4) /\
  (exists b, gp_dec_tp p b = Some tp0) /\ (exists b, gp_parseT p b = Some gs0).
Lemma NV_DEC_iff : forall p, NV_DEC p <-> NV_DEC' p.
Proof.
  intros p; split.
  - intros (A & B & C).
    repeat split; try assumption; apply A; simpl; tauto.
  - intros (A1 & A2 & A3 & A4 & B & C). split; [|split; assumption].
    intros x [<-|[<-|[<-|[<-|[]]]]]; assumption.
Qed.

Lemma NV_SIG_iff : forall C (s : KeyId -> C -> Bytes -> bool),
  NV_SIG s <-> exists n, forall c, exists b, s (mkId n) c b = true.
Proof.
  intros C s; split.
  - intros [[n] H]. exists n. exact H.
  - intros [n H]. exists (mkId n). exact H.
Qed.

(* sot and eot enter the oracle as sotb and eotb; both reflect §3.2. *)
Lemma sotb_iff : forall e, sotb e = true <-> sot e.
Proof. intros e. unfold sotb, sot. apply Nat.eqb_eq. Qed.
Lemma eotb_iff : forall e, eotb e = true <-> eot e.
Proof.
  intros e. unfold eotb, eot. destruct (rlen e) as [n|].
  - rewrite Nat.eqb_eq. split; [intros ->; reflexivity | intros H; injection H; auto].
  - split; discriminate.
Qed.
(* Names in the statements resolve to the declarative layer (fully qualified). *)
Example NV_GB_names : NV_GB = fun p =>
  (forall W be, W <> [] -> Idris.TextSpec.valid W ->
     gp_gbw p W true be 0 = Some true) /\
  (forall W bs, W <> [] -> Idris.TextSpec.valid W ->
     gp_gbw p W bs true (length W) = Some true).
Proof. reflexivity. Qed.
Example NV_a_iii_names : NV_a_iii_at = fun p =>
  exists (E : Env) (u : RawUnit) q,
    HasQuote (Idris.GateA.gate_a p E u) q /\ q_aoff q <> q_off q /\
    exists e, In e (Idris.Types.entries (env_m E)) /\ Idris.Types.eid e = q_ev q /\
      gp_gbw p (Idris.ManifestSpec.win e) (Idris.ManifestSpec.sotb e)
        (Idris.ManifestSpec.eotb e) (length (Idris.Types.cl e) + q_off q) = None /\
      In (Idris.Types.base e + q_off q) (Idris.Types.att e).
Proof. reflexivity. Qed.

(* ---------- 4. Branches of 𝒫₀ ---------- *)
Definition byte (n : nat) (H : (n <? 256) = true) : Byte := mkByte n H.
Definition b0 : Bytes := [byte 0 eq_refl].
Definition b1 : Bytes := [byte 1 eq_refl].
Definition b2 : Bytes := [byte 2 eq_refl].
Definition b3 : Bytes := [byte 3 eq_refl].
Definition b4 : Bytes := [byte 4 eq_refl].
Definition b5 : Bytes := [byte 5 eq_refl].
Definition b11 : Bytes := [byte 1 eq_refl; byte 1 eq_refl].

Lemma gbw0_cond : forall (W : Text) (bs be : bool) (j : nat),
  (match W with [] => false | _ :: _ => true end &&
   ((bs && (j =? 0)) || (be && (j =? length W)))) = true <->
  W <> [] /\ ((bs = true /\ j = 0) \/ (be = true /\ j = length W)).
Proof.
  intros W bs be j. destruct W as [|w W']; cbn [andb].
  - split; [discriminate | intros [N _]; congruence].
  - rewrite orb_true_iff, !andb_true_iff, !Nat.eqb_eq.
    split; [intros H; split; [discriminate | exact H] | intros [_ H]; exact H].
Qed.
Lemma gbw0_spec : forall W bs be j,
  (gbw0 W bs be j = Some true <->
     W <> [] /\ ((bs = true /\ j = 0) \/ (be = true /\ j = length W))) /\
  (gbw0 W bs be j = None <->
     ~ (W <> [] /\ ((bs = true /\ j = 0) \/ (be = true /\ j = length W)))) /\
  gbw0 W bs be j <> Some false.
Proof.
  intros W bs be j. unfold gbw0. pose proof (gbw0_cond W bs be j) as E.
  destruct (match W with [] => false | _ :: _ => true end &&
            ((bs && (j =? 0)) || (be && (j =? length W)))).
  - split; [|split; [|discriminate]].
    + split; [intros _; apply E; reflexivity | reflexivity].
    + split; [discriminate | intros N; exfalso; apply N, E; reflexivity].
  - split; [|split; [|discriminate]].
    + split; [discriminate | intros C; apply E in C; discriminate].
    + split; [intros _ C; apply E in C; discriminate | reflexivity].
Qed.

Example dec_sk0_branches :
  dec_sk0 b1 = Some sk1 /\ dec_sk0 b2 = Some sk2 /\ dec_sk0 b3 = Some sk3 /\
  dec_sk0 b4 = Some sk4 /\ dec_sk0 b0 = None /\ dec_sk0 b5 = None /\
  dec_sk0 b11 = None /\ dec_sk0 [] = None.
Proof. repeat split. Qed.
Lemma dec_sk0_inv : forall b x, dec_sk0 b = Some x ->
  exists k, In k [1; 2; 3; 4] /\ map byte_nat b = [k] /\
    nth_error [sk1; sk2; sk3; sk4] (k - 1) = Some x.
Proof.
  intros b x. unfold dec_sk0.
  destruct (map byte_nat b) as [|n [|m l]]; intros H;
    [discriminate H | | destruct n as [|[|[|[|[|n]]]]]; discriminate H].
  destruct n as [|[|[|[|[|n]]]]]; cbn in H; try discriminate H; injection H as <-;
  eexists; (split; [|split; reflexivity]); simpl; tauto.
Qed.
Lemma dec_tp0_inv : forall b x, dec_tp0 b = Some x -> map byte_nat b = [0] /\ x = tp0.
Proof.
  intros b x. unfold dec_tp0.
  destruct (map byte_nat b) as [|n [|m l]]; intros H;
    [discriminate H | | destruct n; discriminate H].
  destruct n; cbn in H; try discriminate H. injection H as <-. split; reflexivity.
Qed.
Lemma parseT0_inv : forall b x, parseT0 b = Some x -> map byte_nat b = [0] /\ x = gs0.
Proof.
  intros b x. unfold parseT0.
  destruct (map byte_nat b) as [|n [|m l]]; intros H;
    [discriminate H | | destruct n; discriminate H].
  destruct n; cbn in H; try discriminate H. injection H as <-. split; reflexivity.
Qed.
Example dec_tp0_parseT0_branches :
  dec_tp0 b0 = Some tp0 /\ parseT0 b0 = Some gs0 /\
  dec_tp0 b1 = None /\ parseT0 b1 = None /\ dec_tp0 [] = None /\ parseT0 [] = None /\
  dec_tp0 [byte 0 eq_refl; byte 0 eq_refl] = None.
Proof. repeat split. Qed.
Lemma kid0_spec : forall M, id_nat (kid0 M) = 0.
Proof. reflexivity. Qed.
Lemma sig_ok0_spec : forall C k (c : C) s, sig_ok0 k c s = true <-> id_nat k = 0.
Proof. intros C k c s. unfold sig_ok0. apply Nat.eqb_eq. Qed.
Example P0_fields :
  hash_bytes (gp_scheme P0) = 1 /\ gp_nmax P0 = 2 /\ gp_gbw P0 = gbw0 /\
  gp_dec_sk P0 = dec_sk0 /\ gp_dec_tp P0 = dec_tp0 /\ gp_parseT P0 = parseT0 /\
  gp_kid P0 = kid0.
Proof. repeat split. Qed.

(* ---------- 5. Joint satisfiability inside the NV_a domain ---------- *)
Lemma P0_NV_GB : NV_GB P0.
Proof.
  split; intros W x N _; apply (proj1 (gbw0_spec _ _ _ _)); split; auto.
Qed.
Lemma P0_NV_FR : NV_FR P0.
Proof. reflexivity. Qed.
Lemma P0_NV_DEC : NV_DEC P0.
Proof.
  split; [|split; [exists b0; reflexivity | exists b0; reflexivity]].
  intros x [<-|[<-|[<-|[<-|[]]]]];
  [exists b1 | exists b2 | exists b3 | exists b4]; reflexivity.
Qed.
Lemma sig_ok0_NV_SIG : forall C, NV_SIG (@sig_ok0 C).
Proof. intros C. exists (mkId 0). intros c. exists []. reflexivity. Qed.
Theorem NV_sat_holds : NV_sat.
Proof.
  intros C. exists P0, (@sig_ok0 C).
  exact (conj P0_NV_GB (conj P0_NV_FR (conj P0_NV_DEC (sig_ok0_NV_SIG C)))).
Qed.
(* The universe of C admits ordinary record types of the model. *)
Record CoreLike := mkCoreLike { cl_rev : RevId; cl_segs : list Seg; cl_key : KeyId }.
Example NV_sat_at_record : exists p s, NV_GB p /\ NV_FR p /\ NV_DEC p /\ @NV_SIG CoreLike s.
Proof. exact (NV_sat_holds CoreLike). Qed.

(* ---------- 6. The statements are not false: witnesses at 𝒫₀ ---------- *)
(* A1_ANALYSIS §4.5, transcribed independently. *)
Definition rule_op (k : nat) (o : Op) : Rule :=
  mkRule (mkId k) AllowRule Any Any Any Any o Any (mkId 1) 0 100.
Definition pi0 : Policy :=
  mkPolicy (mkId 1) 0 100
    [rule_op 1 citation; rule_op 2 translation; rule_op 3 external_model;
     rule_op 4 derived_display] [] [] [] [] [].
Definition pi0_no_display : Policy :=
  mkPolicy (mkId 1) 0 100
    [rule_op 1 citation; rule_op 2 translation; rule_op 3 external_model] [] [] [] [] [].
Definition c0 : RequestContext := mkContext (mkId 5) (mkId 6) (mkId 7) (mkId 0) None.
Definition rec0 : PepRecord :=
  mkPepRecord (mkId 9) external_model (mkId 5) (mkId 10) (mkId 6) (mkId 7) 0 1
    (mkId 2) None (mkId 3) (mkId 4) (mkId 0) b0 1 (mkId 1).
Definition e1 : Entry :=
  mkEntry (mkId 1) (mkId 10) (Some 1) (mkId 20) 0 [1576] [] [] [] (mkId 30).
Definition basis0 : AnchorBasis := mkBasis 0 None (mkId 30).
Definition a_ii : Anchor :=
  mkAnchor (mkId 1) (mkId 10) 0 1 (mkId 40) (mkId 0) [49] verified basis0.
Definition e3 : Entry :=
  mkEntry (mkId 3) (mkId 11) (Some 2) (mkId 21) 1 [1576] [] [] [1] (mkId 31).
Definition e4 : Entry :=
  mkEntry (mkId 4) (mkId 12) (Some 2) (mkId 22) 0 [1576; 1576] [] [] [] (mkId 32).
Definition a1 : Anchor :=
  mkAnchor (mkId 1) (mkId 12) 0 1 (mkId 40) (mkId 0) [49] verified basis0.
Definition a2 : Anchor :=
  mkAnchor (mkId 2) (mkId 12) 1 1 (mkId 40) (mkId 1) [50] verified basis0.
Definition env_of (m : Manifest) (pi : Policy) : Env :=
  mkEnv m pi [pi] [rec0] c0 1.
Definition E1 := env_of (mkManifest 1 [e1] []) pi0.
Definition E2 := env_of (mkManifest 1 [e1] [a_ii]) pi0.
Definition E3 := env_of (mkManifest 1 [e3] []) pi0.
Definition E4 := env_of (mkManifest 1 [e4] [a1; a2]) pi0.
Definition u_of (sb : Bytes) : RawUnit := mkRawUnit sb [(mkId 2, b0)].

Lemma NV_a_i_at_P0 : NV_a_i_at P0.
Proof.
  exists E1, (u_of b1).
  remember (gate_a P0 E1 (u_of b1)) as U eqn:G. vm_compute in G. subst U.
  do 3 eexists. split; reflexivity.
Qed.
Lemma NV_a_ii_at_P0 : NV_a_ii_at P0.
Proof.
  exists E2, (u_of b2).
  remember (gate_a P0 E2 (u_of b2)) as U eqn:G. vm_compute in G. subst U.
  do 4 eexists. split.
  - do 2 eexists. split; [reflexivity|].
    eexists; split; [left; reflexivity | reflexivity].
  - reflexivity.
Qed.
(* The page claim of (ii) is exactly Verified 40 [0] [1]. *)
Example ii_page : exists h tr,
  gate_a P0 E2 (u_of b2) =
  UnitOk h [mkItem (mkId 1) KQ
              (DQ (mkQuote (mkId 1) [1576] (mkId 1) 0 1 (mkId 10) (mkId 20) (mkId 30) 0
                     (mkId 0) (mkId 1) (Verified (mkId 40) [mkId 0] [mkId 1]) 100));
            mkItem (mkId 2) (KT (mkId 1)) (DT tr)].
Proof. do 2 eexists. vm_compute. reflexivity. Qed.
Lemma NV_a_iii_at_P0 : NV_a_iii_at P0.
Proof.
  exists E3, (u_of b3).
  remember (gate_a P0 E3 (u_of b3)) as U eqn:G. vm_compute in G. subst U.
  eexists. split.
  - do 2 eexists. split; [reflexivity|].
    eexists; split; [left; reflexivity | reflexivity].
  - split; [cbn; discriminate|].
    exists e3. repeat split; cbn; auto.
Qed.
Lemma NV_a_iv_at_P0 : NV_a_iv_at P0.
Proof.
  exists E4, (u_of b4).
  remember (gate_a P0 E4 (u_of b4)) as U eqn:G. vm_compute in G. subst U.
  do 5 eexists. split.
  - do 2 eexists. split; [reflexivity|].
    eexists; split; [left; reflexivity | reflexivity].
  - split; [reflexivity|]. intros H. discriminate H.
Qed.
Example iv_page : exists h q,
  gate_a P0 E4 (u_of b4) = UnitOk h [mkItem (mkId 1) KQ (DQ q)] /\
  q_page q = Verified (mkId 40) [mkId 0; mkId 1] [mkId 1; mkId 2].
Proof. do 2 eexists. split; [vm_compute; reflexivity | reflexivity]. Qed.
(* Without ρ_d the T of witness (i) is withheld with permission_unknown. *)
Example i_without_display : exists h q,
  gate_a P0 (env_of (mkManifest 1 [e1] []) pi0_no_display) (u_of b1) =
  UnitOk h [mkItem (mkId 1) KQ (DQ q);
            mkItem (mkId 2) (KT (mkId 1)) (DW permission_unknown)].
Proof. do 2 eexists. vm_compute. reflexivity. Qed.

(* ---------- 7. (iii): ∃ e is the entry of the quote ---------- *)
Lemma quote_entry_unique : forall p E u q (P : Entry -> Prop),
  HasQuote (gate_a p E u) q ->
  (exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\ P e) ->
  forall e', In e' (entries (env_m E)) -> eid e' = q_ev q -> P e'.
Proof.
  intros p E u q P (h & items & HU & _) (e & Ie & Ee & Pe) e' Ie' Ee'.
  destruct (T4 p E u h items HU) as (sk & _ & (WF & _) & _).
  assert (e = e') as <- by (eapply L3_1; eauto; congruence). exact Pe.
Qed.
Lemma NV_a_iii_at_the_entry : forall p, NV_a_iii_at p ->
  exists E u q, HasQuote (gate_a p E u) q /\ q_aoff q <> q_off q /\
    (exists e, In e (entries (env_m E)) /\ eid e = q_ev q) /\
    forall e, In e (entries (env_m E)) -> eid e = q_ev q ->
      gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
      In (base e + q_off q) (att e).
Proof.
  intros p (E & u & q & HQ & A & e & Ie & Ee & G & I).
  exists E, u, q. split; [exact HQ|]. split; [exact A|]. split; [eauto|].
  intros e' Ie' Ee'.
  apply (quote_entry_unique p E u q
    (fun e => gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
              In (base e + q_off q) (att e)) HQ); eauto.
Qed.

(* ---------- 8. The domain premises are needed at these witnesses ---------- *)
Definition P0_with (h n : nat) : GateParams :=
  mkGateParams (mkScheme h) n gbw0 dec_sk0 dec_tp0 parseT0 kid0.
Example i_at_nmax1 : gate_a (P0_with 1 1) E1 (u_of b1) = UnitW invalid_unit.
Proof. vm_compute. reflexivity. Qed.
Example iv_at_hash0 : gate_a (P0_with 0 2) E4 (u_of b4) = UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.

(* Planned conflict cases for (iii): a definite oracle answer at the edge of
   e₃ overrides att (K7(b) rejects Some false; Some true releases DQ). *)
Definition gbw_edge (v : bool) : gbw_type := fun W bs be j =>
  if match W with [w] => w =? 1576 | _ => false end && negb bs && be && (j =? 0) then Some v
  else gbw0 W bs be j.
Example iii_edge_false :
  gate_a (mkGateParams scheme0 2 (gbw_edge false) dec_sk0 dec_tp0 parseT0 kid0)
    E3 (u_of b3) = UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.
Example iii_edge_true : exists h q,
  gate_a (mkGateParams scheme0 2 (gbw_edge true) dec_sk0 dec_tp0 parseT0 kid0)
    E3 (u_of b3) = UnitOk h [mkItem (mkId 1) KQ (DQ q)] /\ q_aoff q = 1 /\ q_off q = 0.
Proof. do 2 eexists. split; [vm_compute; reflexivity | split; reflexivity]. Qed.

Print Assumptions NV_GB_iff.
Print Assumptions eotb_iff.
Print Assumptions NV_DEC_iff.
Print Assumptions gbw0_spec.
Print Assumptions dec_sk0_inv.
Print Assumptions NV_sat_holds.
Print Assumptions NV_a_i_at_P0.
Print Assumptions NV_a_ii_at_P0.
Print Assumptions NV_a_iii_at_P0.
Print Assumptions NV_a_iv_at_P0.
Print Assumptions quote_entry_unique.
Print Assumptions NV_a_iii_at_the_entry.
