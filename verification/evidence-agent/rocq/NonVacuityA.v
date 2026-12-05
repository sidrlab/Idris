(* A1-r5 §13.5: the parameters 𝒫₀, the statements NV_a(i)–(iv) and NV_sat,
   their witnesses and proofs. NV_a is universal over every 𝒫 of every scheme
   with ℓ_H ≥ 1 and N_max ≥ 2 that satisfies NV-GB and NV-DEC; (iii) also
   needs NV-FR (§2, «Область схемы E0a»). The witness 𝒫₀ of NV_sat is an
   instance, not a replacement for NV_a (PROOF_PLAN §6.3). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextRefl ManifestSpec
  ManifestAlg ManifestRefl GateA NonVacuitySpec.
Import ListNotations.

(* ---------- 𝒫₀ (§13.5, NV_sat) ---------- *)

(* gbw₀(W, bs, be, j) := Some true, если W ≠ ⟨⟩ ∧ ((bs ∧ j = 0) ∨ (be ∧ j = |W|));
   иначе None. *)
Definition gbw0 : gbw_type := fun W bs be j =>
  if match W with [] => false | _ :: _ => true end &&
     ((bs && (j =? 0)) || (be && (j =? length W)))
  then Some true else None.
(* dec_sk₀(⟨k⟩) := Some sk_k при k ∈ {1,2,3,4}; dec_sk₀(b) := None иначе.
   ⟨k⟩ is the one-byte string. *)
Definition dec_sk0 (b : Bytes) : option Sk :=
  match map byte_nat b with
  | [1] => Some sk1 | [2] => Some sk2 | [3] => Some sk3 | [4] => Some sk4
  | _ => None
  end.
(* dec_tp₀(⟨0⟩) := Some tp₀; parseT₀(⟨0⟩) := Some gs₀; иначе None. *)
Definition dec_tp0 (b : Bytes) : option TP :=
  match map byte_nat b with [0] => Some tp0 | _ => None end.
Definition parseT0 (b : Bytes) : option (list Seg) :=
  match map byte_nat b with [0] => Some gs0 | _ => None end.
(* kid₀(M) := 0; sig_ok₀(k, b, s) := (k = 0), for every core type C. *)
Definition kid0 (_ : Manifest) : Digest := mkId 0.
Definition sig_ok0 {C : Type} (k : KeyId) (_ : C) (_ : Bytes) : bool :=
  id_nat k =? 0.
(* §13.5 fixes no scheme and no N_max for 𝒫₀. The smallest values of the
   NV_a domain are taken, ℓ_H = 1 and N_max = 2, so NV_a applies to 𝒫₀ and
   the refutations at ℓ_H = 0 and N_max = 1 (ExamplesW7) sit next to them. *)
Definition scheme0 : Scheme := mkScheme 1.
Definition P0 : GateParams :=
  mkGateParams scheme0 2 gbw0 dec_sk0 dec_tp0 parseT0 kid0.

(* ---------- Statements (§13.5) ---------- *)

(* «gate_a содержит DQ q»: the unit is released and one of its items has the
   decision DQ q. *)
Definition HasQuote (U : Unit) (q : QuoteOut) : Prop :=
  exists h items, U = UnitOk h items /\
    exists it, In it items /\ item_dec it = DQ q.

(* (i) Env and u with gate_a = UnitOk⟨h, ⟨⟨1, KQ, DQ q⟩, ⟨2, KT 1, DT τ⟩⟩⟩ and
   τ.st = Unreviewed. In E0a the conjunct holds by type (TStA has one
   constructor); it is kept as in §13.5. *)
Definition NV_a_i_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) h q tau,
    gate_a p E u = UnitOk h [mkItem (mkId 1) KQ (DQ q);
                             mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
    tr_st tau = Unreviewed.
(* (ii) gate_a contains DQ q with q.page = Verified⟨_, ⟨g⟩, _⟩. *)
Definition NV_a_ii_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q f g ids,
    HasQuote (gate_a p E u) q /\ q_page q = Verified f [g] ids.
(* (iii) gate_a contains DQ q from a fragment, q.aoff ≠ q.off, and for the
   entry e of the quote (e ∈ M.E, e.id = q.ev; unique by K1)
   gbw(win(e), sot(e), eot(e), |e.cl| + q.off) = None and e.base + q.off ∈ e.att.
   sot and eot enter the oracle as the booleans sotb and eotb, as in
   boundary_oracle (BoundarySpec). *)
Definition NV_a_iii_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q,
    HasQuote (gate_a p E u) q /\ q_aoff q <> q_off q /\
    exists e, In e (entries (env_m E)) /\ eid e = q_ev q /\
      gp_gbw p (win e) (sotb e) (eotb e) (length (cl e) + q_off q) = None /\
      In (base e + q_off q) (att e).
(* (iv) gate_a contains DQ q with q.page = Verified⟨_, ⟨g₁, g₂⟩, _⟩, g₁ ≠ g₂. *)
Definition NV_a_iv_at (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) q f g1 g2 ids,
    HasQuote (gate_a p E u) q /\ q_page q = Verified f [g1; g2] ids /\ g1 <> g2.

(* [Теорема NV_a] For every fixed scheme with ℓ_H ≥ 1 and every 𝒫 of it with
   NV-GB and NV-DEC, at N_max ≥ 2; (iii) with NV-FR in addition. The scheme
   and N_max are the fields gp_scheme and gp_nmax of 𝒫, ℓ_H is hash_bytes. *)
Definition NV_a_i : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_i_at p.
Definition NV_a_ii : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_ii_at p.
Definition NV_a_iii : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_FR p -> NV_a_iii_at p.
Definition NV_a_iv : Prop := forall p,
  1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
  NV_a_iv_at p.

(* [Теорема NV_sat] ∃ 𝒫. NV-GB ∧ NV-FR ∧ NV-DEC ∧ NV-SIG, with NV-SIG for an
   arbitrary core type C (owner decision 2026-12-05): for every C there are
   p and sig_ok. *)
Definition NV_sat : Prop := forall C : Type,
  exists (p : GateParams) (sig_ok : KeyId -> C -> Bytes -> bool),
    NV_GB p /\ NV_FR p /\ NV_DEC p /\ NV_SIG sig_ok.

(* ---------- Witnesses (A1_ANALYSIS §4.5 on the accepted types) ---------- *)

(* Π = ⟨pid 1, iss 0, Δ 100, ⟨ρ_c, ρ_t, ρ_x, ρ_d⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ with
   ρ_op = ⟨rid k_op, Allow, Any, Any, Any, Any, op, prv Any, basis 1, 0, 100⟩. *)
Definition rho (k : nat) (o : Op) : Rule :=
  mkRule (mkId k) AllowRule Any Any Any Any o Any (mkId 1) 0 100.
Definition Pi_w : Policy :=
  mkPolicy (mkId 1) 0 100
    [rho 1 citation; rho 2 translation; rho 3 external_model; rho 4 derived_display]
    [] [] [] [] [].
Definition c_w : RequestContext := mkContext (mkId 5) (mkId 6) (mkId 7) (mkId 0) None.
Definition t_w : Time := 1.
(* r = ⟨rid 9, external_model, 5, 10, 6, 7, 0, 1, tlang 2, gl None, prov 3,
   mver 4, reqd 0, resp b_r, top 1, ppid 1⟩. *)
Definition r_w (br : Bytes) : PepRecord :=
  mkPepRecord (mkId 9) external_model (mkId 5) (mkId 10) (mkId 6) (mkId 7) 0 1
    (mkId 2) None (mkId 3) (mkId 4) (mkId 0) br 1 (mkId 1).
(* The basis of a witness Anchor is not fixed by §4.5; any bounded value. *)
Definition basis_w : AnchorBasis := mkBasis 0 None (mkId 0).
Definition unit_T (b bp : Bytes) : RawUnit := mkRawUnit b [(mkId 2, bp)].
Definition unit_Q (b : Bytes) : RawUnit := mkRawUnit b [].

(* (i) whole revision 10 with T. *)
Definition e1 : Entry :=
  mkEntry (mkId 1) (mkId 10) (Some 1) (mkId 20) 0 [1576] [] [] [] (mkId 30).
Definition M1 : Manifest := mkManifest 1 [e1] [].
Definition env_i (br : Bytes) : Env := mkEnv M1 Pi_w [Pi_w] [r_w br] c_w t_w.
(* (ii) the witness of (i) with one Anchor; label ⟨U+0031⟩. *)
Definition a1 : Anchor :=
  mkAnchor (mkId 1) (mkId 10) 0 1 (mkId 40) (mkId 0) [49] verified basis_w.
Definition M2 : Manifest := mkManifest 1 [e1] [a1].
Definition env_ii (br : Bytes) : Env := mkEnv M2 Pi_w [Pi_w] [r_w br] c_w t_w.
(* (iii) fragment of revision 11 at base 1, boundary 1 confirmed by att. *)
Definition e3 : Entry :=
  mkEntry (mkId 3) (mkId 11) (Some 2) (mkId 21) 1 [1576] [] [] [1] (mkId 31).
Definition M3 : Manifest := mkManifest 1 [e3] [].
Definition env_iii : Env := mkEnv M3 Pi_w [Pi_w] [] c_w t_w.
(* (iv) revision 12 over two pages; labels ⟨U+0031⟩ and ⟨U+0032⟩. *)
Definition e4 : Entry :=
  mkEntry (mkId 4) (mkId 12) (Some 2) (mkId 22) 0 [1576; 1576] [] [] [] (mkId 32).
Definition a41 : Anchor :=
  mkAnchor (mkId 1) (mkId 12) 0 1 (mkId 40) (mkId 0) [49] verified basis_w.
Definition a42 : Anchor :=
  mkAnchor (mkId 2) (mkId 12) 1 1 (mkId 40) (mkId 1) [50] verified basis_w.
Definition M4 : Manifest := mkManifest 1 [e4] [a41; a42].
Definition env_iv : Env := mkEnv M4 Pi_w [Pi_w] [] c_w t_w.

(* ---------- Proof tools ---------- *)

(* K8 and the other width checks at ℓ_H ≥ 1: every digest field of the
   witnesses is at most 40 < 2^8 ≤ 2^(8·ℓ_H). *)
Lemma dig_small : forall s n, 1 <= hash_bytes s -> n < 256 -> dig_b s n = true.
Proof.
  intros s n H L. apply dig_b_ref. unfold bounded_digest, bounded_width.
  apply Nat.lt_le_trans with (2 ^ 8); [exact L|]. apply Nat.pow_le_mono_r; lia.
Qed.
Ltac nv_dig Hs := repeat (rewrite dig_small by (first [exact Hs | lia])).

Lemma valid_w1 : valid [1576].
Proof. apply validb_spec. vm_compute. reflexivity. Qed.
Lemma valid_w2 : valid [1576; 1576].
Proof. apply validb_spec. vm_compute. reflexivity. Qed.

(* G1 and G7–G9 of gate_a once G2–G6 pass; no computation of the checks. *)
Lemma gate_unfold : forall p m pi h o c t u sk,
  gp_dec_sk p (sb u) = Some sk -> preflight p m pi c t sk = None ->
  gate_a p (mkEnv m pi h o c t) u =
    UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
      (map (release_item p (mkEnv m pi h o c t) (pay u)
              (flat_map qr_row (map (plan_item p m pi c t) (sk_items sk))))
           (map (plan_item p m pi c t) (sk_items sk))).
Proof.
  intros p m pi h o c t u sk D P. unfold gate_a. rewrite D.
  cbn [env_m env_policy env_c env_t]. rewrite P. reflexivity.
Qed.

(* ---------- NV_a(i)–(iv) ---------- *)

(* 𝒫 is abstract, so gate_a is computed in stages (W7_STATUS, «Общий приём»):
   cbv runs with the width check dig_b and the later stages folded, and every
   abstract answer is rewritten by the hypothesis that gives it (NV-DEC for
   the decoders, NV-GB and NV-FR for gbw at the bstat points, ℓ_H ≥ 1 for
   dig_b) before the next stage is computed. K7(c) compares an oracle answer
   with itself and holds for every answer. gp_kid p M is arbitrary and enters
   only h and q. *)

Theorem NV_a_i_holds : NV_a_i.
Proof.
  intros [s nmax g dsk dtp prs kid] Hs [GB1 GB2] [Dsk [[bp Dtp] [br Prs]]] Hn.
  cbn [gp_scheme gp_nmax gp_gbw gp_dec_sk gp_dec_tp gp_parseT] in *.
  destruct nmax as [|[|k]]; [lia|lia|].
  destruct (Dsk sk1 ltac:(cbn; tauto)) as [b1 D1].
  assert (G0 : g [1576] true true 0 = Some true)
    by (apply GB1; [discriminate | exact valid_w1]).
  assert (G1 : g [1576] true true 1 = Some true)
    by (apply (GB2 [1576] true); [discriminate | exact valid_w1]).
  (* G2–G6: K7(a), K7(b) are empty and K7(c) compares one answer with itself. *)
  assert (PF : preflight (mkGateParams s (S (S k)) g dsk dtp prs kid)
                 M1 Pi_w c_w t_w sk1 = None).
  { unfold preflight. cbv -[dig_b]. nv_dig Hs. cbv.
    destruct (g [1576] true true 0) as [[|]|], (g [1576] true true 1) as [[|]|];
      reflexivity. }
  eexists (env_i br), (unit_T b1 bp), _, _, _. split; cycle 1.
  { destruct (tr_st _). reflexivity. }
  unfold env_i. rewrite (gate_unfold (mkGateParams s (S (S k)) g dsk dtp prs kid)
    M1 Pi_w [Pi_w] [r_w br] c_w t_w (unit_T b1 bp) sk1 D1 PF).
  (* QS1–QS7: bstat(e, 0) and bstat(e, 1) by NV-GB. *)
  cbv -[admitT dig_b]. rewrite G0, G1. cbv -[admitT dig_b].
  (* TS1–TS9 *)
  unfold admitT. cbv -[finishT dig_b]. rewrite Dtp. cbv -[finishT dig_b].
  unfold finishT. cbv -[dig_b segmentsb]. nv_dig Hs. rewrite Prs.
  cbv -[dig_b]. rewrite G0. cbv. reflexivity.
Qed.

Theorem NV_a_ii_holds : NV_a_ii.
Proof.
  intros [s nmax g dsk dtp prs kid] Hs [GB1 GB2] [Dsk [[bp Dtp] [br Prs]]] Hn.
  cbn [gp_scheme gp_nmax gp_gbw gp_dec_sk gp_dec_tp gp_parseT] in *.
  destruct nmax as [|[|k]]; [lia|lia|].
  destruct (Dsk sk2 ltac:(cbn; tauto)) as [b2 D2].
  assert (G0 : g [1576] true true 0 = Some true)
    by (apply GB1; [discriminate | exact valid_w1]).
  assert (G1 : g [1576] true true 1 = Some true)
    by (apply (GB2 [1576] true); [discriminate | exact valid_w1]).
  assert (PF : preflight (mkGateParams s (S (S k)) g dsk dtp prs kid)
                 M2 Pi_w c_w t_w sk2 = None).
  { unfold preflight. cbv -[dig_b]. nv_dig Hs. cbv.
    destruct (g [1576] true true 0) as [[|]|], (g [1576] true true 1) as [[|]|];
      reflexivity. }
  eexists (env_ii br), (unit_T b2 bp), _, _, _, _. split.
  { eexists _, _. split.
    - unfold env_ii. rewrite (gate_unfold (mkGateParams s (S (S k)) g dsk dtp prs kid)
        M2 Pi_w [Pi_w] [r_w br] c_w t_w (unit_T b2 bp) sk2 D2 PF).
      (* page_claim: cover gives Verified 40 [0] [1]. *)
      cbv -[admitT dig_b]. rewrite G0, G1. cbv -[admitT dig_b]. reflexivity.
    - eexists. split; [left; reflexivity | reflexivity]. }
  reflexivity.
Qed.

Theorem NV_a_iii_holds : NV_a_iii.
Proof.
  intros [s nmax g dsk dtp prs kid] Hs [GB1 GB2] [Dsk _] Hn FR.
  cbn [gp_scheme gp_nmax gp_gbw gp_dec_sk gp_dec_tp gp_parseT] in *.
  unfold NV_FR in FR. cbn [gp_gbw] in FR.
  destruct nmax as [|[|k]]; [lia|lia|].
  destruct (Dsk sk3 ltac:(cbn; tauto)) as [b3 D3].
  assert (G1 : g [1576] false true 1 = Some true)
    by (apply (GB2 [1576] false); [discriminate | exact valid_w1]).
  (* K7(a): 1 ∈ [1, 2]; K7(b): ask g e₃ 1 = gbw(⟨ب⟩, false, true, 0) = None by
     NV-FR, not Some false. *)
  assert (PF : preflight (mkGateParams s (S (S k)) g dsk dtp prs kid)
                 M3 Pi_w c_w t_w sk3 = None).
  { unfold preflight. cbv -[dig_b]. nv_dig Hs. rewrite FR. cbv.
    destruct (g [1576] false true 1) as [[|]|]; reflexivity. }
  eexists env_iii, (unit_Q b3), _. split; [|split].
  - eexists _, _. split.
    + unfold env_iii. rewrite (gate_unfold (mkGateParams s (S (S k)) g dsk dtp prs kid)
        M3 Pi_w [Pi_w] [] c_w t_w (unit_Q b3) sk3 D3 PF).
      (* QS3: bstat(e₃, 0) by att (oracle None), bstat(e₃, 1) by NV-GB. *)
      cbv -[dig_b]. rewrite FR, G1. cbv. reflexivity.
    + eexists. split; [left; reflexivity | reflexivity].
  - cbv. discriminate.
  - exists e3. split; [left; reflexivity|]. split; [reflexivity|].
    split; [exact FR | cbv; tauto].
Qed.

Theorem NV_a_iv_holds : NV_a_iv.
Proof.
  intros [s nmax g dsk dtp prs kid] Hs [GB1 GB2] [Dsk _] Hn.
  cbn [gp_scheme gp_nmax gp_gbw gp_dec_sk gp_dec_tp gp_parseT] in *.
  destruct nmax as [|[|k]]; [lia|lia|].
  destruct (Dsk sk4 ltac:(cbn; tauto)) as [b4 D4].
  assert (G0 : g [1576; 1576] true true 0 = Some true)
    by (apply GB1; [discriminate | exact valid_w2]).
  assert (G2 : g [1576; 1576] true true 2 = Some true)
    by (apply (GB2 [1576; 1576] true); [discriminate | exact valid_w2]).
  assert (PF : preflight (mkGateParams s (S (S k)) g dsk dtp prs kid)
                 M4 Pi_w c_w t_w sk4 = None).
  { unfold preflight. cbv -[dig_b]. nv_dig Hs. cbv.
    destruct (g [1576; 1576] true true 0) as [[|]|],
             (g [1576; 1576] true true 1) as [[|]|],
             (g [1576; 1576] true true 2) as [[|]|]; reflexivity. }
  eexists env_iv, (unit_Q b4), _, _, _, _, _. split; [|split].
  - eexists _, _. split.
    + unfold env_iv. rewrite (gate_unfold (mkGateParams s (S (S k)) g dsk dtp prs kid)
        M4 Pi_w [Pi_w] [] c_w t_w (unit_Q b4) sk4 D4 PF).
      (* PgCoh: position 0 only on a₁ (page 0), position 1 only on a₂ (page 1). *)
      cbv -[dig_b]. rewrite G0, G2. cbv. reflexivity.
    + eexists. split; [left; reflexivity | reflexivity].
  - reflexivity.
  - discriminate.
Qed.

(* ---------- 𝒫₀ satisfies the hypotheses; NV_sat ---------- *)

Lemma P0_NV_GB : NV_GB P0.
Proof.
  split.
  - intros [|w W] be N _; [contradiction|]. reflexivity.
  - intros W bs N _. cbn [gp_gbw P0]. unfold gbw0. rewrite Nat.eqb_refl.
    destruct W as [|w W]; [contradiction|]. destruct bs; reflexivity.
Qed.
Lemma P0_NV_FR : NV_FR P0.
Proof. reflexivity. Qed.
Lemma P0_NV_DEC : NV_DEC P0.
Proof.
  split; [|split].
  - intros x H. cbn in H.
    destruct H as [<-|[<-|[<-|[<-|[]]]]].
    + exists [mkByte 1 eq_refl]. reflexivity.
    + exists [mkByte 2 eq_refl]. reflexivity.
    + exists [mkByte 3 eq_refl]. reflexivity.
    + exists [mkByte 4 eq_refl]. reflexivity.
  - exists [mkByte 0 eq_refl]. reflexivity.
  - exists [mkByte 0 eq_refl]. reflexivity.
Qed.
Lemma sig_ok0_NV_SIG : forall C : Type, NV_SIG (@sig_ok0 C).
Proof. intro C. exists (mkId 0). intro c. exists []. reflexivity. Qed.

Theorem NV_sat_holds : NV_sat.
Proof.
  intro C. exists P0, (@sig_ok0 C).
  exact (conj P0_NV_GB (conj P0_NV_FR (conj P0_NV_DEC (sig_ok0_NV_SIG C)))).
Qed.

(* NV_sat with NV_a in the domain ℓ_H ≥ 1, N_max ≥ 2: a concrete E0a input with
   a nonempty release for each of (i)–(iv) at 𝒫₀. *)
Lemma P0_domain : 1 <= hash_bytes (gp_scheme P0) /\ 2 <= gp_nmax P0.
Proof. split; reflexivity. Qed.

Theorem NV_a_P0 :
  NV_a_i_at P0 /\ NV_a_ii_at P0 /\ NV_a_iii_at P0 /\ NV_a_iv_at P0.
Proof.
  destruct P0_domain as [Hs Hn].
  split; [|split; [|split]].
  - exact (NV_a_i_holds P0 Hs P0_NV_GB P0_NV_DEC Hn).
  - exact (NV_a_ii_holds P0 Hs P0_NV_GB P0_NV_DEC Hn).
  - exact (NV_a_iii_holds P0 Hs P0_NV_GB P0_NV_DEC Hn P0_NV_FR).
  - exact (NV_a_iv_holds P0 Hs P0_NV_GB P0_NV_DEC Hn).
Qed.
