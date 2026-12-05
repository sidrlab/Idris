(* Synthetic examples of W7 (A1-r5 §13.5) on the witnesses of NonVacuityA:
   - positive: each witness at 𝒫₀ computes to the exact output;
   - negative and conflicting: the witness without ρ_d, at ℓ_H = 0, and (iii)
     with a definite oracle answer at the confirmed boundary;
   - the statements of NV_a without a domain premise are false (§13.5,
     «Обоснование области NV_a»): N_max ≥ 2 for (i), NV-FR for (iii),
     ℓ_H ≥ 1 for (iv);
   - the refutation of the statement mutated by the first mutant of
     reviews/w7/reproduce.sh, on a copy of gate_a parameterized by the
     function applied to N_max (the copy at the identity is gate_a). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec
  ManifestAlg PolicyAlg InputAlg BoundarySpec GenericSpec PageSpec AdmissibleA GateA
  GateASound T1Admissible TheoremsA NonVacuitySpec NonVacuityA.
Import ListNotations.

Definition b0 : Bytes := [mkByte 0 eq_refl].
Definition b1 : Bytes := [mkByte 1 eq_refl].
Definition b2 : Bytes := [mkByte 2 eq_refl].
Definition b3 : Bytes := [mkByte 3 eq_refl].
Definition b4 : Bytes := [mkByte 4 eq_refl].

(* ---------- Positive: the witnesses at 𝒫₀ ---------- *)

Definition hdr_w : Header := mkHeader (mkId 1) (mkId 0) (mkId 1) c_w t_w.
Definition quote_w (ev rv obj orig : nat) (x : Text) (len aoff : nat) (pg : PageSt) :=
  mkQuote (mkId 1) x (mkId ev) 0 len (mkId rv) (mkId obj) (mkId orig) aoff
    (mkId 0) (mkId 1) pg 100.
Definition trans_w : TransOut :=
  mkTrans (mkId 2) (mkId 1) (mkId 10) 0 1 (mkId 2) gs0 Unreviewed (mkId 9) (mkId 3)
    (mkId 4) None 100.
Definition q_i := quote_w 1 10 20 30 [1576] 1 0 NoClaim.
Definition q_ii := quote_w 1 10 20 30 [1576] 1 0 (Verified (mkId 40) [mkId 0] [mkId 1]).
Definition q_iii := quote_w 3 11 21 31 [1576] 1 1 NoClaim.
Definition q_iv := quote_w 4 12 22 32 [1576; 1576] 2 0
  (Verified (mkId 40) [mkId 0; mkId 1] [mkId 1; mkId 2]).

Example witness_i_P0 :
  gate_a P0 (env_i b0) (unit_T b1 b0) =
    UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_i); mkItem (mkId 2) (KT (mkId 1)) (DT trans_w)].
Proof. vm_compute. reflexivity. Qed.

Example witness_ii_P0 :
  gate_a P0 (env_ii b0) (unit_T b2 b0) =
    UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_ii); mkItem (mkId 2) (KT (mkId 1)) (DT trans_w)].
Proof. vm_compute. reflexivity. Qed.

(* aoff = base + off = 1 ≠ off = 0. *)
Example witness_iii_P0 :
  gate_a P0 env_iii (unit_Q b3) = UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_iii)].
Proof. vm_compute. reflexivity. Qed.

Example witness_iv_P0 :
  gate_a P0 env_iv (unit_Q b4) = UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_iv)].
Proof. vm_compute. reflexivity. Qed.

(* ---------- Negative ---------- *)

(* The witness of (i) without ρ_d: derived_display is Unknown, T is withheld
   (A1-r2, M10, O-2). *)
Definition Pi_no_d : Policy :=
  mkPolicy (mkId 1) 0 100 [rho 1 citation; rho 2 translation; rho 3 external_model]
    [] [] [] [] [].
Example witness_i_without_display_rule :
  gate_a P0 (mkEnv M1 Pi_no_d [Pi_no_d] [r_w b0] c_w t_w) (unit_T b1 b0) =
    UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_i);
                  mkItem (mkId 2) (KT (mkId 1)) (DW permission_unknown)].
Proof. vm_compute. reflexivity. Qed.

(* 𝒫₀ at ℓ_H = 0: the witness of (iv) has two Anchor with different aid, so K8
   or K1 fails. *)
Definition P0_width0 : GateParams :=
  mkGateParams (mkScheme 0) 2 gbw0 dec_sk0 dec_tp0 parseT0 kid0.
Example witness_iv_at_width0 :
  gate_a P0_width0 env_iv (unit_Q b4) = UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.

(* ---------- Conflicting: (iii) with a definite oracle answer ---------- *)

(* gbw₀ except gbw(⟨ب⟩, false, true, 0) = Some v. *)
Definition gbw_at_fragment (v : bool) : gbw_type := fun W bs be j =>
  match W with
  | [w] => if (w =? 1576) && negb bs && be && (j =? 0) then Some v else gbw0 W bs be j
  | _ => gbw0 W bs be j
  end.
Definition P_fragment (v : bool) : GateParams :=
  mkGateParams scheme0 2 (gbw_at_fragment v) dec_sk0 dec_tp0 parseT0 kid0.

(* Some false: K7(b) rejects the snapshot, a definite answer of the oracle
   takes precedence over att. *)
Example witness_iii_oracle_false :
  gate_a (P_fragment false) env_iii (unit_Q b3) = UnitW invalid_snapshot.
Proof. vm_compute. reflexivity. Qed.

(* Some true: the quote is released, but its first boundary is set by the
   oracle, not by att, so it is not a witness of (iii). *)
Example witness_iii_oracle_true :
  gate_a (P_fragment true) env_iii (unit_Q b3) = UnitOk hdr_w [mkItem (mkId 1) KQ (DQ q_iii)] /\
  boundary_oracle (gp_gbw (P_fragment true)) e3 0 = Some true /\
  ~ NV_FR (P_fragment true).
Proof. vm_compute. split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

(* ---------- The domain of NV_a (§2, §13.5) ---------- *)

(* N_max bounds the number of released items (WF_unit via T4). *)
Lemma gate_items_le_nmax : forall p E u h items,
  gate_a p E u = UnitOk h items -> length items <= gp_nmax p.
Proof.
  intros p E u h items G.
  destruct (T4 p E u h items G) as [sk [_ [AU [_ [AL _]]]]].
  destruct AU as [_ [_ [_ [_ [_ [Hlen _]]]]]].
  apply (f_equal (@length _)) in AL. rewrite !length_map in AL. lia.
Qed.

(* (i) without N_max ≥ 2: at N_max = 1 no input gives two items. *)
Lemma nmax1_no_two_items : forall p, gp_nmax p = 1 ->
  forall E u h items, gate_a p E u = UnitOk h items -> length items <= 1.
Proof.
  intros p N E u h items G. rewrite <- N. exact (gate_items_le_nmax p E u h items G).
Qed.
Lemma nmax1_not_NV_a_i : forall p, gp_nmax p = 1 -> ~ NV_a_i_at p.
Proof.
  intros p N [E [u [h [q [tau [G _]]]]]].
  pose proof (nmax1_no_two_items p N E u h _ G) as L. cbn in L. lia.
Qed.
Definition P0_nmax1 : GateParams :=
  mkGateParams scheme0 1 gbw0 dec_sk0 dec_tp0 parseT0 kid0.
Example NV_a_i_without_nmax_refuted :
  ~ (forall p, 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> NV_a_i_at p).
Proof.
  intro H. apply (nmax1_not_NV_a_i P0_nmax1 eq_refl).
  exact (H P0_nmax1 (le_n 1) P0_NV_GB P0_NV_DEC).
Qed.

(* (iii) without NV-FR: at gbw ≡ Some true the conclusion is false. *)
Definition P_all_true : GateParams :=
  mkGateParams scheme0 2 (fun _ _ _ _ => Some true) dec_sk0 dec_tp0 parseT0 kid0.
Lemma P_all_true_NV_GB : NV_GB P_all_true.
Proof. split; reflexivity. Qed.
Lemma P_all_true_not_NV_a_iii : ~ NV_a_iii_at P_all_true.
Proof. intros [E [u [q [_ [_ [e [_ [_ [O _]]]]]]]]]. discriminate O. Qed.
Example NV_a_iii_without_NV_FR_refuted :
  ~ (forall p, 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
       NV_a_iii_at p).
Proof.
  intro H. apply P_all_true_not_NV_a_iii.
  exact (H P_all_true (le_n 1) P_all_true_NV_GB P0_NV_DEC (le_n 2)).
Qed.

(* (iv) without ℓ_H ≥ 1: by K8 every Anchor has aid 0, by K1 there is at most
   one, and by T1′(g) every page of the list is the page of a live Anchor. *)
Lemma compress_in : forall (A : Type) (eqb : A -> A -> bool) l x,
  In x (compress eqb l) -> In x l.
Proof.
  intros A eqb l. induction l as [|a l IH]; intros x H; [exact H|].
  destruct l as [|b l'].
  - exact H.
  - change (In x (if eqb a b then compress eqb (b :: l') else a :: compress eqb (b :: l'))) in H.
    destruct (eqb a b).
    + right. exact (IH x H).
    + destruct H as [<-|H]; [left; reflexivity | right; exact (IH x H)].
Qed.
Lemma nodup_map_inj : forall (A B : Type) (f : A -> B) l x y,
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y N Hx Hy E; [destruct Hx|].
  cbn in N. inversion N as [|? ? Hn N']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; auto.
  - exfalso. apply Hn. rewrite E. apply in_map. exact Hy.
  - exfalso. apply Hn. rewrite <- E. apply in_map. exact Hx.
Qed.
Lemma width0_aid : forall s a, hash_bytes s = 0 -> bounded_anchor s a -> aid a = mkId 0.
Proof.
  intros s a H0 [Ha _]. unfold bounded_digest, bounded_width in Ha.
  rewrite H0 in Ha. destruct a as [[n] ? ? ? ? ? ? ? ?]. cbn in Ha |- *.
  f_equal. lia.
Qed.
Theorem width0_not_NV_a_iv : forall p, hash_bytes (gp_scheme p) = 0 -> ~ NV_a_iv_at p.
Proof.
  intros p H0 (E & u & q & f & g1 & g2 & ids & (h & items & G & it & Hin & Hd) & Pg & Hne).
  destruct (In_nth_error _ _ Hin) as [i Hi].
  destruct it as [id k d]. cbn in Hd. subst d.
  destruct (T1' p E u h items i id k q G Hi)
    as (_ & sk & ev & off & len & preq & _ & _ & e & _ & _ & _ & _ & _ & _ & _ & Tg).
  destruct Tg as [_ [Tg _]]. destruct (Tg f [g1; g2] ids Pg) as [_ [_ [_ [PR _]]]].
  destruct PR as [gs [_ [Hpg Hc]]].
  assert (I1 : In g1 gs)
    by (apply (compress_in _ (fun x y => Nat.eqb (id_nat x) (id_nat y)) gs);
        unfold compress_pages in Hc; rewrite <- Hc; left; reflexivity).
  assert (I2 : In g2 gs)
    by (apply (compress_in _ (fun x y => Nat.eqb (id_nat x) (id_nat y)) gs);
        unfold compress_pages in Hc; rewrite <- Hc; right; left; reflexivity).
  destruct (In_nth_error _ _ I1) as [k1 K1]. destruct (In_nth_error _ _ I2) as [k2 K2].
  destruct (Hpg _ _ K1) as [a1 [[A1 _] [_ P1]]]. destruct (Hpg _ _ K2) as [a2 [[A2 _] [_ P2]]].
  destruct (T4 p E u h items G) as [sk' [_ [[WK _] _]]].
  destruct WK as [[_ ND] [_ [_ [_ [_ [_ [_ K8]]]]]]].
  destruct K8 as [_ [_ [_ [_ BA]]]]. rewrite Forall_forall in BA.
  assert (Ea : aid a1 = aid a2)
    by (rewrite (width0_aid _ a1 H0 (BA a1 A1)), (width0_aid _ a2 H0 (BA a2 A2)); reflexivity).
  pose proof (nodup_map_inj _ _ aid _ a1 a2 ND A1 A2 Ea) as <-.
  apply Hne. rewrite <- P1, <- P2. reflexivity.
Qed.
Example NV_a_iv_without_width_refuted :
  ~ (forall p, NV_GB p -> NV_DEC p -> 2 <= gp_nmax p -> NV_a_iv_at p).
Proof.
  intro H. apply (width0_not_NV_a_iv P0_width0 eq_refl).
  exact (H P0_width0 P0_NV_GB P0_NV_DEC (le_n 2)).
Qed.

(* ---------- First mutant: N_max shifted by one in preflight ---------- *)

(* preflight and gate_a with the function nm applied to N_max; with the
   identity they are preflight and gate_a (the _id lemmas). The mutant of
   reviews/w7/reproduce.sh is the copy at nm = pred; the script compares the
   texts. *)
Definition preflight_nm (nm : nat -> nat) (p : GateParams) (m : Manifest) (pi : Policy)
  (c : RequestContext) (t : Time) (sk : Sk) : option Reason :=
  if negb (wf_K (gp_scheme p) (gp_gbw p) m) then Some invalid_snapshot
  else if negb (wf_policy (gp_scheme p) pi) then Some invalid_policy
  else if negb (fresh pi t) then Some stale_policy
  else if negb (wf_c (gp_scheme p) c) then Some invalid_context
  else if negb (wf_unit (gp_scheme p) (nm (gp_nmax p)) sk) then Some invalid_unit
  else None.

Definition gate_nm (nm : nat -> nat) (p : GateParams) (e : Env) (u : RawUnit) : Unit :=
  (* G1 *)
  match gp_dec_sk p (sb u) with
  | None => UnitW malformed_unit
  | Some sk =>
      let m := env_m e in
      let pi := env_policy e in
      let c := env_c e in
      let t := env_t e in
      (* G2–G6 *)
      match preflight_nm nm p m pi c t sk with
      | Some why => UnitW why
      | None =>
          (* G7–G9 *)
          let planned := map (plan_item p m pi c t) (sk_items sk) in
          let qs := flat_map qr_row planned in
          UnitOk (mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t)
            (map (release_item p e (pay u) qs) planned)
      end
  end.

Lemma preflight_nm_id : forall p m pi c t sk,
  preflight_nm (fun n => n) p m pi c t sk = preflight p m pi c t sk.
Proof. reflexivity. Qed.
Lemma gate_nm_id : forall p e u, gate_nm (fun n => n) p e u = gate_a p e u.
Proof. reflexivity. Qed.

(* The mutant at p is gate_a at p with N_max := pred N_max. *)
Definition with_nmax (p : GateParams) (n : nat) : GateParams :=
  mkGateParams (gp_scheme p) n (gp_gbw p) (gp_dec_sk p) (gp_dec_tp p) (gp_parseT p) (gp_kid p).
Lemma gate_nm_pred : forall p e u,
  gate_nm pred p e u = gate_a (with_nmax p (pred (gp_nmax p))) e u.
Proof. reflexivity. Qed.

(* NV_a(i) for a gate function G; at G = gate_a it is NV_a_i_at. *)
Definition NV_a_i_at_gate (G : GateParams -> Env -> RawUnit -> Unit) (p : GateParams) : Prop :=
  exists (E : Env) (u : RawUnit) h q tau,
    G p E u = UnitOk h [mkItem (mkId 1) KQ (DQ q);
                        mkItem (mkId 2) (KT (mkId 1)) (DT tau)] /\
    tr_st tau = Unreviewed.
Lemma NV_a_i_at_gate_id : forall p, NV_a_i_at_gate gate_a p <-> NV_a_i_at p.
Proof. reflexivity. Qed.

(* The mutated statement is false: at 𝒫₀ (N_max = 2) the mutant is gate_a at
   N_max = 1, where (i) fails. *)
Example mutant_nmax_off_by_one_refuted :
  ~ (forall p, 1 <= hash_bytes (gp_scheme p) -> NV_GB p -> NV_DEC p -> 2 <= gp_nmax p ->
       NV_a_i_at_gate (gate_nm pred) p).
Proof.
  intro H. destruct (H P0 (le_n 1) P0_NV_GB P0_NV_DEC (le_n 2)) as [E [u [h [q [tau [G _]]]]]].
  rewrite gate_nm_pred in G.
  pose proof (gate_items_le_nmax _ E u h _ G) as L. cbn in L. lia.
Qed.
