(* W11. The parameters built from the codec satisfy EncParams and the hypotheses of
   §13.5, so their releases are not empty. Runs with translations at ℓ = 1, and the
   two premises of ENC that the gate does not replace: the bytes of the targets and
   the record, C-09 of A1_ANALYSIS. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl BoundaryAlg
  AdmissibleA CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl GateA NonVacuitySpec
  NonVacuityA TheoremsCodec TheoremsArea TheoremsEnc TheoremsEncT ExamplesW11 ExamplesEnc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow be.

(* ---------- The parameters of the codec ---------- *)
(* len_hash stands for Hash, the format of the responses is the encoding of the
   segments. *)
Definition p_c : GateParams :=
  codec_gate s1 1 3 gbw0 len_hash (fun _ => true) (dec (pList pSeg)).
Lemma p_c_params : EncParams p_c.
Proof.
  apply codec_encparams; [now intro b|]. intros b gs E.
  exact (proj1 (dec_c2 _ _ (proj2 (laws_list True _ _ (laws_seg True))) b gs E)).
Qed.
Example p_c_releases : NV_GB p_c /\ NV_FR p_c /\ NV_DEC p_c /\
  NV_a_i_at p_c /\ NV_a_ii_at p_c /\ NV_a_iii_at p_c /\ NV_a_iv_at p_c.
Proof.
  assert (G : NV_GB p_c) by exact P0_NV_GB. assert (R : NV_FR p_c) by exact P0_NV_FR.
  assert (D : NV_DEC p_c).
  { split; [|split].
    - intros x H. exists (enc (fSk s1) x).
      destruct H as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
    - exists (enc (fTP s1) tp0). vm_compute. reflexivity.
    - exists resp. vm_compute. reflexivity. }
  assert (L : 1 <= hash_bytes (gp_scheme p_c)) by apply le_n.
  assert (N : 2 <= gp_nmax p_c) by (cbn; lia).
  exact (conj G (conj R (conj D (conj (NV_a_i_holds p_c L G D N) (conj (NV_a_ii_holds p_c L G D N)
    (conj (NV_a_iii_holds p_c L G D N R) (NV_a_iv_holds p_c L G D N))))))).
Qed.

(* ---------- Runs with translations ---------- *)
(* W7(ii) with an item of an unknown kind; a quote of two scalars translated in two
   segments, the border between them is in att. *)
Definition sk_mixed : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 (Some (mkPageRequest (mkId 40) false));
                 ST (mkId 2) (mkId 1); SX (mkId 3) 99 (bs [7])].
Definition env_m2 : Env := mkEnv M2 Pi_w [Pi_w] [r_w resp] c_w 1.
Definition gs2 : list Seg := [mkSeg 0 1 [98]; mkSeg 1 1 [1576; 98]].
Definition e2 : Entry :=
  mkEntry (mkId 4) (mkId 12) (Some 2) (mkId 22) 0 [1576; 1576] [] [] [1] (mkId 32).
Definition r2 : PepRecord :=
  mkPepRecord (mkId 9) external_model (mkId 5) (mkId 12) (mkId 6) (mkId 7) 0 2
    (mkId 2) (Some (mkId 8)) (mkId 3) (mkId 4) (mkId 0) (enc (fList fSeg) gs2) 1 (mkId 1).
Definition env_2 : Env := mkEnv (mkManifest 1 [e2] []) Pi_w [Pi_w] [r2] c_w 1.
Definition sk_2 : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 4) 0 2 None; ST (mkId 2) (mkId 1)].

(* kid(M) is the length of obj(manifest, M). *)
Definition head_t (k : nat) : Header := mkHeader (mkId 1) (mkId k) (mkId 1) c_w 1.
Definition quote_t (k : nat) (pg : PageSt) : Item := mkItem (mkId 1) KQ (DQ
  (mkQuote (mkId 1) [1576] (mkId 1) 0 1 (mkId 10) (mkId 20) (mkId 30) 0 (mkId k) (mkId 1) pg 100)).
Definition trans_of (gs : list Seg) (prov mver : nat) (gl : option Digest) : TransOut :=
  mkTrans (mkId 2) (mkId 1) (mkId 10) 0 1 (mkId 2) gs Unreviewed (mkId 9) (mkId prov)
    (mkId mver) gl 100.
Definition trans_t : TransOut := trans_of gs0 3 4 None.
Definition item_t (tr : TransOut) : Item := mkItem (mkId 2) (KT (mkId 1)) (DT tr).
Definition out_i : Unit := UnitOk (head_t 112) [quote_t 112 NoClaim; item_t trans_t].
Definition out_mixed : Unit := UnitOk (head_t 159)
  [quote_t 159 (Verified (mkId 40) [mkId 0] [mkId 1]); item_t trans_t;
   mkItem (mkId 3) (KX 99) (DW unsupported_type)].
Definition out_2 : Unit := UnitOk (head_t 122) [mkItem (mkId 1) KQ (DQ
  (mkQuote (mkId 1) [1576; 1576] (mkId 4) 0 2 (mkId 12) (mkId 22) (mkId 32) 0 (mkId 122)
     (mkId 1) NoClaim 100));
  item_t (mkTrans (mkId 2) (mkId 1) (mkId 12) 0 2 (mkId 2) gs2 Unreviewed (mkId 9) (mkId 3)
    (mkId 4) (Some (mkId 8)) 100)].
Definition runs_t : list (Env * RawUnit * Unit) :=
  [(env_w 1, unit_w sk1, out_i); (env_m2, unit_w sk_mixed, out_mixed);
   (env_2, unit_w sk_2, out_2); (env_w 1, unit_w sk_empty, UnitOk (head_t 112) []);
   (env_w 1, unit_bad, UnitW malformed_unit)].
Example runs_t_out : forall e u o, In (e, u, o) runs_t -> gate_a p_c e u = o.
Proof.
  intros e u o H. destruct H as [H|[H|[H|[H|[H|[]]]]]]; injection H as <- <- <-;
    vm_compute; reflexivity.
Qed.
Lemma runs_t_inputs : forall e u o, In (e, u, o) runs_t -> Inputs s1 e u.
Proof.
  assert (U : forall k, bounded (length (enc (fSk s1) k)) -> Enc fRawUnit (unit_w k))
    by (intros k B; split; [exact B|]; inside).
  assert (T : bounded 1) by inside.
  intros e u o [H|[H|[H|[H|[H|[]]]]]]; injection H as <- <- _.
  - apply (env_inputs 1 _ T), U. inside.
  - split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|].
    split; [exact T|]. apply U. inside.
  - split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|].
    split; [exact T|]. apply U. inside.
  - apply (env_inputs 1 _ T), U. inside.
  - apply (env_inputs 1 _ T). inside.
Qed.
(* Enc of the output is checked on its fields and not through ENC_holds. The reading
   is output_read on the same premises. *)
Example runs_t_enc : forall e u o, In (e, u, o) runs_t ->
  Premises p_c e u /\ Enc (fUnit s1) o /\
  dec (prs s1 RUnit) (enc (fUnit s1) o) = Some o.
Proof.
  intros e u o H. pose proof (conj p_c_params (runs_t_inputs e u o H)) as P.
  split; [exact P|]. split; [|rewrite <- (runs_t_out e u o H); exact (output_read p_c e u P)].
  destruct H as [H|[H|[H|[H|[H|[]]]]]]; injection H as _ _ <-;
    cbv delta [out_i out_mixed out_2 item_t trans_t trans_of gs0 gs2]; inside.
Qed.
(* The segments as a list, Unreviewed, no glossary. *)
Example trans_bytes : enc (fTransOut s1) trans_t =
  bs (n8 2 ++ n8 1 ++ [10] ++ n8 0 ++ n8 1 ++ n8 2 ++
      n8 1 ++ (n8 0 ++ n8 1 ++ n8 1 ++ [98]) ++ [0] ++ [9] ++ n8 3 ++ n8 4 ++ [0] ++ n8 100).
Proof. vm_compute. reflexivity. Qed.

(* ---------- The bytes of a target ---------- *)
(* W7(i), the response is one segment with a target of n scalars U+0062. *)
Definition p_t (n : nat) : GateParams :=
  mkGateParams s1 3 gbw0 (fun _ => Some sk1) (fun _ => Some tp0)
    (fun _ => Some [mkSeg 0 1 (repeat 98 n)]) (fun _ => mkId 0).
Lemma letters n : validb (repeat 98 n) = true /\ bidi_ctrlb (repeat 98 n) = false /\
  utf8len (repeat 98 n) = n.
Proof.
  induction n as [|n (V & B & L)]; [split; [reflexivity|now split]|].
  split; [exact V|]. split; [exact B|]. cbn [repeat utf8len]. now rewrite L.
Qed.
Lemma target_run n : gate_a (p_t (S n)) (env_w 1) (unit_w sk1) =
  UnitOk (head_t 0) [quote_t 0 NoClaim; item_t (trans_of [mkSeg 0 1 (repeat 98 (S n))] 3 4 None)].
Proof.
  destruct (letters (S n)) as (V & B & _). cbn [repeat] in V, B.
  unfold p_t. cbn [repeat].
  remember (validb (98 :: repeat 98 n)) as v eqn:Ev.
  remember (bidi_ctrlb (98 :: repeat 98 n)) as b eqn:Eb.
  cbn - [validb bidi_ctrlb repeat]. rewrite <- Ev, <- Eb, V, B. reflexivity.
Qed.
(* n = 2^64 is the counterexample of the task. The segment keeps the other
   conditions of Enc for every n, and for n < 2^64 all premises hold. *)
Example target_width : forall n, 1 <= n ->
  let p := p_t n in let gs := [mkSeg 0 1 (repeat 98 n)] in
  (forall m, Enc (did s1) (gp_kid p m)) /\
  (forall b sk, gp_dec_sk p b = Some sk -> Enc (fSk s1) sk) /\
  (forall b tp, gp_dec_tp p b = Some tp -> Enc (fTP s1) tp) /\
  (forall b, gp_parseT p b = Some gs) /\
  (bounded (length gs) /\ Forall (fun g => bounded (seg_off g) /\ bounded (seg_len g) /\
     valid (seg_tgt g)) gs) /\
  Inputs s1 (env_w 1) (unit_w sk1) /\
  (Enc (fList fSeg) gs <-> bounded n) /\
  (Enc (fUnit s1) (gate_a p (env_w 1) (unit_w sk1)) <-> bounded n).
Proof.
  intros [|n] N p gs; [lia|]. clear N. destruct (letters (S n)) as (V & _ & L).
  apply validb_spec in V.
  assert (S1 : Enc (fList fSeg) gs <-> bounded (S n)).
  { split.
    - intros [_ F]. apply Forall_inv in F as (_ & _ & _ & B).
      change (bounded (utf8len (repeat 98 (S n)))) in B. rewrite L in B. exact B.
    - intro B. split; [inside|]. constructor; [|constructor].
      split; [inside|]. split; [inside|]. split; [exact V|].
      change (bounded (utf8len (repeat 98 (S n)))). now rewrite L. }
  split; [intro m; inside|]. split; [intros b sk E; injection E as <-; unfold sk1; inside|].
  split; [intros b tp E; injection E as <-; unfold tp0; inside|]. split; [reflexivity|].
  split.
  { split; [inside|]. constructor; [|constructor]. split; [inside|]. split; [inside|exact V]. }
  split; [apply env_inputs; inside|]. split; [exact S1|].
  refine (iff_trans (unit_enc p _ _ _ _ (target_run n)) _). split.
  - intros [_ H]. specialize (H _ _ (or_intror (or_introl eq_refl)) eq_refl)
      as (_ & _ & _ & _ & _ & H). specialize (H _ (or_introl eq_refl)).
    change (bounded (utf8len (repeat 98 (S n)))) in H. rewrite L in H. exact H.
  - intro B. split; [inside|]. intros it tr [<-|[<-|[]]] D; [discriminate D|].
    injection D as <-. split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|].
    split; [exact I|]. intros g [<-|[]].
    change (bounded (utf8len (repeat 98 (S n)))). rewrite L. exact B.
Qed.
Example target_needed :
  ~ Enc (fUnit s1) (gate_a (p_t (2 ^ 64)) (env_w 1) (unit_w sk1)).
Proof.
  assert (N : 1 <= 2 ^ 64) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  destruct (target_width (2 ^ 64) N) as (_ & _ & _ & _ & _ & _ & _ & U).
  intro H. exact (Nat.lt_irrefl (2 ^ 64) (proj1 U H)).
Qed.

(* ---------- The record ---------- *)
(* W7(i) with other prov, mver and gl in the record; the rules have prv = Any. *)
Definition r_any (a b c : nat) : PepRecord :=
  mkPepRecord (mkId 9) external_model (mkId 5) (mkId 10) (mkId 6) (mkId 7) 0 1 (mkId 2)
    (Some (mkId c)) (mkId a) (mkId b) (mkId 0) resp 1 (mkId 1).
Definition env_any (a b c : nat) : Env := mkEnv M1 Pi_w [Pi_w] [r_any a b c] c_w 1.
Lemma record_run a b c : gate_a p_c (env_any a b c) (unit_w sk1) =
  UnitOk (head_t 112) [quote_t 112 NoClaim; item_t (trans_of gs0 a b (Some (mkId c)))].
Proof. vm_compute. reflexivity. Qed.
(* The gate releases the translation for all a, b, c. The premises without O hold,
   and the output is in Enc exactly when the record is. C-09 is a = 2^64. *)
Example record_width : forall a b c, let e := env_any a b c in
  EncParams p_c /\
  (Enc (fManifest s1) (env_m e) /\ Enc (fPolicy s1) (env_policy e) /\
   Enc (fList (fPolicy s1)) (env_h e) /\ Enc (fContext s1) (env_c e) /\
   Enc u64 (env_t e) /\ Enc fRawUnit (unit_w sk1)) /\
  (Enc (fList (fRecord s1)) (env_o e) <-> bounded a /\ bounded b /\ c < 256) /\
  (Enc (fUnit s1) (gate_a p_c e (unit_w sk1)) <-> bounded a /\ bounded b /\ c < 256).
Proof.
  intros a b c e. split; [exact p_c_params|]. split.
  { destruct (env_inputs 1 (unit_w sk1) ltac:(inside) ltac:(inside))
      as (A & B & C & _ & D & E & F). exact (conj A (conj B (conj C (conj D (conj E F))))). }
  split.
  - split.
    + intros [_ F]. apply Forall_inv in F.
      destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3 & K1 & K2 & _).
      exact (conj K1 (conj K2 K3)).
    + intros (K1 & K2 & K3). split; [inside|]. constructor; [|constructor].
      repeat (split; [first [exact K1|exact K2|exact K3|inside]|]). inside.
  - refine (iff_trans (unit_enc p_c _ _ _ _ (record_run a b c)) _). split.
    + intros [_ H]. specialize (H _ _ (or_intror (or_introl eq_refl)) eq_refl)
        as (_ & _ & K1 & K2 & K3 & _). exact (conj K1 (conj K2 K3)).
    + intros (K1 & K2 & K3). split; [inside|]. intros it tr [<-|[<-|[]]] D; [discriminate D|].
      injection D as <-. split; [inside|]. split; [inside|]. split; [exact K1|].
      split; [exact K2|]. split; [exact K3|]. intros g [<-|[]]. inside.
Qed.
(* Only the width of prov is broken. *)
Example prov_needed :
  (Enc (fList (fRecord s1)) (env_o (env_any (2 ^ 64) 4 0)) <-> bounded (2 ^ 64)) /\
  ~ Enc (fUnit s1) (gate_a p_c (env_any (2 ^ 64) 4 0) (unit_w sk1)).
Proof.
  destruct (record_width (2 ^ 64) 4 0) as (_ & _ & O & U). split.
  - rewrite O. split; [now intros [B _]|]. intro B. split; [exact B|]. split; [inside|lia].
  - intro H. exact (Nat.lt_irrefl (2 ^ 64) (proj1 (proj1 U H))).
Qed.
