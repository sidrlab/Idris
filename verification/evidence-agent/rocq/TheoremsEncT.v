(* W11. ENC of CodecSpec, third part: the translations, and with them the whole
   output. A translation takes its range from the quote it translates and its lease
   is not after the lease of the quote. The gate does not bound the fields copied
   from the record and the bytes of the targets, so two more premises are needed.
   ENC3_holds has the three premises that are used, ENC_holds is the form of §15. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec ManifestSpec PolicySpec
  InputSpec PepSpec SegSpec AdmissibleA GateA GateASound T1Admissible NonVacuityA
  CodecSpec CodecAlg CodecRefl CodecTypesAlg CodecTypesRefl TheoremsCodec TheoremsObj
  TheoremsArea TheoremsEnc TheoremsEncQ.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* gate_a gives DT tr; compare HasQuote. *)
Definition HasTrans (U : Unit) (tr : TransOut) : Prop :=
  exists h items, U = UnitOk h items /\ exists it, In it items /\ item_dec it = DT tr.
(* What a translation carries from outside of the checks of the gate. *)
Definition Carried (s : Scheme) (tr : TransOut) : Prop :=
  Enc sid (tr_tlang tr) /\ Enc (did s) (tr_rid tr) /\ Enc sid (tr_prov tr) /\
  Enc sid (tr_mver tr) /\ Enc (fOption (did s)) (tr_gl tr) /\
  forall g, In g (tr_segs tr) -> bounded (utf8len (seg_tgt g)).

(* The offsets of the segments increase strictly, so there is at most one segment
   for a position of the quote. *)
Lemma partition_length gs n : Partition gs n -> length gs <= n.
Proof.
  intros (R & _ & I & _).
  assert (Up : forall k g, nth_error gs k = Some g -> k <= seg_off g).
  { induction k; intros g N; [lia|].
    destruct (nth_error gs k) as [f|] eqn:F.
    - specialize (IHk f eq_refl). specialize (I k f g F N). lia.
    - apply nth_error_None in F.
      assert (N' : nth_error gs (S k) = None) by (apply nth_error_None; lia). congruence. }
  destruct (length gs) as [|k] eqn:L; [lia|].
  destruct (nth_error gs k) as [g|] eqn:N.
  - specialize (Up k g N). apply nth_error_In in N. destruct (R g N). lia.
  - apply nth_error_None in N. lia.
Qed.

(* ---------- The fields of a released translation ---------- *)
Section Trans.
Variables (p : GateParams) (e : Env) (u : RawUnit) (tr : TransOut).
Local Abbreviation s := (gp_scheme p).
Hypothesis OUT : HasTrans (gate_a p e u) tr.

(* The quote it translates, its record, and AT5–AT8. *)
Lemma trans_source : exists id qr q r v,
  bounded (id_nat id) /\ bounded (id_nat qr) /\ HasQuote (gate_a p e u) q /\
  In r (env_o e) /\ gp_parseT p (rec_resp r) = Some (tr_segs tr) /\
  Partition (tr_segs tr) (q_len q) /\
  (forall g, In g (tr_segs tr) -> valid (seg_tgt g)) /\ env_t e < v /\
  tr = mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) (tr_segs tr) Unreviewed
    (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r) (Nat.min v (q_vu q)).
Proof.
  destruct OUT as (h & l & G & it & I & D).
  destruct (T4 p e u h l G) as (sk & _ & AU & _ & AL & Each).
  apply In_nth_error in I as [i N].
  apply (f_equal (fun x => nth_error x i)) in AL. rewrite !nth_error_map, N in AL.
  destruct (nth_error (sk_items sk) i) as [x|] eqn:N'; [|discriminate AL]. clear AL.
  destruct (Each i it x N N') as (_ & A & _). specialize (A tr D).
  destruct x as [id ev off len pr|id qr|id g b]; [destruct A| |destruct A].
  destruct AU as (_ & _ & [_ F] & _ & (_ & _ & (_ & _ & B) & _)).
  rewrite Forall_forall in B. destruct (B _ (nth_error_In _ _ N')) as [B1 B2].
  destruct A as (j & q & b & tp & r & src & vT & vD & (_ & J) & _ & (_ & R & _) & _ & PA &
    (PT & _ & _ & SG) & (_ & (_ & _ & LT) & _ & (_ & _ & LD)) & E).
  exists id, qr, q, r, (Nat.min vT vD). split; [exact B1|]. split; [exact B2|].
  split; [exists h, l; split; [exact G|]; eexists;
    split; [exact (nth_error_In _ _ J)|reflexivity]|].
  split; [exact R|]. split; [exact PA|]. split; [exact PT|].
  split; [intros g I; now destruct (SG g I) as (_ & _ & V & _)|]. split; [|exact E].
  cbn [rq_t translation_req display_req] in LT, LD.
  apply Nat.min_glb_lt; [destruct LT as [->|[_ L]]|destruct LD as [->|[_ L]]]; assumption.
Qed.

(* Range of the quote; the segments lie in it and their targets are valid. *)
Theorem trans_segs : bounded (tr_aoff tr + tr_len tr) /\ length (tr_segs tr) <= tr_len tr /\
  forall g, In g (tr_segs tr) ->
    seg_off g + seg_len g <= tr_len tr /\ valid (seg_tgt g).
Proof.
  destruct trans_source as (id & qr & q & r & v & _ & _ & Q & _ & _ & PT & V & _ & E).
  destruct (quote_span p e u q Q) as (_ & B). rewrite E.
  cbn [tr_aoff tr_len tr_segs]. split; [exact B|]. split; [exact (partition_length _ _ PT)|].
  intros g I. split; [exact (proj2 (proj1 PT g I))|exact (V g I)].
Qed.
Theorem trans_time : env_t e < tr_vu tr /\ bounded (tr_vu tr).
Proof.
  destruct trans_source as (id & qr & q & r & v & _ & _ & Q & _ & _ & _ & _ & L & E).
  destruct (quote_time p e u q Q) as (T & W & B). rewrite E. cbn [tr_vu]. split; [lia|].
  refine (le_u64 _ _ _ B). lia.
Qed.

(* An equivalence: every field outside of Carried is in its width. *)
Theorem trans_enc : Enc (fTransOut s) tr <-> Carried s tr.
Proof.
  destruct trans_segs as (BR & NS & SG). destruct trans_time as (_ & BV).
  assert (REV : bounded_digest s (id_nat (tr_rev tr)) /\ bounded (id_nat (tr_pid tr)) /\
    bounded (id_nat (tr_qref tr))).
  { destruct trans_source as (id & qr & q & r & v & B1 & B2 & Q & _ & _ & _ & _ & _ & E).
    rewrite E. cbn [tr_rev tr_pid tr_qref]. split; [|now split].
    destruct (quote_source p e u q Q) as (sk & i & ev & off & len & pr & AU & _ & A).
    destruct AU as ((_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & W & _)) & _).
    destruct A as (x & (I & _) & _ & _ & _ & _ & _ & F & _).
    destruct F as (_ & _ & _ & _ & -> & _). rewrite Forall_forall in W.
    exact (proj1 (proj2 (W x I))). }
  destruct REV as (B1 & B2 & B3).
  assert (B4 : bounded (tr_aoff tr)) by (refine (le_u64 _ _ _ BR); lia).
  assert (B5 : bounded (tr_len tr)) by (refine (le_u64 _ _ _ BR); lia).
  assert (S : Enc (fList fSeg) (tr_segs tr) <->
    forall g, In g (tr_segs tr) -> bounded (utf8len (seg_tgt g))).
  { split.
    - intros [_ F] g I. rewrite Forall_forall in F. exact (proj2 (proj2 (proj2 (F g I)))).
    - intro F. split; [exact (le_u64 _ _ NS B5)|]. apply Forall_forall. intros g I.
      destruct (SG g I) as (L & V).
      split; [refine (le_u64 _ _ _ B5); cbn; lia|]. split; [refine (le_u64 _ _ _ B5); cbn; lia|].
      split; [exact V|exact (F g I)]. }
  assert (H : Enc (fTransOut s) tr <->
    bounded (id_nat (tr_pid tr)) /\ bounded (id_nat (tr_qref tr)) /\
    bounded_digest s (id_nat (tr_rev tr)) /\ bounded (tr_aoff tr) /\ bounded (tr_len tr) /\
    Enc sid (tr_tlang tr) /\ Enc (fList fSeg) (tr_segs tr) /\ Enc fTSt (tr_st tr) /\
    Enc (did s) (tr_rid tr) /\ Enc sid (tr_prov tr) /\ Enc sid (tr_mver tr) /\
    Enc (fOption (did s)) (tr_gl tr) /\ bounded (tr_vu tr)) by reflexivity.
  assert (ST : Enc fTSt (tr_st tr)) by now destruct (tr_st tr).
  rewrite H, S. unfold Carried. tauto.
Qed.
End Trans.

(* ---------- The whole Unit ---------- *)
(* No width of a released unit is lost: what remains are kid(M) and the fields that
   the translations carry. *)
Theorem unit_enc : forall p e u h l, gate_a p e u = UnitOk h l ->
  (Enc (fUnit (gp_scheme p)) (gate_a p e u) <->
   Enc (did (gp_scheme p)) (gp_kid p (env_m e)) /\
   forall it tr, In it l -> item_dec it = DT tr -> Carried (gp_scheme p) tr).
Proof.
  intros p e u h l OUT. rewrite (unit_reduced_trans p e u h l OUT).
  split; intros [K H]; (split; [exact K|]); intros it tr I D; specialize (H it tr I D);
    apply (trans_enc p e u tr) in H; try exact H;
    (exists h, l; split; [exact OUT|now exists it]).
Qed.
Theorem ENC3_holds : forall p e u, R_ENC3 p e (gate_a p e u).
Proof.
  intros p e u K G O. apply (enc_by_trans p e u (K _)). intros h l it tr OUT I D.
  assert (H : HasTrans (gate_a p e u) tr) by (exists h, l; split; [exact OUT|now exists it]).
  apply (trans_enc p e u tr H).
  destruct (trans_source p e u tr H) as (id & qr & q & r & v & _ & _ & _ & R & PA & _ & _ & _ & E).
  assert (F : Enc (fRecord (gp_scheme p)) r) by exact (O r R).
  destruct F as (F1 & _ & _ & _ & _ & _ & _ & _ & F8 & F9 & F10 & F11 & _).
  split; [rewrite E; exact F8|]. split; [rewrite E; exact F1|]. split; [rewrite E; exact F10|].
  split; [rewrite E; exact F11|]. split; [rewrite E; exact F9|].
  intros g J. exact (G _ _ g PA J).
Qed.
(* §15. The premises on M, Π, H, c, t, u and on the two decoders are not used. *)
Theorem ENC_holds : forall p e u, R_ENC p e u (gate_a p e u).
Proof.
  intros p e u (K & _ & _ & G) _ _ _ [_ O] _ _ _. apply (ENC3_holds p e u K).
  - intros b gs g E I. destruct (G b gs E) as [_ F]. rewrite Forall_forall in F.
    exact (proj2 (proj2 (proj2 (F g I)))).
  - intros r I. rewrite Forall_forall in O. exact (O r I).
Qed.

(* ---------- The parameters of the codec ---------- *)
(* The decoders are those of the codec, kid is the digest of the manifest. A limit
   lim may refuse more inputs. *)
Definition codec_gate (s : Scheme) (n nmax : nat) (g : gbw_type) (Hash : Bytes -> Bytes)
    (lim : Bytes -> bool) (parseT : Bytes -> option (list Seg)) : GateParams :=
  mkGateParams s nmax g (fun b => if lim b then dec (prs s RSk) b else None)
    (fun b => if lim b then dec (prs s RTP) b else None) parseT
    (fun m => mkId (digest s Hash n LManifest m)).
(* The first three conditions of EncParams hold for all inputs and for any Hash with
   ℓ bytes of output; the last one is about a format outside of the scheme. *)
Theorem codec_encparams : forall s n nmax g Hash lim parseT, HashOk s Hash ->
  (EncParams (codec_gate s n nmax g Hash lim parseT) <->
   forall b gs, parseT b = Some gs -> Enc (fList fSeg) gs).
Proof.
  intros s n nmax g Hash lim parseT H. split; [now intros (_ & _ & _ & P)|]. intro P.
  split; [|split; [|split; [|exact P]]].
  - intro m. exact (proj1 (Digest_holds s n Hash H LManifest m)).
  - intros b sk E. cbn in E. destruct (lim b); [|discriminate E].
    exact (proj1 (C2_holds s RSk b sk E)).
  - intros b tp E. cbn in E. destruct (lim b); [|discriminate E].
    exact (proj1 (C2_holds s RTP b tp E)).
Qed.
(* With these parameters two premises are left: the format of the responses and the
   records. *)
Corollary codec_enc : forall s n nmax g Hash lim parseT, HashOk s Hash ->
  (forall b gs, parseT b = Some gs -> Enc (fList fSeg) gs) ->
  forall e u, (forall r, In r (env_o e) -> Enc (fRecord s) r) ->
  Enc (fUnit s) (gate_a (codec_gate s n nmax g Hash lim parseT) e u).
Proof.
  intros s n nmax g Hash lim parseT H P e u O.
  destruct (proj2 (codec_encparams s n nmax g Hash lim parseT H) P) as (K & _).
  apply (ENC3_holds (codec_gate s n nmax g Hash lim parseT) e u K); [|exact O].
  intros b gs f E I. destruct (P b gs E) as [_ F]. rewrite Forall_forall in F.
  exact (proj2 (proj2 (proj2 (F f I)))).
Qed.
(* With C1 the output is read back from its encoding. *)
Corollary output_read : forall p e u, let s := gp_scheme p in Premises p e u ->
  dec (prs s RUnit) (enc (fUnit s) (gate_a p e u)) = Some (gate_a p e u).
Proof.
  intros p e u s H. apply (C1_holds s RUnit Logic.I).
  exact (proj1 (premises_enc p e u _) (ENC_holds p e u) H).
Qed.
