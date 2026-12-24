(* W11. Runs of gate_a with the decoders of the codec at ℓ = 1: UnitW, the empty
   list, a list of DW. The premises of §15 hold on them and the output is in Enc.
   With kid(M) = 256 the other premises hold and the output is outside of Enc. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec InputSpec AdmissibleA CodecSpec
  CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl TheoremsCodec GateA NonVacuitySpec
  NonVacuityA TheoremsArea TheoremsEnc ExamplesW11.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* kid(M) = k for every M; parseT reads the encoding of the segments. *)
Definition codec_p (k : nat) : GateParams :=
  mkGateParams s1 3 gbw0 (dec (prs s1 RSk)) (dec (prs s1 RTP)) (dec (pList pSeg))
    (fun _ => mkId k).
(* The last three conditions of EncParams follow from C2 for any input. *)
Lemma codec_decoders k : let p := codec_p k in
  (forall b sk, gp_dec_sk p b = Some sk -> Enc (fSk s1) sk) /\
  (forall b tp, gp_dec_tp p b = Some tp -> Enc (fTP s1) tp) /\
  (forall b gs, gp_parseT p b = Some gs -> Enc (fList fSeg) gs).
Proof.
  split; [|split]; intros b v E.
  - exact (proj1 (C2_holds s1 RSk b v E)).
  - exact (proj1 (C2_holds s1 RTP b v E)).
  - exact (proj1 (dec_c2 _ _ (proj2 (laws_list True _ _ (laws_seg True))) b v E)).
Qed.
Lemma codec_params k : k < 256 -> EncParams (codec_p k).
Proof.
  intro K. split; [|apply codec_decoders]. intro m. apply w8, Nat.ltb_lt. exact K.
Qed.

(* ---------- Inputs ---------- *)
(* The input of W7(i), the time and the bytes of the unit vary. *)
Definition resp : Bytes := enc (fList fSeg) gs0.
Definition env_w (t : Time) : Env :=
  mkEnv M1 Pi_w [Pi_w] [r_w resp] c_w t.
Definition unit_w (k : Sk) : RawUnit :=
  mkRawUnit (enc (fSk s1) k) [(mkId 2, enc (fTP s1) tp0)].
(* Bytes that are no skeleton. *)
Definition unit_bad : RawUnit := mkRawUnit (bs [7]) [].
Definition sk_empty : Sk := mkSk (mkId 1) [].
(* An unknown evidence, a translation of it and an unknown kind. *)
Definition sk_refused : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 9) 0 1 None; ST (mkId 2) (mkId 1); SX (mkId 3) 99 (bs [7])].
Lemma env_inputs t u : bounded t -> Enc fRawUnit u -> Inputs s1 (env_w t) u.
Proof.
  intros T U. unfold Inputs, env_w. cbn [env_m env_policy env_h env_o env_c env_t].
  split; [inside|]. split; [inside|]. split; [inside|]. split; [inside|].
  split; [inside|]. now split.
Qed.

(* ---------- Outputs without facts ---------- *)
Definition header_w : Header := mkHeader (mkId 1) (mkId 0) (mkId 1) c_w 1.
Definition list_w : list Item :=
  [mkItem (mkId 1) KQ (DW missing_entry); mkItem (mkId 2) (KT (mkId 1)) (DW missing_basis);
   mkItem (mkId 3) (KX 99) (DW unsupported_type)].
Example runs_out : let run t u := gate_a (codec_p 0) (env_w t) u in
  run 1 unit_bad = UnitW malformed_unit /\
  run 100 (unit_w sk_empty) = UnitW stale_policy /\        (* iss + Δ = 100 *)
  run 1 (unit_w sk_empty) = UnitOk header_w [] /\
  run 1 (unit_w sk_refused) = UnitOk header_w list_w.
Proof. vm_compute. auto. Qed.
Example runs_enc : forall t u, In (t, u)
    [(1, unit_bad); (100, unit_w sk_empty); (1, unit_w sk_empty);
     (1, unit_w sk_refused)] ->
  Premises (codec_p 0) (env_w t) u /\ Enc (fUnit s1) (gate_a (codec_p 0) (env_w t) u).
Proof.
  intros t u H. destruct runs_out as (R1 & R2 & R3 & R4).
  split.
  - split; [apply codec_params; lia|].
    destruct H as [H|[H|[H|[H|[]]]]]; injection H as <- <-; (apply env_inputs; inside).
  - apply (enc_without_facts (codec_p 0)); [exact (proj1 (codec_params 0 ltac:(lia)) M1)|].
    intros h l it OUT I.
    destruct H as [H|[H|[H|[H|[]]]]]; injection H as <- <-;
      [rewrite R1 in OUT|rewrite R2 in OUT|rewrite R3 in OUT|rewrite R4 in OUT];
      try discriminate OUT; injection OUT as <- <-; cbn in I; [contradiction|].
    destruct I as [<-|[<-|[<-|[]]]]; eexists; reflexivity.
Qed.
Example runs_bytes :
  enc (fUnit s1) (UnitW malformed_unit) = bs [1; 0] /\
  enc (fUnit s1) (UnitW stale_policy) = bs [1; 3] /\
  enc (fUnit s1) (UnitOk header_w []) =
    bs ([0] ++ n8 1 ++ [0; 1] ++ n8 5 ++ n8 6 ++ n8 7 ++ n8 0 ++ [0] ++ n8 1 ++ n8 0) /\
  dec (prs s1 RUnit) (enc (fUnit s1) (UnitOk header_w list_w)) = Some (UnitOk header_w list_w).
Proof. vm_compute. auto. Qed.

(* ---------- The width of kid(M) ---------- *)
Lemma wide_256 : ~ Enc (did s1) (mkId 256 : Digest).
Proof. exact (Nat.lt_irrefl 256). Qed.
(* The input of W7(i) with a quote and a translation, ℓ = 1 and kid(M) = 256. Only
   the first condition of EncParams is broken. *)
Example kid_width :
  (exists h q tr, gate_a (codec_p 256) (env_w 1) (unit_w sk1) =
     UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT tr)]) /\
  Inputs s1 (env_w 1) (unit_w sk1) /\
  ((forall b sk, gp_dec_sk (codec_p 256) b = Some sk -> Enc (fSk s1) sk) /\
   (forall b tp, gp_dec_tp (codec_p 256) b = Some tp -> Enc (fTP s1) tp) /\
   (forall b gs, gp_parseT (codec_p 256) b = Some gs -> Enc (fList fSeg) gs)) /\
  ~ Enc (did s1) (gp_kid (codec_p 256) (env_m (env_w 1))) /\
  ~ Enc (fUnit s1) (gate_a (codec_p 256) (env_w 1) (unit_w sk1)).
Proof.
  assert (R : exists h q tr, gate_a (codec_p 256) (env_w 1) (unit_w sk1) =
    UnitOk h [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) (DT tr)])
    by (do 3 eexists; vm_compute; reflexivity).
  split; [exact R|]. split; [apply env_inputs; inside|]. split; [apply codec_decoders|].
  split; [exact wide_256|]. destruct R as (h & q & tr & OUT).
  exact (kid_needed _ _ _ _ _ OUT wide_256).
Qed.
(* The empty list does not help: the header already carries kid(M). *)
Example kid_width_empty :
  (exists h, gate_a (codec_p 256) (env_w 1) (unit_w sk_empty) = UnitOk h []) /\
  ~ Enc (fUnit s1) (gate_a (codec_p 256) (env_w 1) (unit_w sk_empty)).
Proof.
  assert (R : exists h, gate_a (codec_p 256) (env_w 1) (unit_w sk_empty) = UnitOk h [])
    by (eexists; vm_compute; reflexivity).
  split; [exact R|]. destruct R as [h OUT]. exact (kid_needed _ _ _ _ _ OUT wide_256).
Qed.
