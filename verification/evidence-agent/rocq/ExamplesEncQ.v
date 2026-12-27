(* W11. Runs of gate_a with quotes and the decoders of the codec at ℓ = 1: every
   state of the page, a fragment with aoff ≠ off, a text with scalars of one to
   three bytes, refusals next to the quotes. The premises of §15 hold on them, the
   output is in Enc and is read back. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec AdmissibleA CodecSpec CodecAlg
  CodecTypesAlg CodecTypesRefl GateA NonVacuitySpec NonVacuityA TheoremsCodec TheoremsEnc
  TheoremsEncQ TheoremsExact ExamplesW11 ExamplesEnc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* The entries of W7(iii) and W7(iv) with the anchors of (iv), and the text
   U+0062 U+0628 U+0800. *)
Definition e5 : Entry := mkEntry (mkId 5) (mkId 13) (Some 3) (mkId 23) 0 [98; 1576; 2048]
  [] [] [] (mkId 33).
Definition M_q : Manifest := mkManifest 1 [e3; e4; e5] [a41; a42].
Definition env_q : Env := mkEnv M_q Pi_w [] [] c_w 1.
Definition unit_q (l : list SItem) : RawUnit :=
  mkRawUnit (enc (fSk s1) (mkSk (mkId 1) l)) [].
Definition ask_page (f : nat) (b : bool) : option PageRequest :=
  Some (mkPageRequest (mkId f) b).
(* No claim, both pages, a facsimile without anchors. *)
Definition l_pages : list SItem :=
  [SQ (mkId 1) (mkId 3) 0 1 None; SQ (mkId 2) (mkId 4) 0 2 (ask_page 40 false);
   SQ (mkId 3) (mkId 4) 0 2 (ask_page 41 true)].
(* The text of three widths, its middle without a known border, the same
   facsimile without fallback. *)
Definition l_texts : list SItem :=
  [SQ (mkId 1) (mkId 5) 0 3 None; SQ (mkId 2) (mkId 5) 1 1 None;
   SQ (mkId 3) (mkId 4) 0 2 (ask_page 41 false)].

Definition quote (i ev len rv aoff : nat) (x : Text) (pg : PageSt) : QuoteOut :=
  mkQuote (mkId i) x (mkId ev) 0 len (mkId rv) (mkId (rv + 10)) (mkId (rv + 20)) aoff
    (mkId 0) (mkId 1) pg 100.
Definition both_pages : PageSt := Verified (mkId 40) [mkId 0; mkId 1] [mkId 1; mkId 2].
Definition out_pages : list Item :=
  [mkItem (mkId 1) KQ (DQ (quote 1 3 1 11 1 [1576] NoClaim));
   mkItem (mkId 2) KQ (DQ (quote 2 4 2 12 0 [1576; 1576] both_pages));
   mkItem (mkId 3) KQ (DQ (quote 3 4 2 12 0 [1576; 1576] (TextOnly (mkId 41))))].
Definition out_texts : list Item :=
  [mkItem (mkId 1) KQ (DQ (quote 1 5 3 13 0 [98; 1576; 2048] NoClaim));
   mkItem (mkId 2) KQ (DW unverified_boundary); mkItem (mkId 3) KQ (DW unverified_page)].
(* Both sets of the manifest are in the order of the encodings. *)
Lemma M_q_enc : Enc (fManifest s1) M_q.
Proof.
  assert (O : forall A (F : Format A) x y, lexb (enc F x) (enc F y) = true -> by_enc F x y)
    by (intros A F x y; exact (proj2 (lexb_spec _ _))).
  split; [inside|]. split; (split; [inside|]).
  - split; [apply O; vm_compute; reflexivity|]. split; [apply O; vm_compute; reflexivity|exact I].
  - split; [apply O; vm_compute; reflexivity|exact I].
Qed.
Example quotes_out :
  gate_a (codec_p 0) env_q (unit_q l_pages) = UnitOk header_w out_pages /\
  gate_a (codec_p 0) env_q (unit_q l_texts) = UnitOk header_w out_texts.
Proof. split; vm_compute; reflexivity. Qed.
Example quotes_enc : forall l, l = l_pages \/ l = l_texts ->
  Premises (codec_p 0) env_q (unit_q l) /\
  Enc (fUnit s1) (gate_a (codec_p 0) env_q (unit_q l)).
Proof.
  intros l L. destruct quotes_out as (R1 & R2). split.
  - split; [apply codec_params; lia|]. unfold Inputs, env_q.
    cbn [env_m env_policy env_h env_o env_c env_t].
    split; [exact M_q_enc|]. split; [inside|]. split; [inside|]. split; [inside|].
    split; [inside|]. split; [inside|]. destruct L as [->| ->]; inside.
  - apply (enc_without_trans (codec_p 0)); [exact (proj1 (codec_params 0 ltac:(lia)) _)|].
    intros h xs it tr OUT I E.
    destruct L as [->| ->]; [rewrite R1 in OUT|rewrite R2 in OUT]; injection OUT as <- <-;
      destruct I as [<-|[<-|[<-|[]]]]; discriminate E.
Qed.
Example quotes_read : forall l, l = out_pages \/ l = out_texts ->
  dec (prs s1 RUnit) (enc (fUnit s1) (UnitOk header_w l)) = Some (UnitOk header_w l).
Proof. intros l [->| ->]; vm_compute; reflexivity. Qed.
(* The prefix of the text counts bytes, len counts scalars; aoff = 1 with off = 0
   in the fragment. *)
Example quote_bytes :
  enc (fQuoteOut s1) (quote 1 5 3 13 0 [98; 1576; 2048] NoClaim) =
    bs (n8 1 ++ n8 6 ++ [98; 216; 168; 224; 160; 128] ++ [5] ++ n8 0 ++ n8 3 ++
        [13; 23; 33] ++ n8 0 ++ [0; 1] ++ [0] ++ n8 100) /\
  enc (fQuoteOut s1) (quote 1 3 1 11 1 [1576] NoClaim) =
    bs (n8 1 ++ n8 2 ++ [216; 168] ++ [3] ++ n8 0 ++ n8 1 ++ [11; 21; 31] ++ n8 1 ++
        [0; 1] ++ [0] ++ n8 100) /\
  enc (fPageSt s1) both_pages = bs ([1; 40] ++ n8 2 ++ n8 0 ++ n8 1 ++ n8 2 ++ [1; 2]) /\
  enc (fPageSt s1) (TextOnly (mkId 41)) = bs [2; 41].
Proof. vm_compute. auto. Qed.

(* ---------- Small ℓ ---------- *)
(* At ℓ = 1 a quote has up to 256 anchors and pages and never 257; at ℓ = 0 there
   is one digest, so one anchor and one page. *)
Example pages_256 :
  let K n := Occurs s1 (fun _ q => exists f ps ids, q_page q = Verified f ps ids /\
    length ps = n /\ length ids = n) in K 256 /\ ~ K 257.
Proof.
  assert (E : 2 ^ (8 * hash_bytes s1) = 256) by reflexivity.
  split; [|intro H]; [|apply pages_exact in H as (_ & _ & H); rewrite E in H; lia].
  apply pages_exact. rewrite E. split; [lia|]. split; [inside|apply le_n].
Qed.
Example pages_0 : forall k n,
  Occurs (mkScheme 0) (fun _ q => exists f ps ids, q_page q = Verified f ps ids /\
    length ps = k /\ length ids = n) <-> k = 1 /\ n = 1.
Proof.
  intros k n. rewrite pages_exact. change (2 ^ (8 * hash_bytes (mkScheme 0))) with 1.
  split; [lia|]. intros [-> ->]. split; [lia|]. split; [inside|apply le_n].
Qed.
