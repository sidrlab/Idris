(* W11. A value of every type of the list Ty at ℓ = 2: it is in Enc and is read
   back. Together the values have all constructors, empty and nested lists and Pat
   of both widths. Then the lengths and the edges of UTF-8, the refused forms, and
   the skeleton sk₁ of §13.5 at ℓ = 32 as it is listed in CODEC.md. *)
From Stdlib Require Import String List Arith Bool NArith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl GenericSpec
  CodecSpec CodecAlg CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl TheoremsCodec
  NonVacuitySpec ExamplesW11.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- Values ---------- *)
(* The fields of a record differ from each other, so two of them cannot be
   exchanged unnoticed. *)
Definition v_entry : Entry := mkEntry (mkId 1) (mkId 2) (Some 3) (mkId 4) 5 [6; 130]
  [8; 131] [9; 135] [12; 13; 12] (mkId 14).
Definition v_entry0 : Entry := mkEntry (mkId 256) (mkId 2) None (mkId 4) 0 [] [] [] [] (mkId 14).
Definition v_basis : AnchorBasis := mkBasis 8 (Some (mkId 9)) (mkId 10).
Definition v_anchor : Anchor :=
  mkAnchor (mkId 1) (mkId 2) 3 4 (mkId 5) (mkId 6) [132] candidate v_basis.
Definition v_anchor2 : Anchor :=
  mkAnchor (mkId 256) (mkId 2) 3 4 (mkId 5) (mkId 6) [] unavailable (mkBasis 8 None (mkId 10)).
Definition v_manifest : Manifest := mkManifest 1 [v_entry; v_entry0] [v_anchor; v_anchor2].
(* Between them the rules have Any and OneOf at both widths of Pat. *)
Definition v_rule : Rule := mkRule (mkId 1) DenyRule (OneOf [mkId 2]) (OneOf [mkId 4; mkId 3]) Any
  (OneOf []) external_model (OneOf [mkId 6]) (mkId 7) 8 9.
Definition v_rule2 : Rule := mkRule (mkId 10) AllowRule Any Any (OneOf [mkId 11])
  (OneOf [mkId 12; mkId 13]) citation Any (mkId 14) 15 16.
Definition v_auth : AuthEntry :=
  mkAuthEntry (mkId 1) (mkId 2) (mkId 3) (OneOf [mkId 4; mkId 5]) 6 7 (Some 8).
Definition v_auth2 : AuthEntry := mkAuthEntry (mkId 9) (mkId 2) (mkId 3) Any 6 7 None.
Definition v_policy : Policy := mkPolicy (mkId 1) 2 3 [v_rule; v_rule2] [(mkId 4, 5)]
  [(mkId 6, 7)] [(mkId 8, 9); (mkId 10, 11)] [(mkId 12, 13)] [v_auth; v_auth2].
Definition v_policy0 : Policy := mkPolicy (mkId 1) 2 3 [] [] [] [] [] [v_auth2].
Definition v_context : RequestContext :=
  mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some (mkId 5)).
Definition v_sk : Sk := mkSk (mkId 1)
  [SQ (mkId 2) (mkId 3) 4 5 (Some (mkPageRequest (mkId 6) true)); SQ (mkId 4) (mkId 3) 4 5 None;
   ST (mkId 7) (mkId 2); SX (mkId 8) 99 (bs [1; 2; 203])].
Definition v_tp : TP := mkTP (mkId 1) (mkId 2).
Definition v_pay : Payload := [(mkId 3, enc (fTP s2) v_tp); (mkId 5, [])].
Definition v_record : PepRecord := mkPepRecord (mkId 1) ocr (mkId 2) (mkId 3) (mkId 4) (mkId 5) 6 7
  (mkId 8) (Some (mkId 9)) (mkId 10) (mkId 11) (mkId 12) (bs [13; 202]) 15 (mkId 16).
Definition v_seg : Seg := mkSeg 1 2 [3; 133].
Definition v_page : PageSt :=
  Verified (mkId 13) [mkId 15; mkId 14; mkId 15] [mkId 255; mkId 256].
Definition v_quote (pg : PageSt) : QuoteOut := mkQuote (mkId 1) [2; 130] (mkId 4) 5 6 (mkId 7)
  (mkId 8) (mkId 9) 10 (mkId 11) (mkId 12) pg 18.
Definition v_trans : TransOut := mkTrans (mkId 1) (mkId 2) (mkId 3) 4 5 (mkId 6)
  [v_seg; mkSeg 3 1 []] Unreviewed (mkId 7) (mkId 8) (mkId 9) (Some (mkId 10)) 11.
Definition v_trans0 : TransOut := mkTrans (mkId 1) (mkId 2) (mkId 3) 4 5 (mkId 6) [] Unreviewed
  (mkId 7) (mkId 8) (mkId 9) None 11.
Definition v_header : Header := mkHeader (mkId 1) (mkId 2) (mkId 3) v_context 4.
Definition v_items : list Item :=
  [mkItem (mkId 1) KQ (DQ (v_quote v_page)); mkItem (mkId 2) KQ (DQ (v_quote NoClaim));
   mkItem (mkId 3) KQ (DQ (v_quote (TextOnly (mkId 13))));
   mkItem (mkId 4) (KT (mkId 1)) (DT v_trans);
   mkItem (mkId 5) (KX 0) (DW unsupported_type)].
Definition sample (t : Ty) : den t := match t return den t with
  | REntry => v_entry | RBasis => v_basis | RAnchor => v_anchor | RManifest => v_manifest
  | RRule => v_rule | RAuthEntry => v_auth | RPolicy => v_policy | RContext => v_context
  | RRawUnit => mkRawUnit (enc (fSk s2) v_sk) v_pay | RPageRequest => mkPageRequest (mkId 6) false
  | RSk => v_sk | RTP => v_tp | RRecord => v_record | RSeg => v_seg
  | RQuoteOut => v_quote v_page | RTransOut => v_trans
  | RItem => mkItem (mkId 4) (KT (mkId 1)) (DT v_trans) | RHeader => v_header
  | RBool => true | RAnchorStatus => candidate | REffect => DenyRule | ROp => redistribution
  | RPageSt => v_page | RTSt => Unreviewed | RKind => KX 99 | RDecision => DW invalid_record
  | RUnit => UnitOk v_header v_items | RReason => invalid_record
  | RSItem => SX (mkId 8) 99 (bs [1; 2; 203])
  | RUnder m => match m return LabelTy m with
    | LEntry => tuple (entry_rest s2) v_entry | LAnchor => tuple (anchor_rest s2) v_anchor
    | LManifest => mkManifest 1 [] [v_anchor2] | LPolicy => tuple (policy_rest s2) v_policy0
    | LPepRecord => tuple (record_rest s2) v_record | LSkeleton => enc (fSk s2) v_sk
    | LTPayload => v_pay | LQuote => v_quote NoClaim | LTranslation => v_trans0
    | LUnit => UnitW malformed_unit | LInputO => (1, [v_record; v_record])
    | LInputH => (1, [v_policy0; v_policy0]) | LInputRv => (1, None)
    | LPepSource => (mkId 1, (2, (3, [130; 134])))
    end
  end.

(* ---------- In Enc and read back ---------- *)
Local Ltac within := lazymatch goal with
  | |- bounded _ => apply w64; vm_compute; reflexivity
  | |- bounded_digest s2 _ => apply w16; vm_compute; reflexivity
  | |- valid _ => apply validb_spec; vm_compute; reflexivity
  | |- StrictlySorted _ [] => exact I
  | |- StrictlySorted _ [_] => exact I
  | |- StrictlySorted _ (_ :: _ :: _) => split; within
  | |- by_enc _ _ _ => apply lexb_spec; vm_compute; reflexivity
  | |- AdmissibleA.AnchorLt _ _ => apply Nat.ltb_lt; vm_compute; reflexivity
  | |- ~ In _ _ => vm_compute; intuition discriminate
  | |- _ /\ _ => split; within
  | |- True => exact I
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) => apply Forall_cons; within
  | |- Forall _ v_items => unfold v_items; within
  | |- Forall _ v_pay => unfold v_pay; within
  | |- _ => progress cbn -[bounded bounded_digest valid utf8len by_enc StrictlySorted In be];
      within
  end.
Example samples_enc : forall t, Enc (fmt s2 t) (sample t).
Proof. intros [| | | | | | | | | | | | | | | | | | | | | | | | | | | | |[]]; within. Qed.
(* By computation, not through C1. *)
Example samples_read : forall t, dec (prs s2 t) (enc (fmt s2 t) (sample t)) = Some (sample t).
Proof.
  intros [| | | | | | | | | | | | | | | | | | | | | | | | | | | | |[]]; vm_compute; reflexivity.
Qed.
(* The enumerations and the numbers of their constructors, for all values. *)
Example enumerations_read :
  (forall v, dec pBool (enc fBool v) = Some v) /\
  (forall v, dec pStatus (enc fAnchorStatus v) = Some v) /\
  (forall v, dec pEffect (enc fEffect v) = Some v) /\ (forall v, dec pOp (enc fOp v) = Some v) /\
  (forall v, dec pTSt (enc fTSt v) = Some v) /\ (forall v, dec pReason (enc fReason v) = Some v).
Proof. repeat split; intros []; vm_compute; reflexivity. Qed.
(* A number after the last constructor. *)
Example numbers_refused :
  read RBool [2] = None /\ read RAnchorStatus [3] = None /\ read REffect [2] = None /\
  read ROp [16] = None /\ read RTSt [1] = None /\ read RReason [26] = None /\
  read RKind [3] = None /\ read RPageSt [3] = None /\ read RDecision [3] = None /\
  read RUnit [2] = None /\ dec (pOption pU64) (bs (2 :: n8 0)) = None /\
  dec (pPat pU64) (bs (2 :: n8 0)) = None.
Proof. vm_compute. auto 20. Qed.

(* ---------- Text ---------- *)
(* Scalars are given in N: in nat the greatest one has a million constructors. *)
Definition scalars_of (l : list N) : Text := map N.to_nat l.
Definition read_text (l : list nat) : option (list N) :=
  option_map (map N.of_nat) (dec pText (bs (n8 (length l) ++ l))).
(* Four scalars of one to four bytes: the prefix is 10, the length in scalars 4. *)
Example text_lengths : let x := scalars_of [98; 1576; 2325; 65536]%N in
  length x = 4 /\ utf8len x = 10 /\
  enc fText x = bs (n8 10 ++ [98; 216; 168; 224; 164; 149; 240; 144; 128; 128]).
Proof. vm_compute. auto. Qed.
(* The edges of the four forms and of the surrogates, U+0000, U+FEFF. By C2 these
   are also the bytes that are written. *)
Definition edges : list (N * list nat) :=
  [(0%N, [0]); (127%N, [127]); (128%N, [194; 128]); (2047%N, [223; 191]); (2048%N, [224; 160; 128]);
   (55295%N, [237; 159; 191]); (57344%N, [238; 128; 128]); (65279%N, [239; 187; 191]);
   (65535%N, [239; 191; 191]); (65536%N, [240; 144; 128; 128])].
Example edges_read : map (fun e => read_text (snd e)) edges = map (fun e => Some [fst e]) edges.
Proof. vm_compute. reflexivity. Qed.
(* Longer forms, surrogates, bytes that begin no scalar. *)
Definition refused_texts : list (list nat) :=
  [[192; 128]; [193; 191]; [224; 128; 128]; [224; 159; 191]; [240; 128; 128; 128];
   [237; 160; 128]; [128]; [216]; [216; 40]; [224; 164]; [255];
   [248; 136; 128; 128; 128]].
Example texts_refused : map read_text refused_texts = repeat None 12.
Proof. vm_compute. reflexivity. Qed.
(* The greatest scalar U+10FFFF and the next value, by the form of four bytes: to
   compute them in nat takes the kernel too long. *)
Lemma form4 a b c d : 16 <= a * 64 + b -> b < 64 -> c < 64 -> d < 64 ->
  utf8_scalar (((a * 64 + b) * 64 + c) * 64 + d) = bs [240 + a; 128 + b; 128 + c; 128 + d].
Proof.
  intros A B C D. set (v := ((a * 64 + b) * 64 + c) * 64 + d).
  assert (V1 : v / 64 = (a * 64 + b) * 64 + c /\ v mod 64 = d).
  { unfold v. rewrite Nat.div_add_l, Nat.div_small, (Nat.add_comm _ d), Nat.Div0.mod_add,
      Nat.mod_small by lia. lia. }
  assert (V2 : ((a * 64 + b) * 64 + c) / 64 = a * 64 + b /\ ((a * 64 + b) * 64 + c) mod 64 = c).
  { rewrite Nat.div_add_l, Nat.div_small, (Nat.add_comm _ c), Nat.Div0.mod_add,
      Nat.mod_small by lia. lia. }
  assert (V3 : (a * 64 + b) / 64 = a /\ (a * 64 + b) mod 64 = b).
  { rewrite Nat.div_add_l, Nat.div_small, (Nat.add_comm _ b), Nat.Div0.mod_add,
      Nat.mod_small by lia. lia. }
  destruct V1 as [Q1 R1], V2 as [Q2 R2], V3 as [Q3 R3].
  unfold utf8_scalar. rewrite div12, div18. change (2 ^ 6) with 64.
  destruct (Nat.ltb_spec v 128) as [E|_]; [unfold v in E; lia|].
  destruct (Nat.ltb_spec v 2048) as [E|_]; [unfold v in E; lia|].
  destruct (Nat.ltb_spec v 65536) as [E|_].
  { exfalso. revert E. replace 65536 with (1024 * 64) by reflexivity. unfold v. lia. }
  now rewrite Q1, R1, Q2, R2, Q3, R3.
Qed.
Lemma top_value : S (((4 * 64 + 15) * 64 + 63) * 64 + 63) = 1114112.
Proof. apply Nat2N.inj. vm_compute. reflexivity. Qed.
Example greatest_scalar : let v := ((4 * 64 + 15) * 64 + 63) * 64 + 63 in
  scalar v /\ dec pText (bs (n8 4 ++ [244; 143; 191; 191])) = Some [v].
Proof.
  intro v. assert (S2 : scalar v).
  { split; [rewrite <- top_value; apply Nat.lt_succ_diag_r|]. intros [_ H]. revert H.
    replace 57343 with (1024 * 55 + 1023) by reflexivity. unfold v. lia. }
  split; [exact S2|].
  assert (F : utf8_scalar v = bs [244; 143; 191; 191]) by (apply form4; lia).
  assert (K : Enc fText [v]).
  { split; [now constructor|]. cbn [utf8len]. rewrite <- scalar_length, F. inside. }
  pose proof (dec_c1 _ _ (proj1 (laws_text True) I) [v] K) as R.
  cbn [enc fText utf8len] in R. unfold utf8 in R. cbn [map concat] in R.
  rewrite <- scalar_length, F in R. exact R.
Qed.
Example above_scalars : dec pText (bs (n8 4 ++ [244; 144; 128; 128])) = None.
Proof.
  change (bs (n8 4 ++ [244; 144; 128; 128])) with (be 8 4 ++ bs [244; 144; 128; 128]).
  destruct (dec pText _) as [x|] eqn:E; [exfalso|reflexivity].
  apply (dec_c2 _ _ (proj2 (laws_text True))) in E as [[V _] W]. cbn [enc fText] in W.
  apply be_split in W as [_ W]. destruct x as [|c x]; [discriminate W|].
  apply Forall_inv in V. destruct (scalar_read c V) as (a & t & E1 & E2 & E3).
  unfold utf8 in W. cbn [map concat] in W. rewrite E1 in W. cbn [app bs map] in W.
  injection W as -> W. change (sc_width (byte_nat (byte 244))) with 4 in E2.
  destruct t as [|x1 [|x2 [|x3 [|? ?]]]]; try discriminate E2. cbn [app] in W.
  injection W as -> -> -> _. revert E3 V. unfold sc_value. cbn [map].
  rewrite !byte_small by lia. intros <- [V _]. rewrite <- top_value in V. revert V.
  replace 262144 with (64 * 64 * 64) by reflexivity.
  replace 4096 with (64 * 64) by reflexivity. lia.
Qed.

(* ---------- sk₁ at ℓ = 32 ---------- *)
(* The listing of CODEC.md, 121 bytes. *)
Definition s32 : Scheme := mkScheme 32.
Example sk1_listing : enc (fSk s32) sk1 =
  bs (n8 1 ++ n8 2 ++
      n8 0 ++ n8 1 ++ n8 49 ++ (repeat 0 31 ++ [1]) ++ n8 0 ++ n8 1 ++ [0] ++
      n8 1 ++ n8 2 ++ n8 8 ++ n8 1) /\
  length (enc (fSk s32) sk1) = 121 /\ dec (prs s32 RSk) (enc (fSk s32) sk1) = Some sk1.
Proof. vm_compute. auto. Qed.
