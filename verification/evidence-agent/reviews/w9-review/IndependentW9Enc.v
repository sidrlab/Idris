(* Independent W9 definitions review at 19cf40af8a5068e99b129312e231d2513cbd839e. Not a W9 module.
   The laws C1-C4 of CodecSpecB.v hold with readers written here, the bytes of E0a are kept, the order
   of V is the order of bytes, the address and the signature of a row do what SIGN asks, ENC_b holds
   for every unit of the second pass. The tables themselves are compared in TablesW9.v. *)
From Stdlib Require Import String List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec GenericRefl OrderInstances CodecSpec CodecAlg
  CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl TheoremsCodec TheoremsObj TheoremsOrder NonVacuitySpec
  ReviewSpec AdmissibleB CodecSpecB RegistrySpec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ================= 1. The bytes of E0a are kept ================= *)
Lemma enc_items s items : concat (map (enc (fItemB s)) (on_items iota_dec items)) = concat (map (enc (fItem s)) items).
Proof.
  unfold on_items. rewrite map_map. f_equal. apply map_ext.
  intros [a b [q|[t1 t2 t3 t4 t5 t6 t7 [] t9 t10 t11 t12 t13]|w]]; reflexivity.
Qed.
Lemma Enc_item s i : Enc (fItemB s) (mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i))) <-> Enc (fItem s) i.
Proof. destruct i as [a b [q|[t1 t2 t3 t4 t5 t6 t7 [] t9 t10 t11 t12 t13]|w]]; reflexivity. Qed.
Theorem iota_bytes s U : enc (fUnitB s) (iota U) = enc (fUnit s) U /\ (Enc (fUnitB s) (iota U) <-> Enc (fUnit s) U).
Proof.
  destruct U as [h items|w]; [|split; reflexivity]. split.
  - change (byte 0 :: enc (fHeader s) h ++ be 8 (length (on_items iota_dec items)) ++ concat (map (enc (fItemB s)) (on_items iota_dec items)) =
      byte 0 :: enc (fHeader s) h ++ be 8 (length items) ++ concat (map (enc (fItem s)) items)).
    rewrite enc_items. unfold on_items. rewrite length_map. reflexivity.
  - change (Enc (fHeader s) h /\ bounded (length (on_items iota_dec items)) /\ Forall (Enc (fItemB s)) (on_items iota_dec items) <->
      Enc (fHeader s) h /\ bounded (length items) /\ Forall (Enc (fItem s)) items).
    unfold on_items. rewrite length_map, Forall_map.
    assert (E : Forall (fun i => Enc (fItemB s) (mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i)))) items <-> Forall (Enc (fItem s)) items).
    { rewrite !Forall_forall. split; intros A i I; [exact (proj1 (Enc_item s i) (A i I))|exact (proj2 (Enc_item s i) (A i I))]. }
    rewrite E. reflexivity.
Qed.
Theorem reasons_kept w : enc fReasonB (Known_a w) = enc fReason w. Proof. reflexivity. Qed.
Theorem input_Rv_kept s n : objB s n (Old LInputRv) (n, None) = obj s n LInputRv (n, None).
Proof. reflexivity. Qed.
Theorem dRv_kept s Hash n : dRv s Hash n None = mkId (digest s Hash n LInputRv (n, None)).
Proof. reflexivity. Qed.

(* ================= 2. Readers and laws ================= *)
Ltac cases n := repeat (destruct n as [|n]; [let H := fresh in intro H; injection H as <-; reflexivity|]); now destruct n.
Ltac rd H := unfold pOn; rewrite H; cbn [bind]; unfold pRet; reflexivity.
Ltac inv := match goal with
  | H : pOn _ ?p ?b = Some _ |- _ => unfold pOn in H; destruct (p b) as [[? ?]|] eqn:E; [|discriminate];
      cbn [bind] in H; unfold pRet in H; injection H as <- <-
  | H : pRet _ _ = Some _ |- _ => unfold pRet in H; injection H as <- <- end.
Ltac places n := repeat (destruct n as [|n]; [let H := fresh in intro H; injection H as <-; intro|]); try (now destruct n).
Ltac done K := split; [reflexivity|split; [exact K|reflexivity]].
Ltac tup := let t := fresh in intro t; repeat match goal with x : (_ * _)%type |- _ => destruct x end; reflexivity.
Ltac row := unfold fRow; apply laws_on; [now intros []|tup|]; cbn [kinds tuple follow field].
Ltac fields := repeat match goal with
  | |- Laws _ (fPair _ _) _ => apply laws_pair
  | |- Laws _ (fOption _) _ => apply laws_option
  | |- Laws _ (fList _) _ => apply laws_list
  | |- Laws _ sid _ => apply laws_sid
  | |- Laws _ (did _) _ => apply laws_did
  | |- Laws _ u64 _ => apply laws_u64
  | |- Laws _ fText _ => apply laws_text
  | |- Laws _ fBytes _ => apply laws_bytes
  | |- Laws _ fSeg _ => apply laws_seg
  | |- Laws _ (fAuthEntry _) _ => apply laws_auth
  | |- Laws _ fKind _ => apply laws_kind end.
Section Readers.
Variables (P : Prop) (s : Scheme).
Local Open Scope reader_scope.
Definition rVerdict : parser Verdict := pEnum [Accept; Reject; Contested].
Definition rCC : parser CC := pOn (fun '(a, (b, (c, (d, (e, (f, (g, (h, i)))))))) => mkCC a b c d e f g h i)
  (pDid s ** pU64 ** pU64 ** pText ** pSid ** pList pSeg ** pSid ** pSid ** pOption (pDid s)).
Definition rCore : parser ReportCore := pOn (fun '(a, (b, (c, (d, (e, (f, (g, (h, i)))))))) => mkReportCore a b c d e f g h i)
  (pDid s ** pSid ** pSid ** pDid s ** pDid s ** rVerdict ** pU64 ** pU64 ** pDid s).
Definition rReport : parser Report := pOn (fun '(a, (b, c)) => mkReport a b c) (pDid s ** rCore ** pBytes).
Definition rAction : parser Action := pAlt [pRet Withdraw; pOn Supersede (pDid s)].
Definition rECore : parser EventCore := pOn (fun '(a, (b, (c, (d, (e, f))))) => mkEventCore a b c d e f)
  (pDid s ** rAction ** pSid ** pDid s ** pU64 ** pDid s).
Definition rEvent : parser Event := pOn (fun '(a, b) => mkEvent a b) (rECore ** pBytes).
Definition rRow : parser RegRow := pAlt [pOn (fun '(w, x) => RowR w x) (pU64 ** rReport); pOn (fun '(w, x) => RowE w x) (pU64 ** rEvent)].
Definition rRegistry : parser Registry := pOn (fun '(a, (b, c)) => mkRegistry a b c) (pDid s ** pList (pAuthEntry s) ** pList rRow).
Definition ltb2 (x y : ProtoId * ReportId) : bool :=
  ((id_nat (fst x) <? id_nat (fst y)) || ((id_nat (fst x) =? id_nat (fst y)) && (id_nat (snd x) <? id_nat (snd y))))%bool.
Definition rTSt : parser TStB := pAlt [pRet Unreviewed_b; pOn Reviewed (pSet ltb2 (pDid s ** pDid s))].
Definition rReason : parser ReasonB := pEnum (map Known_a all_reason ++ [By_review review_unavailable; By_review review_negative]).
Definition rTrans : parser TransOutB := pOn (fun '(p, (q, (r, (a, (n, (l, (g, (st, (i, (pr, (m, (gl, v)))))))))))) =>
    mkTransB p q r a n l g st i pr m gl v)
  (pSid ** pSid ** pDid s ** pU64 ** pU64 ** pSid ** pList pSeg ** rTSt ** pDid s ** pSid ** pSid ** pOption (pDid s) ** pU64).
Definition rDecision : parser DecisionB := pAlt [pOn DQb (pQuoteOut s); pOn DTb rTrans; pOn DWb rReason].
Definition rItem : parser ItemB := pOn (fun '(p, (k, d)) => mkItemB p k d) (pSid ** pKind ** rDecision).
Definition rUnit : parser UnitB := pAlt [pOn (fun '(h, l) => UnitOkB h l) (pHeader s ** pList rItem); pOn UnitWB rReason].

Lemma l_verdict : Laws P fVerdict rVerdict.
Proof. apply laws_enum; [cbn; lia|now intros []|]. intros n v. unfold rVerdict. cases n. Qed.
Lemma l_cc : Laws P (fCC s) rCC. Proof. row. fields. Qed.
Lemma l_core : Laws P (fReportCore s) rCore. Proof. row. fields. exact l_verdict. Qed.
Lemma l_report : Laws P (fReport s) rReport. Proof. row. fields. exact l_core. Qed.
Lemma l_action : Laws P (fAction s) rAction.
Proof.
  destruct (laws_did P s ReportTag) as [D1 D2]. apply laws_alt.
  - intros HP [|x] r K; (split; [lia|]); (eexists; split; [reflexivity|]); [reflexivity|rd (D1 HP x r K)].
  - intros n q b v r. cbn [nth_error]. places n; inv; [now repeat split|]. apply D2 in E as [K ->]. done K.
Qed.
Lemma l_ecore : Laws P (fEventCore s) rECore. Proof. row. fields. exact l_action. Qed.
Lemma l_event : Laws P (fEvent s) rEvent. Proof. row. fields. exact l_ecore. Qed.
Lemma l_row : Laws P (fRegRow s) rRow.
Proof.
  assert (A : Laws P (u64 ** fReport s)%format (pU64 ** rReport)) by (fields; exact l_report).
  assert (B : Laws P (u64 ** fEvent s)%format (pU64 ** rEvent)) by (fields; exact l_event).
  destruct A as [A1 A2], B as [B1 B2]. apply laws_alt.
  - intros HP [w x|w x] r K; (split; [lia|]); (eexists; split; [reflexivity|]); [rd (A1 HP (w, x) r K)|rd (B1 HP (w, x) r K)].
  - intros n q b v r. cbn [nth_error]. places n; inv.
    + apply A2 in E as [K ->]. destruct p as [w x]. done K.
    + apply B2 in E as [K ->]. destruct p as [w x]. done K.
Qed.
Lemma l_registry : Laws P (fRegistry s) rRegistry. Proof. row. fields. exact l_row. Qed.
Lemma ltb2_spec x y : PairLt x y <-> ltb2 x y = true.
Proof.
  destruct x as [[a] [b]], y as [[c] [d]]. unfold PairLt, ltb2. cbn [fst snd id_nat].
  rewrite Bool.orb_true_iff, Bool.andb_true_iff, !Nat.ltb_lt, Nat.eqb_eq. split; (intros [H|[H K]]; [left; exact H|right; split; [congruence|exact K]]).
Qed.
Lemma l_tst : Laws P (fTStB s) rTSt.
Proof.
  assert (V : Laws P (fSet PairLt (did s ** did s)%format) (pSet ltb2 (@pDid s ProtoTag ** @pDid s ReportTag))).
  { apply laws_set; [exact ltb2_spec|fields]. }
  destruct V as [V1 V2]. apply laws_alt.
  - intros HP [|V] r K; (split; [lia|]); (eexists; split; [reflexivity|]); [reflexivity|rd (V1 HP V r K)].
  - intros n q b v r. cbn [nth_error]. places n; inv; [now repeat split|]. apply V2 in E as [K ->]. done K.
Qed.
Definition num_reason (v : ReasonB) : nat := match v with
  | Known_a w => match enc fReason w with [x] => byte_nat x | _ => 0 end
  | By_review review_unavailable => 26 | By_review review_negative => 27 end.
Lemma l_reason : Laws P fReasonB rReason.
Proof.
  assert (E : Laws P (fSum (fun v => con0 (num_reason v))) rReason).
  { apply laws_enum; [cbn; lia|now intros [[]|[]]|]. intros n v. cbn. cases n. }
  assert (S : forall v, enc (fSum (fun v => con0 (num_reason v))) v = enc fReasonB v) by (intros [[]|[]]; reflexivity).
  destruct E as [E1 E2]. split.
  - intros HP v r K. rewrite <- S. apply (E1 HP v r). exact I.
  - intros b v r H. destruct (E2 b v r H) as [_ X]. rewrite S in X. split; [destruct v; exact I|exact X].
Qed.
Lemma l_trans : Laws P (fTransOutB s) rTrans. Proof. row. fields. exact l_tst. Qed.
Lemma l_decision : Laws P (fDecisionB s) rDecision.
Proof.
  destruct (laws_quote P s) as [Q1 Q2], l_trans as [T1 T2], l_reason as [R1 R2]. apply laws_alt.
  - intros HP [q|t|w] r K; (split; [lia|]); (eexists; split; [reflexivity|]); [rd (Q1 HP q r K)|rd (T1 HP t r K)|rd (R1 HP w r K)].
  - intros n q b v r. cbn [nth_error]. places n; inv; [apply Q2 in E as [K ->]|apply T2 in E as [K ->]|apply R2 in E as [K ->]]; done K.
Qed.
Lemma l_item : Laws P (fItemB s) rItem. Proof. row. fields. exact l_decision. Qed.
Lemma l_unit : Laws P (fUnitB s) rUnit.
Proof.
  assert (V : Laws P (fHeader s ** fList (fItemB s))%format (pHeader s ** pList rItem)).
  { apply laws_pair; [apply laws_header|apply laws_list; exact l_item]. }
  destruct V as [V1 V2], l_reason as [R1 R2]. apply laws_alt.
  - intros HP [h l|w] r K; (split; [lia|]); (eexists; split; [reflexivity|]); [rd (V1 HP (h, l) r K)|rd (R1 HP w r K)].
  - intros n q b v r. cbn [nth_error]. places n; inv; [apply V2 in E as [K ->]; destruct p as [h l]|apply R2 in E as [K ->]]; done K.
Qed.
Definition rLabel (m : LabelB) : parser (LabelTyB m) := match m return parser (LabelTyB m) with
  | Old m => match m return parser (LabelTyB (Old m)) with
    | LTranslation => rTrans | LUnit => rUnit | LInputRv => pU64 ** pOption (pOption rRegistry)
    | LEntry => label_prs s LEntry | LAnchor => label_prs s LAnchor | LManifest => label_prs s LManifest
    | LPolicy => label_prs s LPolicy | LPepRecord => label_prs s LPepRecord | LSkeleton => label_prs s LSkeleton
    | LTPayload => label_prs s LTPayload | LQuote => label_prs s LQuote | LInputO => label_prs s LInputO
    | LInputH => label_prs s LInputH | LPepSource => label_prs s LPepSource end
  | LClaim => rCC | LReport => rCore | LEvent => rECore | LNote => pText | LKey => pBytes | LRegistry => rRegistry end.
Lemma l_label m : Laws P (labelB_fmt s m) (rLabel m).
Proof.
  destruct m as [[]| | | | | |]; cbn [labelB_fmt rLabel]; try apply laws_label.
  - exact l_trans.
  - exact l_unit.
  - fields. exact l_registry.
  - exact l_cc.
  - exact l_core.
  - exact l_ecore.
  - apply laws_text.
  - apply laws_bytes.
  - exact l_registry.
Qed.
Definition rTy (t : TyB) : parser (denB t) := match t return parser (denB t) with
  | BCC => rCC | BReportCore => rCore | BReport => rReport | BEventCore => rECore | BEvent => rEvent | BRegistry => rRegistry
  | BVerdict => rVerdict | BAction => rAction | BRow => rRow | BTSt => rTSt | BReason => rReason
  | BTransOut => rTrans | BDecision => rDecision | BItem => rItem | BUnit => rUnit | BUnder m => rLabel m end.
Lemma l_ty t : Laws P (fmtB s t) (rTy t).
Proof.
  destruct t; cbn [fmtB rTy]; first [exact l_cc|exact l_core|exact l_report|exact l_ecore|exact l_event|exact l_registry|exact l_verdict|
    exact l_action|exact l_row|exact l_tst|exact l_reason|exact l_trans|exact l_decision|exact l_item|exact l_unit|apply l_label].
Qed.
End Readers.
Theorem laws_B s : C1_codecB s (fun t => dec (rTy s t)) /\ C2_codecB s (fun t => dec (rTy s t)) /\ C3_codecB s /\ C1r_codecB s (rTy s).
Proof.
  split; [|split; [|split]]; intro t.
  - exact (dec_c1 _ _ (proj1 (l_ty True s t) I)).
  - exact (dec_c2 _ _ (proj2 (l_ty True s t))).
  - exact (laws_c3 _ _ (l_ty True s t)).
  - exact (proj1 (l_ty True s t) I).
Qed.

(* ================= 3. Labels: 20 with a type and the five reserved ones ================= *)
Definition all_labelsB : list LabelB := map Old [LEntry; LAnchor; LManifest; LPolicy; LPepRecord; LSkeleton; LTPayload;
  LQuote; LTranslation; LUnit; LInputO; LInputH; LInputRv; LPepSource] ++ [LClaim; LReport; LEvent; LNote; LKey; LRegistry].
Definition stringsB := map labelB_ds all_labelsB ++ reserved_labelsB.
Fixpoint nodupb (l : list string) : bool := match l with [] => true | x :: r => (negb (existsb (String.eqb x) r) && nodupb r)%bool end.
Lemma nodupb_ok l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intro H; [constructor|]. cbn in H. apply Bool.andb_true_iff in H as [A B]. constructor; [|exact (IH B)].
  intro I. rewrite Bool.negb_true_iff in A. assert (existsb (String.eqb x) l = true); [|congruence].
  apply existsb_exists. exists x. split; [exact I|apply String.eqb_refl].
Qed.
Theorem labels_25 : length stringsB = 25 /\ NoDup stringsB /\ (forall m, In m all_labelsB) /\
  Forall (fun x => length (ascii_bytes x) <= 30) stringsB.
Proof.
  split; [reflexivity|]. split; [apply nodupb_ok; vm_compute; reflexivity|]. split.
  - intros [[]| | | | | |]; cbn; tauto.
  - apply Forall_forall. intros x I. assert (E : forallb (fun x => length (ascii_bytes x) <=? 30) stringsB = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in E. apply Nat.leb_le. exact (E x I).
Qed.
Lemma labelB_inj m m' : labelB_ds m = labelB_ds m' -> m = m'.
Proof. destruct m as [[]| | | | | |], m' as [[]| | | | | |]; intro E; try reflexivity; discriminate E. Qed.
Lemma labelB_short m : Enc fBytes (ascii_bytes (labelB_ds m)).
Proof. apply small_u64. destruct m as [[]| | | | | |]; vm_compute; lia. Qed.
Theorem C4_B s n : C4_codecB s n.
Proof.
  apply C4_any_holds; [exact labelB_inj|exact labelB_short|]. intro m. exact (laws_c3 _ _ (l_label True s m)).
Qed.

(* ================= 4. The order of V is the order of bytes (C5) ================= *)
Theorem PairLt_is_C5 s x y : Enc (did s ** did s)%format x -> Enc (did s ** did s)%format y ->
  (PairLt x y <-> LexLt (enc (did s ** did s)%format x) (enc (did s ** did s)%format y)).
Proof. exact (proj2 (C5_holds s) (ODid ProtoTag) (ODid ReportTag) x y). Qed.

(* ================= 5. Address and signature: SIGN and NV-SIG_b ================= *)
Lemma digest_fits s Hash n m v : HashOk s Hash -> bounded_digest s (digestB s Hash n m v).
Proof.
  intro H. unfold bounded_digest, bounded_width, digestB. rewrite <- pow256, <- (H (objB s n m v)). apply be_value_bound.
Qed.
(* digest(m,v) is the d with BE_ℓ(d) = Hash(obj(m,v)), as Digest_codec of CodecSpec.v for the labels of E0a. *)
Theorem digest_B s Hash n m v : HashOk s Hash -> be (hash_bytes s) (digestB s Hash n m v) = Hash (objB s n m v).
Proof. intro H. unfold digestB. rewrite <- (H (objB s n m v)). apply be_be_value. Qed.
Section Sign.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (verify : Bytes -> Bytes -> Bytes -> bool) (p : ReviewParams).
Hypothesis HH : HashOk s Hash.
Hypothesis OK : SigOk s Hash n verify p.
Variables (pk : Bytes) (sign : Bytes -> Bytes).
Hypothesis owner : forall m, verify pk m (sign m) = true.
Hypothesis short : forall m, bounded (length pk) /\ bounded (length (sign m)) /\ bounded (length (sig_bytes pk (sign m))).
Theorem owner_signs_report c : Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk -> exists rp, rep_core rp = c /\ SignedR s Hash n p rp.
Proof.
  intros E K. set (x := sig_bytes pk (sign (body_obj s n (BodyR c)))). exists (mkReport (report_id s Hash n c) c x).
  split; [reflexivity|]. destruct (short (body_obj s n (BodyR c))) as (A & B & D). split; [|split; [reflexivity|]].
  - split; [apply digest_fits; exact HH|]. split; [exact E|exact D].
  - cbn [rep_core rep_sig]. apply OK. exists pk, (sign (body_obj s n (BodyR c))). split; [exact A|]. split; [exact B|]. split; [reflexivity|].
    split; [symmetry; exact K|apply owner].
Qed.
Theorem owner_signs_event c : Enc (fEventCore s) c -> ec_key c = key_id s Hash n pk -> exists e, ev_core e = c /\ SignedE s p e.
Proof.
  intros E K. set (x := sig_bytes pk (sign (body_obj s n (BodyE c)))). exists (mkEvent c x).
  split; [reflexivity|]. destruct (short (body_obj s n (BodyE c))) as (A & B & D). split.
  - split; [exact E|exact D].
  - cbn [ev_core ev_sig]. apply OK. exists pk, (sign (body_obj s n (BodyE c))). split; [exact A|]. split; [exact B|]. split; [reflexivity|].
    split; [symmetry; exact K|apply owner].
Qed.
Theorem NV_SIG_b_reached : bounded_digest s (id_nat (rv_claim p cc0)) -> NV_SIG_b s Hash n p.
Proof.
  intro B. assert (Z : bounded_digest s 0) by (unfold bounded_digest, bounded_width; apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  assert (N : forall k, k <= 32 -> bounded k) by exact small_u64.
  destruct (owner_signs_report (mkReportCore (rv_claim p cc0) (mkId 2) (mkId 1) (mkId 0) (key_id s Hash n pk) Accept 1 2 (mkId 0))) as (a & C & S).
  - repeat split; try exact B; try exact Z; try (apply N; cbn; lia). apply digest_fits. exact HH.
  - reflexivity.
  - exists a. unfold SignedAccept, Accepts. rewrite C. cbn. split; [exact S|]. repeat split; lia.
Qed.
(* The field sig fixes the key; what is not two strings of Bytes is refused. *)
Theorem sig_one_key k k' b b' x : rv_sig_ok p k b x = true -> rv_sig_ok p k' b' x = true -> k = k'.
Proof.
  intros A B. apply OK in A as (pk1 & s1 & E1 & F1 & X1 & <- & _). apply OK in B as (pk2 & s2 & E2 & F2 & X2 & <- & _).
  rewrite X1 in X2. unfold sig_bytes in X2. destruct (laws_c3 _ _ (laws_bytes True) _ _ _ _ E1 E2 X2) as [-> _]. reflexivity.
Qed.
Theorem sig_refused k b x : (forall pk' sg, Enc fBytes pk' -> Enc fBytes sg -> x <> enc fBytes pk' ++ enc fBytes sg) -> rv_sig_ok p k b x = false.
Proof.
  intro N. destruct (rv_sig_ok p k b x) eqn:E; [|reflexivity]. apply OK in E as (pk' & sg & A & B & X & _). contradiction (N pk' sg A B X).
Qed.
End Sign.

(* ---------- Assumptions ---------- *)
Print Assumptions iota_bytes.
Print Assumptions reasons_kept.
Print Assumptions input_Rv_kept.
Print Assumptions dRv_kept.
Print Assumptions laws_B.
Print Assumptions labels_25.
Print Assumptions C4_B.
Print Assumptions PairLt_is_C5.
Print Assumptions digest_B.
Print Assumptions owner_signs_report.
Print Assumptions owner_signs_event.
Print Assumptions NV_SIG_b_reached.
Print Assumptions sig_one_key.
Print Assumptions sig_refused.
