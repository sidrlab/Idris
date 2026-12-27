(* W11. CodecSpec and research/evidence-agent/codec-review/CodecTables.v give the
   same bytes and the same area for every value of every type, so the comparison
   of those tables with CODEC.md (check_tables.py) holds for CodecSpec as well.
   Compiled in the build directory of reproduce.sh, next to a copy of the tables. *)
From Stdlib Require Import String Ascii List Arith Bool NArith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec TextAlg TextRefl ByteAlg GenericSpec
  AdmissibleA CodecSpec CodecRefl CodecTextRefl CodecTypesRefl.
From Idris Require CodecAlg CodecTables.
Import ListNotations.
Module T := CodecTables.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

Definition Link {A} (F : Format A) (G : T.Fmt A) : Prop :=
  (forall v, enc F v = T.enc G v) /\ (forall v, Enc F v <-> T.ok G v = true).

(* ---------- Numbers and combinators ---------- *)
Lemma byte_link n : byte n = T.byte n.
Proof.
  unfold byte, T.byte, byte_of_nat, T.byte0.
  now destruct (bool_dec (n mod 256 <? 256) true).
Qed.
Lemma be_link k : forall n, be k n = T.be k n.
Proof. induction k; intro n; cbn [be T.be]; [reflexivity|]. now rewrite IHk, byte_link. Qed.
Lemma fits_spec w n : T.fits w n = true <-> n < 2 ^ w.
Proof.
  unfold T.fits. rewrite N.ltb_lt.
  assert (E : (2 ^ N.of_nat w)%N = N.of_nat (2 ^ w)) by (rewrite Nat2N.inj_pow; reflexivity).
  rewrite E. lia.
Qed.
Lemma L_u64 : Link u64 T.u64.
Proof. split; intro v; [apply (be_link 8)|]. symmetry. apply (fits_spec 64). Qed.
Lemma L_dig s : Link (dig s) (T.dig (hash_bytes s)).
Proof. split; intro v; [apply be_link|]. symmetry. apply fits_spec. Qed.
Lemma L_on {A B} (f to : A -> B) from F G : (forall a, f a = to a) -> Link F G ->
  Link (on f F) (T.fIso to from G).
Proof.
  intros E [H K]. split; intro v; cbn [enc Enc on T.enc T.ok T.fIso]; rewrite E;
    [apply H|apply K].
Qed.
Lemma L_sid tag : Link (@sid tag) (@T.sid tag).
Proof. apply L_on; [reflexivity|exact L_u64]. Qed.
Lemma L_did s tag : Link (@did s tag) (@T.did (hash_bytes s) tag).
Proof. apply L_on; [reflexivity|apply L_dig]. Qed.
Lemma L_pair {A B} (F : Format A) (G : Format B) F' G' : Link F F' -> Link G G' ->
  Link (fPair F G) (T.fPair F' G').
Proof.
  intros [H K] [H' K']. split; intros [a b]; cbn [enc Enc fPair T.enc T.ok T.fPair fst snd].
  - now rewrite H, H'.
  - now rewrite andb_true_iff, K, K'.
Qed.
Lemma L_bytes : Link fBytes T.fBytes.
Proof.
  split; intro v; cbn [enc Enc fBytes T.enc T.ok T.fBytes]; [now rewrite be_link|].
  symmetry. apply (fits_spec 64).
Qed.
Lemma L_list {A} (F : Format A) G : Link F G -> Link (fList F) (T.fList G).
Proof.
  intros [H K]. split; intro v; cbn [enc Enc fList T.enc T.ok T.fList].
  - rewrite be_link. do 2 f_equal. now apply map_ext.
  - rewrite andb_true_iff, forallb_forall, Forall_forall, (fits_spec 64).
    unfold bounded, bounded_width.
    split; intros [L I]; (split; [exact L|intros x X; apply K; auto]).
Qed.
Lemma incr_link {A} (lt : A -> A -> Prop) ltb : (forall x y, lt x y <-> ltb x y = true) ->
  forall l, StrictlySorted lt l <-> T.incr ltb l = true.
Proof.
  intros H l. induction l as [|x [|y l] IH]; [now split|now split|].
  change (T.incr ltb (x :: y :: l)) with (ltb x y && T.incr ltb (y :: l)).
  change (StrictlySorted lt (x :: y :: l)) with (lt x y /\ StrictlySorted lt (y :: l)).
  now rewrite andb_true_iff, H, IH.
Qed.
Lemma L_set {A} lt ltb (F : Format A) G : (forall x y, lt x y <-> ltb x y = true) ->
  Link F G -> Link (fSet lt F) (T.fSet ltb G).
Proof.
  intros H K. pose proof (L_list F G K) as [E O]. split; intro v; [exact (E v)|].
  change (Enc (fList F) v /\ StrictlySorted lt v <->
    T.ok (T.fList G) v && T.incr ltb v = true).
  now rewrite andb_true_iff, (incr_link lt ltb H v), (O v).
Qed.
Lemma lexb_link : CodecAlg.lexb = T.lexb.
Proof. reflexivity. Qed.
Lemma L_by_enc {A} (F : Format A) G : Link F G ->
  forall x y, by_enc F x y <-> T.by_enc G x y = true.
Proof.
  intros [E _] x y. unfold by_enc, T.by_enc. rewrite !E, <- lexb_link. apply lexb_spec.
Qed.
Lemma L_enum {A} (num : A -> nat) all : Link (fSum (fun v => con0 (num v))) (T.fEnum num all).
Proof. split; intro v; cbn; [now rewrite byte_link|now split]. Qed.
Lemma L_option {A} (F : Format A) G : Link F G -> Link (fOption F) (T.fOpt G).
Proof.
  intros [H K]. split; intros [x|];
    cbn [enc Enc fOption fSum con0 fNoArgs fst snd T.enc T.ok T.fOpt T.fSum].
  - now rewrite H, byte_link.
  - now rewrite byte_link.
  - apply K.
  - now split.
Qed.
Lemma L_pat {A} (F : Format A) G : Link F G -> Link (fPat F) (T.fPat G).
Proof.
  intro L. apply L_list in L as [H K]. split; intros [|l];
    cbn [enc Enc fPat fSum con0 fNoArgs fst snd T.enc T.ok T.fPat T.fSum].
  - now rewrite byte_link.
  - now rewrite byte_link, H.
  - now split.
  - apply K.
Qed.
Lemma scalar_link c : utf8_scalar c = T.enc_sc c.
Proof.
  unfold utf8_scalar, T.enc_sc. change (2 ^ 6) with 64. change (2 ^ 12) with 4096.
  change (2 ^ 18) with 262144. now rewrite !byte_link.
Qed.
Lemma utf8_link x : utf8 x = T.utf8 x.
Proof. unfold utf8, T.utf8. f_equal. apply map_ext, scalar_link. Qed.
Lemma L_text : Link fText T.fText.
Proof.
  split; intro v; cbn [enc Enc fText T.enc T.ok T.fText].
  - now rewrite be_link, <- utf8_link, utf8_length.
  - rewrite andb_true_iff, (fits_spec 64). change (forallb scalarb v) with (validb v).
    now rewrite validb_spec.
Qed.

(* ---------- Records and sums ---------- *)
Ltac lk := repeat match goal with
  | |- Link (fPair _ _) _ => apply L_pair
  | |- Link (fOption _) _ => apply L_option
  | |- Link (fPat _) _ => apply L_pat
  | |- Link (fList _) _ => apply L_list
  | |- Link sid _ => apply L_sid
  | |- Link (did _) _ => apply L_did
  | |- Link (dig _) _ => apply L_dig
  | |- Link u64 _ => apply L_u64
  | |- Link fText _ => apply L_text
  | |- Link fBytes _ => apply L_bytes
  | |- Link fBool _ => apply L_enum
  | |- Link fEffect _ => apply L_enum
  | |- Link fOp _ => apply L_enum
  | |- Link fAnchorStatus _ => apply L_enum
  | |- Link fReason _ => apply L_enum
  end.
(* The same tuple of fields, the same kinds. *)
Ltac row := unfold fRow; apply L_on; [reflexivity|]; cbn [kinds tuple follow field].
(* The number, then the arguments. *)
Ltac sum := split; intros [];
  cbn [enc Enc fSum con0 fNoArgs fst snd T.enc T.ok T.fSum]; rewrite ?byte_link;
  try reflexivity.
Lemma K_tst : Link fTSt T.fTSt.
Proof. split; intros []; [exact (f_equal (fun b => [b]) (byte_link 0))|now split]. Qed.

Section Registry.
Variable s : Scheme.
Local Abbreviation ell := (hash_bytes s).
Lemma K_entry_rest : Link (kinds (entry_rest s)) (T.fEntryBody ell).
Proof. unfold entry_rest, T.fEntryBody. cbn [kinds follow field]. lk. Qed.
Lemma K_entry : Link (fEntry s) (T.fEntry ell).
Proof. row. apply L_pair; [lk|exact K_entry_rest]. Qed.
Lemma K_basis : Link (fBasis s) (T.fBasis ell).
Proof. row. lk. Qed.
Lemma K_anchor_rest : Link (kinds (anchor_rest s)) (T.fAnchorBody ell).
Proof. unfold anchor_rest, T.fAnchorBody. cbn [kinds follow field]. lk. exact K_basis. Qed.
Lemma K_anchor : Link (fAnchor s) (T.fAnchor ell).
Proof. row. apply L_pair; [lk|exact K_anchor_rest]. Qed.
Lemma K_manifest : Link (fManifest s) (T.fManifest ell).
Proof.
  row. apply L_pair; [lk|]. apply L_pair; apply L_set; try (apply L_by_enc);
    first [exact K_entry|exact K_anchor].
Qed.
Lemma K_rule : Link (fRule s) (T.fRule ell).
Proof. row. lk. Qed.
Lemma K_auth : Link (fAuthEntry s) (T.fAuth ell).
Proof. row. lk. Qed.
Lemma K_policy_rest : Link (kinds (policy_rest s)) (T.fPolicyBody ell).
Proof.
  unfold policy_rest, T.fPolicyBody. cbn [kinds follow field]. lk; [exact K_rule|exact K_auth].
Qed.
Lemma K_policy : Link (fPolicy s) (T.fPolicy ell).
Proof. row. apply L_pair; [lk|exact K_policy_rest]. Qed.
Lemma K_context : Link (fContext s) (T.fContext ell).
Proof. row. lk. Qed.
Lemma K_pay : Link fPay T.fPay.
Proof. unfold fPay, T.fPay. lk. Qed.
Lemma K_raw : Link fRawUnit T.fRaw.
Proof. row. apply L_pair; [lk|exact K_pay]. Qed.
Lemma K_preq : Link (fPageRequest s) (T.fPreq ell).
Proof. row. lk. Qed.
Lemma K_frame : Link fFrame T.fFrame.
Proof. unfold fFrame, T.fFrame. lk. Qed.
Lemma K_sq : Link (fSQBody s) (T.fSQb ell).
Proof. unfold fSQBody, T.fSQb. lk. exact K_preq. Qed.
Lemma K_st : Link fSTBody T.fSTb.
Proof. exact (L_sid PropTag). Qed.
Lemma known_link g : ~ In g KnownTags <-> negb (T.known g) = true.
Proof.
  unfold T.known. change T.known_tags with KnownTags.
  rewrite negb_true_iff, <- not_true_iff_false, existsb_exists. split; intros H J; apply H.
  - destruct J as (x & J & X). apply Nat.eqb_eq in X. now subst.
  - exists g. split; [exact J|apply Nat.eqb_refl].
Qed.
Lemma K_sitem : Link (fSItem s) (T.fSItem ell).
Proof.
  split; intros [p ev off len pr|p qr|p g b];
    cbn [enc Enc fSItem T.enc T.ok T.fSItem T.frame T.ok_item].
  - rewrite (proj1 K_sq). apply (proj1 K_frame).
  - rewrite (proj1 K_st). apply (proj1 K_frame).
  - apply (proj1 K_frame).
  - rewrite andb_true_iff, <- (proj2 (L_sid PropTag) p), <- (proj2 K_sq). reflexivity.
  - rewrite andb_true_iff, <- (proj2 (L_sid PropTag) p), <- (proj2 K_st). reflexivity.
  - rewrite !andb_true_iff, <- (proj2 (L_sid PropTag) p), <- (proj2 L_u64), <- known_link,
      <- (proj2 L_bytes). tauto.
Qed.
Lemma K_sk : Link (fSk s) (T.fSk ell).
Proof. row. lk. exact K_sitem. Qed.
Lemma K_tp : Link (fTP s) (T.fTP ell).
Proof. row. lk. Qed.
Lemma K_record_rest : Link (kinds (record_rest s)) (T.fRecordBody ell).
Proof. unfold record_rest, T.fRecordBody. cbn [kinds follow field]. lk. Qed.
Lemma K_record : Link (fRecord s) (T.fRecord ell).
Proof. row. apply L_pair; [lk|exact K_record_rest]. Qed.
Lemma K_seg : Link fSeg T.fSeg.
Proof. row. lk. Qed.
Lemma K_page : Link (fPageSt s) (T.fPageSt ell).
Proof.
  assert (V : Link (did s ** fList (@sid PageTag) ** fSet AnchorLt (did s))%format
    (T.fPair (@T.did ell FacTag) (T.fPair (T.fList T.sid) (T.fSet T.by_id (T.did ell))))).
  { lk. apply L_set; [|lk]. intros x y. symmetry. apply Nat.ltb_lt. }
  unfold fPageSt, T.fPageSt. sum.
  - now rewrite (proj1 V).
  - now rewrite (proj1 (L_did s FacTag)).
  - now split.
  - apply (proj2 V).
  - apply (proj2 (L_did s FacTag)).
Qed.
Lemma K_quote : Link (fQuoteOut s) (T.fQuote ell).
Proof. row. lk. exact K_page. Qed.
Lemma K_trans : Link (fTransOut s) (T.fTrans ell).
Proof. row. lk; [exact K_seg|exact K_tst]. Qed.
Lemma K_kind : Link fKind T.fKind.
Proof.
  unfold fKind, T.fKind. sum.
  - now rewrite (proj1 (L_sid PropTag)).
  - now rewrite (proj1 L_u64).
  - now split.
  - apply (proj2 (L_sid PropTag)).
  - apply (proj2 L_u64).
Qed.
Lemma K_reason : Link fReason T.fReason.
Proof. lk. Qed.
Lemma K_decision : Link (fDecision s) (T.fDecision ell).
Proof.
  unfold fDecision, T.fDecision. sum.
  - now rewrite (proj1 K_quote).
  - now rewrite (proj1 K_trans).
  - now rewrite (proj1 K_reason).
  - apply (proj2 K_quote).
  - apply (proj2 K_trans).
  - apply (proj2 K_reason).
Qed.
Lemma K_item : Link (fItem s) (T.fItem ell).
Proof. row. lk; [exact K_kind|exact K_decision]. Qed.
Lemma K_header : Link (fHeader s) (T.fHeader ell).
Proof. row. lk. exact K_context. Qed.
Lemma K_unit : Link (fUnit s) (T.fUnit ell).
Proof.
  assert (V : Link (fHeader s ** fList (fItem s))%format
    (T.fPair (T.fHeader ell) (T.fList (T.fItem ell))))
    by (apply L_pair; [exact K_header|apply L_list; exact K_item]).
  unfold fUnit, T.fUnit. sum.
  - now rewrite (proj1 V).
  - now rewrite (proj1 K_reason).
  - apply (proj2 V).
  - apply (proj2 K_reason).
Qed.

(* ---------- The closed lists ---------- *)
(* The tables have no Empty_set of their own: CheckFormat writes it as an empty
   enumeration, with the same bytes. *)
Definition tab_empty : T.Fmt Empty_set :=
  T.fEnum (fun x : Empty_set => match x with end) [].
Definition tab_label (m : Label) : T.Fmt (LabelTy m) := match m return T.Fmt (LabelTy m) with
  | LEntry => T.fEntryBody ell | LAnchor => T.fAnchorBody ell | LManifest => T.fManifest ell
  | LPolicy => T.fPolicyBody ell | LPepRecord => T.fRecordBody ell | LSkeleton => T.fBytes
  | LTPayload => T.fPay | LQuote => T.fQuote ell | LTranslation => T.fTrans ell
  | LUnit => T.fUnit ell | LInputO => T.fPair T.u64 (T.fList (T.fRecord ell))
  | LInputH => T.fPair T.u64 (T.fList (T.fPolicy ell))
  | LInputRv => T.fPair T.u64 (T.fOpt tab_empty)
  | LPepSource => T.fPair (T.did ell) (T.fPair T.u64 (T.fPair T.u64 T.fText)) end.
Definition tab (t : Ty) : T.Fmt (den t) := match t return T.Fmt (den t) with
  | REntry => T.fEntry ell | RBasis => T.fBasis ell | RAnchor => T.fAnchor ell
  | RManifest => T.fManifest ell | RRule => T.fRule ell | RAuthEntry => T.fAuth ell
  | RPolicy => T.fPolicy ell | RContext => T.fContext ell | RRawUnit => T.fRaw
  | RPageRequest => T.fPreq ell | RSk => T.fSk ell | RTP => T.fTP ell
  | RRecord => T.fRecord ell | RSeg => T.fSeg | RQuoteOut => T.fQuote ell
  | RTransOut => T.fTrans ell | RItem => T.fItem ell | RHeader => T.fHeader ell
  | RBool => T.fBool | RAnchorStatus => T.fEnum T.num_status T.all_status
  | REffect => T.fEnum T.num_eff T.all_eff | ROp => T.fEnum T.num_op T.all_op
  | RPageSt => T.fPageSt ell | RTSt => T.fTSt | RKind => T.fKind
  | RDecision => T.fDecision ell | RUnit => T.fUnit ell | RReason => T.fReason
  | RSItem => T.fSItem ell | RUnder m => tab_label m end.
Lemma link_label m : Link (label_fmt s m) (tab_label m).
Proof.
  destruct m; cbn [label_fmt tab_label];
    first [exact K_entry_rest|exact K_anchor_rest|exact K_manifest|exact K_policy_rest
      |exact K_record_rest|exact L_bytes|exact K_pay|exact K_quote|exact K_trans|exact K_unit
      |idtac].
  - apply L_pair; [lk|apply L_list; exact K_record].
  - apply L_pair; [lk|apply L_list; exact K_policy].
  - apply L_pair; [lk|]. apply L_option. split; intros [].
  - apply (L_pair (@did s RevTag)); [lk|]. lk.
Qed.
Theorem link_all t : Link (fmt s t) (tab t).
Proof.
  destruct t; cbn [fmt tab];
    first [apply link_label|exact K_entry|exact K_basis|exact K_anchor|exact K_manifest
      |exact K_rule|exact K_auth|exact K_policy|exact K_context|exact K_raw|exact K_preq
      |exact K_sk|exact K_tp|exact K_record|exact K_seg|exact K_quote|exact K_trans
      |exact K_item|exact K_header|exact K_page|exact K_kind|exact K_decision|exact K_unit
      |exact K_sitem|exact K_tst|lk].
Qed.
End Registry.
(* obj of the tables has n = 1 and ℓ = 32. *)
Theorem link_obj : forall m v,
  obj (mkScheme 32) 1 m v = T.obj (label_ds m) (tab_label (mkScheme 32) m) v.
Proof.
  intros m v. unfold obj, T.obj, fObj. cbn [enc].
  rewrite (proj1 L_bytes), (proj1 L_u64), (proj1 (link_label (mkScheme 32) m)).
  do 2 f_equal. unfold ascii_bytes, T.str. apply map_ext. intro a. apply byte_link.
Qed.

Set Printing Width 100.
Print Link.
Print tab_empty.
Print tab_label.
Print tab.
Check @link_all.
Check @link_obj.
Print Assumptions byte_link.
Print Assumptions be_link.
Print Assumptions fits_spec.
Print Assumptions L_u64.
Print Assumptions L_dig.
Print Assumptions L_on.
Print Assumptions L_sid.
Print Assumptions L_did.
Print Assumptions L_pair.
Print Assumptions L_bytes.
Print Assumptions L_list.
Print Assumptions incr_link.
Print Assumptions L_set.
Print Assumptions lexb_link.
Print Assumptions L_by_enc.
Print Assumptions L_enum.
Print Assumptions L_option.
Print Assumptions L_pat.
Print Assumptions scalar_link.
Print Assumptions utf8_link.
Print Assumptions L_text.
Print Assumptions K_tst.
Print Assumptions K_entry_rest.
Print Assumptions K_entry.
Print Assumptions K_basis.
Print Assumptions K_anchor_rest.
Print Assumptions K_anchor.
Print Assumptions K_manifest.
Print Assumptions K_rule.
Print Assumptions K_auth.
Print Assumptions K_policy_rest.
Print Assumptions K_policy.
Print Assumptions K_context.
Print Assumptions K_pay.
Print Assumptions K_raw.
Print Assumptions K_preq.
Print Assumptions K_frame.
Print Assumptions K_sq.
Print Assumptions K_st.
Print Assumptions known_link.
Print Assumptions K_sitem.
Print Assumptions K_sk.
Print Assumptions K_tp.
Print Assumptions K_record_rest.
Print Assumptions K_record.
Print Assumptions K_seg.
Print Assumptions K_page.
Print Assumptions K_quote.
Print Assumptions K_trans.
Print Assumptions K_kind.
Print Assumptions K_reason.
Print Assumptions K_decision.
Print Assumptions K_item.
Print Assumptions K_header.
Print Assumptions K_unit.
Print Assumptions link_label.
Print Assumptions link_all.
Print Assumptions link_obj.
