(* W11. The laws of CodecSpec for the scheme σ. The reader with the remainder is
   prs of CodecTypesAlg, the reader of a whole string is dec over the same prs. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types W2Types GenericSpec GenericRefl AdmissibleA CodecSpec
  CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- C1 ---------- *)
(* The encoding of a value of Enc is read back whatever follows it. *)
Theorem C1r_holds : forall s, C1r_codec s (prs s).
Proof. intros s t. exact (proj1 (laws_all s t)). Qed.
Theorem C1_holds : forall s, C1_codec s (fun t => dec (prs s t)).
Proof. intros s t H. now apply dec_c1, C1r_holds. Qed.

(* ---------- C2 ---------- *)
(* What has been read is a value of Enc, and the bytes read are its encoding.
   There is no condition on ℓ. *)
Theorem C2r_holds : forall s t, C2r (fmt s t) (prs s t).
Proof. intros s t. exact (proj2 (laws_all s t)). Qed.
Theorem C2_holds : forall s, C2_codec s (fun t => dec (prs s t)).
Proof. intros s t. apply dec_c2, C2r_holds. Qed.

(* C1 and C2 fix the reader: it reads the encodings of the values of Enc and no
   other string, so two readers with both laws agree on every string. *)
Theorem dec_iff : forall A (F : Format A) d, C1 F d -> C2 F d ->
  forall b v, d b = Some v <-> Enc F v /\ enc F v = b.
Proof. intros A F d H1 H2 b v. split; [apply H2|]. intros [K <-]. now apply H1. Qed.
Theorem dec_unique : forall A (F : Format A) d d', C1 F d -> C2 F d -> C1 F d' -> C2 F d' ->
  forall b, d b = d' b.
Proof.
  intros A F d d' H1 H2 H1' H2' b. destruct (d b) as [v|] eqn:E.
  - symmetry. now apply (dec_iff A F d' H1' H2'), H2.
  - destruct (d' b) as [v|] eqn:E'; [|reflexivity].
    apply H2', (dec_iff A F d H1 H2) in E'. congruence.
Qed.
Corollary codec_unique : forall s d, C1_codec s d -> C2_codec s d ->
  forall t, Fits s t -> forall b, d t b = dec (prs s t) b.
Proof.
  intros s d H1 H2 t HF.
  apply (dec_unique _ (fmt s t));
    [now apply H1|apply H2|now apply C1_holds|apply C2_holds].
Qed.

(* ---------- Refused strings ---------- *)
(* C2 alone refuses every string that is not the encoding of a value of Enc. *)
Lemma refused {A} (F : Format A) d b :
  C2 F d -> (forall v, Enc F v -> enc F v <> b) -> d b = None.
Proof.
  intros H N. destruct (d b) as [v|] eqn:E; [|reflexivity].
  apply H in E as [K E]. now destruct (N v K).
Qed.

(* Bytes after the end of a value, and a value without its last bytes. *)
Theorem ends_refused : forall s t v, Fits s t -> Enc (fmt s t) v ->
  (forall x r, dec (prs s t) (enc (fmt s t) v ++ x :: r) = None) /\
  (forall b x r, enc (fmt s t) v = b ++ x :: r -> dec (prs s t) b = None).
Proof.
  intros s t v HF K. pose proof (C1r_holds s t HF) as H. split.
  - intros x r. unfold dec. now rewrite (H v (x :: r) K).
  - intros b x r E. apply (refused (fmt s t)); [apply C2_holds|]. intros w Kw <-.
    pose proof (H v [] K) as V. rewrite app_nil_r, E, (H w (x :: r) Kw) in V. discriminate.
Qed.

(* ---------- Sets ---------- *)
Lemma LexLt_irrefl x : ~ LexLt x x.
Proof.
  rewrite lexb_spec. induction x as [|a x IH]; cbn [lexb]; [discriminate|].
  now rewrite Nat.ltb_irrefl, Nat.eqb_refl.
Qed.
Lemma LexLt_trans x y z : LexLt x y -> LexLt y z -> LexLt x z.
Proof.
  rewrite !lexb_spec. revert y z.
  induction x as [|a x IH]; intros [|b y] [|c z] H K; cbn [lexb] in *; try discriminate;
    [reflexivity|].
  rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq in *.
  destruct H as [H|[E H]], K as [K|[E' K]]; [left; lia..|].
  right. split; [lia|exact (IH y z H K)].
Qed.
(* A set has one list: with a repeated element or in another order the same
   elements do not increase. *)
Definition OneList {A} (lt : A -> A -> Prop) : Prop := forall l, StrictlySorted lt l ->
  NoDup l /\ forall l', StrictlySorted lt l' -> (forall x, In x l' <-> In x l) -> l' = l.
Lemma one_list {A} (lt : A -> A -> Prop) : (forall x, ~ lt x x) ->
  (forall x y z, lt x y -> lt y z -> lt x z) -> OneList lt.
Proof.
  intros N T l S. split.
  - apply (adjacent_strong lt T) in S.
    induction S as [|x l H _ IH]; constructor; [|exact IH].
    intro J. exact (N x (proj1 (Forall_forall _ _) H x J)).
  - intros l' S' E.
    exact (LG_2 lt N T l' l (fun x => In x l) (conj S' E) (conj S (fun x => iff_refl _))).
Qed.
Theorem sets_one_list : forall s, OneList (by_enc (fEntry s)) /\
  OneList (by_enc (fAnchor s)) /\ OneList AnchorLt.
Proof.
  intro s. split; [|split]; apply one_list.
  - intro x. apply LexLt_irrefl.
  - intros x y z. apply LexLt_trans.
  - intro x. apply LexLt_irrefl.
  - intros x y z. apply LexLt_trans.
  - intro x. apply Nat.lt_irrefl.
  - intros x y z. apply Nat.lt_trans.
Qed.
(* The bytes of a list that does not increase are refused where a set is read,
   whatever follows them. *)
Lemma set_read {A} lt ltb (F : Format A) p : (forall x y, lt x y <-> ltb x y = true) ->
  Laws True F p -> forall l r, Enc (fList F) l ->
  pSet ltb p (enc (fSet lt F) l ++ r) = if incr ltb l then Some (l, r) else None.
Proof.
  intros L H l r K. apply laws_list in H as [H _]. unfold pSet, pIf.
  change (enc (fSet lt F) l) with (enc (fList F) l). now rewrite (H I l r K).
Qed.
Theorem manifest_refused : forall s m r, Enc u64 (schema m) ->
  Enc (fList (fEntry s)) (entries m) -> Enc (fList (fAnchor s)) (anchors m) ->
  ~ (StrictlySorted (by_enc (fEntry s)) (entries m) /\
     StrictlySorted (by_enc (fAnchor s)) (anchors m)) ->
  prs s RManifest (enc (fmt s RManifest) m ++ r) = None.
Proof.
  intros s [n es an] r Kn Ke Ka N. cbn [schema entries anchors] in *.
  change (enc (fmt s RManifest) (mkManifest n es an)) with
    (enc u64 n ++ enc (fSet (by_enc (fEntry s)) (fEntry s)) es ++
     enc (fSet (by_enc (fAnchor s)) (fAnchor s)) an).
  rewrite <- !app_assoc. cbn [prs]. unfold pManifest, pOn, pPair, pOn.
  assert (LE : forall x y, by_enc (fEntry s) x y <-> by_encb (fEntry s) x y = true)
    by (intros x y; apply lexb_spec).
  assert (LA : forall x y, by_enc (fAnchor s) x y <-> by_encb (fAnchor s) x y = true)
    by (intros x y; apply lexb_spec).
  rewrite (proj1 (laws_u64 True) I n _ Kn : pU64 _ = _). cbn [bind].
  rewrite (set_read _ _ _ _ LE (laws_entry True s) es _ Ke).
  destruct (incr (by_encb (fEntry s)) es) eqn:Ee; [|reflexivity]. cbn [bind].
  rewrite (set_read _ _ _ _ LA (laws_anchor True s) an _ Ka).
  destruct (incr (by_encb (fAnchor s)) an) eqn:Ea; [|reflexivity].
  exfalso. apply N. now rewrite (incr_spec _ _ LE), (incr_spec _ _ LA).
Qed.
Theorem page_refused : forall s f ps us r, Enc (did s) f -> Enc (fList sid) ps ->
  Enc (fList (did s)) us -> ~ StrictlySorted AnchorLt us ->
  prs s RPageSt (enc (fmt s RPageSt) (Verified f ps us) ++ r) = None.
Proof.
  intros s f ps us r Kf Kp Ku N.
  assert (L : forall x y : AnchorId, AnchorLt x y <-> by_id x y = true)
    by (intros x y; symmetry; apply Nat.ltb_lt).
  change (enc (fmt s RPageSt) (Verified f ps us)) with
    (byte 1 :: enc (did s) f ++ enc (fList sid) ps ++ enc (fSet AnchorLt (did s)) us).
  cbn [prs app]. unfold pPageSt, pAlt.
  rewrite (byte_small 1) by (apply Nat.ltb_lt; reflexivity). cbn [nth_error].
  rewrite <- !app_assoc. unfold pOn, pPair, pOn.
  rewrite (proj1 (laws_did True s FacTag) I f _ Kf). cbn [bind].
  rewrite (proj1 (laws_list True _ _ (laws_sid True PageTag)) I ps _ Kp). cbn [bind].
  rewrite (set_read _ _ _ _ L (laws_did True s AnchorTag) us _ Ku).
  match goal with |- context [if ?b then _ else _] => destruct b eqn:E end; [|reflexivity].
  now apply (incr_spec _ _ L) in E.
Qed.

(* ---------- Known tags ---------- *)
(* A frame with a known tag, the body of which is not the encoding of the fields
   of that kind. *)
Definition Damaged (s : Scheme) (f : nat * (PropId * Bytes)) : Prop :=
  let '(g, (_, body)) := f in
  g = tag_SQ /\ (forall x, Enc (fSQBody s) x -> enc (fSQBody s) x <> body) \/
  g = tag_ST /\ (forall x, Enc fSTBody x -> enc fSTBody x <> body).
Lemma damaged_unframe s f : Damaged s f -> unframe s f = None.
Proof.
  destruct f as [g [pid body]]. intros [[-> N]|[-> N]]; unfold unframe.
  - change (tag_SQ =? tag_SQ) with true. cbn iota.
    now rewrite (refused _ _ body (dec_c2 _ _ (proj2 (laws_sqbody True s))) N).
  - change (tag_ST =? tag_SQ) with false. change (tag_ST =? tag_ST) with true. cbn iota.
    now rewrite (refused _ (dec pSTBody) body (dec_c2 _ _ (proj2 (laws_sid True PropTag))) N).
Qed.
Lemma frame_read s f r : Enc fFrame f -> pSItem s (enc fFrame f ++ r) =
  match unframe s f with Some v => Some (v, r) | None => None end.
Proof. intro K. unfold pSItem. now rewrite (proj1 (laws_frame True) I f r K). Qed.
(* Such an item is refused and does not become SX. A skeleton is its uid and
   the list of the frames; one damaged frame is enough to refuse it. *)
Theorem damaged_item_refused : forall s f r, Enc fFrame f -> Damaged s f ->
  prs s RSItem (enc fFrame f ++ r) = None.
Proof.
  intros s f r K D. cbn [prs]. now rewrite (frame_read s f r K), (damaged_unframe s f D).
Qed.
Theorem damaged_skeleton_refused : forall s uid fs r, Enc (@sid UnitTag) uid ->
  Enc (fList fFrame) fs -> Exists (Damaged s) fs ->
  prs s RSk (enc (@sid UnitTag) uid ++ enc (fList fFrame) fs ++ r) = None.
Proof.
  intros s uid fs r Ku [Kn Kf] D. cbn [prs]. unfold pSk, pOn, pPair, pOn.
  rewrite (proj1 (laws_sid True UnitTag) I uid _ Ku). cbn [bind]. unfold pList.
  cbn [enc fList]. rewrite <- app_assoc.
  rewrite (proj1 (laws_u64 True) I (length fs) _ Kn :
    pNat 8 (be 8 (length fs) ++ concat (map (enc fFrame) fs) ++ r) = _). cbn [bind].
  assert (E : pN (pSItem s) (length fs) (concat (map (enc fFrame) fs) ++ r) = None);
    [clear Kn|now rewrite E].
  induction Kf as [|f fs K Kf IH]; [inversion D|].
  cbn [length pN map concat]. rewrite <- app_assoc, (frame_read s f _ K).
  destruct (unframe s f) as [v|] eqn:U; [|reflexivity]. cbn [bind]. unfold pOn.
  rewrite IH; [reflexivity|]. inversion D as [? ? H|? ? H]; subst; [|exact H].
  rewrite (damaged_unframe s f H) in U. discriminate.
Qed.
