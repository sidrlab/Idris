(* W11. The laws of CodecSpec for the scheme σ. The reader with the remainder is
   prs of CodecTypesAlg, the reader of a whole string is dec over the same prs. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types W2Types TextSpec GenericSpec GenericRefl AdmissibleA CodecSpec
  CodecAlg CodecTypesAlg CodecRefl CodecTextRefl CodecTypesRefl.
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

(* ---------- C3 ---------- *)
(* A reader with C1r finds the end of a value whatever follows it. *)
Lemma c1r_c3 {A} (F : Format A) p : C1r F p -> C3 F.
Proof.
  intros H v w r r' Kv Kw E. pose proof (H v r Kv) as X.
  rewrite E, (H w r' Kw) in X. injection X as -> ->. now split.
Qed.
Lemma laws_c3 {A} (F : Format A) p : Laws True F p -> C3 F.
Proof. intros [H _]. exact (c1r_c3 F p (H I)). Qed.
Lemma c3_on {A B} (f : A -> B) (F : Format B) :
  (forall a a', f a = f a' -> a = a') -> C3 F -> C3 (on f F).
Proof.
  intros J H v w r r' Kv Kw E. destruct (H _ _ _ _ Kv Kw E) as [X ->].
  split; [now apply J|reflexivity].
Qed.
Lemma c3_pair {A B} (F : Format A) (G : Format B) : C3 F -> C3 G -> C3 (fPair F G).
Proof.
  intros HF HG [a b] [a' b'] r r' [Ka Kb] [Ka' Kb'] E. cbn [enc fPair fst snd] in *.
  rewrite <- !app_assoc in E.
  destruct (HF _ _ _ _ Ka Ka' E) as [-> E']. destruct (HG _ _ _ _ Kb Kb' E') as [-> ->].
  now split.
Qed.
Lemma c3_list {A} (F : Format A) : C3 F -> C3 (fList F).
Proof.
  intros H l m r r' [Nl Kl] [Nm Km] E. cbn [enc fList] in E. rewrite <- !app_assoc in E.
  destruct (laws_c3 _ _ (laws_u64 True) _ _ _ _ Nl Nm E) as [L X]. clear E Nl Nm.
  revert m Km L X. induction Kl as [|x l Kx Kl IH]; intros [|y m] Km L X;
    try discriminate L; [now split|].
  apply Forall_cons_iff in Km as [Ky Km]. injection L as L. cbn [map concat] in X.
  rewrite <- !app_assoc in X. destruct (H _ _ _ _ Kx Ky X) as [-> X'].
  destruct (IH m Km L X') as [-> ->]. now split.
Qed.

(* An item. The frame alone does not give the end of the body: without the
   condition on ℓ the length may be cut to 8 bytes. The body of a known kind has
   its own end, and the length of the body of SX is in u64. *)
Lemma be_split k n m (r r' : Bytes) : be k n ++ r = be k m ++ r' -> be k n = be k m /\ r = r'.
Proof.
  intro E. assert (L : length (be k n) = length (be k m)) by now rewrite !be_length.
  revert L E. generalize (be k n) (be k m).
  induction b as [|x b IH]; intros [|y c] L E; try discriminate; [now split|].
  injection E as -> E. injection L as L. destruct (IH c L E) as [-> ->]. now split.
Qed.
Lemma frame_inv g p x r g' p' x' r' : Enc u64 g -> Enc u64 g' ->
  Enc (@sid PropTag) p -> Enc (@sid PropTag) p' ->
  enc fFrame (g, (p, x)) ++ r = enc fFrame (g', (p', x')) ++ r' ->
  g = g' /\ p = p' /\ be 8 (length x) = be 8 (length x') /\ x ++ r = x' ++ r'.
Proof.
  intros G G' K K' E. unfold fFrame in E. cbn [enc fPair fst snd] in E.
  rewrite <- !app_assoc in E.
  destruct (laws_c3 _ _ (laws_u64 True) _ _ _ _ G G' E) as [-> E1].
  destruct (laws_c3 _ _ (laws_sid True PropTag) _ _ _ _ K K' E1) as [-> E2].
  change (enc fBytes x) with (be 8 (length x) ++ x) in E2.
  change (enc fBytes x') with (be 8 (length x') ++ x') in E2.
  rewrite <- !app_assoc in E2. apply be_split in E2 as [L E3]. now repeat split.
Qed.
Lemma small_u64 n : n <= 32 -> bounded n.
Proof.
  intro H. apply (le_u64 _ _ H). unfold bounded, bounded_width. change 32 with (2 ^ 5).
  apply Nat.pow_lt_mono_r; lia.
Qed.
Lemma c3_sitem s : C3 (fSItem s).
Proof.
  assert (B0 : Enc u64 tag_SQ) by (apply small_u64; unfold tag_SQ; lia).
  assert (B1 : Enc u64 tag_ST) by (apply small_u64; unfold tag_ST; lia).
  pose proof (laws_c3 _ _ (laws_sqbody True s)) as Q.
  pose proof (laws_c3 _ _ (laws_sid True PropTag)) as S.
  pose proof (laws_c3 _ _ (laws_bytes True)) as B.
  intros v w r r' Kv Kw E.
  destruct v as [p ev off len pr|p qr|p g b], w as [p' ev' off' len' pr'|p' qr'|p' g' b'];
    cbn [enc Enc fSItem] in *;
    repeat match goal with K : _ /\ _ |- _ => destruct K end;
    apply frame_inv in E as (T & -> & L & E); try assumption;
    (* two kinds: the tags differ, since the tag of SX is not a known one *)
    try discriminate T;
    try (exfalso; subst; match goal with N : ~ In _ KnownTags |- _ => apply N; cbn; tauto end).
  - match goal with K : Enc (fSQBody s) (ev, _), K' : Enc (fSQBody s) (ev', _) |- _ =>
      destruct (Q _ _ _ _ K K' E) as [X ->] end.
    injection X as -> -> -> ->. now split.
  - match goal with K : Enc fSTBody qr, K' : Enc fSTBody qr' |- _ =>
      destruct (S _ _ _ _ K K' E) as [-> ->] end.
    now split.
  - subst g'. match goal with K : Enc fBytes b, K' : Enc fBytes b' |- _ =>
      destruct (B b b' r r' K K') as [-> ->] end; [|now split].
    change (enc fBytes b) with (be 8 (length b) ++ b).
    change (enc fBytes b') with (be 8 (length b') ++ b').
    rewrite <- !app_assoc, L. now f_equal.
Qed.
Lemma c3_sk s : C3 (fSk s).
Proof.
  unfold fSk, fRow. apply c3_on; [intros [] [] H; now injection H as -> ->|].
  apply c3_pair; [exact (laws_c3 _ _ (laws_sid True UnitTag))|apply c3_list, c3_sitem].
Qed.
(* No condition on ℓ, also for SItem and Sk. *)
Theorem C3_holds : forall s, C3_codec s.
Proof.
  intros s t. assert (G : Fits s t -> C3 (fmt s t))
    by (intro H; exact (c1r_c3 _ _ (C1r_holds s t H))).
  destruct t; try exact (G I); [exact (c3_sk s)|exact (c3_sitem s)].
Qed.

(* No encoding is a proper prefix of another one. *)
Theorem no_prefix : forall A (F : Format A), C3 F -> forall v w x r, Enc F v -> Enc F w ->
  enc F w <> enc F v ++ x :: r.
Proof.
  intros A F H v w x r Kv Kw E. rewrite <- (app_nil_r (enc F w)) in E.
  now destruct (H w v [] (x :: r) Kw Kv E).
Qed.
(* A sequence of values of the given types ts, written one after another without
   their number: the concatenation gives back every value. *)
Section Sequences.
Context {L : Type} {T : L -> Type} (F : forall m, Format (T m)).
Fixpoint Seq (ts : list L) : Type := match ts with [] => unit | t :: ts => T t * Seq ts end.
Fixpoint fSeq (ts : list L) : Format (Seq ts) :=
  match ts return Format (Seq ts) with [] => fNoArgs | t :: ts => fPair (F t) (fSeq ts) end.
Theorem sequences_c3 : (forall m, C3 (F m)) -> forall ts, C3 (fSeq ts).
Proof.
  intros H ts. induction ts as [|t ts IH]; [|exact (c3_pair _ _ (H t) IH)].
  intros [] [] r r' _ _ E. now split.
Qed.
End Sequences.
Theorem concat_injective : forall s ts (x y : Seq ts),
  Enc (fSeq (fmt s) ts) x -> Enc (fSeq (fmt s) ts) y ->
  enc (fSeq (fmt s) ts) x = enc (fSeq (fmt s) ts) y -> x = y.
Proof.
  intros s ts x y Kx Ky E. apply (sequences_c3 (fmt s) (C3_holds s) ts x y [] [] Kx Ky).
  now rewrite E.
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
Theorem ends_refused : forall s t v, Enc (fmt s t) v ->
  (forall x r, dec (prs s t) (enc (fmt s t) v ++ x :: r) = None) /\
  (forall b x r, enc (fmt s t) v = b ++ x :: r -> dec (prs s t) b = None).
Proof.
  intros s t v K. pose proof (no_prefix _ _ (C3_holds s t)) as N.
  split; [intros x r|intros b x r E]; apply (refused (fmt s t)); try apply C2_holds;
    intros w Kw.
  - now apply N.
  - intros <-. exact (N w v x r Kw K E).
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

(* ---------- Any type with the laws ---------- *)
(* A reader with the remainder from any reader of whole strings: it takes the
   shortest prefix that is read. By C3 there is only one such prefix. *)
Fixpoint search {A} (d : Bytes -> option A) (h b : Bytes) : option (A * Bytes) :=
  match d h with
  | Some v => Some (v, b)
  | None => match b with [] => None | x :: r => search d (h ++ [x]) r end
  end.
Lemma search_inv {A} (F : Format A) d : C2 F d ->
  forall b h v r, search d h b = Some (v, r) -> Enc F v /\ h ++ b = enc F v ++ r.
Proof.
  intros H b. induction b as [|x b IH]; intros h v r E; cbn [search] in E;
    destruct (d h) as [w|] eqn:D; try discriminate.
  1, 2: injection E as <- <-; apply H in D as [K <-]; now split.
  apply IH in E as [K E]. rewrite <- app_assoc in E. now split.
Qed.
Lemma search_read {A} (F : Format A) d : C1 F d -> C2 F d -> C3 F ->
  forall v r, Enc F v -> forall t h, h ++ t = enc F v -> search d h (t ++ r) = Some (v, r).
Proof.
  intros H1 H2 H3 v r K t. induction t as [|x t IH]; intros h E.
  - rewrite app_nil_r in E. subst h. pose proof (H1 v K) as R. cbn [app].
    destruct r; cbn [search]; now rewrite R.
  - cbn [app search]. destruct (d h) as [w|] eqn:D.
    + apply H2 in D as [Kw <-]. now destruct (no_prefix _ F H3 w v x t Kw K).
    + apply IH. now rewrite <- app_assoc.
Qed.
Lemma search_laws {A} (F : Format A) d : C1 F d -> C2 F d -> C3 F -> Laws True F (search d []).
Proof.
  intros H1 H2 H3. split.
  - intros _ v r K. now apply (search_read F d H1 H2 H3 v r K (enc F v) []).
  - intros b v r. apply (search_inv F d H2 b []).
Qed.
Lemma laws_lawful {A} (F : Format A) p : Laws True F p -> Lawful F.
Proof.
  intro H. split; [|exact (laws_c3 F p H)]. destruct H as [H1 H2].
  exists (dec p). split; [apply dec_c1, H1, I|now apply dec_c2].
Qed.
Theorem Lawful_over_holds : Lawful_over.
Proof.
  intros A F [(d & H1 & H2) H3]. pose proof (search_laws F d H1 H2 H3) as L.
  split; [|split]; eapply laws_lawful;
    [apply laws_option|apply laws_pat|apply laws_list]; exact L.
Qed.

(* The kinds that are not in Ty: u64, dig, the identifiers of both kinds, Bytes
   and Text (W11-D-04), then Option and Pat of the registry over them. *)
Theorem primitives_lawful : forall s,
  (forall o, Lawful (ordered_fmt s o)) /\ Lawful fBytes /\ Lawful fText.
Proof.
  intro s. split; [intros [| |tag|tag]; cbn [ordered_fmt]|split]; eapply laws_lawful.
  - apply laws_u64.
  - apply (laws_be True (hash_bytes s)).
  - apply laws_sid.
  - apply laws_did.
  - apply laws_bytes.
  - apply laws_text.
Qed.
Corollary registry_sums : forall s, Lawful (fOption u64) /\ forall tag,
  Lawful (fOption (@sid tag)) /\ Lawful (fOption (@did s tag)) /\
  Lawful (fPat (@sid tag)) /\ Lawful (fPat (@did s tag)).
Proof.
  intro s. destruct (primitives_lawful s) as [P _].
  split; [exact (proj1 (Lawful_over_holds _ _ (P OU64)))|]. intro tag.
  destruct (Lawful_over_holds _ _ (P (OSid tag))) as (A & B & _).
  destruct (Lawful_over_holds _ _ (P (ODid tag))) as (C & D & _).
  exact (conj A (conj C (conj B D))).
Qed.
