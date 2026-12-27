(* W11. The premises of C1, C3, C4 and C5 are needed: for each of them all the
   other ones hold and the law fails. An area P without one premise stands in
   place of Enc F, the bytes stay the same. The premises of ENC are in ExamplesEnc
   (kid) and ExamplesEncT (targets, records). *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types W2Types TextSpec TextAlg TextRefl GenericSpec OrderInstances
  AdmissibleA CodecSpec CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl TheoremsCodec
  TheoremsEnc ExamplesW11.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope format_scope.
Local Opaque Nat.pow.

Definition over {A} (F : Format A) (P : A -> Prop) : Format A := mkFormat (enc F) P.
(* Two values of P with the same bytes: no reader at all has C1, and C3 is false. *)
Lemma same_bytes {A} (F : Format A) P v w : P v -> P w -> v <> w -> enc F v = enc F w ->
  (forall d, ~ C1 (over F P) d) /\ ~ C3 (over F P).
Proof.
  intros V W N E. split.
  - intros d H. apply N. pose proof (H v V) as Hv. pose proof (H w W) as Hw.
    cbn [enc over] in Hv, Hw. rewrite E in Hv. congruence.
  - intro H. apply N. apply (H v w [] [] V W). cbn [enc over]. now rewrite E.
Qed.
(* A value of P outside of Enc: a reader with C2 does not give it back. *)
Lemma outside {A} (F : Format A) P v d : P v -> ~ Enc F v -> C2 F d ->
  d (enc F v) <> Some v /\ ~ C1 (over F P) d.
Proof.
  intros V N H. assert (R : d (enc F v) <> Some v) by (intro E; now apply H in E as [E _]).
  split; [exact R|]. intro K. exact (R (K v V)).
Qed.

(* ---------- g ∉ KnownTags ---------- *)
(* Enc of an item without the condition on the tag of SX. *)
Definition any_tag (s : Scheme) (i : SItem) : Prop := match i with
  | SX pid g body => Enc sid pid /\ Enc u64 g /\ Enc fBytes body
  | _ => Enc (fSItem s) i end.
Definition sq_one : SItem := SQ (mkId 1) (mkId 3) 0 1 None.
Definition sx_zero (s : Scheme) : SItem :=
  SX (mkId 1) tag_SQ (enc (fSQBody s) (mkId 3, (0, (1, None)))).
Theorem known_tag_needed :
  any_tag s1 (sx_zero s1) /\ In tag_SQ KnownTags /\
  dec (prs s1 RSItem) (enc (fSItem s1) (sx_zero s1)) = Some sq_one /\
  (forall d, ~ C1 (over (fSItem s1) (any_tag s1)) d) /\ ~ C3 (over (fSItem s1) (any_tag s1)).
Proof.
  assert (X : any_tag s1 (sx_zero s1)) by (split; [inside|split; inside]).
  split; [exact X|]. split; [now left|]. split; [vm_compute; reflexivity|].
  apply (same_bytes _ _ (sx_zero s1) sq_one); [exact X|inside|discriminate|reflexivity].
Qed.

(* ---------- 2·ℓ + 18 < 2^64 ---------- *)
(* The reader takes the body by the length in the frame. At 2·ℓ + 18 = 2^64 this
   length is written as 0, so the only skeleton of the encoding is refused. *)
Lemma be_wrap k : forall n m, be k (n + 256 ^ k * m) = be k n.
Proof.
  induction k; intros n m; [reflexivity|]. cbn [be]. rewrite Nat.pow_succ_r'.
  replace (n + 256 * 256 ^ k * m) with (n + (256 ^ k * m) * 256) by lia.
  rewrite Nat.div_add, IHk by discriminate. do 2 f_equal.
  apply byte_ext. rewrite !byte_val. apply Nat.Div0.mod_add.
Qed.
Lemma wrap_64 n : be 8 (n + 2 ^ 64) = be 8 n.
Proof.
  assert (W : n + 2 ^ 64 = n + 256 ^ 8 * 1) by (rewrite pow256, Nat.mul_1_r; reflexivity).
  rewrite W. exact (be_wrap 8 n 1).
Qed.
Definition with_page : option PageRequest := Some (mkPageRequest (mkId 0) false).
Definition sk_page : Sk := mkSk (mkId 0) [SQ (mkId 0) (mkId 0) 0 0 with_page].
Theorem frame_needed : forall s, 2 * hash_bytes s + 18 = 2 ^ 64 ->
  Enc (fSk s) sk_page /\ dec (prs s RSk) (enc (fSk s) sk_page) = None /\
  ~ C1 (fmt s RSk) (dec (prs s RSk)).
Proof.
  intros s E. pose proof (zero_fits 64) as Z. pose proof (small_u64 1 ltac:(lia)) as O.
  assert (K : Enc (fSk s) sk_page).
  { split; [exact Z|]. split; [exact O|]. apply Forall_cons; [|apply Forall_nil].
    split; [exact Z|]. split; [exact (zero_fits _)|]. split; [exact Z|].
    split; [exact Z|]. split; [exact (zero_fits _)|exact I]. }
  assert (R : dec (prs s RSk) (enc (fSk s) sk_page) = None).
  { set (body := enc (fSQBody s) (mkId 0, (0, (0, with_page)))).
    assert (L : be 8 (length body) = be 8 0).
    { unfold body, with_page. rewrite sqbody_length, E. exact (wrap_64 0). }
    assert (X : enc (fSk s) sk_page =
        enc (@sid UnitTag) (mkId 0) ++ enc u64 1 ++ enc fFrame (0, (mkId 0, [])) ++ body).
    { change (enc (fSk s) sk_page) with (enc (@sid UnitTag) (mkId 0) ++ enc u64 1 ++
        (enc u64 0 ++ enc (@sid PropTag) (mkId 0) ++ be 8 (length body) ++ body) ++ []).
      rewrite L, app_nil_r. unfold fFrame. cbn [enc fPair fst snd fBytes].
      now rewrite <- !app_assoc. }
    assert (N : dec (pSQBody s) [] = None).
    { apply (refused (fSQBody s)); [exact (dec_c2 _ _ (proj2 (laws_sqbody True s)))|].
      intros [ev [off [len pr]]] _ H. apply (f_equal (@length Byte)) in H.
      rewrite sqbody_length in H. cbn [length] in H. destruct pr; lia. }
    unfold dec at 1. cbn [prs]. rewrite X. unfold pSk, pOn at 1, pPair.
    rewrite (proj1 (laws_sid True UnitTag) I (mkId 0) _ Z). cbn [bind]. unfold pOn at 1, pList.
    rewrite (proj1 (laws_u64 True) I 1 _ O : pNat 8 _ = _). cbn [bind pN].
    rewrite (frame_read s (0, (mkId 0, [])) body (conj Z (conj Z Z))).
    unfold unframe. change (0 =? tag_SQ) with true. cbn iota. now rewrite N. }
  split; [exact K|]. split; [exact R|]. intro H. specialize (H sk_page K).
  change (dec (prs s RSk) (enc (fSk s) sk_page) = Some sk_page) in H.
  rewrite R in H. discriminate.
Qed.
Corollary fits_needed : ~ (forall s t, C1 (fmt s t) (dec (prs s t))).
Proof.
  intro H. assert (E : 2 ^ 64 = 2 * 2 ^ 63) by (rewrite <- Nat.pow_succ_r'; reflexivity).
  assert (L : 2 ^ 5 <= 2 ^ 63) by (apply Nat.pow_le_mono_r; lia).
  change (2 ^ 5) with 32 in L. set (s := mkScheme (2 ^ 63 - 9)).
  apply (proj2 (proj2 (frame_needed s ltac:(cbn [s hash_bytes]; lia)))). exact (H s RSk).
Qed.

(* ---------- The width of a number ---------- *)
(* One byte: 256 and 0 are both written as 00. *)
Theorem width_needed : enc (dig s1) 256 = bs [0] /\ enc (dig s1) 0 = bs [0] /\
  Enc (dig s1) 0 /\ ~ Enc (dig s1) 256 /\
  (forall d, ~ C1 (over (dig s1) (fun _ => True)) d) /\ ~ C3 (over (dig s1) (fun _ => True)).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply w8; reflexivity|]. split; [exact (Nat.lt_irrefl 256)|].
  apply (same_bytes _ _ 256 0); [exact I|exact I|discriminate|vm_compute; reflexivity].
Qed.
(* C4 for pep-source without the width of rev; the other fields stay in Enc. *)
Definition any_rev (s : Scheme) (m : Label) : Format (LabelTy m) :=
  match m return Format (LabelTy m) with
  | LPepSource => over (label_fmt s LPepSource) (fun v => Enc (u64 ** u64 ** fText) (snd v))
  | m => label_fmt s m end.
Theorem width_needed_c4 : forall n,
  let v r : LabelTy LPepSource := (mkId r, (0, (1, [98]))) in
  Enc (any_rev s1 LPepSource) (v 256) /\ Enc (label_fmt s1 LPepSource) (v 0) /\
  obj s1 n LPepSource (v 256) = obj s1 n LPepSource (v 0) /\ v 256 <> v 0 /\
  ~ C4_for label_ds LabelTy (any_rev s1) n.
Proof.
  intros n v. assert (K : Enc (u64 ** u64 ** fText) (0, (1, [98]))) by inside.
  assert (N : v 256 <> v 0) by discriminate.
  assert (E : obj s1 n LPepSource (v 256) = obj s1 n LPepSource (v 0)).
  { unfold obj. cbn [enc fObj]. do 2 f_equal. }
  split; [exact K|]. split; [split; [apply w8; reflexivity|exact K]|].
  split; [exact E|]. split; [exact N|]. intro H. apply N.
  pose proof (H LPepSource LPepSource (v 256) (v 0) K K E) as X.
  apply (f_equal (fun x => match x with existT _ m y =>
    match m return LabelTy m -> nat with
    | LPepSource => fun y => id_nat (fst y) | _ => fun _ => 0 end y end)) in X.
  discriminate X.
Qed.
(* C5: 255 < 256, but the byte FF is not before 00. *)
Theorem width_needed_c5 : order_lt NatOrder 255 256 /\ Enc (dig s1) 255 /\
  ~ LexLt (enc (dig s1) 255) (enc (dig s1) 256) /\
  ~ C5 (over (dig s1) (fun _ => True)) NatOrder.
Proof.
  destruct order_width as (L & K & _ & N). split; [exact L|]. split; [exact K|].
  split; [exact N|]. intro H. exact (N (proj1 (H 255 256 I I) L)).
Qed.

(* ---------- valid ---------- *)
Theorem valid_needed : let v := [55296] in   (* U+D800 *)
  bounded (utf8len v) /\ ~ valid v /\ dec pText (enc fText v) = None /\
  forall d, C2 fText d -> ~ C1 (over fText (fun x => bounded (utf8len x))) d.
Proof.
  intro v. assert (B : bounded (utf8len v)) by inside.
  assert (N : ~ valid v).
  { intro H. apply validb_spec in H. vm_compute in H. discriminate. }
  split; [exact B|]. split; [exact N|]. split; [vm_compute; reflexivity|].
  intros d H. refine (proj2 (outside _ _ v d B _ H)). now intros [K _].
Qed.

(* ---------- The strict order of a set ---------- *)
(* The anchors ⟨1, 1⟩ and ⟨2, 1⟩ as a list are in Enc. *)
Theorem order_needed : let F := fSet AnchorLt (did s1) in
  forall v, v = [mkId 1; mkId 1] \/ v = [mkId 2; mkId 1] ->
  Enc (fList (did s1)) v /\ ~ StrictlySorted AnchorLt v /\
  dec (pSet by_id (@pDid s1 AnchorTag)) (enc F v) = None /\
  forall d, C2 F d -> ~ C1 (over F (Enc (fList (did s1)))) d.
Proof.
  intros F v V. assert (K : Enc (fList (did s1)) v) by (destruct V as [->| ->]; inside).
  assert (N : ~ StrictlySorted AnchorLt v).
  { destruct V as [->| ->]; intros [H _]; unfold AnchorLt in H; cbn in H; lia. }
  split; [exact K|]. split; [exact N|].
  split; [destruct V as [->| ->]; vm_compute; reflexivity|].
  intros d H. refine (proj2 (outside _ _ v d K _ H)). now intros [_ S].
Qed.
