(* Second independent W11 definitions review of CodecSpec.v at
   1528583a1b259d1fc8a2f8393673623746fde91d. Not a W11 module.
   It concerns the three changed formulas C3_codec, C4_any, Obj_codec and needs
   nothing of the first review.
   Part 1: numbers. Part 2: C3 by the structure of a kind, without readers.
   Part 3: C3 for all 43 types and every scheme. Part 4: C4.
   Part 5: obj(m,·): what Obj_codec says and which premises it needs.
   Part 6: the condition on ℓ for a reader by frames. *)
From Stdlib Require Import String Ascii List Arith Bool Lia Eqdep_dec.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec
  OrderInstances AdmissibleA CodecSpec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Arguments Nat.pow : simpl never.
Local Arguments Nat.div : simpl never.
Local Arguments Nat.modulo : simpl never.
Local Arguments Nat.mul : simpl never.
Local Arguments Nat.add : simpl never.
Local Arguments Nat.ltb : simpl never.
Local Arguments Nat.leb : simpl never.

(* ================= 1. Numbers ================= *)
Lemma byte_eq a b : byte_nat a = byte_nat b -> a = b.
Proof.
  destruct a as [x H], b as [y J]. cbn. intros <-. f_equal. apply (UIP_dec bool_dec).
Qed.
Lemma byte_mod n : byte_nat (byte n) = n mod 256.
Proof.
  unfold byte. destruct bool_dec as [H|H]; [reflexivity|].
  exfalso. apply H, Nat.ltb_lt, Nat.mod_upper_bound. lia.
Qed.
Lemma byte_small n : n < 256 -> byte_nat (byte n) = n.
Proof. intro H. rewrite byte_mod. now apply Nat.mod_small. Qed.
Lemma byte_inj n m : n < 256 -> m < 256 -> byte n = byte m -> n = m.
Proof. intros H J E. apply (f_equal byte_nat) in E. now rewrite !byte_small in E. Qed.
Lemma byte_of_byte b : byte (byte_nat b) = b.
Proof. apply byte_eq, byte_small. destruct b as [x H]. now apply Nat.ltb_lt. Qed.
Lemma be_len k : forall n, length (be k n) = k.
Proof.
  induction k as [|k IH]; intro n; [reflexivity|]. simpl. rewrite length_app, IH. simpl. lia.
Qed.
(* be k tells numbers apart exactly modulo 256^k. *)
Lemma be_same k : forall n m, be k n = be k m <-> n mod 256 ^ k = m mod 256 ^ k.
Proof.
  induction k as [|k IH]; intros n m.
  - rewrite Nat.pow_0_r, !Nat.mod_1_r. easy.
  - simpl. rewrite Nat.pow_succ_r', !Nat.Div0.mod_mul_r. split.
    + intro E. apply app_inj_tail in E as [E B]. apply IH in E. rewrite E.
      apply (f_equal byte_nat) in B. rewrite !byte_mod in B. now rewrite B.
    + intro E.
      pose proof (Nat.mod_upper_bound n 256 ltac:(lia)).
      pose proof (Nat.mod_upper_bound m 256 ltac:(lia)).
      assert (n mod 256 = m mod 256 /\ (n / 256) mod 256 ^ k = (m / 256) mod 256 ^ k) as [J K].
      { revert E. generalize ((n / 256) mod 256 ^ k) ((m / 256) mod 256 ^ k). intros. lia. }
      apply IH in K. rewrite K. do 2 f_equal. apply byte_eq. now rewrite !byte_mod.
Qed.
Lemma pow8 k : 2 ^ (8 * k) = 256 ^ k.
Proof. now rewrite Nat.pow_mul_r. Qed.
Lemma in_u64 n : bounded n <-> n < 256 ^ 8.
Proof. unfold bounded, bounded_width. replace 64 with (8 * 8) by reflexivity. now rewrite pow8. Qed.
Lemma b1 : 65536 = 1024 * 64. Proof. reflexivity. Qed.
Lemma b2 : 1114112 = 1024 * 1088. Proof. reflexivity. Qed.
Lemma q6 : 2 ^ 6 = 64. Proof. reflexivity. Qed.
Lemma q12 : 2 ^ 12 = 64 * 64. Proof. now rewrite <- q6, <- Nat.pow_add_r. Qed.
Lemma q18 : 2 ^ 18 = 64 * 64 * 64. Proof. now rewrite <- q6, <- !Nat.pow_add_r. Qed.
(* 2^64 is never computed. *)
Local Opaque Nat.pow.
Lemma u64_big : 256 < 256 ^ 8.
Proof. rewrite <- (Nat.pow_1_r 256) at 1. apply Nat.pow_lt_mono_r; lia. Qed.
Lemma be8_inj n m : bounded n -> bounded m -> be 8 n = be 8 m -> n = m.
Proof.
  intros H J E. apply (proj1 (in_u64 _)) in H, J. apply be_same in E.
  rewrite !Nat.mod_small in E by assumption. exact E.
Qed.
Lemma cut (x y r r' : Bytes) : length x = length y -> x ++ r = y ++ r' -> x = y /\ r = r'.
Proof.
  revert y. induction x as [|a x IH]; intros [|b y] L E; try discriminate; [now split|].
  injection E as -> E. injection L as L. destruct (IH y L E) as [-> ->]. now split.
Qed.
Lemma cut_be k n m r r' : be k n ++ r = be k m ++ r' -> be k n = be k m /\ r = r'.
Proof. apply cut. now rewrite !be_len. Qed.
Local Opaque be byte.

(* ================= 2. C3 by structure ================= *)
Lemma c3_num k : C3 (mkFormat (be k) (bounded_width (8 * k))).
Proof.
  intros n m r r' H J E. cbn in *. unfold bounded_width in *. rewrite pow8 in H, J.
  apply cut_be in E as [E ->]. apply be_same in E. now rewrite !Nat.mod_small in E.
Qed.
Lemma c3_u64 : C3 u64. Proof. exact (c3_num 8). Qed.
Lemma c3_on {A B} (f : A -> B) (F : Format B) :
  (forall x y, f x = f y -> x = y) -> C3 F -> C3 (on f F).
Proof. intros I H x y r r' Hx Hy E. destruct (H _ _ _ _ Hx Hy E) as [K ->]. split; auto. Qed.
Lemma id_inj {tag} (x y : Id tag) : id_nat x = id_nat y -> x = y.
Proof. destruct x, y. cbn. now intros ->. Qed.
Lemma c3_sid {tag} : C3 (@sid tag). Proof. exact (c3_on _ _ id_inj c3_u64). Qed.
Lemma c3_did s {tag} : C3 (@did s tag). Proof. exact (c3_on _ _ id_inj (c3_num _)). Qed.
Lemma c3_pair {A B} (F : Format A) (G : Format B) : C3 F -> C3 G -> C3 (fPair F G).
Proof.
  intros H J [x y] [x' y'] r r' [Hx Hy] [Kx Ky] E. cbn in *. rewrite <- !app_assoc in E.
  apply H in E as [-> E]; auto. apply J in E as [-> ->]; auto.
Qed.
Lemma c3_bytes : C3 fBytes.
Proof.
  intros v w r r' H J E. cbn in *. rewrite <- !app_assoc in E.
  apply cut_be in E as [E K]. apply be8_inj in E; auto. now apply cut.
Qed.
Lemma c3_repeat {A} (F : Format A) : C3 F -> forall v w r r', length v = length w ->
  Forall (Enc F) v -> Forall (Enc F) w ->
  concat (map (enc F) v) ++ r = concat (map (enc F) w) ++ r' -> v = w /\ r = r'.
Proof.
  intro H. induction v as [|x v IH]; intros [|y w] r r' L Hv Hw E; try discriminate; [now split|].
  cbn in E. rewrite <- !app_assoc in E. inversion Hv; inversion Hw; subst.
  apply H in E as [-> E]; auto. injection L as L. destruct (IH w r r') as [-> ->]; auto.
Qed.
Lemma c3_list {A} (F : Format A) : C3 F -> C3 (fList F).
Proof.
  intros H v w r r' [L Hv] [M Hw] E. cbn in E. rewrite <- !app_assoc in E.
  apply cut_be in E as [E K]. apply be8_inj in E; auto. now apply (c3_repeat F H).
Qed.
Lemma c3_set {A} (lt : A -> A -> Prop) (F : Format A) : C3 F -> C3 (fSet lt F).
Proof. intros H v w r r' [Hv _] [Hw _] E. exact (c3_list F H v w r r' Hv Hw E). Qed.

Ltac split64 c :=
  pose proof (Nat.div_mod_eq c 64); pose proof (Nat.mod_upper_bound c 64 ltac:(lia));
  pose proof (Nat.div_mod_eq (c / 64) 64); pose proof (Nat.mod_upper_bound (c / 64) 64 ltac:(lia));
  pose proof (Nat.div_mod_eq (c / 64 / 64) 64);
  pose proof (Nat.mod_upper_bound (c / 64 / 64) 64 ltac:(lia)).
Ltac bytes_eq := repeat match goal with
  | H : byte _ = byte _ |- _ => apply byte_inj in H; [|lia|lia] end.
Lemma c3_scalar c d r r' : scalar c -> scalar d ->
  utf8_scalar c ++ r = utf8_scalar d ++ r' -> c = d /\ r = r'.
Proof.
  unfold scalar. rewrite b2. intros [H _] [J _]. unfold utf8_scalar.
  rewrite q6, q12, q18, <- !Nat.Div0.div_div, b1. split64 c. split64 d.
  destruct (Nat.ltb_spec c 128); [|destruct (Nat.ltb_spec c 2048);
    [|destruct (Nat.ltb_spec c (1024 * 64))]];
  (destruct (Nat.ltb_spec d 128); [|destruct (Nat.ltb_spec d 2048);
    [|destruct (Nat.ltb_spec d (1024 * 64))]]);
  cbn [app]; intro E; injection E; intros; bytes_eq; split; first [lia|assumption].
Qed.
Lemma u8_pos c : 0 < u8 c.
Proof. unfold u8. repeat match goal with |- context [if ?x then _ else _] => destruct x end; auto using Nat.lt_0_succ. Qed.
Lemma c3_text : C3 fText.
Proof.
  intros v w r r' [Hv Lv] [Hw Lw] E. cbn in E. rewrite <- !app_assoc in E.
  apply cut_be in E as [E K]. apply be8_inj in E; auto. clear Lv Lw. revert w Hw E K.
  unfold utf8. induction Hv as [|c v Hc Hv IH]; intros [|d w] Hw E K; cbn in E.
  - now split.
  - pose proof (u8_pos d). lia.
  - pose proof (u8_pos c). lia.
  - cbn in K. rewrite <- !app_assoc in K. inversion Hw; subst.
    apply c3_scalar in K as [-> K]; auto. destruct (IH w) as [-> ->]; auto. lia.
Qed.

Lemma c3_enum {A} (num : A -> nat) : (forall v, num v < 256) ->
  (forall v w, num v = num w -> v = w) -> C3 (fSum (fun v => con0 (num v))).
Proof. intros B I v w r r' _ _ E. injection E as E ->. apply byte_inj in E; auto. Qed.
Ltac enum := apply c3_enum; [intros []; lia|intros [] []; first [reflexivity|discriminate]].
Lemma c3_bool : C3 fBool. Proof. enum. Qed.
Lemma c3_status : C3 fAnchorStatus. Proof. enum. Qed.
Lemma c3_effect : C3 fEffect. Proof. enum. Qed.
Lemma c3_op : C3 fOp. Proof. enum. Qed.
Lemma c3_tst : C3 fTSt. Proof. enum. Qed.
Lemma c3_reason : C3 fReason. Proof. enum. Qed.
Lemma c3_empty : C3 fEmpty. Proof. intros []. Qed.
(* A sum by cases: equal numbers give the arguments, different ones stop. *)
Lemma c3_sum {A} (row : A -> Con) : (forall v, match row v with con n _ _ => n < 256 end) ->
  (forall v w, match row v, row w with con n F a, con m G b => n = m -> Enc F a -> Enc G b ->
     forall r r', enc F a ++ r = enc G b ++ r' -> v = w /\ r = r' end) -> C3 (fSum row).
Proof.
  intros B H v w r r' Hv Hw E. specialize (H v w). pose proof (B v) as Bv. pose proof (B w) as Bw.
  unfold fSum in Hv, Hw, E. cbn [enc Enc] in Hv, Hw, E.
  destruct (row v) as [n X F a], (row w) as [m Y G b]. injection E as E K.
  exact (H (byte_inj n m Bv Bw E) Hv Hw r r' K).
Qed.
Ltac sum_with t :=
  apply c3_sum; [intros []; cbn beta iota delta [con0]; lia|];
  intros [] []; cbn beta iota delta [con0];
  let N := fresh in let H := fresh in let J := fresh in let E := fresh in
  intros N H J ? ? E; first [discriminate N|split; [reflexivity|exact E]|t H J E].
Ltac by_c3 K H J E := destruct (K _ _ _ _ H J E) as [X Y];
  first [injection X; intros; subst; now split|subst; now split].
Lemma c3_option {A} (F : Format A) : C3 F -> C3 (fOption F).
Proof. intro K. sum_with ltac:(fun H J E => by_c3 K H J E). Qed.
Lemma c3_pat {A} (F : Format A) : C3 F -> C3 (fPat F).
Proof. intro K. sum_with ltac:(fun H J E => by_c3 (c3_list F K) H J E). Qed.
Lemma c3_kind : C3 fKind.
Proof. sum_with ltac:(fun H J E => first [by_c3 (@c3_sid PropTag) H J E|by_c3 c3_u64 H J E]). Qed.

(* ================= 3. Every type, every scheme ================= *)
Create HintDb c3.
#[local] Hint Resolve c3_u64 c3_bytes c3_text c3_bool c3_status c3_effect c3_op c3_tst
  c3_reason c3_empty c3_kind : c3.
#[local] Hint Extern 1 (C3 sid) => apply c3_sid : c3.
#[local] Hint Extern 1 (C3 (did _)) => apply c3_did : c3.
#[local] Hint Extern 2 (C3 (fPair _ _)) => apply c3_pair : c3.
#[local] Hint Extern 2 (C3 (fList _)) => apply c3_list : c3.
#[local] Hint Extern 2 (C3 (fSet _ _)) => apply c3_set : c3.
#[local] Hint Extern 2 (C3 (fOption _)) => apply c3_option : c3.
#[local] Hint Extern 2 (C3 (fPat _)) => apply c3_pat : c3.
(* TSt has one value and lies in Prop, so injection skips it. *)
Lemma one_st (x y : TStA) : x = y. Proof. now destruct x, y. Qed.
Ltac row := unfold fRow, follow, field; cbn [tuple kinds];
  first [apply c3_on;
         [intros [] []; cbn; let E := fresh in intro E; injection E; clear E; intros; subst; f_equal; apply one_st|]
        |idtac]; auto 40 with c3.
Section Every.
Variable s : Scheme.
Lemma c3_entry_rest : C3 (kinds (entry_rest s)). Proof. unfold entry_rest. row. Qed.
Lemma c3_entry : C3 (fEntry s). Proof. unfold fEntry, entry_rest. row. Qed.
Lemma c3_basis : C3 (fBasis s). Proof. unfold fBasis. row. Qed.
#[local] Hint Resolve c3_entry c3_basis : c3.
Lemma c3_anchor_rest : C3 (kinds (anchor_rest s)). Proof. unfold anchor_rest. row. Qed.
Lemma c3_anchor : C3 (fAnchor s). Proof. unfold fAnchor, anchor_rest. row. Qed.
#[local] Hint Resolve c3_anchor : c3.
Lemma c3_manifest : C3 (fManifest s). Proof. unfold fManifest. row. Qed.
Lemma c3_rule : C3 (fRule s). Proof. unfold fRule. row. Qed.
Lemma c3_auth : C3 (fAuthEntry s). Proof. unfold fAuthEntry. row. Qed.
#[local] Hint Resolve c3_rule c3_auth : c3.
Lemma c3_policy_rest : C3 (kinds (policy_rest s)). Proof. unfold policy_rest. row. Qed.
Lemma c3_policy : C3 (fPolicy s). Proof. unfold fPolicy, policy_rest. row. Qed.
Lemma c3_context : C3 (fContext s). Proof. unfold fContext. row. Qed.
Lemma c3_pay : C3 fPay. Proof. unfold fPay. auto 9 with c3. Qed.
#[local] Hint Resolve c3_pay c3_context c3_policy : c3.
Lemma c3_raw : C3 fRawUnit. Proof. unfold fRawUnit. row. Qed.
Lemma c3_preq : C3 (fPageRequest s). Proof. unfold fPageRequest. row. Qed.
#[local] Hint Resolve c3_preq : c3.
(* The item: the recorded length of the body is not used for SQ and ST, so no
   condition on ℓ appears. *)
Lemma c3_sqbody : C3 (fSQBody s). Proof. unfold fSQBody. auto 9 with c3. Qed.
Lemma small_u64 k : k < 256 -> bounded k.
Proof. intro. apply (proj2 (in_u64 _)). pose proof u64_big. lia. Qed.
Lemma c3_item : C3 (fSItem s).
Proof.
  assert (forall t i x t' i' x' r r', enc fFrame (t, (i, x)) ++ r = enc fFrame (t', (i', x')) ++ r' ->
    be 8 t = be 8 t' /\ be 8 (id_nat i) = be 8 (id_nat i') /\ be 8 (length x) = be 8 (length x') /\
    x ++ r = x' ++ r') as F.
  { intros * E. cbn in E. rewrite <- !app_assoc in E.
    apply cut_be in E as [? E]. apply cut_be in E as [? E]. apply cut_be in E as [? E]. auto. }
  assert (bounded 0 /\ bounded 1) as [B0 B1] by (split; apply small_u64; lia).
  intros [i ev o l p|i q|i g x] [i' ev' o' l' p'|i' q'|i' g' x'] r r' H J E;
    cbn [enc fSItem] in E; apply F in E as [T [I [L E]]]; unfold tag_SQ, tag_ST in *;
    cbn [Enc fSItem] in H, J.
  - destruct H as [H K], J as [J M]. apply be8_inj in I; auto. apply id_inj in I as ->.
    apply c3_sqbody in E as [E ->]; auto. now injection E as -> -> -> ->.
  - apply be8_inj in T; [discriminate| |]; auto.
  - destruct J as [_ [G [N _]]]. apply be8_inj in T; auto. subst g'. exfalso. apply N. now left.
  - apply be8_inj in T; [discriminate| |]; auto.
  - destruct H as [H K], J as [J M]. apply be8_inj in I; auto. apply id_inj in I as ->.
    apply (@c3_sid PropTag) in E as [-> ->]; auto.
  - destruct J as [_ [G [N _]]]. apply be8_inj in T; auto. subst g'. exfalso. apply N.
    right. now left.
  - destruct H as [_ [G [N _]]]. apply be8_inj in T; auto. subst g. exfalso. apply N. now left.
  - destruct H as [_ [G [N _]]]. apply be8_inj in T; auto. subst g. exfalso. apply N.
    right. now left.
  - destruct H as [H [G [_ B]]], J as [J [G' [_ B']]].
    apply be8_inj in T; auto. apply be8_inj in I; auto. apply id_inj in I.
    apply be8_inj in L; auto. apply cut in E as [-> ->]; auto. subst. now split.
Qed.
#[local] Hint Resolve c3_item : c3.
Lemma c3_sk : C3 (fSk s). Proof. unfold fSk. row. Qed.
Lemma c3_tp : C3 (fTP s). Proof. unfold fTP. row. Qed.
Lemma c3_record_rest : C3 (kinds (record_rest s)). Proof. unfold record_rest. row. Qed.
Lemma c3_record : C3 (fRecord s). Proof. unfold fRecord, record_rest. row. Qed.
Lemma c3_seg : C3 fSeg. Proof. unfold fSeg. row. Qed.
#[local] Hint Resolve c3_seg c3_record : c3.
Lemma c3_pagest : C3 (fPageSt s).
Proof.
  assert (C3 (fPair (@did s FacTag) (fPair (fList (@sid PageTag)) (fSet AnchorLt (did s))))) as P
    by auto 9 with c3.
  sum_with ltac:(fun H J E => first [by_c3 P H J E|by_c3 (@c3_did s FacTag) H J E]).
Qed.
#[local] Hint Resolve c3_pagest : c3.
Lemma c3_quote : C3 (fQuoteOut s). Proof. unfold fQuoteOut. row. Qed.
Lemma c3_trans : C3 (fTransOut s). Proof. unfold fTransOut. row. Qed.
Lemma c3_decision : C3 (fDecision s).
Proof.
  sum_with ltac:(fun H J E =>
    first [by_c3 c3_quote H J E|by_c3 c3_trans H J E|by_c3 c3_reason H J E]).
Qed.
#[local] Hint Resolve c3_decision c3_quote c3_trans : c3.
Lemma c3_out_item : C3 (fItem s). Proof. unfold fItem. row. Qed.
Lemma c3_header : C3 (fHeader s). Proof. unfold fHeader. row. Qed.
#[local] Hint Resolve c3_out_item c3_header : c3.
Lemma c3_unit : C3 (fUnit s).
Proof.
  assert (C3 (fPair (fHeader s) (fList (fItem s)))) as P by auto 9 with c3.
  sum_with ltac:(fun H J E => first [by_c3 P H J E|by_c3 c3_reason H J E]).
Qed.
#[local] Hint Resolve c3_unit c3_manifest c3_entry_rest c3_anchor_rest c3_policy_rest
  c3_record_rest : c3.
Lemma c3_label m : C3 (label_fmt s m).
Proof. destruct m; cbn [label_fmt LabelTy]; auto 9 with c3. Qed.
#[local] Hint Resolve c3_label c3_context c3_raw c3_sk c3_tp : c3.
(* The changed formula C3_codec, for every ℓ. *)
Theorem C3_codec_holds : C3_codec s.
Proof. intros []; cbn [fmt den]; auto with c3. Qed.
End Every.
Print Assumptions C3_codec_holds.
(* Types with a frame at an ℓ outside of the condition: the formula of 25a4499
   said nothing about them, the changed one does. *)
Example C3_beyond_fits : exists s, ~ FrameFits s /\ ~ Fits s RSk /\ ~ Fits s RSItem /\
  C3 (fmt s RSk) /\ C3 (fmt s RSItem).
Proof.
  exists (mkScheme (256 ^ 8)).
  assert (~ FrameFits (mkScheme (256 ^ 8))) as N
    by (unfold FrameFits; rewrite in_u64; cbn [hash_bytes]; lia).
  split; [exact N|]. split; [exact N|]. split; [exact N|]. split; apply C3_codec_holds.
Qed.
Print Assumptions C3_beyond_fits.

(* ================= 4. C4 ================= *)
Lemma ascii_inj x y : ascii_bytes x = ascii_bytes y -> x = y.
Proof.
  unfold ascii_bytes. intro H. rewrite <- (string_of_list_ascii_of_string x),
    <- (string_of_list_ascii_of_string y). f_equal. revert H.
  generalize (list_ascii_of_string x) (list_ascii_of_string y).
  induction l as [|a l IH]; intros [|b k] H; try discriminate; [reflexivity|].
  injection H as H J. f_equal; [|auto]. apply byte_inj in H; try apply nat_ascii_bounded.
  now rewrite <- (ascii_nat_embedding a), <- (ascii_nat_embedding b), H.
Qed.
(* The header of any object: label, number, value. *)
Lemma header {A B} n n' d d' (F : Format A) (G : Format B) v w :
  Enc fBytes (ascii_bytes d) -> Enc fBytes (ascii_bytes d') ->
  enc (fObj n d F) v = enc (fObj n' d' G) w ->
  d = d' /\ be 8 n = be 8 n' /\ enc F v = enc G w.
Proof.
  intros H J E. unfold fObj in E. cbn [enc] in E. apply c3_bytes in E as [E K]; auto.
  change (enc u64) with (be 8) in K. apply cut_be in K as [K L]. split; [now apply ascii_inj|auto].
Qed.
Theorem C4_any_holds : C4_any.
Proof.
  intros L ds T F n I B H m m' v v' Hv Hw E. apply header in E as [E [_ K]]; auto.
  apply I in E as <-. destruct (H m v v' [] []) as [-> _]; auto. now rewrite !app_nil_r.
Qed.
Lemma short_label m : Enc fBytes (ascii_bytes (label_ds m)).
Proof. apply small_u64. destruct m; vm_compute; lia. Qed.
Lemma label_inj m m' : label_ds m = label_ds m' -> m = m'.
Proof. destruct m, m'; first [reflexivity|discriminate]. Qed.
(* The 14 labels, no premise on s or n is left. *)
Theorem C4_holds : forall s n, C4 s n.
Proof. intros s n. apply C4_any_holds; [exact label_inj|exact short_label|exact (c3_label s)]. Qed.
Print Assumptions C4_any_holds.
Print Assumptions C4_holds.

(* ================= 5. obj(m,·) ================= *)
Definition bytes_dec (x y : Bytes) : {x = y} + {x <> y}.
Proof.
  apply list_eq_dec. intros a b. destruct (Nat.eq_dec (byte_nat a) (byte_nat b)) as [E|E];
    [left; now apply byte_eq|right; congruence].
Defined.
Definition head (n : nat) (m : Label) : Bytes :=
  enc fBytes (ascii_bytes (label_ds m)) ++ be 8 n.
(* A reader of obj from a reader of the values under the labels. *)
Definition obj_dec (n : nat) (d : forall m, Bytes -> option (LabelTy m)) (m : Label) (b : Bytes) :=
  let k := length (head n m) in
  if bytes_dec (firstn k b) (head n m) then d m (skipn k b) else None.
Definition Obj_laws s n (dec : forall m, Bytes -> option (LabelTy m)) : Prop :=
  forall m, C1 (fObj n (label_ds m) (label_fmt s m)) (dec m) /\
            C2 (fObj n (label_ds m) (label_fmt s m)) (dec m).
Lemma obj_dec_laws s n d : (forall m, C1 (label_fmt s m) (d m) /\ C2 (label_fmt s m) (d m)) ->
  Obj_laws s n (obj_dec n d).
Proof.
  intros H m. destruct (H m) as [H1 H2].
  assert (forall v, enc (fObj n (label_ds m) (label_fmt s m)) v = head n m ++ enc (label_fmt s m) v) as E
    by (intro v; unfold fObj, head; cbn [enc]; now rewrite <- app_assoc).
  split.
  - intros v Hv. rewrite E. unfold obj_dec.
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r,
      skipn_app, skipn_all, Nat.sub_diag, skipn_O. destruct bytes_dec; [now apply H1|contradiction].
  - intros b v. unfold obj_dec. destruct bytes_dec as [K|]; [|discriminate]. intro D.
    apply H2 in D as [D L]. split; [exact D|]. rewrite E, L, <- K at 1. apply firstn_skipn.
Qed.
(* The changed Obj_codec is C1 and C2 of obj(m,·) for every m: both refusals
   follow from C2, so the formula is satisfiable whenever the values have a
   reader, and nothing is asked that the scheme does not give. *)
Theorem Obj_codec_iff : forall s n dec, Obj_codec s n dec <-> Obj_laws s n dec.
Proof.
  intros s n dec. split; intros H m; [destruct (H m) as [H1 [H2 _]]; now split|].
  destruct (H m) as [H1 H2]. split; [exact H1|]. split; [exact H2|]. split.
  - intros n' ds A G v D L. destruct (dec m _) as [w|] eqn:E; [|reflexivity]. exfalso.
    apply H2 in E as [_ E]. apply header in E as [E _]; auto using short_label.
  - intros n' A G v D B B'. destruct (dec m _) as [w|] eqn:E; [|reflexivity]. exfalso.
    apply H2 in E as [_ E]. apply header in E as [_ [E _]]; auto using short_label.
    apply be8_inj in E; auto.
Qed.
Corollary Obj_codec_from_values : forall s n d,
  (forall m, C1 (label_fmt s m) (d m) /\ C2 (label_fmt s m) (d m)) -> Obj_codec s n (obj_dec n d).
Proof. intros s n d H. now apply Obj_codec_iff, obj_dec_laws. Qed.
Print Assumptions Obj_codec_iff.
Print Assumptions Obj_codec_from_values.

(* The refusals for obj of the same scheme (the form of W11-D-02), of another
   scheme and under the seven reserved labels. *)
Theorem refusals : forall s n dec, Obj_codec s n dec ->
  (forall s' m m' n' v, m <> m' -> dec m (obj s' n' m' v) = None) /\
  (NumberOk n -> forall s' m m' n' v, NumberOk n' -> n <> n' -> dec m (obj s' n' m' v) = None) /\
  (forall ds m n' A (G : Format A) v, In ds reserved_labels -> dec m (enc (fObj n' ds G) v) = None).
Proof.
  intros s n dec H.
  assert (forall s' m m' n' v, m <> m' -> dec m (obj s' n' m' v) = None) as K.
  { intros s' m m' n' v D. destruct (H m) as [_ [_ [R _]]].
    apply R; [|apply short_label]. intro E. now apply D, label_inj. }
  split; [exact K|]. split.
  - intros B s' m m' n' v B' D. destruct (H m) as [_ [_ [_ R]]].
    assert ({m = m'} + {m <> m'}) as [<-|M] by decide equality; [apply R; auto|now apply K].
  - intros ds m n' A G v I. destruct (H m) as [_ [_ [R _]]].
    apply R; cbn in I; repeat destruct I as [<-|I]; try easy;
      try (destruct m; discriminate); apply small_u64; vm_compute; lia.
Qed.
Print Assumptions refusals.

(* The formulas of 25a4499 follow from the changed ones. *)
Theorem stronger : (forall s, C3_codec s -> forall t, Fits s t -> C3 (fmt s t)) /\
  (C4_any -> forall (L : Type) (ds : L -> string) (T : L -> Type) (F : forall m, Format (T m)) n,
    (forall m m', ds m = ds m' -> m = m') -> (forall m, Enc fBytes (ascii_bytes (ds m))) ->
    (forall m, Lawful (F m)) -> C4_for ds T F n) /\
  (forall s n dec, Obj_codec s n dec -> forall m,
    (NumberOk n -> C1 (fObj n (label_ds m) (label_fmt s m)) (dec m)) /\
    C2 (fObj n (label_ds m) (label_fmt s m)) (dec m)).
Proof.
  split; [|split].
  - intros s H t _. apply H.
  - intros H L ds T F n I B K. apply H; auto. intro m. apply K.
  - intros s n dec H m. destruct (H m) as [H1 [H2 _]]. now split.
Qed.
Print Assumptions stronger.

(* Each premise of the refusals is needed. No reader with C1 satisfies the
   refusal without it, so this does not depend on the reader. *)
Definition ObjC1 s n (dec : forall m, Bytes -> option (LabelTy m)) : Prop :=
  forall m, C1 (fObj n (label_ds m) (label_fmt s m)) (dec m).
Lemma wrap n : be 8 (256 ^ 8 + n) = be 8 n.
Proof.
  apply be_same. replace (256 ^ 8 + n) with (n + 1 * 256 ^ 8) by lia. apply Nat.Div0.mod_add.
Qed.
Lemma same_number s n n' dec : ObjC1 s n dec -> be 8 n' = be 8 n ->
  dec LSkeleton (enc (fObj n' (label_ds LSkeleton) fBytes) []) <> None.
Proof.
  intros H E. replace (enc (fObj n' (label_ds LSkeleton) fBytes) [])
    with (enc (fObj n (label_ds LSkeleton) (label_fmt s LSkeleton)) []).
  - rewrite (H LSkeleton); [discriminate|]. apply small_u64. cbn. lia.
  - unfold fObj. cbn [enc label_fmt]. change (enc u64) with (be 8). now rewrite E.
Qed.
Theorem number_premises : forall s, exists n n', NumberOk n /\ n' <> n /\
  (* without NumberOk n' *)
  (forall dec, ObjC1 s n dec ->
     dec LSkeleton (enc (fObj n' (label_ds LSkeleton) fBytes) []) <> None) /\
  (* without NumberOk n: the same two numbers in the other order *)
  (forall dec, ObjC1 s n' dec ->
     dec LSkeleton (enc (fObj n (label_ds LSkeleton) fBytes) []) <> None).
Proof.
  intro s. exists 1, (256 ^ 8 + 1). pose proof u64_big. split; [apply small_u64; lia|].
  split; [lia|]. split; intros dec D.
  - exact (same_number s 1 (256 ^ 8 + 1) dec D (wrap 1)).
  - exact (same_number s (256 ^ 8 + 1) 1 dec D (eq_sym (wrap 1))).
Qed.
Print Assumptions number_premises.
(* The premise on the length of the foreign label: a label of 2^64 + 17
   characters that starts as obj(skeleton, ·) does. *)
Lemma ascii_of_bytes (b : Bytes) :
  ascii_bytes (string_of_list_ascii (map (fun x => ascii_of_nat (byte_nat x)) b)) = b.
Proof.
  unfold ascii_bytes. rewrite list_ascii_of_string_of_list_ascii, map_map.
  induction b as [|x b IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal.
  rewrite nat_ascii_embedding; [apply byte_of_byte|]. destruct x as [k H]. now apply Nat.ltb_lt.
Qed.
Theorem label_premise : forall s n n', exists ds, ds <> label_ds LSkeleton /\
  forall dec, ObjC1 s n dec -> dec LSkeleton (enc (fObj n' ds fNoArgs) tt) <> None.
Proof.
  intros s n n'. set (lab := ascii_bytes (label_ds LSkeleton)).
  assert (length lab = 17) as L by reflexivity.
  pose proof u64_big as B. pose proof (wrap 17) as W. pose proof (in_u64 (256 ^ 8 - 8)) as K.
  set (N := 256 ^ 8) in *. clearbody N.
  set (rep := repeat (byte 0) (N - 16)).
  set (b := lab ++ be 8 n ++ be 8 (N - 8) ++ rep).
  assert (length b = N + 17) as Lb.
  { unfold b, rep. rewrite !length_app, !be_len, repeat_length, L. lia. }
  exists (string_of_list_ascii (map (fun x => ascii_of_nat (byte_nat x)) b)). split.
  - intro E. apply (f_equal ascii_bytes) in E. rewrite ascii_of_bytes in E. fold lab in E.
    rewrite E in Lb. lia.
  - intros dec D. set (w := rep ++ be 8 n').
    assert (length w = N - 8) as Lw.
    { unfold w, rep. rewrite length_app, be_len, repeat_length. lia. }
    assert (Enc (label_fmt s LSkeleton) w) as Hw.
    { change (bounded (length w)). rewrite Lw. apply (proj2 K). lia. }
    pose proof (D LSkeleton w Hw) as R.
    match goal with |- dec _ ?x <> _ => match type of R with _ ?y = _ => replace x with y end end;
      [rewrite R; discriminate|].
    unfold fObj. cbn [enc label_fmt fNoArgs]. rewrite ascii_of_bytes. fold lab.
    change (enc u64) with (be 8). change (enc fBytes ?x) with (be 8 (length x) ++ x).
    rewrite Lw, Lb, L, W. unfold b, w. rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.
Print Assumptions label_premise.

(* ================= 6. ℓ and readers by frames ================= *)
(* Fits stays in C1_codec. It is needed by every reader that accepts only a
   string which is an encodable frame, however the body is read. *)
Definition ByFrame (dec : Bytes -> option SItem) : Prop :=
  forall b v, dec b = Some v -> exists f, Enc fFrame f /\ enc fFrame f = b.
Theorem by_frame_needs_fits : exists s, 2 * hash_bytes s + 18 = 256 ^ 8 /\
  forall dec, ByFrame dec -> ~ C1 (fSItem s) dec.
Proof.
  assert (exists h, 2 * h + 18 = 256 ^ 8) as [h E].
  { exists (128 * 256 ^ 7 - 9). pose proof (Nat.pow_succ_r' 256 7) as P.
    pose proof (Nat.pow_le_mono_r 256 1 7 ltac:(lia) ltac:(lia)) as Q. rewrite Nat.pow_1_r in Q.
    change (S 7) with 8 in P. revert P Q. generalize (256 ^ 8) (256 ^ 7). intros. lia. }
  exists (mkScheme h). split; [exact E|]. intros dec R H.
  assert (bounded_width (8 * h) 0) as Z
    by (unfold bounded_width; rewrite pow8; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (bounded 0 /\ bounded 1) as [B0 B1] by (split; apply small_u64; lia).
  set (q := (mkId 0, (0, (1, Some (mkPageRequest (mkId 0) true)))) : EvId * (nat * (nat * option PageRequest))).
  set (v := SQ (mkId 1) (mkId 0) 0 1 (Some (mkPageRequest (mkId 0) true))).
  assert (Enc (fSItem (mkScheme h)) v) as V
    by (split; [exact B1|split; [exact Z|split; [exact B0|split; [exact B1|split; [exact Z|exact I]]]]]).
  destruct (R _ _ (H v V)) as [[t [i x]] [[_ [_ B]] F]].
  assert (enc (fSItem (mkScheme h)) v =
    be 8 0 ++ be 8 1 ++ be 8 (length (enc (fSQBody (mkScheme h)) q)) ++ enc (fSQBody (mkScheme h)) q) as G
    by reflexivity.
  assert (length (enc (fSQBody (mkScheme h)) q) = 256 ^ 8) as Ly.
  { rewrite <- E. change (enc (fSQBody (mkScheme h)) q) with
      (be h 0 ++ be 8 0 ++ be 8 1 ++ byte 1 :: be h 0 ++ [byte 1]).
    rewrite !length_app. cbn [length]. rewrite length_app, !be_len. cbn [length]. lia. }
  rewrite G in F. revert Ly F. generalize (enc (fSQBody (mkScheme h)) q). intros y Ly F.
  change (enc fFrame (t, (i, x))) with (be 8 t ++ be 8 (id_nat i) ++ be 8 (length x) ++ x) in F.
  apply (f_equal (@length Byte)) in F. rewrite !length_app, !be_len, Ly in F.
  change (bounded (length x)) in B. apply (proj1 (in_u64 _)) in B. lia.
Qed.
Print Assumptions by_frame_needs_fits.
