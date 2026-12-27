(* Independent W11 definitions review of CodecSpec.v at
   25a449952ffb4ca585c18e4ae46d73dabe0ab4a4. Not a W11 module.
   Part 1: own kinds for the statements generated from CODEC.md.
   Part 2: numbers, UTF-8 and <_lex against their closed forms.
   Part 3: own readers for every type of the registry; the laws C1-C5.
   Part 4: which premises the laws need.
   Part 5: Enc against the widths of the accepted modules. Part 6: values. *)
From Stdlib Require Import String Ascii List Arith Bool Lia Eqdep_dec.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec OrderInstances
  ManifestSpec PolicySpec InputSpec AdmissibleA CodecSpec.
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

(* ================= 1. Kinds of the document ================= *)
Class Num (A : Type) := num : A -> nat.
#[global] Instance num_nat : Num nat := fun n => n.
#[global] Instance num_id {tag} : Num (Id tag) := id_nat.
Definition K (A : Type) : Type := (A -> Bytes) * (A -> Prop).
Definition knum (w : nat) {A} {N : Num A} : K A :=
  (fun v => be w (num v), fun v => num v < 2 ^ (8 * w)).
Definition kBytes : K Bytes := (fun v => be 8 (length v) ++ v, fun v => length v < 2 ^ 64).
Definition kText : K Text :=
  (fun v => be 8 (utf8len v) ++ concat (map utf8_scalar v),
   fun v => valid v /\ utf8len v < 2 ^ 64).
Definition klist {A} (k : K A) : K (list A) :=
  (fun v => be 8 (length v) ++ concat (map (fst k) v),
   fun v => length v < 2 ^ 64 /\ Forall (snd k) v).
Definition kset {A} (lt : A -> A -> Prop) (k : K A) : K (list A) :=
  (fst (klist k), fun v => snd (klist k) v /\ StrictlySorted lt v).
Definition kpair {A B} (k : K A) (l : K B) : K (A * B) :=
  (fun v => fst k (fst v) ++ fst l (snd v), fun v => snd k (fst v) /\ snd l (snd v)).
(* Option and Pat as formats of CodecSpec over a kind: their constructors are
   checked for any kind by the generated rows sum_fOption_* and sum_fPat_*. *)
Definition kopt {A} (k : K A) : K (option A) :=
  (enc (fOption (mkFormat (fst k) (snd k))), Enc (fOption (mkFormat (fst k) (snd k)))).
Definition kpat {A} (k : K A) : K (Pat A) :=
  (enc (fPat (mkFormat (fst k) (snd k))), Enc (fPat (mkFormat (fst k) (snd k)))).
Definition kof {A} (F : Format A) : K A := (enc F, Enc F).
Definition lexless := LexLt.

(* ================= 2. Bytes, numbers, UTF-8, order ================= *)
Lemma byte_ext a b : byte_nat a = byte_nat b -> a = b.
Proof.
  destruct a as [x H], b as [y J]. simpl. intro E. subst y.
  f_equal. apply (UIP_dec bool_dec).
Qed.
Lemma byte_nat_byte n : byte_nat (byte n) = n mod 256.
Proof.
  unfold byte. destruct (bool_dec (n mod 256 <? 256) true) as [H|H]; [reflexivity|].
  exfalso. apply H, Nat.ltb_lt, Nat.mod_upper_bound. lia.
Qed.
Lemma byte_lt (b : Byte) : byte_nat b < 256.
Proof. destruct b as [x H]. simpl. now apply Nat.ltb_lt. Qed.
Lemma byte_nat_small n : n < 256 -> byte_nat (byte n) = n.
Proof. intro H. rewrite byte_nat_byte. now apply Nat.mod_small. Qed.
Lemma byte_back b : byte (byte_nat b) = b.
Proof. apply byte_ext, byte_nat_small, byte_lt. Qed.
Definition byte_eq_dec (a b : Byte) : {a = b} + {a <> b}.
Proof.
  destruct (Nat.eq_dec (byte_nat a) (byte_nat b)) as [E|E];
    [left; now apply byte_ext|right; congruence].
Defined.

Lemma pow256 k : 2 ^ (8 * k) = 256 ^ k.
Proof. rewrite Nat.pow_mul_r. reflexivity. Qed.
Lemma bounded_256 n : bounded n <-> n < 256 ^ 8.
Proof.
  unfold bounded, bounded_width. replace 64 with (8 * 8) by reflexivity.
  now rewrite pow256.
Qed.
Lemma pow256_pos k : 0 < 256 ^ k.
Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.
Lemma be_length k : forall n, length (be k n) = k.
Proof.
  induction k as [|k IH]; intro n; [reflexivity|].
  simpl. rewrite length_app, IH. simpl. lia.
Qed.
Lemma fold_be b : forall a, fold_left (fun a x => a * 256 + byte_nat x) b a =
  a * 256 ^ length b + be_value b.
Proof.
  unfold be_value. induction b as [|x b IH]; intro a; simpl.
  - rewrite Nat.pow_0_r. lia.
  - rewrite (IH (a * 256 + byte_nat x)), (IH (0 * 256 + byte_nat x)).
    rewrite Nat.pow_succ_r'. lia.
Qed.
Lemma be_value_app a b : be_value (a ++ b) = be_value a * 256 ^ length b + be_value b.
Proof. unfold be_value at 1. rewrite fold_left_app. apply fold_be. Qed.
Lemma be_value_one x : be_value [x] = byte_nat x.
Proof. unfold be_value. simpl. lia. Qed.
Lemma be_value_lt b : be_value b < 256 ^ length b.
Proof.
  induction b as [|x b IH] using rev_ind; [cbv; lia|].
  rewrite be_value_app, length_app, be_value_one. simpl length.
  rewrite Nat.pow_1_r, Nat.add_1_r, Nat.pow_succ_r'. pose proof (byte_lt x). nia.
Qed.
(* BE_k(n) is n modulo 256^k, and exactly n in the area. *)
Lemma be_value_be k : forall n, be_value (be k n) = n mod 256 ^ k.
Proof.
  induction k as [|k IH]; intro n; simpl.
  - now rewrite Nat.pow_0_r, Nat.mod_1_r.
  - rewrite be_value_app, IH, be_value_one, byte_nat_byte. simpl length.
    rewrite Nat.pow_1_r, Nat.pow_succ_r', Nat.Div0.mod_mul_r. lia.
Qed.
Lemma be_back b : be (length b) (be_value b) = b.
Proof.
  induction b as [|x b IH] using rev_ind; [reflexivity|].
  rewrite length_app, be_value_app, be_value_one. simpl length.
  rewrite Nat.add_1_r, Nat.pow_1_r. simpl. pose proof (byte_lt x).
  replace ((be_value b * 256 + byte_nat x) / 256) with (be_value b)
    by (rewrite Nat.div_add_l, Nat.div_small; lia).
  rewrite IH. do 2 f_equal. apply byte_ext. rewrite byte_nat_byte.
  rewrite Nat.add_comm, Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.
Lemma be_inj k n m : n < 256 ^ k -> m < 256 ^ k -> be k n = be k m -> n = m.
Proof.
  intros H J E. apply (f_equal be_value) in E. rewrite !be_value_be in E.
  now rewrite !Nat.mod_small in E.
Qed.
Print Assumptions be_value_be.
Print Assumptions be_back.

(* utf8_scalar against RFC 3629: the well-formed ranges of the bytes and the
   number written by the payload bits. *)
Definition cont (b : Byte) : Prop := 128 <= byte_nat b < 192.
Definition low6 (b : Byte) : nat := byte_nat b - 128.
Definition rfc3629 (c : nat) (b : Bytes) : Prop :=
  match b with
  | [a] => byte_nat a < 128 /\ c = byte_nat a
  | [a; x] => 194 <= byte_nat a < 224 /\ cont x /\ c = (byte_nat a - 192) * 64 + low6 x
  | [a; x; y] => 224 <= byte_nat a < 240 /\ cont x /\ cont y /\
      (byte_nat a = 224 -> 160 <= byte_nat x) /\ (byte_nat a = 237 -> byte_nat x < 160) /\
      c = (byte_nat a - 224) * (64 * 64) + low6 x * 64 + low6 y
  | [a; x; y; z] => 240 <= byte_nat a < 245 /\ cont x /\ cont y /\ cont z /\
      (byte_nat a = 240 -> 144 <= byte_nat x) /\ (byte_nat a = 244 -> byte_nat x < 144) /\
      c = (byte_nat a - 240) * (64 * 64 * 64) + low6 x * (64 * 64) + low6 y * 64 + low6 z
  | _ => False
  end.
Lemma p6 : 2 ^ 6 = 64. Proof. reflexivity. Qed.
Lemma p12 : 2 ^ 12 = 64 * 64. Proof. now rewrite <- p6, <- Nat.pow_add_r. Qed.
Lemma p18 : 2 ^ 18 = 64 * 64 * 64. Proof. now rewrite <- p6, <- !Nat.pow_add_r. Qed.
(* lia does not read the literals above 5000. *)
Lemma big1 : 65536 = 1024 * 64. Proof. reflexivity. Qed.
Lemma big2 : 1114112 = 1024 * 1088. Proof. reflexivity. Qed.
Lemma big3 : 55296 = 1024 * 54. Proof. reflexivity. Qed.
Lemma big4 : 57343 = 1024 * 56 - 1. Proof. reflexivity. Qed.
Ltac digits c :=
  pose proof (Nat.div_mod_eq c 64); pose proof (Nat.mod_upper_bound c 64 ltac:(lia));
  pose proof (Nat.div_mod_eq (c / 64) 64); pose proof (Nat.mod_upper_bound (c / 64) 64 ltac:(lia));
  pose proof (Nat.div_mod_eq (c / 64 / 64) 64);
  pose proof (Nat.mod_upper_bound (c / 64 / 64) 64 ltac:(lia)).
Lemma utf8_scalar_rfc c : scalar c -> rfc3629 c (utf8_scalar c) /\ length (utf8_scalar c) = u8 c.
Proof.
  unfold scalar. rewrite big2, big3, big4. intros [H S]. unfold utf8_scalar, u8.
  rewrite p6, p12, p18, <- !Nat.Div0.div_div, big1. digits c.
  destruct (Nat.ltb_spec c 128); [|destruct (Nat.ltb_spec c 2048);
    [|destruct (Nat.ltb_spec c (1024 * 64))]]; split; try reflexivity;
    unfold rfc3629, cont, low6; rewrite !byte_nat_small by lia; repeat split; lia.
Qed.
Print Assumptions utf8_scalar_rfc.
Lemma utf8_length x : length (utf8 x) = utf8len x.
Proof.
  unfold utf8. induction x as [|c x IH]; [reflexivity|].
  simpl. rewrite length_app, IH. f_equal. unfold utf8_scalar, u8.
  destruct (c <? 128), (c <? 2048), (c <? 65536); reflexivity.
Qed.

(* <_lex as a recursive comparison; a strict linear order. *)
Fixpoint lexb (x y : Bytes) : comparison :=
  match x, y with
  | [], [] => Eq | [], _ :: _ => Lt | _ :: _, [] => Gt
  | a :: x', b :: y' => match byte_nat a ?= byte_nat b with Eq => lexb x' y' | c => c end
  end.
Lemma LexLt_cons a x b y : LexLt (a :: x) (b :: y) <->
  byte_nat a < byte_nat b \/ (a = b /\ LexLt x y).
Proof.
  split.
  - intros [[c [r E]]|[p [c [d [r [r' [E [J L]]]]]]]].
    + injection E as -> ->. right. split; [reflexivity|]. left. now exists c, r.
    + destruct p as [|e p]; injection E as -> ->; injection J as -> ->; [now left|].
      right. split; [reflexivity|]. right. now exists p, c, d, r, r'.
  - intros [L|[-> [[c [r ->]]|[p [c [d [r [r' [-> [-> L]]]]]]]]]].
    + right. now exists [], a, b, x, y.
    + left. now exists c, r.
    + right. now exists (b :: p), c, d, r, r'.
Qed.
Lemma lexb_spec x : forall y, CompareSpec (x = y) (LexLt x y) (LexLt y x) (lexb x y).
Proof.
  induction x as [|a x IH]; intros [|b y]; simpl.
  - now constructor.
  - constructor. left. now exists b, y.
  - constructor. left. now exists a, x.
  - destruct (Nat.compare_spec (byte_nat a) (byte_nat b)) as [E|L|L].
    + apply byte_ext in E. subst b. destruct (IH y); constructor.
      * congruence.
      * apply LexLt_cons. now right.
      * apply LexLt_cons. now right.
    + constructor. apply LexLt_cons. now left.
    + constructor. apply LexLt_cons. now left.
Qed.
Lemma LexLt_nil_r x : ~ LexLt x [].
Proof. intros [[c [r E]]|[p [a [b [r [r' [_ [E _]]]]]]]]; destruct x, p || destruct x; discriminate. Qed.
Lemma LexLt_irrefl x : ~ LexLt x x.
Proof.
  induction x as [|a x IH]; [apply LexLt_nil_r|].
  rewrite LexLt_cons. intros [H|[_ H]]; [lia|tauto].
Qed.
Lemma LexLt_trans x : forall y z, LexLt x y -> LexLt y z -> LexLt x z.
Proof.
  induction x as [|a x IH]; intros [|b y] [|c z] H J;
    try (now apply LexLt_nil_r in H); try (now apply LexLt_nil_r in J).
  - left. now exists c, z.
  - rewrite LexLt_cons in *.
    destruct H as [H|[-> H]], J as [J|[-> J]]; try (left; lia). right. eauto.
Qed.
Definition LexLt_dec x y : {LexLt x y} + {~ LexLt x y}.
Proof.
  destruct (lexb x y) eqn:E; pose proof (lexb_spec x y) as S; rewrite E in S.
  - right. inversion S. subst. apply LexLt_irrefl.
  - left. now inversion S.
  - right. inversion S as [| |H]. intro J. exact (LexLt_irrefl x (LexLt_trans _ _ _ J H)).
Defined.
Print Assumptions LexLt_dec.

(* ================= 3. Readers for every type; no premise on the scheme ================= *)
Local Opaque be Nat.pow.
Definition Rd {A} (F : Format A) : Type :=
  { p : Bytes -> option (A * Bytes) |
    C1r F p /\ forall b v r, p b = Some (v, r) -> Enc F v /\ b = enc F v ++ r }.

Lemma split_app (x r : Bytes) : firstn (length x) (x ++ r) = x /\ skipn (length x) (x ++ r) = r.
Proof.
  split; [rewrite firstn_app, firstn_all, Nat.sub_diag; simpl; apply app_nil_r|].
  now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.
Lemma rd_num k : Rd (mkFormat (be k) (bounded_width (8 * k))).
Proof.
  exists (fun b => if k <=? length b then Some (be_value (firstn k b), skipn k b) else None). split.
  - intros v r H. unfold bounded_width in H. simpl in *. rewrite pow256 in H.
    destruct (Nat.leb_spec k (length (be k v ++ r))) as [_|L].
    + destruct (split_app (be k v) r) as [E J]. rewrite be_length in *.
      now rewrite E, J, be_value_be, Nat.mod_small.
    + rewrite length_app, be_length in L. lia.
  - intros b v r H. destruct (Nat.leb_spec k (length b)) as [L|]; [|discriminate].
    injection H as <- <-. assert (length (firstn k b) = k) as J by (rewrite length_firstn; lia).
    simpl. unfold bounded_width. rewrite pow256. split.
    + rewrite <- J at 2. apply be_value_lt.
    + rewrite <- J at 1. now rewrite be_back, firstn_skipn.
Qed.
Lemma rd_u64 : Rd u64. Proof. exact (rd_num 8). Qed.
Lemma rd_on {A B} (f : A -> B) (g : B -> A) (F : Format B) :
  (forall a, g (f a) = a) -> (forall b, f (g b) = b) -> Rd F -> Rd (on f F).
Proof.
  intros G J [p [C S]].
  exists (fun b => match p b with Some (v, r) => Some (g v, r) | None => None end). split.
  - intros v r H. simpl in *. now rewrite C, G.
  - intros b v r H. destruct (p b) as [[w q]|] eqn:E; [|discriminate].
    injection H as <- <-. simpl. rewrite J. now apply S.
Qed.
Lemma rd_id {tag} F : Rd F -> Rd (on (@id_nat tag) F).
Proof. apply (rd_on id_nat mkId); [now intros []|reflexivity]. Qed.
Lemma rd_sid {tag} : Rd (@sid tag). Proof. apply rd_id, rd_u64. Qed.
Lemma rd_did s {tag} : Rd (@did s tag). Proof. apply rd_id, rd_num. Qed.
Lemma rd_pair {A B} (F : Format A) (G : Format B) : Rd F -> Rd G -> Rd (fPair F G).
Proof.
  intros [p [C S]] [q [D T]].
  exists (fun b => match p b with
    | Some (v, r) => match q r with Some (w, r') => Some ((v, w), r') | None => None end
    | None => None end). split.
  - intros [v w] r [H J]. simpl in *. now rewrite <- app_assoc, C, D.
  - intros b [v w] r H. destruct (p b) as [[v' m]|] eqn:E; [|discriminate].
    destruct (q m) as [[w' m']|] eqn:J; [|discriminate]. injection H as <- <- <-.
    apply S in E as [E ->]. apply T in J as [J ->]. simpl. now rewrite <- app_assoc.
Qed.
Lemma rd_bytes : Rd fBytes.
Proof.
  destruct rd_u64 as [p [C S]].
  exists (fun b => match p b with
    | Some (n, r) => if n <=? length r then Some (firstn n r, skipn n r) else None
    | None => None end). split.
  - intros v r H. simpl in *. rewrite <- app_assoc. rewrite (C (length v)) by exact H.
    destruct (Nat.leb_spec (length v) (length (v ++ r))) as [_|L].
    + now destruct (split_app v r) as [-> ->].
    + rewrite length_app in L. lia.
  - intros b v r H. destruct (p b) as [[n m]|] eqn:E; [|discriminate].
    destruct (Nat.leb_spec n (length m)) as [L|]; [|discriminate]. injection H as <- <-.
    apply S in E as [E ->]. simpl. rewrite length_firstn, Nat.min_l by exact L.
    split; [exact E|]. now rewrite <- app_assoc, firstn_skipn.
Qed.

(* One scalar: a candidate by the first byte, accepted when it is a scalar and
   its bytes are the bytes read. *)
Definition scalar_dec c : {scalar c} + {~ scalar c}.
Proof.
  unfold scalar. destruct (lt_dec c 1114112) as [H|H]; [|right; intros [J _]; exact (H J)].
  destruct (le_dec 55296 c) as [J|J]; [|left; split; [exact H|intros [K _]; exact (J K)]].
  destruct (le_dec c 57343) as [K|K]; [right; intros [_ L]; apply L; now split|].
  left. split; [exact H|]. intros [_ L]. exact (K L).
Defined.
Definition width (a : nat) : nat :=
  if a <? 128 then 1 else if a <? 224 then 2 else if a <? 240 then 3 else 4.
Definition guess (b : Bytes) : nat := match b with
  | [a] => byte_nat a
  | [a; x] => (byte_nat a - 192) * 64 + low6 x
  | [a; x; y] => (byte_nat a - 224) * (64 * 64) + low6 x * 64 + low6 y
  | [a; x; y; z] => (byte_nat a - 240) * (64 * 64 * 64) + low6 x * (64 * 64) + low6 y * 64 + low6 z
  | _ => 0
  end.
Definition rd1 (b : Bytes) : option (nat * Bytes) := match b with
  | [] => None
  | a :: _ => let k := width (byte_nat a) in let h := firstn k b in
      if scalar_dec (guess h) then
        if list_eq_dec byte_eq_dec (utf8_scalar (guess h)) h then Some (guess h, skipn k b) else None
      else None
  end.
Lemma rd1_sound b c r : rd1 b = Some (c, r) -> scalar c /\ b = utf8_scalar c ++ r.
Proof.
  unfold rd1. destruct b as [|a b]; [discriminate|]. cbv zeta.
  destruct scalar_dec as [S|]; [|discriminate]. destruct list_eq_dec as [E|]; [|discriminate].
  intro H. injection H as <- <-. split; [exact S|]. now rewrite E, firstn_skipn.
Qed.
Lemma rd1_complete c r : scalar c -> rd1 (utf8_scalar c ++ r) = Some (c, r).
Proof.
  intro S. destruct (utf8_scalar_rfc c S) as [R _].
  assert (exists a t, utf8_scalar c = a :: t /\ width (byte_nat a) = length (utf8_scalar c)) as [a [t [E W]]].
  { destruct (utf8_scalar c) as [|a [|x [|y [|z [|? ?]]]]]; try contradiction; exists a;
      eexists; (split; [reflexivity|]); unfold rfc3629 in R; unfold width; simpl;
      destruct (Nat.ltb_spec (byte_nat a) 128); try lia;
      destruct (Nat.ltb_spec (byte_nat a) 224); try lia;
      destruct (Nat.ltb_spec (byte_nat a) 240); lia. }
  assert (guess (utf8_scalar c) = c) as G.
  { destruct (utf8_scalar c) as [|? [|? [|? [|? [|? ?]]]]]; try contradiction;
      unfold rfc3629 in R; simpl; lia. }
  unfold rd1. rewrite E at 1. simpl app at 1. cbv beta iota zeta. rewrite W.
  destruct (split_app (utf8_scalar c) r) as [F K]. rewrite F, K, G.
  destruct (scalar_dec c); [|contradiction]. now destruct list_eq_dec.
Qed.
Fixpoint rds (fuel : nat) (b : Bytes) : option Text := match b, fuel with
  | [], _ => Some []
  | _, 0 => None
  | _, S f => match rd1 b with
      | Some (c, r) => match rds f r with Some x => Some (c :: x) | None => None end
      | None => None end
  end.
Lemma rds_sound f : forall b x, rds f b = Some x -> valid x /\ b = utf8 x.
Proof.
  induction f as [|f IH]; intros [|a b] x H;
    [injection H as <-; split; [constructor|reflexivity]|discriminate
    |injection H as <-; split; [constructor|reflexivity]|].
  cbn [rds] in H.
  destruct (rd1 (a :: b)) as [[c r]|] eqn:E; [|discriminate].
  destruct (rds f r) as [y|] eqn:J; [|discriminate]. injection H as <-.
  apply rd1_sound in E as [E ->]. apply IH in J as [J ->]. split; [now constructor|reflexivity].
Qed.
Lemma rds_complete x : forall f, valid x -> length x <= f -> rds f (utf8 x) = Some x.
Proof.
  induction x as [|c x IH]; intros f V L; [now destruct f|].
  inversion V as [|? ? S V']; subst. destruct f as [|f]; [simpl in L; lia|].
  change (utf8 (c :: x)) with (utf8_scalar c ++ utf8 x).
  assert (exists a t, utf8_scalar c = a :: t) as [a [t E]].
  { destruct (utf8_scalar_rfc c S) as [R _]. destruct (utf8_scalar c); [contradiction|eauto]. }
  pose proof (rd1_complete c (utf8 x) S) as C. rewrite E in *. simpl app in *.
  cbn [rds]. rewrite C, IH; [reflexivity|exact V'|simpl in L; lia].
Qed.
Lemma short x : length x <= utf8len x.
Proof.
  induction x as [|c x IH]; [simpl; lia|]. simpl.
  assert (1 <= u8 c) by (unfold u8; destruct (c <? 128), (c <? 2048), (c <? 65536); lia). lia.
Qed.
Lemma rd_text : Rd fText.
Proof.
  destruct rd_bytes as [p [C S]].
  exists (fun b => match p b with
    | Some (h, r) => match rds (length h) h with Some x => Some (x, r) | None => None end
    | None => None end). split.
  - intros v r [V H]. simpl. replace (be 8 (utf8len v) ++ utf8 v) with (enc fBytes (utf8 v))
      by (simpl; now rewrite utf8_length).
    rewrite C by (simpl; now rewrite utf8_length).
    rewrite rds_complete; [reflexivity|exact V|rewrite utf8_length; apply short].
  - intros b v r H. destruct (p b) as [[h m]|] eqn:E; [|discriminate].
    destruct (rds (length h) h) as [x|] eqn:J; [|discriminate]. injection H as <- <-.
    apply S in E as [E ->]. apply rds_sound in J as [J ->]. simpl in *.
    rewrite utf8_length in *. now repeat split.
Qed.

Fixpoint rdn {A} (p : Bytes -> option (A * Bytes)) (n : nat) (b : Bytes) :=
  match n with
  | 0 => Some ([], b)
  | S n => match p b with
      | Some (v, r) => match rdn p n r with Some (l, r') => Some (v :: l, r') | None => None end
      | None => None end
  end.
Lemma rd_list {A} (F : Format A) : Rd F -> Rd (fList F).
Proof.
  intros [q [D T]]. destruct rd_u64 as [p [C S]].
  exists (fun b => match p b with Some (n, r) => rdn q n r | None => None end). split.
  - intros l r [H J]. simpl in *. rewrite <- app_assoc, (C (length l)) by exact H. clear H.
    induction J as [|v l V J IH]; [reflexivity|]. simpl. now rewrite <- app_assoc, D, IH.
  - intros b l r H. destruct (p b) as [[n m]|] eqn:E; [|discriminate].
    apply S in E as [E ->]. simpl.
    assert (length l = n /\ Forall (Enc F) l /\ m = concat (map (enc F) l) ++ r) as [<- [K ->]].
    { clear E. revert m l H. induction n as [|n IH]; intros m l H; simpl in H.
      - injection H as <- <-. now repeat split.
      - destruct (q m) as [[v m']|] eqn:E; [|discriminate].
        destruct (rdn q n m') as [[l' r']|] eqn:J; [|discriminate]. injection H as <- <-.
        apply T in E as [E ->]. apply IH in J as [<- [J ->]]. simpl.
        rewrite <- app_assoc. split; [reflexivity|]. split; [now constructor|reflexivity]. }
    split; [now split|]. now rewrite <- app_assoc.
Qed.
Lemma sorted_dec {A} (lt : A -> A -> Prop) (D : forall x y, {lt x y} + {~ lt x y}) l :
  {StrictlySorted lt l} + {~ StrictlySorted lt l}.
Proof.
  induction l as [|x [|y l] IH]; [left; exact I|left; exact I|].
  destruct (D x y) as [H|H], IH as [J|J]; [left; split; assumption| | |];
    right; intros [? ?]; tauto.
Defined.
Lemma rd_set {A} (lt : A -> A -> Prop) (D : forall x y, {lt x y} + {~ lt x y}) (F : Format A) :
  Rd F -> Rd (fSet lt F).
Proof.
  intro R. destruct (rd_list F R) as [p [C S]].
  exists (fun b => match p b with
    | Some (l, r) => if sorted_dec lt D l then Some (l, r) else None | None => None end). split.
  - intros l r [H J]. change (enc (fSet lt F) l) with (enc (fList F) l). rewrite C by exact H.
    now destruct (sorted_dec lt D l).
  - intros b l r H. destruct (p b) as [[l' r']|] eqn:E; [|discriminate].
    destruct (sorted_dec lt D l') as [J|]; [|discriminate]. injection H as <- <-.
    apply S in E as [E ->]. now repeat split; try apply E.
Qed.

(* A sum from a reader of the arguments for every number. *)
Lemma rd_sum {A} (row : A -> Con) (rd : nat -> Bytes -> option (A * Bytes)) :
  (forall v, match row v with con n F args =>
     n < 256 /\ (Enc F args -> forall r, rd n (enc F args ++ r) = Some (v, r)) end) ->
  (forall n b v r, rd n b = Some (v, r) ->
     match row v with con m F args => m = n /\ Enc F args /\ b = enc F args ++ r end) ->
  Rd (fSum row).
Proof.
  intros C S.
  exists (fun b => match b with [] => None | x :: b => rd (byte_nat x) b end). split.
  - intros v r H. specialize (C v). simpl in *. destruct (row v) as [n B F args].
    destruct C as [L C]. simpl. rewrite byte_nat_small by exact L. now apply C.
  - intros [|x b] v r H; [discriminate|]. apply S in H. simpl.
    destruct (row v) as [n B F args]. destruct H as [-> [H ->]]. split; [exact H|].
    now rewrite byte_back.
Qed.
Lemma rd_enum {A} (num : A -> nat) (all : list A) :
  (forall v, num v < 256 /\ nth_error all (num v) = Some v) ->
  (forall n v, nth_error all n = Some v -> num v = n) -> Rd (fSum (fun v => con0 (num v))).
Proof.
  intros H J. apply (rd_sum _ (fun n b => match nth_error all n with
    | Some v => Some (v, b) | None => None end)).
  - intro v. simpl. destruct (H v) as [L E]. split; [exact L|]. intros _ r. now rewrite E.
  - intros n b v r E. destruct (nth_error all n) as [w|] eqn:K; [|discriminate].
    injection E as <- <-. simpl. now rewrite (J n w K).
Qed.
Ltac enum l := apply (rd_enum _ l);
  [intros []; (split; [simpl; lia|reflexivity])
  |intros n v; do 27 (destruct n as [|n]; [simpl; intros; first [discriminate|destruct v; first [reflexivity|discriminate]]|]); simpl;
   intros; destruct n; discriminate].
Lemma rd_bool : Rd fBool. Proof. enum [false; true]. Qed.
Lemma rd_status : Rd fAnchorStatus. Proof. enum [verified; candidate; unavailable]. Qed.
Lemma rd_effect : Rd fEffect. Proof. enum [AllowRule; DenyRule]. Qed.
Lemma rd_op : Rd fOp.
Proof.
  enum [citation; translation; derived_display; external_model; ocr; acquisition; storage;
    index; discovery; remote_view; export; log; debug; cache; offline; redistribution].
Qed.
Lemma rd_tst : Rd fTSt. Proof. enum [Unreviewed]. Qed.
Lemma rd_reason : Rd fReason.
Proof.
  enum [malformed_unit; invalid_snapshot; invalid_policy; stale_policy; invalid_context;
    invalid_unit; missing_entry; evidence_revoked; bad_span; unverified_boundary;
    context_mismatch; permission_denied; permission_unknown; permission_revoked;
    unverified_page; unsupported_type; missing_basis; missing_payload; missing_record;
    ambiguous_payload; ambiguous_record; malformed_payload; malformed_response;
    bad_segmentation; record_mismatch; invalid_record].
Qed.
Lemma rd_empty : Rd fEmpty.
Proof. exists (fun _ => None). split; [intros []|discriminate]. Qed.
(* Constructors with arguments: numbers 0, 1, 2. *)
Definition ret {A B} (g : A -> B) (x : option (A * Bytes)) : option (B * Bytes) :=
  match x with Some (v, r) => Some (g v, r) | None => None end.
Ltac sound := intros n b v r H; destruct n as [|[|[|n]]]; try discriminate; simpl in H;
  try (injection H as <- <-; now repeat split);
  match goal with S : forall b v r, ?p b = Some (v, r) -> _ |- _ =>
    destruct (p b) as [[w m]|] eqn:E; [|discriminate]; injection H as <- <-;
    apply S in E as [E ->] end;
  repeat match goal with x : _ * _ |- _ => destruct x end;
  (split; [reflexivity|]); (split; [assumption|reflexivity]).
Ltac complete := intros []; (split; [lia|]); intros H r;
  try reflexivity; match goal with C : C1r _ _ |- _ => now rewrite C end.
Lemma rd_option {A} (F : Format A) : Rd F -> Rd (fOption F).
Proof.
  intros [p [C S]]. apply (rd_sum _ (fun n b => match n with
    | 0 => Some (None, b) | 1 => ret Some (p b) | _ => None end)); [complete|sound].
Qed.
Lemma rd_pat {A} (F : Format A) : Rd F -> Rd (fPat F).
Proof.
  intro R. destruct (rd_list F R) as [p [C S]]. apply (rd_sum _ (fun n b => match n with
    | 0 => Some (Any, b) | 1 => ret OneOf (p b) | _ => None end)); [complete|sound].
Qed.

(* The rows of the registry: tuple and record are inverse to each other. *)
Ltac back := let x := fresh in intro x;
  repeat match goal with p : _ * _ |- _ => destruct p end; reflexivity.
Ltac row g := unfold fRow; apply (rd_on _ g); [intros []; reflexivity|back|].
Ltac fields := lazymatch goal with
  | |- Rd (kinds (follow ?x ?r)) => change (Rd (fPair (kinds x) (kinds r))); apply rd_pair; fields
  | |- Rd (kinds (field ?p ?F)) => change (Rd F); fields
  | |- Rd (fPair _ _) => apply rd_pair; fields
  | |- Rd (fList _) => apply rd_list; fields
  | |- Rd (fOption _) => apply rd_option; fields
  | |- Rd (fPat _) => apply rd_pat; fields
  | |- Rd u64 => exact rd_u64
  | |- Rd sid => exact rd_sid
  | |- Rd (did _) => apply rd_did
  | |- Rd fText => exact rd_text
  | |- Rd fBytes => exact rd_bytes
  | |- _ => idtac end.
Lemma rd_entry_rest s : Rd (kinds (entry_rest s)). Proof. unfold entry_rest. fields. Qed.
Lemma rd_entry s : Rd (fEntry s).
Proof.
  unfold fEntry. row (fun '(i, (r, (l, (o, (b, (t, (c1, (c2, (a, g))))))))) => mkEntry i r l o b t c1 c2 a g).
  fields. apply rd_entry_rest.
Qed.
Lemma rd_basis s : Rd (fBasis s).
Proof. unfold fBasis. row (fun '(m, (r, p)) => mkBasis m r p). fields. Qed.
Lemma rd_anchor_rest s : Rd (kinds (anchor_rest s)).
Proof. unfold anchor_rest. fields. - apply rd_status. - apply rd_basis. Qed.
Lemma rd_anchor s : Rd (fAnchor s).
Proof.
  unfold fAnchor. row (fun '(i, (r, (o, (n, (f, (p, (l, (st, b)))))))) => mkAnchor i r o n f p l st b).
  fields. apply rd_anchor_rest.
Qed.
Definition by_enc_dec {A} (F : Format A) x y : {by_enc F x y} + {~ by_enc F x y} :=
  LexLt_dec (enc F x) (enc F y).
Lemma rd_manifest s : Rd (fManifest s).
Proof.
  unfold fManifest. row (fun '(x, (e, a)) => mkManifest x e a). fields;
    (apply rd_set; [apply by_enc_dec|]); [apply rd_entry|apply rd_anchor].
Qed.
Lemma rd_rule s : Rd (fRule s).
Proof.
  unfold fRule. row (fun '(i, (e, (x, (o, (t, (p, (op, (v, (b, (f, u)))))))))) => mkRule i e x o t p op v b f u).
  fields. - apply rd_effect. - apply rd_op.
Qed.
Lemma rd_auth s : Rd (fAuthEntry s).
Proof. unfold fAuthEntry. row (fun '(r, (k, (p, (l, (f, (u, v)))))) => mkAuthEntry r k p l f u v). fields. Qed.
Lemma rd_policy_rest s : Rd (kinds (policy_rest s)).
Proof. unfold policy_rest. fields. - apply rd_rule. - apply rd_auth. Qed.
Lemma rd_policy s : Rd (fPolicy s).
Proof.
  unfold fPolicy. row (fun '(i, (x, (d, (r, (b, (o, (e, (a, u)))))))) => mkPolicy i x d r b o e a u).
  fields. apply rd_policy_rest.
Qed.
Lemma rd_context s : Rd (fContext s).
Proof. unfold fContext. row (fun '(x, (t, (p, (l, r)))) => mkContext x t p l r). fields. Qed.
Lemma rd_pay : Rd fPay. Proof. unfold fPay. fields. Qed.
Lemma rd_raw : Rd fRawUnit.
Proof. unfold fRawUnit. row (fun '(x, p) => mkRawUnit x p). fields. apply rd_pay. Qed.
Lemma rd_preq s : Rd (fPageRequest s).
Proof. unfold fPageRequest. row (fun '(f, b) => mkPageRequest f b). fields. apply rd_bool. Qed.
Lemma rd_sqbody s : Rd (fSQBody s). Proof. unfold fSQBody. fields. apply rd_preq. Qed.

(* The items for EVERY scheme. The body of a known kind is read by its own
   fields and the recorded length is compared with the number of bytes read
   modulo 2^64, so nothing here needs 2ℓ + 18 < 2^64. *)
Lemma be_mod n m : be 8 n = be 8 m <-> n mod 256 ^ 8 = m mod 256 ^ 8.
Proof.
  split; intro H.
  - apply (f_equal be_value) in H. now rewrite !be_value_be in H.
  - assert (forall x, be 8 x = be 8 (be_value (be 8 x))) as E
      by (intro x; pose proof (be_back (be 8 x)) as B; now rewrite be_length in B).
    now rewrite (E n), (E m), !be_value_be, H.
Qed.
Definition u8bytes (b : Bytes) : option (Bytes * Bytes) :=
  if 8 <=? length b then Some (firstn 8 b, skipn 8 b) else None.
Definition known {A} (p : Bytes -> option (A * Bytes)) (F : Format A) (b : Bytes) :=
  match u8bytes b with
  | Some (l, b) => match p b with
      | Some (v, r) => if list_eq_dec byte_eq_dec (be 8 (length (enc F v))) l then Some (v, r) else None
      | None => None end
  | None => None end.
Lemma known_ok {A} (F : Format A) p : C1r F p ->
  (forall b v r, p b = Some (v, r) -> Enc F v /\ b = enc F v ++ r) ->
  (forall v r, Enc F v -> known p F (enc fBytes (enc F v) ++ r) = Some (v, r)) /\
  (forall b v r, known p F b = Some (v, r) -> Enc F v /\ b = enc fBytes (enc F v) ++ r).
Proof.
  intros C S. split.
  - intros v r H. unfold known, u8bytes.
    change (enc fBytes (enc F v)) with (be 8 (length (enc F v)) ++ enc F v). rewrite <- app_assoc.
    destruct (split_app (be 8 (length (enc F v))) (enc F v ++ r)) as [E J].
    rewrite be_length in *.
    destruct (Nat.leb_spec 8 (length (be 8 (length (enc F v)) ++ enc F v ++ r))) as [_|L];
      [|rewrite length_app, be_length in L; lia].
    rewrite E, J, C by exact H. now destruct list_eq_dec.
  - intros b v r. unfold known, u8bytes. destruct (Nat.leb_spec 8 (length b)); [|discriminate].
    destruct (p (skipn 8 b)) as [[w m]|] eqn:E; [|discriminate].
    destruct list_eq_dec as [J|]; [|discriminate]. intro K. injection K as -> ->.
    apply S in E as [E K]. split; [exact E|].
    change (enc fBytes (enc F v)) with (be 8 (length (enc F v)) ++ enc F v).
    rewrite J, <- app_assoc, <- K. symmetry. apply firstn_skipn.
Qed.
Lemma rd_item s : Rd (fSItem s).
Proof.
  destruct rd_u64 as [pn [Cn Sn]], (@rd_sid PropTag) as [pp [Cp Sp]], rd_bytes as [pb [Cb Sb]].
  destruct (rd_sqbody s) as [q [Cq Sq]]. destruct (known_ok _ q Cq Sq) as [Cq' Sq'].
  destruct (known_ok (@sid PropTag) pp Cp Sp) as [Ct St].
  exists (fun b => match pn b with None => None | Some (g, b) =>
    match pp b with None => None | Some (i, b) => match g with
      | 0 => match known q (fSQBody s) b with
             | Some ((ev, (off, (len, pr))), r) => Some (SQ i ev off len pr, r) | None => None end
      | 1 => match known pp sid b with Some (qr, r) => Some (ST i qr, r) | None => None end
      | g => match pb b with Some (x, r) => Some (SX i g x, r) | None => None end end end end).
  assert (forall k, k <= 1 -> Enc u64 k) as Z.
  { intros k L. simpl. apply bounded_256. pose proof (Nat.pow_gt_lin_r 256 8 ltac:(lia)). lia. }
  split.
  - intros v r H. destruct v as [i ev off len pr|i qr|i g x]; cbn [enc Enc fSItem] in *.
    + destruct H as [Hi H]. change (enc fFrame (tag_SQ, (i, enc (fSQBody s) (ev, (off, (len, pr))))))
        with (enc u64 0 ++ enc sid i ++ enc fBytes (enc (fSQBody s) (ev, (off, (len, pr))))).
      rewrite <- !app_assoc, Cn, Cp by auto.
      specialize (Cq' _ r H). cbn [enc] in Cq'. now rewrite Cq'.
    + destruct H as [Hi H]. change (enc fFrame (tag_ST, (i, enc fSTBody qr)))
        with (enc u64 1 ++ enc sid i ++ enc fBytes (enc sid qr)).
      rewrite <- !app_assoc, Cn, Cp by auto.
      specialize (Ct _ r H). cbn [enc] in Ct. now rewrite Ct.
    + destruct H as [Hi [Hg [Hk H]]].
      change (enc fFrame (g, (i, x))) with (enc u64 g ++ enc sid i ++ enc fBytes x).
      rewrite <- !app_assoc, Cn, Cp by auto.
      destruct g as [|[|g]]; [exfalso; apply Hk; simpl; tauto..|]. now rewrite Cb.
  - intros b v r. destruct (pn b) as [[g m]|] eqn:E; [|discriminate]. apply Sn in E as [Hg ->].
    destruct (pp m) as [[i m']|] eqn:E; [|discriminate]. apply Sp in E as [Hi ->].
    destruct g as [|[|g]].
    + destruct (known q (fSQBody s) m') as [[[ev [off [len pr]]] r']|] eqn:E; [|discriminate].
      apply Sq' in E as [E ->]. intro J. injection J as <- <-. split; [now split|].
      cbn [enc fSItem]. change (enc fFrame (tag_SQ, (i, enc (fSQBody s) (ev, (off, (len, pr))))))
        with (enc u64 0 ++ enc sid i ++ enc fBytes (enc (fSQBody s) (ev, (off, (len, pr))))).
      now rewrite <- !app_assoc.
    + destruct (known pp sid m') as [[qr r']|] eqn:E; [|discriminate].
      apply St in E as [E ->]. intro J. injection J as <- <-. split; [now split|].
      cbn [enc fSItem]. change (enc fFrame (tag_ST, (i, enc fSTBody qr)))
        with (enc u64 1 ++ enc sid i ++ enc fBytes (enc sid qr)). now rewrite <- !app_assoc.
    + destruct (pb m') as [[x r']|] eqn:E; [|discriminate].
      apply Sb in E as [E ->]. intro J. injection J as <- <-. split.
      * repeat split; auto. intros [K|[K|[]]]; discriminate.
      * cbn [enc fSItem]. change (enc fFrame (S (S g), (i, x)))
          with (enc u64 (S (S g)) ++ enc sid i ++ enc fBytes x). now rewrite <- !app_assoc.
Qed.
Lemma rd_sk s : Rd (fSk s).
Proof. unfold fSk. row (fun '(u, l) => mkSk u l). fields. apply rd_item. Qed.
Lemma rd_tp s : Rd (fTP s).
Proof. unfold fTP. row (fun '(p, l) => mkTP p l). fields. Qed.
Lemma rd_record_rest s : Rd (kinds (record_rest s)).
Proof. unfold record_rest. fields. apply rd_op. Qed.
Lemma rd_record s : Rd (fRecord s).
Proof.
  unfold fRecord. row (fun '(i, (o, (x, (b, (t, (p, (a, (n, (l, (g, (v, (m, (q, (y, (u, d))))))))))))))) =>
    mkPepRecord i o x b t p a n l g v m q y u d). fields. apply rd_record_rest.
Qed.
Lemma rd_seg : Rd fSeg.
Proof. unfold fSeg. row (fun '(o, (n, t)) => mkSeg o n t). fields. Qed.
Lemma anchor_lt_dec x y : {AnchorLt x y} + {~ AnchorLt x y}.
Proof. apply lt_dec. Defined.
Ltac fin E := split; [reflexivity|]; split; [exact E|reflexivity].
Lemma rd_pagest s : Rd (fPageSt s).
Proof.
  assert (Rd (@did s FacTag ** fList (@sid PageTag) ** fSet AnchorLt (did s))%format) as [p [C S]].
  { fields. apply rd_set; [exact anchor_lt_dec|apply rd_did]. }
  destruct (@rd_did s FacTag) as [q [D T]].
  apply (rd_sum _ (fun n b => match n with
    | 0 => Some (NoClaim, b) | 1 => ret (fun '(f, (l, a)) => Verified f l a) (p b)
    | 2 => ret TextOnly (q b) | _ => None end)).
  - intros [|f l a|f]; (split; [lia|]); intros H r; [reflexivity|now rewrite C|now rewrite D].
  - intros [|[|[|n]]] b v r H; try discriminate; simpl in H.
    + now injection H as <- <-.
    + destruct (p b) as [[[f [l a]] m]|] eqn:E; [|discriminate]. injection H as <- <-.
      apply S in E as [E ->]. fin E.
    + destruct (q b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-.
      apply T in E as [E ->]. fin E.
Qed.
Lemma rd_quote s : Rd (fQuoteOut s).
Proof.
  unfold fQuoteOut. row (fun '(p, (x, (e, (o, (n, (r, (b, (g, (a, (k, (d, (st, v)))))))))))) =>
    mkQuote p x e o n r b g a k d st v). fields. apply rd_pagest.
Qed.
Lemma rd_trans s : Rd (fTransOut s).
Proof.
  unfold fTransOut. row (fun '(p, (q, (r, (a, (n, (l, (g, (st, (i, (v, (m, (d, u)))))))))))) =>
    mkTrans p q r a n l g st i v m d u). fields. - apply rd_seg. - apply rd_tst.
Qed.
Lemma rd_kind : Rd fKind.
Proof.
  destruct (@rd_sid PropTag) as [p [C S]], rd_u64 as [q [D T]].
  apply (rd_sum _ (fun n b => match n with
    | 0 => Some (KQ, b) | 1 => ret KT (p b) | 2 => ret KX (q b) | _ => None end)).
  - intros [|x|x]; (split; [lia|]); intros H r; [reflexivity|now rewrite C|now rewrite D].
  - intros [|[|[|n]]] b v r H; try discriminate; simpl in H.
    + now injection H as <- <-.
    + destruct (p b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply S in E as [E ->]. fin E.
    + destruct (q b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply T in E as [E ->]. fin E.
Qed.
Lemma rd_decision s : Rd (fDecision s).
Proof.
  destruct (rd_quote s) as [p [C S]], (rd_trans s) as [q [D T]], rd_reason as [o [G U]].
  apply (rd_sum _ (fun n b => match n with
    | 0 => ret DQ (p b) | 1 => ret DT (q b) | 2 => ret DW (o b) | _ => None end)).
  - intros [x|x|x]; (split; [lia|]); intros H r; [now rewrite C|now rewrite D|now rewrite G].
  - intros [|[|[|n]]] b v r H; try discriminate; simpl in H.
    + destruct (p b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply S in E as [E ->]. fin E.
    + destruct (q b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply T in E as [E ->]. fin E.
    + destruct (o b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply U in E as [E ->]. fin E.
Qed.
Lemma rd_out_item s : Rd (fItem s).
Proof. unfold fItem. row (fun '(p, (k, d)) => mkItem p k d). fields. - apply rd_kind. - apply rd_decision. Qed.
Lemma rd_header s : Rd (fHeader s).
Proof. unfold fHeader. row (fun '(u, (k, (p, (c, t)))) => mkHeader u k p c t). fields. apply rd_context. Qed.
Lemma rd_unit s : Rd (fUnit s).
Proof.
  assert (Rd (fHeader s ** fList (fItem s))%format) as [p [C S]]
    by (fields; [apply rd_header|apply rd_out_item]).
  destruct rd_reason as [q [D T]].
  apply (rd_sum _ (fun n b => match n with
    | 0 => ret (fun '(h, l) => UnitOk h l) (p b) | 1 => ret UnitW (q b) | _ => None end)).
  - intros [h l|w]; (split; [lia|]); intros H r; [now rewrite C|now rewrite D].
  - intros [|[|n]] b v r H; try discriminate; simpl in H.
    + destruct (p b) as [[[h l] m]|] eqn:E; [|discriminate]. injection H as <- <-. apply S in E as [E ->]. fin E.
    + destruct (q b) as [[f m]|] eqn:E; [|discriminate]. injection H as <- <-. apply T in E as [E ->]. fin E.
Qed.
Definition rd_label s m : Rd (label_fmt s m).
Proof.
  destruct m; cbn [label_fmt]; fields.
  - apply rd_entry_rest. - apply rd_anchor_rest. - apply rd_manifest. - apply rd_policy_rest.
  - apply rd_record_rest. - apply rd_pay. - apply rd_quote. - apply rd_trans. - apply rd_unit.
  - apply rd_record. - apply rd_policy. - apply rd_empty.
Qed.
Definition rd_all s t : Rd (fmt s t).
Proof.
  destruct t; cbn [fmt].
  - apply rd_entry. - apply rd_basis. - apply rd_anchor. - apply rd_manifest. - apply rd_rule.
  - apply rd_auth. - apply rd_policy. - apply rd_context. - apply rd_raw. - apply rd_preq.
  - apply rd_sk. - apply rd_tp. - apply rd_record. - apply rd_seg. - apply rd_quote.
  - apply rd_trans. - apply rd_out_item. - apply rd_header. - apply rd_bool. - apply rd_status.
  - apply rd_effect. - apply rd_op. - apply rd_pagest. - apply rd_tst. - apply rd_kind.
  - apply rd_decision. - apply rd_unit. - apply rd_reason. - apply rd_item. - apply rd_label.
Qed.

(* ================= 4. The laws and the premises they need ================= *)
Section Reader.
Context {A : Type} {F : Format A} (R : Rd F).
Definition rd_prs : Bytes -> option (A * Bytes) := proj1_sig R.
Definition rd_dec (b : Bytes) : option A := match rd_prs b with Some (v, []) => Some v | _ => None end.
Lemma rd_C1r : C1r F rd_prs. Proof. exact (proj1 (proj2_sig R)). Qed.
Lemma rd_C1 : C1 F rd_dec.
Proof.
  intros v H. unfold rd_dec. replace (enc F v) with (enc F v ++ []) by apply app_nil_r.
  now rewrite rd_C1r.
Qed.
Lemma rd_C2 : C2 F rd_dec.
Proof.
  intros b v H. unfold rd_dec in H. destruct (rd_prs b) as [[w [|]]|] eqn:E; try discriminate.
  injection H as <-. apply (proj2 (proj2_sig R)) in E as [E ->]. now rewrite app_nil_r.
Qed.
Lemma rd_C3 : C3 F.
Proof.
  intros v w r r' H J E. pose proof (rd_C1r v r H) as K. rewrite E, (rd_C1r w r' J) in K.
  now injection K as <- <-.
Qed.
Lemma rd_lawful : Lawful F.
Proof. split; [|exact rd_C3]. exists rd_dec. split; [exact rd_C1|exact rd_C2]. Qed.
End Reader.

(* 4.1. C1, C1r, C2 and C3 hold for every type and EVERY scheme: the premise
   Fits is used by none of them, also at 2ℓ + 18 >= 2^64. *)
Theorem laws_without_fits : forall s, exists dec prs, (forall t, C1 (fmt s t) (dec t)) /\
  (forall t, C2 (fmt s t) (dec t)) /\ (forall t, C1r (fmt s t) (prs t)) /\ forall t, C3 (fmt s t).
Proof.
  intro s. exists (fun t => rd_dec (rd_all s t)), (fun t => rd_prs (rd_all s t)).
  split; [|split; [|split]]; intro t;
    [apply rd_C1|apply rd_C2|apply rd_C1r|exact (rd_C3 (rd_all s t))].
Qed.
Corollary laws_of_the_module : forall s, exists dec prs,
  C1_codec s dec /\ C2_codec s dec /\ C1r_codec s prs /\ C3_codec s.
Proof.
  intro s. destruct (laws_without_fits s) as [dec [prs [H [J [K L]]]]].
  exists dec, prs. split; [intros t _; apply H|]. split; [exact J|].
  split; [intros t _; apply K|intros t _; apply L].
Qed.
Print Assumptions laws_without_fits.
Print Assumptions laws_of_the_module.

(* What 2ℓ + 18 < 2^64 is for: the frame of an item is itself encodable, so
   the recorded length is the length of the body. Without it this fails. *)
Definition frame s (v : SItem) : nat * (PropId * Bytes) := match v with
  | SQ i ev off len pr => (0, (i, enc (@did s EvTag) ev ++ enc u64 off ++ enc u64 len ++ enc (fOption (fPageRequest s)) pr))
  | ST i qr => (1, (i, enc (@sid PropTag) qr))
  | SX i g x => (g, (i, x)) end.
Lemma item_is_frame s v : enc (fSItem s) v = enc fFrame (frame s v).
Proof. now destruct v. Qed.
Lemma body_length s ev off len pr :
  length (enc (@did s EvTag) ev ++ enc u64 off ++ enc u64 len ++ enc (fOption (fPageRequest s)) pr) =
  match pr with None => hash_bytes s + 17 | Some _ => 2 * hash_bytes s + 18 end.
Proof.
  rewrite !length_app. simpl. rewrite !be_length. destruct pr as [[f b]|]; simpl.
  - rewrite length_app, be_length. simpl. lia.
  - lia.
Qed.
Lemma small_pow k : k < 256 -> k < 256 ^ 8.
Proof.
  intro H. eapply Nat.lt_le_trans; [exact H|]. rewrite <- (Nat.pow_1_r 256) at 1.
  apply Nat.pow_le_mono_r; lia.
Qed.
Theorem frame_encodable s : FrameFits s -> forall v, Enc (fSItem s) v -> Enc fFrame (frame s v).
Proof.
  unfold FrameFits. rewrite bounded_256. intros L [i ev off len pr|i qr|i g x] H.
  - destruct H as [Hi _]. split; [apply bounded_256, small_pow; simpl; lia|]. split; [exact Hi|].
    change (bounded (length (enc (@did s EvTag) ev ++ enc u64 off ++ enc u64 len ++
      enc (fOption (fPageRequest s)) pr))).
    rewrite bounded_256, body_length. destruct pr; lia.
  - destruct H as [Hi _]. split; [apply bounded_256, small_pow; simpl; lia|]. split; [exact Hi|].
    change (bounded (length (be 8 (id_nat qr)))). rewrite bounded_256, be_length. apply small_pow. lia.
  - destruct H as [Hi [Hg [_ H]]]. split; [exact Hg|]. split; [exact Hi|exact H].
Qed.
Theorem frame_needs_fits : exists s v, 2 * hash_bytes s + 18 = 256 ^ 8 /\ Enc (fSItem s) v /\
  ~ Enc fFrame (frame s v) /\
  enc (fSItem s) v = be 8 0 ++ be 8 1 ++ be 8 0 ++ snd (snd (frame s v)).
Proof.
  assert (exists h, 2 * h + 18 = 256 ^ 8) as [h E].
  { exists (128 * 256 ^ 7 - 9). pose proof (pow256_pos 7).
    replace (256 ^ 8) with (256 * 256 ^ 7) by (symmetry; exact (Nat.pow_succ_r' 256 7)).
    generalize dependent (256 ^ 7). intros. lia. }
  assert (forall k, k < 256 -> bounded k) as Z by (intros; now apply bounded_256, small_pow).
  exists (mkScheme h), (SQ (mkId 1) (mkId 0) 0 1 (Some (mkPageRequest (mkId 0) true))).
  assert (0 < 2 ^ (8 * h)) as P by (rewrite pow256; apply pow256_pos).
  split; [exact E|]. split; [|split].
  - split; [apply Z; simpl; lia|]. split; [exact P|]. split; [apply Z; simpl; lia|].
    split; [apply Z; simpl; lia|]. split; [exact P|exact I].
  - intros [_ [_ H]]. revert H. cbn [frame snd].
    change (Enc fBytes ?x) with (bounded (length x)). rewrite bounded_256, body_length.
    simpl hash_bytes. lia.
  - rewrite item_is_frame. unfold fFrame. cbn [enc fPair fst snd frame].
    change (enc fBytes ?x) with (be 8 (length x) ++ x). rewrite body_length. simpl hash_bytes.
    rewrite E. replace (be 8 (256 ^ 8)) with (be 8 0); [reflexivity|].
    apply be_mod. now rewrite Nat.Div0.mod_same, Nat.Div0.mod_0_l.
Qed.
Print Assumptions frame_encodable.
Print Assumptions frame_needs_fits.

(* 4.2. obj(m,·): C1 and C2 hold for every n; NumberOk is not used. *)
Lemma rd_prefix {A} (F : Format A) (p : Bytes) :
  Rd F -> Rd (mkFormat (fun v => p ++ enc F v) (Enc F)).
Proof.
  intros [q [C S]]. exists (fun b => if list_eq_dec byte_eq_dec (firstn (length p) b) p
    then q (skipn (length p) b) else None). split.
  - intros v r H. simpl. rewrite <- app_assoc. destruct (split_app p (enc F v ++ r)) as [-> ->].
    destruct list_eq_dec; [now apply C|contradiction].
  - intros b v r. destruct list_eq_dec as [E|]; [|discriminate]. intro H.
    apply S in H as [H J]. split; [exact H|]. simpl.
    rewrite <- app_assoc, <- J.
    transitivity (firstn (length p) b ++ skipn (length p) b);
      [symmetry; apply firstn_skipn|now rewrite E].
Qed.
Theorem obj_without_NumberOk : forall s n, exists dec, forall m,
  C1 (fObj n (label_ds m) (label_fmt s m)) (dec m) /\ C2 (fObj n (label_ds m) (label_fmt s m)) (dec m).
Proof.
  intros s n.
  assert (forall m, Rd (fObj n (label_ds m) (label_fmt s m))) as R.
  { intro m. pose proof (rd_prefix _ (enc fBytes (ascii_bytes (label_ds m)) ++ enc u64 n)
      (rd_label s m)) as [p [C S]]. exists p. split.
    - intros v r H. specialize (C v r H). simpl in *. now rewrite <- !app_assoc in *.
    - intros b v r H. apply S in H as [H ->]. split; [exact H|]. simpl. now rewrite <- !app_assoc. }
  exists (fun m => rd_dec (R m)). intro m. split; [apply rd_C1|apply rd_C2].
Qed.
Corollary Obj_codec_holds : forall s n, exists dec, Obj_codec s n dec.
Proof.
  intros s n. destruct (obj_without_NumberOk s n) as [dec H]. exists dec. intro m.
  destruct (H m) as [H1 H2]. now split.
Qed.
(* What n < 2^64 is for: refusing the bytes of another scheme number. A foreign
   label is refused by C2 alone, for any value under it. *)
Lemma ascii_bytes_inj x y : ascii_bytes x = ascii_bytes y -> x = y.
Proof.
  unfold ascii_bytes. intro H. rewrite <- (string_of_list_ascii_of_string x),
    <- (string_of_list_ascii_of_string y). f_equal.
  revert H. generalize (list_ascii_of_string x) (list_ascii_of_string y).
  induction l as [|a l IH]; intros [|b l'] H; try discriminate; [reflexivity|].
  injection H as H J. f_equal; [|now apply IH].
  apply (f_equal byte_nat) in H. rewrite !byte_nat_small in H by apply nat_ascii_bounded.
  now rewrite <- (ascii_nat_embedding a), <- (ascii_nat_embedding b), H.
Qed.
Lemma label_short m : Enc fBytes (ascii_bytes (label_ds m)).
Proof. simpl. apply bounded_256, small_pow. destruct m; vm_compute; lia. Qed.
Lemma label_inj m m' : label_ds m = label_ds m' -> m = m'.
Proof. destruct m, m'; first [reflexivity|discriminate]. Qed.
Lemma obj_header s n m v n' m' v' : obj s n m v = obj s n' m' v' ->
  m = m' /\ n mod 256 ^ 8 = n' mod 256 ^ 8.
Proof.
  unfold obj, fObj. cbn [enc]. intro H.
  apply (rd_C3 rd_bytes) in H as [H J]; [|apply label_short..].
  split; [now apply label_inj, ascii_bytes_inj|].
  apply be_mod. apply (f_equal (firstn 8)) in J.
  change (enc u64) with (be 8) in J.
  pose proof (proj1 (split_app (be 8 n) (enc (label_fmt s m) v))) as K.
  pose proof (proj1 (split_app (be 8 n') (enc (label_fmt s m') v'))) as L.
  rewrite be_length in K, L. congruence.
Qed.
Theorem obj_refusals : forall s n dec,
  (forall m, C2 (fObj n (label_ds m) (label_fmt s m)) (dec m)) ->
  (forall m m' n' v', m <> m' -> dec m (obj s n' m' v') = None) /\
  (NumberOk n -> forall m m' n' v', NumberOk n' -> n <> n' -> dec m (obj s n' m' v') = None).
Proof.
  intros s n dec D.
  assert (forall m m' n' v', dec m (obj s n' m' v') <> None -> m = m' /\ n mod 256 ^ 8 = n' mod 256 ^ 8) as E.
  { intros m m' n' v' H. destruct (dec m (obj s n' m' v')) as [v|] eqn:E; [|contradiction].
    apply D in E as [_ E]. apply (obj_header s n m v) in E. tauto. }
  assert (forall m m' n' v', ~ (m = m' /\ n mod 256 ^ 8 = n' mod 256 ^ 8) ->
    dec m (obj s n' m' v') = None) as G.
  { intros m m' n' v' H. destruct (dec m (obj s n' m' v')) eqn:J; [|reflexivity].
    exfalso. apply H, (E m m' n' v'). congruence. }
  unfold NumberOk. rewrite bounded_256. split.
  - intros m m' n' v' H. apply G. tauto.
  - intros L m m' n' v' L' H. apply G. rewrite bounded_256 in L'.
    rewrite !Nat.mod_small by assumption. tauto.
Qed.
Example number_out_of_u64 : forall s n m v, obj s (n + 256 ^ 8) m v = obj s n m v.
Proof.
  intros. unfold obj, fObj. cbn [enc]. do 2 f_equal. change (be 8 (n + 256 ^ 8) = be 8 n).
  apply be_mod. replace (n + 256 ^ 8) with (n + 1 * 256 ^ 8) by lia. apply Nat.Div0.mod_add.
Qed.
Print Assumptions obj_without_NumberOk.
Print Assumptions Obj_codec_holds.
Print Assumptions obj_refusals.
Print Assumptions number_out_of_u64.

(* 4.3. C4 for any list of labels: C3 of the types is enough, and the length
   premise, which is not in the assignment, cannot be dropped. *)
Theorem C4_from_C3 : forall (L : Type) (ds : L -> string) (T : L -> Type)
  (F : forall m, Format (T m)) n, (forall m m', ds m = ds m' -> m = m') ->
  (forall m, Enc fBytes (ascii_bytes (ds m))) -> (forall m, C3 (F m)) -> C4_for ds T F n.
Proof.
  intros L ds T F n I B H m m' v v' E E' J. unfold fObj in J. cbn [enc] in J.
  apply (rd_C3 rd_bytes) in J as [J K]; [|apply B..].
  apply ascii_bytes_inj, I in J. subst m'. apply app_inv_head in K.
  assert (v = v') as ->; [|reflexivity].
  apply (H m v v' [] [] E E'). now rewrite !app_nil_r.
Qed.
Corollary C4_any_holds : C4_any.
Proof. intros L ds T F n I B H. apply C4_from_C3; auto. intro m. apply H. Qed.
Corollary C4_holds : forall s n, C4 s n.
Proof.
  intros s n. apply C4_from_C3; [exact label_inj|exact label_short|].
  intro m. exact (rd_C3 (rd_label s m)).
Qed.
(* The equality of the pairs is the pair of equalities of CODEC. *)
Corollary C4_pairs : forall s n m m' v v', Enc (label_fmt s m) v -> Enc (label_fmt s m') v' ->
  obj s n m v = obj s n m' v' -> exists e : m = m', eq_rect m LabelTy v m' e = v'.
Proof.
  intros s n m m' v v' H J E. apply (C4_holds s n) in E; [|exact H|exact J].
  destruct (proj1 (EqdepFacts.eq_sigT_sig_eq _ _ _ _ _) E) as [e K]. exists e. exact K.
Qed.
Lemma be_zeros k : be k 0 = repeat (byte 0) k.
Proof.
  Local Transparent be.
  induction k as [|k IH]; [reflexivity|]. simpl be. rewrite Nat.Div0.div_0_l, IH.
  change [byte 0] with (repeat (byte 0) 1). rewrite <- repeat_app. now rewrite Nat.add_1_r.
Qed.
Local Opaque be.
Theorem C4_any_needs_length : ~ (forall (L : Type) (ds : L -> string) (T : L -> Type)
  (F : forall m, Format (T m)) n, (forall m m', ds m = ds m' -> m = m') ->
  (forall m, Lawful (F m)) -> C4_for ds T F n).
Proof.
  intro H. set (N := 256 ^ 8).
  assert (N <> 0) as NZ by (apply Nat.neq_0_lt_0, pow256_pos).
  assert (be 8 N = be 8 0) as Z
    by (apply be_mod; unfold N; now rewrite Nat.Div0.mod_same, Nat.Div0.mod_0_l).
  clearbody N.
  (* Two labels, the empty one and N zero characters; one value each. *)
  set (long := string_of_list_ascii (repeat (ascii_of_nat 0) N)).
  assert (ascii_bytes long = repeat (byte 0) N) as E.
  { unfold ascii_bytes, long. rewrite list_ascii_of_string_of_list_ascii. generalize N as k.
    induction k as [|k IH]; [reflexivity|]. simpl. now rewrite IH. }
  set (one := fun p : Bytes => mkFormat (fun _ : unit => p) (fun _ => True)).
  assert (forall p, Lawful (one p)) as L.
  { intro p. split.
    - exists (fun b => if list_eq_dec byte_eq_dec b p then Some tt else None). split.
      + intros [] _. simpl. now destruct list_eq_dec.
      + intros b [] J. destruct list_eq_dec as [->|]; [now split|discriminate].
    - intros [] [] r r' _ _ J. split; [reflexivity|]. now apply app_inv_head in J. }
  specialize (H bool (fun b => if b then long else EmptyString) (fun _ => unit)
    (fun b => one (if b then [] else repeat (byte 0) N)) 0).
  assert (long <> EmptyString) as D.
  { intro J. rewrite J in E. destruct N; [contradiction|discriminate]. }
  specialize (H ltac:(intros [] [] J; congruence) ltac:(intro m; apply L) true false tt tt I I).
  assert (existT (fun _ : bool => unit) true tt = existT _ false tt) as Q; [|discriminate Q].
  apply H. unfold fObj, one. cbn [enc]. rewrite E. change (enc u64 0) with (be 8 0).
  change (enc fBytes ?x) with (be 8 (length x) ++ x). rewrite repeat_length.
  change (ascii_bytes EmptyString) with (@nil Byte). simpl length.
  rewrite Z, app_nil_r, be_zeros, <- !app_assoc, <- !repeat_app. f_equal. lia.
Qed.
Print Assumptions C4_from_C3.
Print Assumptions C4_any_holds.
Print Assumptions C4_holds.
Print Assumptions C4_pairs.
Print Assumptions C4_any_needs_length.

(* 4.4. C5 for all types of Ordered and all their pairs. *)
Lemma be_value_cons a x : be_value (a :: x) = byte_nat a * 256 ^ length x + be_value x.
Proof. change (a :: x) with ([a] ++ x). now rewrite be_value_app, be_value_one. Qed.
Lemma lex_value x : forall y, length x = length y -> (LexLt x y <-> be_value x < be_value y).
Proof.
  induction x as [|a x IH]; intros [|b y] H; try discriminate.
  - split; [intro J; now apply LexLt_nil_r in J|unfold be_value; simpl; lia].
  - injection H as H. rewrite LexLt_cons, !be_value_cons, <- H.
    pose proof (be_value_lt x) as L. pose proof (be_value_lt y) as L'. rewrite <- H in L'.
    specialize (IH y H). split.
    + intros [J|[-> J]]; [nia|]. apply IH in J. lia.
    + intro J. destruct (lt_eq_lt_dec (byte_nat a) (byte_nat b)) as [[K|K]|K]; [now left| |nia].
      right. split; [now apply byte_ext|]. apply IH. rewrite K in J. lia.
Qed.
Lemma lex_app x x' : forall y y', length x = length y ->
  (LexLt (x ++ x') (y ++ y') <-> LexLt x y \/ (x = y /\ LexLt x' y')).
Proof.
  induction x as [|a x IH]; intros [|b y] y' H; try discriminate; simpl app.
  - split; [tauto|]. intros [J|[_ J]]; [now apply LexLt_nil_r in J|exact J].
  - injection H as H. rewrite !LexLt_cons, (IH y y' H). split.
    + intros [J|[-> [J|[-> J]]]]; tauto.
    + intros [[J|[-> J]]|[E J]]; try tauto. injection E as -> ->. tauto.
Qed.
Lemma C5_be k n m : n < 256 ^ k -> m < 256 ^ k -> (n < m <-> LexLt (be k n) (be k m)).
Proof.
  intros H J. rewrite lex_value by now rewrite !be_length.
  now rewrite !be_value_be, !Nat.mod_small.
Qed.
Lemma C5_one s o : C5 (ordered_fmt s o) (ordered_by o).
Proof.
  destruct o; intros x y; simpl; unfold bounded_digest, bounded, bounded_width;
    try (replace 64 with (8 * 8) by reflexivity); rewrite pow256; apply C5_be.
Qed.
Lemma same_length s o x y : length (enc (ordered_fmt s o) x) = length (enc (ordered_fmt s o) y).
Proof. destruct o; simpl; now rewrite !be_length. Qed.
Theorem C5_holds : forall s, C5_codec s.
Proof.
  intro s. split; [apply C5_one|]. intros o o' [x x'] [y y'] [H H'] [J J'].
  cbn [enc fPair fst snd] in *. rewrite lex_app by apply same_length.
  rewrite <- (C5_one s o x y H J), <- (C5_one s o' x' y' H' J'). simpl. unfold lex_lt. simpl.
  split; intros [K|[K L]]; try tauto; right; (split; [|exact L]).
  - now rewrite K.
  - assert (C3 (ordered_fmt s o)) as C
      by (destruct o; [exact (rd_C3 rd_u64)|exact (rd_C3 (rd_num _))|exact (rd_C3 rd_sid)|exact (rd_C3 (rd_did s))]).
    apply (C x y [] [] H J). now rewrite !app_nil_r.
Qed.
Example anchors_order : forall x y, AnchorLt x y <-> order_lt (IdOrder AnchorTag) x y.
Proof. reflexivity. Qed.
Theorem Digest_holds : forall s n, Digest_codec s n.
Proof.
  intros s n Hash H m v. specialize (H (obj s n m v)). unfold digest. split.
  - simpl. unfold bounded_digest, bounded_width. rewrite pow256, <- H. apply be_value_lt.
  - simpl. rewrite <- H. apply be_back.
Qed.
Print Assumptions C5_holds.
Print Assumptions Digest_holds.

(* 4.5. Option, Pat, lists over any lawful format: a reader from dec alone. *)
Fixpoint find_cut {A} (dec : Bytes -> option A) (ks : list nat) (b : Bytes) : option (A * Bytes) :=
  match ks with
  | [] => None
  | k :: ks => match dec (firstn k b) with Some v => Some (v, skipn k b) | None => find_cut dec ks b end
  end.
Lemma lawful_rd {A} (F : Format A) : Lawful F -> exists R : Rd F, True.
Proof.
  intros [[dec [C1' C2']] C3'].
  assert (forall ks b v r, find_cut dec ks b = Some (v, r) -> Enc F v /\ b = enc F v ++ r) as S.
  { induction ks as [|k ks IH]; intros b v r H; [discriminate|]. simpl in H.
    destruct (dec (firstn k b)) as [w|] eqn:E; [|now apply IH].
    injection H as <- <-. apply C2' in E as [E ->]. now rewrite firstn_skipn. }
  unshelve eexists; [|exact I]. exists (fun b => find_cut dec (seq 0 (1 + length b)) b).
  split; [|intros b; apply S]. intros v r H.
  assert (forall ks, In (length (enc F v)) ks -> find_cut dec ks (enc F v ++ r) <> None) as T.
  { induction ks as [|k ks IH]; [intros []|]. intros [->|K]; simpl.
    - destruct (split_app (enc F v) r) as [-> _]. now rewrite C1'.
    - destruct (dec (firstn k (enc F v ++ r))); [discriminate|now apply IH]. }
  destruct (find_cut dec _ (enc F v ++ r)) as [[w q]|] eqn:E.
  - apply S in E as [E J]. destruct (C3' v w r q H E J) as [-> ->]. reflexivity.
  - exfalso. revert E. apply T, in_seq. rewrite length_app. lia.
Qed.
Theorem Lawful_over_holds : Lawful_over.
Proof.
  intros A F H. destruct (lawful_rd F H) as [R _].
  split; [exact (rd_lawful (rd_option F R))|].
  split; [exact (rd_lawful (rd_pat F R))|exact (rd_lawful (rd_list F R))].
Qed.
Print Assumptions Lawful_over_holds.

(* ================= 5. Enc against the accepted widths ================= *)
Lemma area_context s c : Enc (fContext s) c <-> WF_c s c.
Proof. destruct c as [a b d e [x|]]; reflexivity. Qed.
Lemma Forall_iff {A} (P Q : A -> Prop) l : (forall x, P x <-> Q x) -> (Forall P l <-> Forall Q l).
Proof. intro H. split; apply Forall_impl; apply H. Qed.
Lemma Forall_split {A} (P Q : A -> Prop) l : Forall (fun x => P x /\ Q x) l <-> Forall P l /\ Forall Q l.
Proof. split; [apply Forall_and_inv|intros [H J]; now apply Forall_and]. Qed.
Lemma area_pat {tag} F (P : nat -> Prop) (p : Pat (Id tag)) :
  (forall x, Enc F x <-> P (id_nat x)) -> (Enc (fPat F) p <-> bounded_pat P p).
Proof.
  intro H. destruct p as [|l]; [simpl; tauto|]. change (Enc (fPat F) (OneOf l)) with (Enc (fList F) l).
  simpl. unfold bounded_list. now rewrite (Forall_iff _ _ l H).
Qed.
Lemma area_rule s r : Enc (fRule s) r <-> bounded_rule s r.
Proof.
  transitivity (Enc sid (rid r) /\ Enc fEffect (eff r) /\ Enc (fPat sid) (rule_subj r) /\
    Enc (fPat (did s)) (rule_obj r) /\ Enc (fPat sid) (rule_ter r) /\ Enc (fPat sid) (rule_pur r) /\
    Enc fOp (rule_op r) /\ Enc (fPat sid) (rule_prv r) /\ Enc sid (rule_basis r) /\
    Enc u64 (rule_from r) /\ Enc u64 (rule_until r)); [reflexivity|].
  rewrite !(area_pat sid bounded) by reflexivity.
  rewrite (area_pat (did s) (bounded_digest s)) by reflexivity.
  unfold bounded_rule. destruct (eff r), (rule_op r); simpl; tauto.
Qed.
Lemma area_auth s a : Enc (fAuthEntry s) a <-> bounded_auth s a.
Proof.
  transitivity (Enc sid (auth_reviewer a) /\ Enc (did s) (auth_key a) /\ Enc (did s) (auth_proto a) /\
    Enc (fPat sid) (auth_tl a) /\ Enc u64 (auth_from a) /\ Enc u64 (auth_until a) /\
    Enc (fOption u64) (auth_revoked a)); [reflexivity|].
  rewrite (area_pat sid bounded) by reflexivity.
  unfold bounded_auth. destruct (auth_revoked a); simpl; tauto.
Qed.
Lemma area_policy s p : Enc (fPolicy s) p <-> bounded_policy s p.
Proof.
  unfold bounded_policy, bounded_revlist, bounded_list.
  rewrite <- (Forall_iff _ _ (rules p) (area_rule s)), <- (Forall_iff _ _ (auth p) (area_auth s)).
  reflexivity.
Qed.
Lemma valid_bounded x : valid x -> Forall bounded x.
Proof.
  apply Forall_impl. intros c [H _]. rewrite big2 in H. apply bounded_256.
  eapply Nat.lt_le_trans; [exact H|].
  transitivity (256 ^ 3); [rewrite !Nat.pow_succ_r', Nat.pow_0_r; lia|].
  apply Nat.pow_le_mono_r; lia.
Qed.
Lemma area_text x : Enc fText x <-> bounded_text x /\ valid x.
Proof.
  simpl. unfold bounded_text. split.
  - intros [V H]. split; [|exact V]. split; [|split; [exact H|now apply valid_bounded]].
    unfold bounded, bounded_width in *. pose proof (short x). lia.
  - tauto.
Qed.
Lemma area_entry s e : Enc (fEntry s) e <->
  bounded_entry s e /\ valid (txt e) /\ valid (cl e) /\ valid (cr e).
Proof.
  transitivity (Enc (did s) (eid e) /\ Enc (did s) (erev e) /\ Enc (fOption u64) (rlen e) /\
    Enc (did s) (eobj e) /\ Enc u64 (base e) /\ Enc fText (txt e) /\ Enc fText (cl e) /\
    Enc fText (cr e) /\ Enc (fList u64) (att e) /\ Enc (did s) (orig e)); [reflexivity|].
  rewrite !area_text. unfold bounded_entry. destruct (rlen e); simpl; tauto.
Qed.
Lemma area_anchor s a : Enc (fAnchor s) a <-> bounded_anchor s a /\ valid (label a).
Proof.
  transitivity (Enc (did s) (aid a) /\ Enc (did s) (arev a) /\ Enc u64 (aoff a) /\
    Enc u64 (alen a) /\ Enc (did s) (fac a) /\ Enc sid (page a) /\ Enc fText (label a) /\
    Enc fAnchorStatus (ast a) /\ Enc u64 (method (basis a)) /\
    Enc (fOption sid) (reviewer (basis a)) /\ Enc (did s) (prov (basis a))); [reflexivity|].
  rewrite !area_text. unfold bounded_anchor.
  destruct (ast a), (reviewer (basis a)); simpl; tauto.
Qed.
Lemma area_manifest s m : Enc (fManifest s) m <-> K8 s m /\
  Forall (fun e => valid (txt e) /\ valid (cl e) /\ valid (cr e)) (entries m) /\
  Forall (fun a => valid (label a)) (anchors m) /\
  StrictlySorted (fun x y => LexLt (enc (fEntry s) x) (enc (fEntry s) y)) (entries m) /\
  StrictlySorted (fun x y => LexLt (enc (fAnchor s) x) (enc (fAnchor s) y)) (anchors m).
Proof.
  transitivity (bounded (schema m) /\
    ((bounded (length (entries m)) /\ Forall (Enc (fEntry s)) (entries m)) /\
      StrictlySorted (fun x y => LexLt (enc (fEntry s) x) (enc (fEntry s) y)) (entries m)) /\
    ((bounded (length (anchors m)) /\ Forall (Enc (fAnchor s)) (anchors m)) /\
      StrictlySorted (fun x y => LexLt (enc (fAnchor s) x) (enc (fAnchor s) y)) (anchors m)));
    [reflexivity|].
  rewrite (Forall_iff _ _ _ (area_entry s)), (Forall_iff _ _ _ (area_anchor s)).
  rewrite !Forall_split. unfold K8. tauto.
Qed.
Lemma area_sk s k : Enc (fSk s) k <-> (bounded (id_nat (sk_uid k)) /\
  bounded (length (sk_items k)) /\ Forall (bounded_item s) (sk_items k)) /\
  Forall (fun x => match x with SX _ g _ => ~ In g [0; 1] | _ => True end) (sk_items k).
Proof.
  transitivity (bounded (id_nat (sk_uid k)) /\ bounded (length (sk_items k)) /\
    Forall (Enc (fSItem s)) (sk_items k)); [reflexivity|].
  assert (Forall (Enc (fSItem s)) (sk_items k) <-> Forall (bounded_item s) (sk_items k) /\
    Forall (fun x => match x with SX _ g _ => ~ In g [0; 1] | _ => True end) (sk_items k)) as ->.
  { rewrite <- Forall_split. apply Forall_iff. intros [i ev off len [[f b]|]|i qr|i g x].
    - transitivity (Enc sid i /\ Enc (did s) ev /\ bounded off /\ bounded len /\ Enc (did s) f /\ Enc fBool b);
        [reflexivity|]. unfold bounded_item. simpl. destruct b; simpl; tauto.
    - unfold bounded_item. simpl. tauto.
    - unfold bounded_item. simpl. tauto.
    - unfold bounded_item. simpl. tauto. }
  tauto.
Qed.
Print Assumptions area_context.
Print Assumptions area_policy.
Print Assumptions area_manifest.
Print Assumptions area_sk.

(* ================= 6. Values ================= *)
Local Transparent be Nat.pow.
(* The listing of sk_1 of CODEC.md at ℓ = 32: 121 bytes. *)
Definition sk1 : Sk := mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 None; ST (mkId 2) (mkId 1)].
Example sk1_listing : map byte_nat (enc (fSk (mkScheme 32)) sk1) =
  [0;0;0;0;0;0;0;1; 0;0;0;0;0;0;0;2;
   0;0;0;0;0;0;0;0; 0;0;0;0;0;0;0;1; 0;0;0;0;0;0;0;49] ++
  repeat 0 31 ++ [1; 0;0;0;0;0;0;0;0; 0;0;0;0;0;0;0;1; 0;
   0;0;0;0;0;0;0;1; 0;0;0;0;0;0;0;2; 0;0;0;0;0;0;0;8; 0;0;0;0;0;0;0;1]
  /\ length (enc (fSk (mkScheme 32)) sk1) = 121.
Proof. split; vm_compute; reflexivity. Qed.
(* §13.5: at ℓ = 0 the only digest is 0 and its encoding is empty. *)
Example dig0 : forall x, Enc (dig (mkScheme 0)) x -> x = 0 /\ enc (dig (mkScheme 0)) x = [].
Proof. intros x H. change (x < 1) in H. split; [lia|reflexivity]. Qed.
(* Three premises of C1 are needed whatever the decoder is: two different
   values have the same bytes. *)
Example known_tag_needed : forall s ev, let b := enc (fSQBody s) (ev, (0, (1, None))) in
  SX (mkId 1) 0 b <> SQ (mkId 1) ev 0 1 None /\
  enc (fSItem s) (SX (mkId 1) 0 b) = enc (fSItem s) (SQ (mkId 1) ev 0 1 None).
Proof. split; [discriminate|reflexivity]. Qed.
Example width_needed : enc (dig (mkScheme 1)) 256 = enc (dig (mkScheme 1)) 0.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions sk1_listing.
Print Assumptions known_tag_needed.
Print Assumptions width_needed.
