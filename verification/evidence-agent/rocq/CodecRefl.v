(* W11. The laws of the readers of CodecAlg: numbers, Bytes and the combinators.
   Both directions are proved together, since a list, a set and a sum need the
   same induction for both. The texts are in CodecTextRefl, the registry in
   CodecTypesRefl. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec GenericSpec ByteAlg ByteRefl CodecSpec CodecAlg.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* What has been read is the encoding of a value of Enc. *)
Definition C2r {A} (F : Format A) (p : parser A) : Prop :=
  forall b v r, p b = Some (v, r) -> Enc F v /\ b = enc F v ++ r.
(* C1r may need a condition P (the frame of an item does), C2r never does. *)
Definition Laws (P : Prop) {A} (F : Format A) (p : parser A) : Prop :=
  (P -> C1r F p) /\ C2r F p.

(* ---------- From the remainder to the whole string ---------- *)
Lemma dec_c1 {A} (F : Format A) p : C1r F p -> C1 F (dec p).
Proof.
  intros H v K. unfold dec. rewrite <- (app_nil_r (enc F v)). now rewrite (H v [] K).
Qed.
Lemma dec_c2 {A} (F : Format A) p : C2r F p -> C2 F (dec p).
Proof.
  intros H b v E. unfold dec in E.
  destruct (p b) as [[w [|x r]]|] eqn:R; try discriminate. injection E as <-.
  apply H in R as [K ->]. split; [exact K|]. now rewrite app_nil_r.
Qed.

(* ---------- One byte ---------- *)
Lemma byte_ext a b : byte_nat a = byte_nat b -> a = b.
Proof.
  intro H. pose proof (byte_of_nat_roundtrip a) as E.
  rewrite H, byte_of_nat_roundtrip in E. congruence.
Qed.
Lemma byte_val n : byte_nat (byte n) = n mod 256.
Proof.
  unfold byte. destruct (bool_dec (n mod 256 <? 256) true) as [E|E]; [reflexivity|].
  exfalso. apply E, Nat.ltb_lt, Nat.mod_upper_bound. discriminate.
Qed.
Lemma byte_small n : n < 256 -> byte_nat (byte n) = n.
Proof. intro H. now rewrite byte_val, Nat.mod_small. Qed.
Lemma byte_back b : byte (byte_nat b) = b.
Proof. apply byte_ext, byte_small, byte_nat_bound. Qed.
Lemma byte_add q b : byte (q * 256 + byte_nat b) = b.
Proof.
  apply byte_ext. rewrite byte_val, Nat.add_comm, Nat.Div0.mod_add.
  apply Nat.mod_small, byte_nat_bound.
Qed.
Lemma beqb_eq x : forall y, beqb x y = true <-> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y]; cbn [beqb];
    try (split; [discriminate|discriminate]); [now split|].
  rewrite andb_true_iff, Nat.eqb_eq, IH. split.
  - intros [E ->]. f_equal. now apply byte_ext.
  - intro E. injection E as -> ->. now split.
Qed.

(* ---------- Numbers ---------- *)
Lemma be_length k : forall n, length (be k n) = k.
Proof.
  induction k; intro n; cbn [be]; [reflexivity|]. rewrite length_app, IHk. cbn. lia.
Qed.
Lemma be_value_snoc h b : be_value (h ++ [b]) = be_value h * 256 + byte_nat b.
Proof. unfold be_value. now rewrite fold_left_app. Qed.
Lemma be_value_be k : forall n, n < 256 ^ k -> be_value (be k n) = n.
Proof.
  induction k; intros n H.
  - rewrite Nat.pow_0_r in H. assert (n = 0) by lia. now subst.
  - cbn [be]. rewrite be_value_snoc, byte_val, IHk.
    + pose proof (Nat.div_mod_eq n 256). lia.
    + apply Nat.Div0.div_lt_upper_bound. rewrite Nat.pow_succ_r' in H. lia.
Qed.
Lemma length_snoc (h : Bytes) b : length (h ++ [b]) = S (length h).
Proof. rewrite length_app. cbn. lia. Qed.
Lemma be_value_bound h : be_value h < 256 ^ length h.
Proof.
  induction h as [|b h IH] using rev_ind; [cbn; rewrite Nat.pow_0_r; lia|].
  rewrite be_value_snoc, length_snoc, Nat.pow_succ_r'.
  pose proof (byte_nat_bound b). lia.
Qed.
Lemma be_be_value h : be (length h) (be_value h) = h.
Proof.
  induction h as [|b h IH] using rev_ind; [reflexivity|].
  rewrite length_snoc. cbn [be]. rewrite be_value_snoc. f_equal.
  - rewrite Nat.div_add_l, Nat.div_small, Nat.add_0_r
      by (discriminate || apply byte_nat_bound).
    exact IH.
  - now rewrite byte_add.
Qed.
Lemma pow256 k : 256 ^ k = 2 ^ (8 * k).
Proof. change 256 with (2 ^ 8). now rewrite <- Nat.pow_mul_r. Qed.
Lemma take_app h : forall r, take (length h) (h ++ r) = Some (h, r).
Proof. induction h as [|x h IH]; intro r; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma take_inv k : forall b h r, take k b = Some (h, r) -> length h = k /\ b = h ++ r.
Proof.
  induction k; intros b h r H; cbn in H; [injection H as <- <-; now split|].
  destruct b as [|x b]; [discriminate|].
  destruct (take k b) as [[h' t]|] eqn:E; [|discriminate].
  injection H as <- <-. apply IHk in E as [L ->]. cbn. now rewrite L.
Qed.
(* A number of k bytes; dig is the case k = ℓ, also for ℓ = 0. *)
Lemma laws_be P k : Laws P (mkFormat (be k) (bounded_width (8 * k))) (pNat k).
Proof.
  split.
  - intros _ v r H. cbn [enc Enc] in *. unfold bounded_width in H.
    rewrite <- pow256 in H. unfold pNat, pOn.
    rewrite <- (be_length k v) at 1. rewrite take_app. cbn [bind]. unfold pRet.
    now rewrite be_value_be.
  - intros b v r H. unfold pNat, pOn in H.
    destruct (take k b) as [[h t]|] eqn:E; [|discriminate].
    cbn [bind] in H. unfold pRet in H. injection H as <- <-.
    apply take_inv in E as [<- ->]. cbn [enc Enc]. split.
    + unfold bounded_width. rewrite <- pow256. apply be_value_bound.
    + now rewrite be_be_value.
Qed.

(* ---------- Combinators ---------- *)
Section Combinators.
Variable P : Prop.
Lemma laws_u64 : Laws P u64 (pNat 8).
Proof. exact (laws_be P 8). Qed.
Lemma laws_on {A B} (f : A -> B) g F p :
  (forall a, g (f a) = a) -> (forall b, f (g b) = b) ->
  Laws P F p -> Laws P (on f F) (pOn g p).
Proof.
  intros GF FG [H1 H2]. split.
  - intros HP v r K. unfold pOn. cbn [enc on Enc] in *. rewrite (H1 HP _ r K).
    cbn [bind]. unfold pRet. now rewrite GF.
  - intros b v r H. unfold pOn in H.
    destruct (p b) as [[w t]|] eqn:E; [|discriminate].
    cbn [bind] in H. unfold pRet in H. injection H as <- <-.
    cbn [enc on Enc]. rewrite FG. now apply H2.
Qed.
Lemma laws_pair {A B} (F : Format A) (G : Format B) p q :
  Laws P F p -> Laws P G q -> Laws P (fPair F G) (pPair p q).
Proof.
  intros [F1 F2] [G1 G2]. split.
  - intros HP [a b] r [Ka Kb]. cbn [enc fPair fst snd] in *. unfold pPair, pOn.
    rewrite <- app_assoc, (F1 HP _ _ Ka). cbn [bind]. now rewrite (G1 HP _ _ Kb).
  - intros b [x y] r H. unfold pPair, pOn in H.
    destruct (p b) as [[x' t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    destruct (q t) as [[y' t']|] eqn:E'; [|discriminate]. cbn [bind] in H.
    unfold pRet in H. injection H as <- <- <-.
    apply F2 in E as [Ex ->]. apply G2 in E' as [Ey ->].
    cbn [enc Enc fPair fst snd]. rewrite <- app_assoc. now repeat split.
Qed.
Lemma laws_bytes : Laws P fBytes pBytes.
Proof.
  destruct laws_u64 as [U1 U2]. split.
  - intros HP v r K. cbn [enc fBytes]. unfold pBytes. rewrite <- app_assoc.
    rewrite (U1 HP (length v) _ K : pNat 8 (be 8 (length v) ++ v ++ r) = _).
    cbn [bind]. apply take_app.
  - intros b v r H. unfold pBytes in H.
    destruct (pNat 8 b) as [[n t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    apply U2 in E as [En ->]. apply take_inv in H as [L ->].
    cbn [enc Enc fBytes]. rewrite L. split; [exact En|]. now rewrite <- app_assoc.
Qed.

(* n values one after another. *)
Lemma laws_n {A} (F : Format A) p : Laws P F p ->
  (P -> forall l r, Forall (Enc F) l ->
     pN p (length l) (concat (map (enc F) l) ++ r) = Some (l, r)) /\
  (forall n b l r, pN p n b = Some (l, r) ->
     length l = n /\ Forall (Enc F) l /\ b = concat (map (enc F) l) ++ r).
Proof.
  intros [H1 H2]. split.
  - intros HP l r K. induction K as [|x l Kx Kl IH]; [reflexivity|].
    cbn [length pN map concat]. rewrite <- app_assoc, (H1 HP _ _ Kx). cbn [bind].
    unfold pOn. rewrite IH. reflexivity.
  - induction n; intros b l r H; cbn [pN] in H.
    + unfold pRet in H. injection H as <- <-. now repeat split.
    + destruct (p b) as [[x t]|] eqn:E; [|discriminate]. cbn [bind] in H.
      unfold pOn in H. destruct (pN p n t) as [[l' t']|] eqn:E'; [|discriminate].
      cbn [bind] in H. unfold pRet in H. injection H as <- <-.
      apply H2 in E as [Ex ->]. apply IHn in E' as (L & El & ->).
      cbn [length map concat]. rewrite L, <- app_assoc.
      split; [reflexivity|split; [now constructor|reflexivity]].
Qed.
Lemma laws_list {A} (F : Format A) p : Laws P F p -> Laws P (fList F) (pList p).
Proof.
  intro H. apply laws_n in H as [H1 H2]. destruct laws_u64 as [U1 U2]. split.
  - intros HP l r [Kn Kl]. cbn [enc fList]. unfold pList. rewrite <- app_assoc.
    rewrite (U1 HP (length l) _ Kn :
      pNat 8 (be 8 (length l) ++ concat (map (enc F) l) ++ r) = _).
    cbn [bind]. now apply H1.
  - intros b l r H. unfold pList in H.
    destruct (pNat 8 b) as [[n t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    apply U2 in E as [En ->]. apply H2 in H as (L & El & ->).
    cbn [enc Enc fList]. rewrite L, <- app_assoc.
    split; [split; [exact En|exact El]|reflexivity].
Qed.
Lemma incr_spec {A} (lt : A -> A -> Prop) ltb :
  (forall x y, lt x y <-> ltb x y = true) ->
  forall l, StrictlySorted lt l <-> incr ltb l = true.
Proof.
  intros H l. induction l as [|x [|y l] IH]; [now split|now split|].
  change (incr ltb (x :: y :: l)) with (ltb x y && incr ltb (y :: l)).
  change (StrictlySorted lt (x :: y :: l)) with (lt x y /\ StrictlySorted lt (y :: l)).
  now rewrite andb_true_iff, H, IH.
Qed.
Lemma laws_set {A} lt ltb (F : Format A) p : (forall x y, lt x y <-> ltb x y = true) ->
  Laws P F p -> Laws P (fSet lt F) (pSet ltb p).
Proof.
  intros L H. apply laws_list in H as [H1 H2]. split.
  - intros HP l r [K S]. unfold pSet, pIf.
    change (enc (fSet lt F) l) with (enc (fList F) l). rewrite (H1 HP _ r K).
    cbn [bind]. now rewrite (proj1 (incr_spec lt ltb L l) S).
  - intros b l r H. unfold pSet, pIf in H.
    destruct (pList p b) as [[l' t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    destruct (incr ltb l') eqn:I; [|discriminate]. injection H as <- <-.
    apply H2 in E as [El ->].
    split; [split; [exact El|now apply (incr_spec lt ltb L)]|reflexivity].
Qed.

(* A sum: the place of the reader in the list is the number in the row. *)
Lemma laws_alt {A} (row : A -> Con) (alts : list (parser A)) :
  (P -> forall v (r : Bytes), match row v with con n F args => Enc F args ->
     n < 256 /\ exists p, nth_error alts n = Some p /\ p (enc F args ++ r) = Some (v, r) end) ->
  (forall n p (b : Bytes) v (r : Bytes), nth_error alts n = Some p -> p b = Some (v, r) ->
     match row v with con n' F args => n' = n /\ Enc F args /\ b = enc F args ++ r end) ->
  Laws P (fSum row) (pAlt alts).
Proof.
  intros H1 H2. split.
  - intros HP v r K. specialize (H1 HP v r). cbn [enc Enc fSum] in *.
    destruct (row v) as [n B F args]. destruct (H1 K) as (L & p & N & E).
    cbn [app pAlt]. rewrite (byte_small n L), N. exact E.
  - intros b v r H. unfold pAlt in H. destruct b as [|x b]; [discriminate|].
    destruct (nth_error alts (byte_nat x)) as [p|] eqn:N; [|discriminate].
    specialize (H2 _ _ _ _ _ N H). cbn [enc Enc fSum].
    destruct (row v) as [n B F args]. destruct H2 as (-> & K & ->).
    split; [exact K|]. cbn [app]. now rewrite byte_back.
Qed.
Lemma laws_enum {A} (num : A -> nat) all : length all <= 256 ->
  (forall v, nth_error all (num v) = Some v) ->
  (forall n v, nth_error all n = Some v -> num v = n) ->
  Laws P (fSum (fun v => con0 (num v))) (pEnum all).
Proof.
  intros L N I. apply laws_alt.
  - intros _ v r _. split.
    + assert (num v < length all) by (apply nth_error_Some; rewrite N; discriminate). lia.
    + exists (pRet v). rewrite nth_error_map, N. now split.
  - intros n p b v r E H. rewrite nth_error_map in E.
    destruct (nth_error all n) as [w|] eqn:W; [|discriminate].
    injection E as <-. unfold pRet in H. injection H as -> ->.
    unfold con0. now rewrite (I _ _ W).
Qed.
End Combinators.
