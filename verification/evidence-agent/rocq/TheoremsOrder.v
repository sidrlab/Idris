(* W11. C5 of CodecSpec: on the values of Enc the accepted orders of the numbers,
   the identifiers and their pairs are the order <_lex of the encodings. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types W2Types TextSpec GenericSpec OrderInstances AdmissibleA
  CodecSpec CodecAlg CodecRefl CodecTypesRefl TheoremsCodec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- Strings of the same length ---------- *)
Lemma lexb_app x : forall y x' y', length x = length y ->
  lexb (x ++ x') (y ++ y') = lexb x y || (beqb x y && lexb x' y').
Proof.
  induction x as [|a x IH]; intros [|b y] x' y' L; try discriminate L; [reflexivity|].
  injection L as L. cbn [app lexb beqb]. rewrite (IH y x' y' L).
  destruct (byte_nat a <? byte_nat b), (byte_nat a =? byte_nat b), (lexb x y), (beqb x y);
    reflexivity.
Qed.
(* The first parts decide; the second ones are compared when the first are equal. *)
Lemma LexLt_app x y x' y' : length x = length y ->
  LexLt (x ++ x') (y ++ y') <-> LexLt x y \/ (x = y /\ LexLt x' y').
Proof.
  intro L.
  rewrite !lexb_spec, (lexb_app x y x' y' L), orb_true_iff, andb_true_iff, beqb_eq.
  reflexivity.
Qed.
Lemma LexLt_one a b : LexLt [a] [b] <-> byte_nat a < byte_nat b.
Proof. rewrite lexb_spec. cbn. rewrite andb_false_r, orb_false_r. apply Nat.ltb_lt. Qed.

(* ---------- Numbers of k bytes ---------- *)
Lemma be_inj k x y : x < 256 ^ k -> y < 256 ^ k -> be k x = be k y -> x = y.
Proof.
  intros Hx Hy E. rewrite <- (be_value_be k x Hx), <- (be_value_be k y Hy). now rewrite E.
Qed.
(* The most significant byte stands first, so the first different byte decides.
   For k = 0 the only number is 0 and both sides are false. *)
Theorem be_order : forall k x y, x < 256 ^ k -> y < 256 ^ k ->
  (x < y <-> LexLt (be k x) (be k y)).
Proof.
  induction k; intros x y Hx Hy.
  - rewrite Nat.pow_0_r in Hx, Hy. split; [lia|]. intro H. now apply LexLt_irrefl in H.
  - rewrite Nat.pow_succ_r' in Hx, Hy.
    assert (Qx : x / 256 < 256 ^ k) by (apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Qy : y / 256 < 256 ^ k) by (apply Nat.Div0.div_lt_upper_bound; lia).
    cbn [be]. rewrite LexLt_app by now rewrite !be_length.
    rewrite <- (IHk _ _ Qx Qy), LexLt_one, !byte_val.
    pose proof (Nat.div_mod_eq x 256). pose proof (Nat.div_mod_eq y 256).
    assert (x mod 256 < 256) by (apply Nat.mod_upper_bound; discriminate).
    assert (y mod 256 < 256) by (apply Nat.mod_upper_bound; discriminate).
    split.
    + intro L. destruct (Nat.lt_trichotomy (x / 256) (y / 256)) as [Q|[Q|Q]];
        [now left|right|lia]. rewrite Q. split; [reflexivity|lia].
    + intros [L|[E L]]; [lia|]. apply (be_inj k) in E; [lia|assumption..].
Qed.

(* ---------- C5 ---------- *)
(* Each of the ordered types is a number written in a fixed count of bytes. *)
Definition width (s : Scheme) (o : Ordered) : nat :=
  match o with OU64 | OSid _ => 8 | ODig | ODid _ => hash_bytes s end.
Definition number (o : Ordered) : ordered_ty o -> nat :=
  match o return ordered_ty o -> nat with
  | OU64 | ODig => fun n => n | OSid _ | ODid _ => id_nat end.
Lemma ordered_facts s o :
  (forall x, enc (ordered_fmt s o) x = be (width s o) (number o x)) /\
  (forall x, Enc (ordered_fmt s o) x -> number o x < 256 ^ width s o) /\
  (forall x y, order_lt (ordered_by o) x y <-> number o x < number o y) /\
  (forall x y, number o x = number o y -> x = y).
Proof.
  rewrite pow256.
  destruct o; (split; [reflexivity|split; [intros x H; exact H|split; [reflexivity|]]]);
    cbn [number]; try (intros x y H; exact H); intros [x] [y] H; cbn in H; now subst.
Qed.
(* No condition on ℓ. For ℓ = 0 there is one digest, see zero_width. *)
Theorem C5_holds : forall s, C5_codec s.
Proof.
  intro s. split.
  - intros o x y Kx Ky. destruct (ordered_facts s o) as (E & W & O & _).
    rewrite !E, O. apply be_order; now apply W.
  - intros o o' [a b] [c d] [Ka Kb] [Kc Kd]. cbn [fst snd] in *.
    destruct (ordered_facts s o) as (E & W & O & J).
    destruct (ordered_facts s o') as (E' & W' & O' & _).
    cbn [enc fPair fst snd]. rewrite !E, !E', LexLt_app by now rewrite !be_length.
    rewrite <- !be_order by (now apply W || now apply W').
    cbn [order_lt LexOrder]. unfold lex_lt. cbn [fst snd]. rewrite O, O'.
    split; (intros [L|[Q L]]; [now left|right; split; [|exact L]]); [now rewrite Q|].
    apply J, (be_inj (width s o)); [now apply W|now apply W|exact Q].
Qed.
Theorem zero_width : forall s x y, hash_bytes s = 0 ->
  Enc (dig s) x -> Enc (dig s) y -> x = y /\ enc (dig s) x = [].
Proof.
  intros s x y Z Kx Ky. cbn [Enc dig] in Kx, Ky.
  unfold bounded_digest, bounded_width in Kx, Ky.
  rewrite Z, Nat.mul_0_r, Nat.pow_0_r in Kx, Ky. split; [lia|].
  cbn [enc dig]. now rewrite Z.
Qed.

(* ---------- Sets ---------- *)
Lemma sorted_iff {A} (P : A -> Prop) (R R' : A -> A -> Prop) :
  (forall x y, P x -> P y -> (R x y <-> R' x y)) ->
  forall l, Forall P l -> (StrictlySorted R l <-> StrictlySorted R' l).
Proof.
  intros H l K. induction K as [|x l Kx K IH]; [reflexivity|].
  destruct K as [|y l Ky K]; [reflexivity|].
  change (R x y /\ StrictlySorted R (y :: l) <-> R' x y /\ StrictlySorted R' (y :: l)).
  now rewrite IH, (H x y Kx Ky).
Qed.
(* With C5 the set ordered by O and the set ordered by the encodings are the
   same lists. *)
Theorem C5_sets : forall A (F : Format A) O, C5 F O ->
  forall l, Enc (fSet (order_lt O) F) l <-> Enc (fSet (by_enc F) F) l.
Proof.
  intros A F O H l. cbn [Enc fSet].
  split; intros [[N K] S]; (split; [now split|]); revert S;
    apply (sorted_iff (Enc F) _ _ H l K).
Qed.
(* The set of anchors of Verified, ordered by AnchorLt. *)
Corollary anchors_by_enc : forall s l,
  Enc (fSet AnchorLt (did s)) l <-> Enc (fSet (by_enc (did s)) (did s)) l.
Proof.
  intros s. exact (C5_sets _ _ _ (proj1 (C5_holds s) (ODid AnchorTag))).
Qed.
