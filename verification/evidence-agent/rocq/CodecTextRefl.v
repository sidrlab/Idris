(* W11. UTF-8 is read back, and only the shortest form of a scalar is read. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg TextRefl CodecSpec CodecAlg CodecRefl.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

Lemma scalar_length c : length (utf8_scalar c) = u8 c.
Proof.
  unfold utf8_scalar, u8. destruct (c <? 128), (c <? 2048), (c <? 65536); reflexivity.
Qed.
Lemma u8_pos c : 1 <= u8 c.
Proof. unfold u8. destruct (c <? 128), (c <? 2048), (c <? 65536); lia. Qed.
Lemma utf8_length x : length (utf8 x) = utf8len x.
Proof.
  induction x as [|c x IH]; [reflexivity|]. unfold utf8 in *. cbn [map concat utf8len].
  now rewrite length_app, IH, scalar_length.
Qed.

(* ---------- The four forms of a scalar ---------- *)
(* One lemma per form: 65536 and 262144 in one goal would be compared in unary. *)
Lemma m64 x : x mod 64 < 64.
Proof. apply Nat.mod_upper_bound. discriminate. Qed.
Lemma read1 c : c < 128 -> sc_width (byte_nat (byte c)) = 1 /\ sc_value [byte c] = c.
Proof.
  intro H. unfold sc_width, sc_value. cbn [map]. rewrite byte_small by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) H). now split.
Qed.
Lemma read2 c : 2 <= c / 64 -> c / 64 < 32 ->
  sc_width (byte_nat (byte (192 + c / 64))) = 2 /\
  sc_value [byte (192 + c / 64); byte (128 + c mod 64)] = c.
Proof.
  intros L H. pose proof (Nat.div_mod_eq c 64) as D0. pose proof (m64 c) as M0.
  unfold sc_width, sc_value. cbn [map]. rewrite !byte_small by lia.
  rewrite (proj2 (Nat.ltb_ge (192 + c / 64) 128)),
    (proj2 (Nat.ltb_lt (192 + c / 64) 224)) by lia.
  split; [reflexivity|lia].
Qed.
Lemma read3 c : c / 64 / 64 < 16 ->
  sc_width (byte_nat (byte (224 + c / 64 / 64))) = 3 /\
  sc_value [byte (224 + c / 64 / 64); byte (128 + (c / 64) mod 64);
            byte (128 + c mod 64)] = c.
Proof.
  intro H. pose proof (Nat.div_mod_eq c 64) as D0. pose proof (m64 c) as M0.
  pose proof (Nat.div_mod_eq (c / 64) 64) as D1. pose proof (m64 (c / 64)) as M1.
  unfold sc_width, sc_value. cbn [map]. rewrite !byte_small by lia.
  rewrite (proj2 (Nat.ltb_ge (224 + c / 64 / 64) 128)),
    (proj2 (Nat.ltb_ge (224 + c / 64 / 64) 224)),
    (proj2 (Nat.ltb_lt (224 + c / 64 / 64) 240)) by lia.
  split; [reflexivity|]. replace 4096 with (64 * 64) by reflexivity. lia.
Qed.
Lemma read4 c : c / 64 / 64 / 64 < 5 ->
  sc_width (byte_nat (byte (240 + c / 64 / 64 / 64))) = 4 /\
  sc_value [byte (240 + c / 64 / 64 / 64); byte (128 + (c / 64 / 64) mod 64);
            byte (128 + (c / 64) mod 64); byte (128 + c mod 64)] = c.
Proof.
  intro H. pose proof (Nat.div_mod_eq c 64) as D0. pose proof (m64 c) as M0.
  pose proof (Nat.div_mod_eq (c / 64) 64) as D1. pose proof (m64 (c / 64)) as M1.
  pose proof (Nat.div_mod_eq (c / 64 / 64) 64) as D2. pose proof (m64 (c / 64 / 64)) as M2.
  unfold sc_width, sc_value. cbn [map]. rewrite !byte_small by lia.
  rewrite (proj2 (Nat.ltb_ge (240 + c / 64 / 64 / 64) 128)),
    (proj2 (Nat.ltb_ge (240 + c / 64 / 64 / 64) 224)),
    (proj2 (Nat.ltb_ge (240 + c / 64 / 64 / 64) 240)) by lia.
  split; [reflexivity|]. replace 262144 with (64 * 64 * 64) by reflexivity.
  replace 4096 with (64 * 64) by reflexivity. lia.
Qed.
Lemma div12 c : c / 2 ^ 12 = c / 64 / 64.
Proof. rewrite Nat.Div0.div_div. f_equal. Qed.
Lemma div18 c : c / 2 ^ 18 = c / 64 / 64 / 64.
Proof. rewrite !Nat.Div0.div_div. f_equal. Qed.
(* The first byte tells the number of bytes, the bits give the scalar. *)
Lemma scalar_read c : scalar c -> exists a t, utf8_scalar c = a :: t /\
  sc_width (byte_nat a) = length (a :: t) /\ sc_value (a :: t) = c.
Proof.
  intros [Hmax _]. unfold utf8_scalar. rewrite div12, div18. change (2 ^ 6) with 64.
  destruct (Nat.ltb_spec c 128) as [E1|E1].
  { eexists _, _. split; [reflexivity|exact (read1 c E1)]. }
  destruct (Nat.ltb_spec c 2048) as [E2|E2].
  { eexists _, _. split; [reflexivity|]. apply read2.
    - apply Nat.div_le_lower_bound; lia.
    - apply Nat.Div0.div_lt_upper_bound; lia. }
  destruct (Nat.ltb_spec c 65536) as [E3|_]; eexists _, _; (split; [reflexivity|]).
  - apply read3. do 2 apply Nat.Div0.div_lt_upper_bound. exact E3.
  - apply read4. do 3 apply Nat.Div0.div_lt_upper_bound.
    eapply Nat.lt_le_trans; [exact Hmax|]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
Lemma pScalar_read c r : scalar c -> pScalar (utf8_scalar c ++ r) = Some (c, r).
Proof.
  intro H. destruct (scalar_read c H) as (a & t & E & W & V). rewrite <- E in W, V.
  assert (X : pScalar (utf8_scalar c ++ r) =
              pScalarN (sc_width (byte_nat a)) (utf8_scalar c ++ r))
    by (rewrite E; reflexivity).
  rewrite X, W. unfold pScalarN. rewrite take_app. cbn [bind].
  rewrite V, (proj2 (scalarb_spec c) H), (proj2 (beqb_eq _ _) eq_refl). reflexivity.
Qed.
Lemma pScalar_inv b c r : pScalar b = Some (c, r) -> scalar c /\ b = utf8_scalar c ++ r.
Proof.
  unfold pScalar. destruct b as [|a b]; [discriminate|].
  generalize (sc_width (byte_nat a)) (a :: b). clear a b. intros n b.
  unfold pScalarN. destruct (take n b) as [[h t]|] eqn:T; [|discriminate]. cbn [bind].
  destruct (scalarb (sc_value h) && beqb (utf8_scalar (sc_value h)) h) eqn:K; [|discriminate].
  intro H. injection H as <- <-. apply andb_prop in K as [S B].
  apply scalarb_spec in S. apply beqb_eq in B. apply take_inv in T as [_ T].
  split; [exact S|]. now rewrite B.
Qed.

(* ---------- A text ---------- *)
Lemma scalars_read x : forall f, length (utf8 x) <= f -> valid x ->
  scalars f (utf8 x) = Some x.
Proof.
  induction x as [|c x IH]; intros f L V; [now destruct f|].
  inversion V as [|? ? Hc Hx]; subst.
  unfold utf8 in *. cbn [map concat] in *. rewrite length_app, scalar_length in L.
  pose proof (u8_pos c). destruct f as [|f]; [lia|].
  destruct (scalar_read c Hc) as (a & t & E & _).
  replace (scalars (S f) (utf8_scalar c ++ concat (map utf8_scalar x))) with
    (match pScalar (utf8_scalar c ++ concat (map utf8_scalar x)) with
     | Some (d, r) => option_map (cons d) (scalars f r)
     | None => None
     end) by (rewrite E; reflexivity).
  rewrite (pScalar_read c _ Hc), IH by (assumption || lia). reflexivity.
Qed.
Lemma scalars_inv f : forall b x, scalars f b = Some x -> valid x /\ utf8 x = b.
Proof.
  induction f as [|f IH]; intros [|a b] x H; cbn [scalars] in H; try discriminate;
    try (injection H as <-; split; [constructor|reflexivity]).
  destruct (pScalar (a :: b)) as [[c r]|] eqn:E; [|discriminate].
  destruct (scalars f r) as [x'|] eqn:R; [|discriminate].
  cbn [option_map] in H. injection H as <-.
  apply pScalar_inv in E as [S ->]. apply IH in R as [V <-].
  split; [now constructor|reflexivity].
Qed.
(* The texts that are read are those of the accepted validb. *)
Lemma scalars_spec b x : scalars (length b) b = Some x <-> validb x = true /\ utf8 x = b.
Proof.
  rewrite validb_spec. split; [apply scalars_inv|].
  intros [V <-]. now apply scalars_read.
Qed.
Lemma laws_text P : Laws P fText pText.
Proof.
  destruct (laws_bytes P) as [B1 B2]. split.
  - intros HP x r [V L]. cbn [enc fText]. rewrite <- utf8_length in L |- *. unfold pText.
    rewrite (B1 HP (utf8 x) r L : pBytes ((be 8 (length (utf8 x)) ++ utf8 x) ++ r) = _).
    cbn [bind]. apply validb_spec in V. now rewrite (proj2 (scalars_spec _ x) (conj V eq_refl)).
  - intros b x r H. unfold pText in H.
    destruct (pBytes b) as [[h t]|] eqn:E; [|discriminate]. cbn [bind] in H.
    destruct (scalars (length h) h) as [y|] eqn:S; [|discriminate]. injection H as <- <-.
    apply B2 in E as [L ->]. apply scalars_spec in S as [V <-]. apply validb_spec in V.
    cbn [enc Enc fText fBytes] in *. rewrite <- utf8_length. now repeat split.
Qed.
