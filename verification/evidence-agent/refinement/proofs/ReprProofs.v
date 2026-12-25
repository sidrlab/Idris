(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: proofs of the goals R of Goals.v. R1: two values of Rust with the same image in the
   model are the same value, so the relation of Repr.v loses nothing. R2: which values of the
   model are images. *)
From Stdlib Require Import ZArith List Bool Eqdep_dec Lia.
Import ListNotations.
From Idris Require Types TextSpec.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr Goals.

(*** Values of the library *)

(* A value of the library is its content with a boolean equation about it. Such equations
   have one proof, so values with the same content are equal. *)
Lemma content_inj {A} (f : A -> bool) (x y : {a : A | f a = true}) :
  proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as [x p], y as [y q]. cbn. intros <-. f_equal. apply UIP_dec, bool_dec.
Qed.

Lemma to_Z_bounds {ty} (x : scalar ty) : (0 <= to_Z x <= scalar_max ty)%Z.
Proof.
  destruct x as [z H]. cbn. apply andb_true_iff in H. destruct H as [L U].
  split; apply Z.leb_le; assumption.
Qed.

Lemma num_inj {ty} (x y : scalar ty) : num x = num y -> x = y.
Proof.
  intro H. apply content_inj. apply Z2Nat.inj; [apply to_Z_bounds ..|exact H].
Qed.

Lemma char_nonneg (c : char) : (0 <= char_to_Z c)%Z.
Proof.
  destruct c as [z H]. cbn. apply andb_true_iff in H. destruct H as [H _].
  apply andb_true_iff in H. destruct H as [H _]. apply Z.leb_le. exact H.
Qed.

Lemma char_inj (c d : char) : Z.to_nat (char_to_Z c) = Z.to_nat (char_to_Z d) -> c = d.
Proof.
  intro H. apply content_inj. apply Z2Nat.inj; [apply char_nonneg ..|exact H].
Qed.

Lemma map_inj {A B} (f : A -> B) : (forall x y, f x = f y -> x = y) ->
  forall l m, map f l = map f m -> l = m.
Proof.
  intros F l. induction l as [|x l IH]; intros [|y m] H; try discriminate H; [reflexivity|].
  injection H as E H. f_equal; [apply F, E|apply IH, H].
Qed.

Lemma option_map_inj {A B} (f : A -> B) : (forall x y, f x = f y -> x = y) ->
  forall o p, option_map f o = option_map f p -> o = p.
Proof.
  intros F [x|] [y|] H; try discriminate H; [|reflexivity].
  injection H as E. f_equal. apply F, E.
Qed.

(*** Digests *)

(* Two numbers written with equally many bytes: the last byte is the remainder by 256. *)
Lemma be_Z_inj : forall (l m : list u8) a b, length l = length m ->
  fold_left (fun acc x => 256 * acc + to_Z x)%Z l a =
  fold_left (fun acc x => 256 * acc + to_Z x)%Z m b -> a = b /\ l = m.
Proof.
  induction l as [|x l IH]; intros [|y m] a b L H; try discriminate L; [split; auto|].
  injection L as L. destruct (IH m _ _ L H) as [E ->].
  pose proof (to_Z_bounds x) as X. pose proof (to_Z_bounds y) as Y.
  change (scalar_max U8) with 255%Z in X, Y.
  split; [lia|]. f_equal. apply content_inj. change (to_Z x = to_Z y). lia.
Qed.

Lemma be_Z_nonneg : forall (l : list u8) a, (0 <= a)%Z ->
  (0 <= fold_left (fun acc x => 256 * acc + to_Z x)%Z l a)%Z.
Proof.
  induction l as [|x l IH]; intros a A; [exact A|].
  apply IH. pose proof (to_Z_bounds x). lia.
Qed.

Lemma array_length {T n} (a : array T n) : Z.of_nat (length (array_to_list a)) = to_Z n.
Proof. destruct a as [l H]. apply Z.eqb_eq. exact H. Qed.

Theorem R1_digest_holds : R1_digest.
Proof.
  intros d e. unfold digest_num. split; [|intros ->; reflexivity].
  intro H. apply Z2Nat.inj in H; [|apply be_Z_nonneg; reflexivity ..].
  apply be_Z_inj in H; [exact (proj2 H)|].
  apply Nat2Z.inj. rewrite !array_length. reflexivity.
Qed.

Lemma absDigest_inj {tag} (d e : idris_core_Digest_t) :
  @absDigest tag d = @absDigest tag e -> d = e.
Proof.
  intro H. apply content_inj. apply R1_digest_holds. exact (f_equal Types.id_nat H).
Qed.

(*** Entries, anchors, manifests *)

Lemma absText_inj (v w : alloc_vec_Vec char) : absText v = absText w -> v = w.
Proof. intro H. apply content_inj. exact (map_inj _ char_inj _ _ H). Qed.

(* Field by field: the projection of the model at each place gives the field of Rust. *)
Theorem R1_entry_holds : R1_entry.
Proof.
  intros [id rev rlen obj base txt cl cr att orig] [id' rev' rlen' obj' base' txt' cl' cr' att' orig'] H.
  f_equal.
  - exact (absDigest_inj _ _ (f_equal Types.eid H)).
  - exact (absDigest_inj _ _ (f_equal Types.erev H)).
  - exact (option_map_inj _ num_inj _ _ (f_equal Types.rlen H)).
  - exact (absDigest_inj _ _ (f_equal Types.eobj H)).
  - exact (num_inj _ _ (f_equal Types.base H)).
  - exact (absText_inj _ _ (f_equal Types.txt H)).
  - exact (absText_inj _ _ (f_equal Types.cl H)).
  - exact (absText_inj _ _ (f_equal Types.cr H)).
  - apply content_inj. exact (map_inj _ num_inj _ _ (f_equal Types.att H)).
  - exact (absDigest_inj _ _ (f_equal Types.orig H)).
Qed.

Lemma absBasis_inj (a b : manifest_AnchorBasis_t) : absBasis a = absBasis b -> a = b.
Proof.
  destruct a as [method reviewer prov], b as [method' reviewer' prov']. intro H. f_equal.
  - exact (num_inj _ _ (f_equal Types.method H)).
  - refine (option_map_inj _ _ _ _ (f_equal Types.reviewer H)).
    intros r s E. exact (num_inj _ _ (f_equal Types.id_nat E)).
  - exact (absDigest_inj _ _ (f_equal Types.prov H)).
Qed.

Lemma absA_inj (a b : manifest_Anchor_t) : absA a = absA b -> a = b.
Proof.
  destruct a as [aid rev off len fac page label st basis],
    b as [aid' rev' off' len' fac' page' label' st' basis']. intro H. f_equal.
  - exact (absDigest_inj _ _ (f_equal Types.aid H)).
  - exact (absDigest_inj _ _ (f_equal Types.arev H)).
  - exact (num_inj _ _ (f_equal Types.aoff H)).
  - exact (num_inj _ _ (f_equal Types.alen H)).
  - exact (absDigest_inj _ _ (f_equal Types.fac H)).
  - exact (num_inj _ _ (f_equal (fun x => Types.id_nat (Types.page x)) H)).
  - exact (absText_inj _ _ (f_equal Types.label H)).
  - apply (f_equal Types.ast) in H. destruct st, st'; solve [reflexivity|discriminate H].
  - exact (absBasis_inj _ _ (f_equal Types.basis H)).
Qed.

Theorem R1_manifest_holds : R1_manifest.
Proof.
  intros [schema entries anchors] [schema' entries' anchors'] H. f_equal.
  - exact (num_inj _ _ (f_equal Types.schema H)).
  - apply content_inj. exact (map_inj _ R1_entry_holds _ _ (f_equal Types.entries H)).
  - apply content_inj. exact (map_inj _ absA_inj _ _ (f_equal Types.anchors H)).
Qed.

(*** Images: texts and digests *)

(* The bounds of TextSpec.scalar are numerals of nat, too large to compute in unary; lia gets
   their decimal digits instead. *)
Lemma scalar_char_in_S (n : nat) : TextSpec.scalar n <-> char_in_S (Z.of_nat n) = true.
Proof.
  unfold TextSpec.scalar, char_in_S. rewrite !andb_true_iff, negb_true_iff, andb_false_iff.
  rewrite Z.leb_le, Z.ltb_lt, !Z.leb_gt.
  cbv [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. rewrite !Nat.tail_mul_spec. lia.
Qed.

Theorem R2_valid_holds : R2_valid.
Proof.
  intro x. apply Forall_map, Forall_forall. intros c _. apply scalar_char_in_S.
  rewrite Z2Nat.id by apply char_nonneg. exact (proj2_sig c).
Qed.

Theorem R2_text_holds : R2_text.
Proof.
  intros t V L.
  assert (exists l : list char, map (fun c => Z.to_nat (char_to_Z c)) l = t) as [l <-].
  { clear L. induction V as [|n t S _ [l <-]]; [exists []; reflexivity|].
    apply scalar_char_in_S in S. exists (exist _ (Z.of_nat n) S :: l).
    cbn. rewrite Nat2Z.id. reflexivity. }
  rewrite length_map in L. apply Z.leb_le in L. exists (exist _ l L). reflexivity.
Qed.

Lemma be_Z_bound : forall (l : list u8) a,
  (fold_left (fun acc x => 256 * acc + to_Z x) l a < (a + 1) * 256 ^ Z.of_nat (length l))%Z.
Proof.
  induction l as [|x l IH]; intro a; [cbn; lia|].
  cbn [fold_left length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by apply Nat2Z.is_nonneg.
  specialize (IH (256 * a + to_Z x)%Z). pose proof (to_Z_bounds x) as X.
  change (scalar_max U8) with 255%Z in X.
  pose proof (Z.pow_nonneg 256 (Z.of_nat (length l)) ltac:(discriminate)). nia.
Qed.

Theorem R2_digest_bound_holds : R2_digest_bound.
Proof.
  intro d. unfold digest_num. rewrite Z2Nat.id by (apply be_Z_nonneg; reflexivity).
  pose proof (be_Z_bound (array_to_list d) 0) as B. rewrite array_length in B. exact B.
Qed.

(* The last byte of k is the remainder by 256. *)
Lemma be_Z_onto : forall k z, (0 <= z < 256 ^ Z.of_nat k)%Z ->
  exists l, length l = k /\ be_Z l = z.
Proof.
  induction k as [|k IH]; intros z Z; [exists []; split; [reflexivity|cbn in *; lia]|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Z by apply Nat2Z.is_nonneg.
  destruct (IH (z / 256)%Z) as (l & L & E).
  { split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]. }
  pose proof (Z.mod_pos_bound z 256 eq_refl) as M.
  assert (B : scalar_in_bounds U8 (z mod 256) = true)
    by (apply andb_true_iff; rewrite !Z.leb_le; change (scalar_max U8) with 255%Z; lia).
  exists (l ++ [exist _ _ B]). split; [rewrite length_app, L; cbn; lia|].
  unfold be_Z. rewrite fold_left_app. change (256 * be_Z l + z mod 256 = z)%Z. rewrite E.
  symmetry. apply Z.div_mod. discriminate.
Qed.

Theorem R2_digest_holds : R2_digest.
Proof.
  intros n B. destruct (be_Z_onto 32 (Z.of_nat n)) as (l & L & E).
  { split; [apply Nat2Z.is_nonneg|exact B]. }
  assert (F : (Z.of_nat (length l) =? to_Z 32%usize)%Z = true) by (rewrite L; reflexivity).
  exists (exist _ l F). unfold digest_num. cbn [array_to_list proj1_sig]. rewrite E.
  apply Nat2Z.id.
Qed.

(*** The width of usize *)

(* The goals L and Q do not need it: usize_max <= u64_max is enough for them. S does. *)
Theorem R3_holds : R3.
Proof. reflexivity. Qed.
