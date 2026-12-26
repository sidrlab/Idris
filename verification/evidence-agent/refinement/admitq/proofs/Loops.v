(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: what the proofs about gen/ have in common: the numbers of machine integers, `==` of
   identifiers, and the bound k on the iterations of a loop. Of gen/ only the instances of
   PartialEq are named here, so a mutant of a function of the crate does not reach this file. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
From Idris Require Types ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs LookupProofs ReprAdmitQ.

(*** Machine integers *)

Lemma num_Z {ty} (x : scalar ty) : Z.of_nat (num x) = to_Z x.
Proof. apply Z2Nat.id, to_Z_bounds. Qed.

Lemma num_eqb {ty} (x y : scalar ty) : scalar_eqb x y = (num x =? num y).
Proof.
  apply eq_true_iff_eq. unfold scalar_eqb. rewrite Z.eqb_eq, Nat.eqb_eq, <- !num_Z. lia.
Qed.
Lemma num_leb {ty} (x y : scalar ty) : scalar_leb x y = (num x <=? num y).
Proof.
  apply eq_true_iff_eq. unfold scalar_leb. rewrite Z.leb_le, Nat.leb_le, <- !num_Z. lia.
Qed.
Lemma num_ltb {ty} (x y : scalar ty) : scalar_ltb x y = (num x <? num y).
Proof.
  apply eq_true_iff_eq. unfold scalar_ltb. rewrite Z.ltb_lt, Nat.ltb_lt, <- !num_Z. lia.
Qed.

(*** `==` of identifiers *)

(* The instance inst compares as the model does the images under f. *)
Definition eq_agrees {T tag} (inst : core_cmp_PartialEq_t T T) (f : T -> Types.Id tag) : Prop :=
  forall x y, inst.(core_cmp_PartialEq_t_eq) x y = Ok (ManifestAlg.id_eqb (f x) (f y)).

Lemma id_eqb_sym {tag} (x y : Types.Id tag) : ManifestAlg.id_eqb x y = ManifestAlg.id_eqb y x.
Proof. apply Nat.eqb_sym. Qed.

Lemma eq_digest {tag} (x y : idris_core_Digest_t) :
  idris_core_Digest_Insts_CoreCmpPartialEqDigest_eq x y =
    Ok (ManifestAlg.id_eqb (@absDigest tag x) (absDigest y)).
Proof.
  destruct (array_eq_u8 x y) as (c & R & C). refine (eq_trans R _). f_equal.
  apply eq_true_iff_eq. rewrite C. unfold ManifestAlg.id_eqb. rewrite Nat.eqb_eq.
  split; [intros ->; reflexivity|].
  intro H. exact (absDigest_inj (tag := tag) _ _ (f_equal Types.mkId H)).
Qed.

Lemma eq_RevId : eq_agrees (tag := Types.RevTag)
  idris_core_RevId_Insts_CoreCmpPartialEqRevId absDigest.
Proof. exact eq_digest. Qed.
Lemma eq_EvId : eq_agrees (tag := Types.EvTag)
  idris_core_EvId_Insts_CoreCmpPartialEqEvId absDigest.
Proof. exact eq_digest. Qed.
Lemma eq_AnchorId : eq_agrees (tag := Types.AnchorTag)
  idris_core_AnchorId_Insts_CoreCmpPartialEqAnchorId absDigest.
Proof. exact eq_digest. Qed.

Lemma eq_BasisId : eq_agrees (tag := Types.BasisTag)
  idris_core_BasisId_Insts_CoreCmpPartialEqBasisId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_SubjId : eq_agrees (tag := Types.SubjTag)
  idris_core_SubjId_Insts_CoreCmpPartialEqSubjId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_TerrId : eq_agrees (tag := Types.TerrTag)
  idris_core_TerrId_Insts_CoreCmpPartialEqTerrId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_PurpId : eq_agrees (tag := Types.PurpTag)
  idris_core_PurpId_Insts_CoreCmpPartialEqPurpId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_ProvId : eq_agrees (tag := Types.ProvTag)
  idris_core_ProvId_Insts_CoreCmpPartialEqProvId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.

(*** The bound k *)

(* What a returns, b returns too. A larger bound k gives such a b: an iteration that was not
   reached can only turn OutOfFuel into something else. *)
Definition extends {A} (a b : result A) : Prop := forall r, a = Ok r -> b = Ok r.

Lemma extends_refl {A} (a : result A) : extends a a.
Proof. intros r H. exact H. Qed.

Lemma extends_fail {A} e (b : result A) : extends (Fail_ e) b.
Proof. intros r H. discriminate H. Qed.

Lemma extends_bind {A B} (a a' : result A) (f f' : A -> result B) :
  extends a a' -> (forall x, extends (f x) (f' x)) -> extends (bind a f) (bind a' f').
Proof.
  intros E F r H. destruct a as [x|e]; [|discriminate H].
  rewrite (E x eq_refl). exact (F x r H).
Qed.

(* For two copies of one body with different bounds: goes through it in step, and closes the
   calls of other functions and of the loop itself by the hypotheses and by the base extends. *)
Create HintDb extends.
Ltac extends_body := cbv zeta; repeat first
  [ apply extends_refl
  | apply extends_fail
  | solve [auto with extends arith]
  | apply extends_bind; [|intro]
  | match goal with |- extends (match ?x with _ => _ end) _ => destruct x end ].
