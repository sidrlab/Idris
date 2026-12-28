(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: the widths that the model asks of its numbers and digests hold of every value of Rust:
   a u64 is less than 2^64, the length of a Vec too, a digest has the 32 bytes of the scheme.
   So Rust has no code for them. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextSpec ManifestAlg ManifestRefl PolicyAlg W2Types InputSpec InputAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr Goals ReprProofs ReprAdmitQ GoalsAdmitQ Loops ReprGateA GoalsGateA.

(*** Numbers and digests *)

Lemma num_b_Z n : ManifestAlg.num_b n = true <-> (Z.of_nat n <= u64_max)%Z.
Proof.
  rewrite ManifestRefl.num_b_ref. unfold TextSpec.bounded, TextSpec.bounded_width.
  rewrite Nat2Z.inj_lt, Nat2Z.inj_pow. change (Z.of_nat 2 ^ Z.of_nat 64)%Z with (u64_max + 1)%Z.
  lia.
Qed.

Lemma num_b_num (x : u64) : ManifestAlg.num_b (num x) = true.
Proof. apply num_b_Z. rewrite num_Z. exact (proj2 (to_Z_bounds x)). Qed.

(* As the sum of which checked_add gives None. *)
Lemma num_b_exceeds n : (forall x : u64, num x < n) -> ManifestAlg.num_b n = false.
Proof.
  intro H. apply not_true_iff_false. rewrite num_b_Z. specialize (H core_num_U64_MAX).
  apply Nat2Z.inj_lt in H. rewrite num_Z in H.
  change (to_Z core_num_U64_MAX) with u64_max in H. lia.
Qed.

Lemma num_b_absNum {tag} (x : u64) : ManifestAlg.num_b (Types.id_nat (@absNum tag x)) = true.
Proof. exact (num_b_num x). Qed.

Lemma vlen_fits {T} (v : alloc_vec_Vec T) : (Z.of_nat (vlen v) <= usize_max)%Z.
Proof. exact (proj1 (Z.leb_le _ _) (vec_fits v)). Qed.

Lemma num_b_vlen {T} (v : alloc_vec_Vec T) : ManifestAlg.num_b (vlen v) = true.
Proof. apply num_b_Z. exact (vlen_fits v). Qed.

Lemma dig_b_absDigest s : digests_agree s -> forall tag (d : idris_core_Digest_t),
  ManifestAlg.dig_b s (Types.id_nat (@absDigest tag d)) = true.
Proof.
  intros D tag d. apply ManifestRefl.dig_b_ref.
  unfold TextSpec.bounded_digest, TextSpec.bounded_width. rewrite D.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow. exact (R2_digest_bound_holds d).
Qed.

(*** Options and lists *)

Lemma opt_b_map {A B} (g : B -> bool) (f : A -> B) o : (forall x, g (f x) = true) ->
  ManifestAlg.opt_b g (option_map f o) = true.
Proof. intro H. destruct o; [apply H|reflexivity]. Qed.

Lemma forallb_map {A B} (g : B -> bool) (f : A -> B) l :
  forallb g (map f l) = forallb (fun x => g (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map forallb]. rewrite IH. reflexivity. Qed.

Lemma forallb_all {A B} (g : B -> bool) (f : A -> B) l : (forall x, g (f x) = true) ->
  forallb g (map f l) = true.
Proof. intro H. rewrite forallb_map. apply forallb_forall. intros x _. apply H. Qed.

Lemma bounded_listb_vec {A B} (g : B -> bool) (f : A -> B) (v : alloc_vec_Vec A) :
  (forall x, g (f x) = true) ->
  PolicyAlg.bounded_listb g (map f (alloc_vec_Vec_to_list v)) = true.
Proof.
  intro H. unfold PolicyAlg.bounded_listb. rewrite length_map.
  apply andb_true_intro. split; [exact (num_b_vlen v)|exact (forallb_all _ _ _ H)].
Qed.

Lemma bounded_patb_pat {T tag} (g : nat -> bool) (f : T -> Types.Id tag) p :
  (forall x, g (Types.id_nat (f x)) = true) -> PolicyAlg.bounded_patb g (absPat f p) = true.
Proof. intro H. destruct p as [|l]; [reflexivity|]. exact (bounded_listb_vec _ _ l H). Qed.

Lemma bounded_revlistb_rev {T tag} (g : nat -> bool) (f : T -> Types.Id tag)
  (v : alloc_vec_Vec (T * idris_core_Time_t)) : (forall x, g (Types.id_nat (f x)) = true) ->
  PolicyAlg.bounded_revlistb g (absRev f (alloc_vec_Vec_to_list v)) = true.
Proof.
  intro H. apply bounded_listb_vec. intros [x t].
  apply andb_true_intro. split; [apply H|apply num_b_num].
Qed.

(* A conjunction of widths of the fields of an image, each by one of the lemmas above. *)
Create HintDb widths.
#[export] Hint Resolve num_b_num num_b_absNum num_b_vlen dig_b_absDigest opt_b_map
  bounded_listb_vec bounded_patb_pat bounded_revlistb_rev : widths.
Ltac widths := cbn [absP absRule absAuth absC absItem absSItem InputSpec.pid
    PolicyTypes.policy_id PolicyTypes.iss PolicyTypes.ttl PolicyTypes.rules PolicyTypes.rvb
    PolicyTypes.rvo PolicyTypes.rve PolicyTypes.rva PolicyTypes.auth PolicyTypes.rid
    PolicyTypes.rule_subj PolicyTypes.rule_obj PolicyTypes.rule_ter PolicyTypes.rule_pur
    PolicyTypes.rule_prv PolicyTypes.rule_basis PolicyTypes.rule_from PolicyTypes.rule_until
    PolicyTypes.auth_reviewer PolicyTypes.auth_key PolicyTypes.auth_proto PolicyTypes.auth_tl
    PolicyTypes.auth_from PolicyTypes.auth_until PolicyTypes.auth_revoked
    W2Types.c_subj W2Types.c_ter W2Types.c_pur W2Types.c_loc W2Types.c_sel];
  repeat match goal with |- (_ && _) = true => apply andb_true_intro; split end;
  auto with widths.

(*** The policy, the context, an item *)

Lemma rule_widths s : digests_agree s -> forall r, PolicyAlg.bounded_ruleb s (absRule r) = true.
Proof. intros D r. unfold PolicyAlg.bounded_ruleb. widths. Qed.

Lemma auth_widths s : digests_agree s -> forall a, PolicyAlg.bounded_authb s (absAuth a) = true.
Proof. intros D a. unfold PolicyAlg.bounded_authb. widths. Qed.

Lemma policy_widths s pi : digests_agree s -> PolicyAlg.bounded_policyb s (absP pi) = true.
Proof.
  intro D. pose proof (rule_widths s D). pose proof (auth_widths s D).
  unfold PolicyAlg.bounded_policyb. widths.
Qed.

Lemma context_widths s c : digests_agree s -> InputAlg.wf_c s (absC c) = true.
Proof. intro D. unfold InputAlg.wf_c. widths. Qed.

Lemma item_widths s : digests_agree s -> forall i, InputAlg.bounded_itemb s (absSItem i) = true.
Proof.
  intros D [q|pid tag body]; unfold InputAlg.bounded_itemb; widths.
  - apply opt_b_map. intro p. exact (dig_b_absDigest s D _ _).
  - rewrite length_map. exact (num_b_vlen body).
Qed.
