(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proofs of the goals Gat1-Gat3 of GoalsGateA.v about gate_valid_policy, page_contains and
   gate_valid_skeleton of gen/. The arguments about what a mutant changes stand inside the
   theorem that must reject it: one iteration of the loop over the rules in Gat1, the comparison
   with n_max in Gat3. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg PolicyTypes PolicyAlg W2Types InputSpec InputAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs ReprAdmitQ GoalsAdmitQ Loops PageProofs ReprGateA GoalsGateA
  SeenProofs WidthProofs.

(*** Gat1. valid_policy *)

Theorem Gat1_holds : Gat1.
Proof.
  intros s pi D k K. unfold policy_size in K. set (rules := pi.(policy_Policy_rules)) in *.
  assert (Loop : gate_valid_policy_loop k (alloc_vec_Vec_to_list rules) (alloc_vec_Vec_new _) =
    Ok (ManifestAlg.nodupb ManifestAlg.id_eqb
          (map PolicyTypes.rid (map absRule (alloc_vec_Vec_to_list rules))) &&
        forallb (fun r => PolicyTypes.rule_from r <? PolicyTypes.rule_until r)
          (map absRule (alloc_vec_Vec_to_list rules)))).
  { rewrite map_map, forallb_map.
    apply (collects (T := idris_core_RuleId_t) _ absNum policy_Rule_rid _
      gate_valid_policy_loop 0 eq_RuleId).
    - reflexivity.
    - intros n r l seen b _ Listed.
      change (gate_valid_policy_loop (S n) (r :: l) seen) with
        (b <- snapshot_listed idris_core_RuleId_Insts_CoreCmpPartialEqRuleId n
           (alloc_vec_Vec_deref seen) r.(policy_Rule_rid);
         if b then Ok false
         else if scalar_leb r.(policy_Rule_until) r.(policy_Rule_from) then Ok false
         else seen' <- alloc_vec_Vec_push seen r.(policy_Rule_rid);
              gate_valid_policy_loop n l seen').
      cbn [absRule PolicyTypes.rule_from PolicyTypes.rule_until].
      rewrite Listed, num_leb, Nat.ltb_antisym, negb_involutive. cbn [bind].
      destruct b, (_ <=? _); reflexivity.
    - exact (vlen_fits rules).
    - change (length (alloc_vec_Vec_to_list rules)) with (vlen rules). lia. }
  unfold gate_valid_policy, PolicyAlg.wf_policy. rewrite (policy_widths s pi D), num_eqb.
  change (num 0%u64) with 0. cbn [absP PolicyTypes.ttl PolicyTypes.iss PolicyTypes.rules].
  fold rules. destruct (Nat.eqb_spec (num pi.(policy_Policy_delta)) 0) as [->|N];
    [rewrite andb_false_r; reflexivity|].
  rewrite (proj2 (Nat.leb_le 1 _)) by lia.
  pose proof (checked_add_num pi.(policy_Policy_iss) pi.(policy_Policy_delta)) as Sum.
  destruct (U64_checked_add _ _) as [stop|].
  - rewrite <- Sum, num_b_num. cbn [andb]. rewrite andb_true_r. exact Loop.
  - rewrite (num_b_exceeds _ Sum), !andb_false_r. reflexivity.
Qed.

(*** Gat2. contains *)

Theorem Gat2_holds : Gat2.
Proof. intros pi t. exact (contains _ _ _). Qed.

(*** Gat3. valid_skeleton, and the context *)

(* No item of Rust is the translation of a quote, which must stand after it. *)
Lemma no_translations items i : InputAlg.earlier_qb (map absSItem items) i = true.
Proof.
  unfold InputAlg.earlier_qb. rewrite nth_error_map.
  destruct (nth_error items i) as [[q|pid tag body]|]; reflexivity.
Qed.

Theorem Gat3_holds : Gat3.
Proof.
  intros s D. split; [|intro c; exact (context_widths s c D)].
  intros n_max [uid items] k K. cbn [gate_Skeleton_items] in K.
  assert (Loop : gate_valid_skeleton_loop k (alloc_vec_Vec_to_list items) (alloc_vec_Vec_new _) =
    Ok (ManifestAlg.nodupb ManifestAlg.id_eqb
      (map InputSpec.pid (map absSItem (alloc_vec_Vec_to_list items))))).
  { set (key := fun i => match i with
      | Gate_SkeletonItem_Quote q => q.(admit_QuoteItem_pid)
      | Gate_SkeletonItem_Unknown pid _ _ => pid
      end).
    rewrite (collects (T := idris_core_PropId_t) _ absNum key (fun _ => true)
      gate_valid_skeleton_loop 0 eq_PropId).
    - rewrite (proj2 (forallb_forall _ _) (fun _ _ => eq_refl)), andb_true_r, map_map.
      do 2 f_equal. apply map_ext. intros [q|pid tag body]; reflexivity.
    - reflexivity.
    - intros n i l seen b _ Listed.
      change (gate_valid_skeleton_loop (S n) (i :: l) seen) with
        (pid <- match i with
           | Gate_SkeletonItem_Quote q => Ok q.(admit_QuoteItem_pid)
           | Gate_SkeletonItem_Unknown pid _ _ => Ok pid
           end;
         b <- snapshot_listed idris_core_PropId_Insts_CoreCmpPartialEqPropId n
           (alloc_vec_Vec_deref seen) pid;
         if b then Ok false
         else seen' <- alloc_vec_Vec_push seen pid; gate_valid_skeleton_loop n l seen').
      replace (match i with _ => _ end) with (Ok (key i)) by (destruct i; reflexivity).
      cbn [bind]. rewrite Listed. destruct b; reflexivity.
    - exact (vlen_fits items).
    - change (length (alloc_vec_Vec_to_list items)) with (vlen items). lia. }
  unfold gate_valid_skeleton, InputAlg.wf_unit. cbv zeta.
  cbn [absSk gate_Skeleton_items gate_Skeleton_uid W2Types.sk_items W2Types.sk_uid].
  rewrite (forallb_all _ _ _ (item_widths s D)), num_b_absNum, length_map,
    (proj2 (forallb_forall _ _) (fun i _ => no_translations _ i)).
  destruct (vec_len_u64 items) as (n & -> & N). cbn [bind]. rewrite num_ltb, N.
  change (length (alloc_vec_Vec_to_list items)) with (vlen items).
  rewrite num_b_vlen, Nat.ltb_antisym. destruct (vlen items <=? num n_max); cbn [negb andb].
  - rewrite andb_true_r. exact Loop.
  - rewrite andb_false_r. reflexivity.
Qed.
