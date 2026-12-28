(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proof of the goal Snp6 of GoalsGateA.v about snapshot_anchored of gen/. The loop over the
   Anchors is an instance of collects of SeenProofs.v, whose test is K5 of a listing with one
   Anchor. The argument about what a mutant changes, the start of found in supported, stands
   inside the theorem. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr GoalsAdmitQ Loops ReprGateA GoalsGateA SeenProofs WidthProofs FrameProofs.

Theorem Snp6_holds : Snp6.
Proof.
  intros a l v Fs k Kk.
  (* supported: K5 for one Anchor. *)
  assert (Supported : forall x k, S (length l) <= k ->
    snapshot_supported k x v = Ok (ManifestAlg.k5b (listing l [x]))).
  { clear a k Kk. intros a k Kk.
    set (stop := num a.(manifest_Anchor_off) + num a.(manifest_Anchor_len)).
    set (same := fun e => ManifestAlg.id_eqb (Types.erev e)
      (@absDigest Types.RevTag a.(manifest_Anchor_rev))).
    set (fits := fun e => if same e then
      ManifestAlg.opt_b (fun L => stop <=? L) (Types.rlen e) else true).
    replace (ManifestAlg.k5b (listing l [a])) with
      ((1 <=? num a.(manifest_Anchor_len)) && (ManifestAlg.num_b stop &&
        (existsb same (map absE l) && forallb fits (map absE l)))) by (symmetry; apply andb_true_r).
    unfold snapshot_supported. cbv zeta. rewrite num_eqb. change (num 0%u64) with 0.
    destruct (Nat.eqb_spec (num a.(manifest_Anchor_len)) 0) as [->|Len]; [reflexivity|].
    rewrite (proj2 (Nat.leb_le _ _)) by lia.
    pose proof (checked_add_num a.(manifest_Anchor_off) a.(manifest_Anchor_len)) as Stop.
    fold stop in Stop.
    destruct (U64_checked_add _ _) as [last|]; [|rewrite (num_b_exceeds _ Stop); reflexivity].
    rewrite <- Stop, num_b_num.
    cbn [andb]. change (snapshot_supported_loop k (slice_to_list v) a.(manifest_Anchor_rev) last
      false = Ok ((false || existsb same (map absE l)) && forallb fits (map absE l))).
    generalize false as found. revert k Kk.
    induction Fs as [|e f l' m F Fs IH]; intros [|k] Kk found; cbn [length] in Kk; try lia.
    - cbn. rewrite orb_false_r, andb_true_r. reflexivity.
    - cbn [snapshot_supported_loop].
      change (core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next _) with
        (Ok (Some f, m)).
      cbn [bind map existsb forallb]. rewrite (frame_rev _ _ F), (eq_RevId _ _ : _ = _).
      change (ManifestAlg.id_eqb _ _) with (same (absE e)). unfold fits at 1.
      destruct (same (absE e)); cbn [bind orb]; [|rewrite IH by lia; reflexivity].
      rewrite within_num, (frame_rlen _ _ F), Stop.
      change (option_map num e.(manifest_Entry_rlen)) with (Types.rlen (absE e)).
      destruct (ManifestAlg.opt_b _ _); cbn [bind]; [|rewrite andb_false_r; reflexivity].
      rewrite IH by lia. rewrite orb_true_r. reflexivity. }
  change (snapshot_anchored k a v) with (snapshot_anchored_loop k (slice_to_list a) v
    (alloc_vec_Vec_new idris_core_AnchorId_t)).
  rewrite (collects (T := idris_core_AnchorId_t) _ absDigest manifest_Anchor_aid
    (fun x => ManifestAlg.k5b (listing l [x])) (fun k m seen => snapshot_anchored_loop k m v seen)
    (S (length l)) eq_AnchorId).
  - f_equal. f_equal.
    + unfold ManifestAlg.k1b. cbn [listing Types.entries Types.anchors map ManifestAlg.nodupb andb].
      rewrite map_map. reflexivity.
    + unfold ManifestAlg.k5b. cbn [listing Types.entries Types.anchors map]. rewrite forallb_map.
      apply forallb_ext. intro x. apply andb_true_r.
  - reflexivity.
  - intros n x m seen b N Listed. change (snapshot_anchored_loop (S n) (x :: m) v seen) with
      (b <- snapshot_listed idris_core_AnchorId_Insts_CoreCmpPartialEqAnchorId n
         (alloc_vec_Vec_deref seen) x.(manifest_Anchor_aid);
       if b then Ok false
       else
         b <- snapshot_supported n x v;
         if b then seen' <- alloc_vec_Vec_push seen x.(manifest_Anchor_aid);
           snapshot_anchored_loop n m v seen'
         else Ok false).
    rewrite Listed, (Supported x n N). cbn [bind].
    destruct b, (ManifestAlg.k5b _); reflexivity.
  - exact (proj1 (Z.leb_le _ _) (proj2_sig a)).
  - lia.
Qed.
