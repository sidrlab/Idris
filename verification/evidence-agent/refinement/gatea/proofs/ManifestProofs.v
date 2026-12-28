(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proof of the goal Snp7 of GoalsGateA.v about snapshot_well_formed of gen/: the whole of
   step G2, put together from Snp4, Snp5 and Snp6. The conditions of the model that Rust does not
   check hold of every manifest of Rust: K2 by the type char, K6 by definition, K8 by
   WidthProofs.v. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg TextRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs GoalsAdmitQ ReprGateA GoalsGateA WidthProofs PairProofs
  AttestedProofs AnchoredProofs.

Lemma k2_chars m : ManifestAlg.k2b (absM m) = true.
Proof.
  apply forallb_all. intro e. cbn [absE Types.txt Types.cl Types.cr].
  rewrite !(proj2 (TextRefl.validb_spec _) (R2_valid_holds _)). reflexivity.
Qed.

(* K7(a) and K7(b) for one entry, the answer of attested. *)
Definition confirmed gbw (l : list manifest_Entry_t) (e : manifest_Entry_t) : bool :=
  ManifestAlg.k7a (listing [e] []) && forallb (ManifestAlg.k7bpair gbw (absE e)) (map absE l).

(* The conditions of the model in the order of Rust. *)
Lemma wf_K_steps s gbw m : digests_agree s -> texts_fit m ->
  let l := entries_of m in
  let a := alloc_vec_Vec_to_list m.(manifest_Manifest_anchors) in
  ManifestAlg.wf_K s gbw (absM m) = entries_ok gbw l && (forallb (confirmed gbw l) l &&
    (ManifestAlg.k1b (listing [] a) && ManifestAlg.k5b (listing l a))).
Proof.
  intros D T l a. unfold ManifestAlg.wf_K, ManifestAlg.k7b, entries_ok.
  rewrite k2_chars, (manifest_widths s m D T).
  assert (K1 : ManifestAlg.k1b (absM m) =
    ManifestAlg.k1b (listing l []) && ManifestAlg.k1b (listing [] a)).
  { unfold ManifestAlg.k1b. cbn [listing Types.entries Types.anchors map ManifestAlg.nodupb andb].
    rewrite andb_true_r. reflexivity. }
  assert (K7 : forallb (confirmed gbw l) l = ManifestAlg.k7a (absM m) &&
    ManifestAlg.pairb (ManifestAlg.k7bpair gbw) (Types.entries (absM m))).
  { unfold confirmed. rewrite forallb_and. f_equal.
    - unfold ManifestAlg.k7a. cbn [absM listing Types.entries map]. rewrite forallb_map.
      apply forallb_ext. intro e. apply andb_true_r.
    - symmetry. exact (forallb_map _ absE l). }
  rewrite K1, K7. change (ManifestAlg.k3b (listing l [])) with (ManifestAlg.k3b (absM m)).
  change (ManifestAlg.k4b (listing l [])) with (ManifestAlg.k4b (absM m)).
  change (ManifestAlg.k5b (listing l a)) with (ManifestAlg.k5b (absM m)).
  change (Types.entries (listing l [])) with (Types.entries (absM m)).
  apply eq_true_iff_eq. unfold ManifestAlg.k6b. rewrite !andb_true_iff. tauto.
Qed.

Theorem Snp7_holds : Snp7.
Proof.
  intros G inst g s gbw m Agree D T k Kk. rewrite (wf_K_steps s gbw m D T). cbv zeta.
  set (l := entries_of m). set (a := alloc_vec_Vec_deref m.(manifest_Manifest_anchors)).
  change (alloc_vec_Vec_to_list m.(manifest_Manifest_anchors)) with (slice_to_list a).
  assert (Size : manifest_size m = entries_size l + 2 * length (slice_to_list a)) by reflexivity.
  destruct (Snp4_holds G inst g gbw (alloc_vec_Vec_deref m.(manifest_Manifest_entries)) Agree)
    as (o & O & Frames).
  change (slice_to_list (alloc_vec_Vec_deref m.(manifest_Manifest_entries))) with l in O, Frames.
  unfold snapshot_well_formed. cbv zeta. rewrite Frames by lia. cbn [bind].
  destruct o as [v|]; [|rewrite O; reflexivity]. destruct O as [-> Fs]. cbn [andb].
  (* The entries of l that are left; the frames are of all. *)
  assert (Loop : forall rest k,
    4 + entries_size rest + 2 * length (slice_to_list a) + length l <= k ->
    snapshot_well_formed_loop inst k rest g m.(manifest_Manifest_anchors) v =
      Ok (forallb (confirmed gbw l) rest && (ManifestAlg.k1b (listing [] (slice_to_list a)) &&
        ManifestAlg.k5b (listing l (slice_to_list a))))).
  { clear k Kk. induction rest as [|e rest IH]; intros [|k] Kk; try lia.
    - exact (Snp6_holds a l (alloc_vec_Vec_deref v) Fs k ltac:(lia)).
    - change (entries_size (e :: rest)) with
        (S (length rest + (entry_size e + list_sum (map entry_size rest)))) in Kk.
      change (snapshot_well_formed_loop inst (S k) (e :: rest) g _ v) with
        (b <- snapshot_attested inst k g e (alloc_vec_Vec_deref v);
         if b then snapshot_well_formed_loop inst k rest g m.(manifest_Manifest_anchors) v
         else Ok false).
      rewrite (Snp5_holds G inst g gbw e l (alloc_vec_Vec_deref v) Agree Fs)
        by (unfold entry_size in Kk; lia).
      fold (confirmed gbw l e). cbn [bind forallb].
      destruct (confirmed gbw l e); [|reflexivity]. apply IH. unfold entries_size. lia. }
  apply (Loop l). unfold entries_size in *. lia.
Qed.
