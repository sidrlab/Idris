(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proof of the goal Snp5 of GoalsGateA.v about snapshot_attested of gen/. For each boundary
   that an entry confirms Rust walks over the frames, the model for each entry over the
   boundaries; forallb_swap is where the two meet. The argument about what a mutant changes, the
   ends of the text in in_text, stands inside the theorem. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestSpec ManifestAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr GoalsAdmitQ Loops BoundaryProofs PageProofs ReprGateA GoalsGateA WidthProofs
  FrameProofs.

(*** One boundary and one window *)

(* The window of x does not deny a boundary of the revision r at p. *)
Definition allows gbw (r : Types.RevId) (x : Types.Entry) (p : nat) : bool :=
  if ManifestAlg.id_eqb r (Types.erev x) then
    if ManifestAlg.inside_closed x p then ManifestAlg.not_false (ManifestSpec.ask gbw x p)
    else true
  else true.

Lemma k7bpair_allows gbw e x : ManifestAlg.k7bpair gbw e x =
  forallb (allows gbw (Types.erev e) x) (Types.att e).
Proof.
  unfold ManifestAlg.k7bpair, allows. destruct (ManifestAlg.id_eqb _ _); [reflexivity|].
  symmetry. apply forallb_forall. reflexivity.
Qed.

(*** denied *)

Lemma denied_num {G} (inst : boundary_Graphemes_t G) g gbw rev (p : u64) :
  graphemes_agree inst g gbw ->
  forall l (v : slice snapshot_Frame_t), Forall2 frame_of l (slice_to_list v) ->
  forall k, S (length l) <= k -> snapshot_denied inst k g v rev p =
    Ok (negb (forallb (fun x => allows gbw (absDigest rev) (absE x) (num p)) l)).
Proof.
  intros Agree l v Fs. change (forall k, S (length l) <= k ->
    snapshot_denied_loop inst k (slice_to_list v) g rev p =
      Ok (negb (forallb (fun x => allows gbw (absDigest rev) (absE x) (num p)) l))).
  induction Fs as [|x f l m F Fs IH]; intros [|k] K; cbn [length] in K; [lia|reflexivity|lia|].
  specialize (IH k ltac:(lia)). cbn [snapshot_denied_loop].
  change (core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next _) with
    (Ok (Some f, m)).
  cbn [bind forallb]. rewrite (frame_rev _ _ F), (eq_RevId _ _ : _ = _), id_eqb_sym.
  change (absDigest x.(manifest_Entry_rev)) with (Types.erev (absE x)).
  unfold allows at 1. destruct (ManifestAlg.id_eqb _ _); [|exact IH]. cbn [bind].
  rewrite !num_leb, (frame_lo _ _ F), (frame_hi _ _ F). unfold ManifestAlg.inside_closed.
  destruct (Nat.leb_spec (ManifestSpec.lo (absE x)) (num p)) as [Lo|]; [|exact IH].
  destruct (Nat.leb_spec (num p) (ManifestSpec.hi (absE x))) as [Hi|]; [|exact IH].
  rewrite (ask_num inst g gbw x f p Agree F (conj Lo Hi)).
  destruct (ManifestSpec.ask _ _ _) as [[|]|]; [exact IH|reflexivity|exact IH].
Qed.

(*** Snp5. attested *)

Theorem Snp5_holds : Snp5.
Proof.
  intros G inst g gbw e l v Agree Fs k Kk.
  set (inside := fun p => (Types.base (absE e) <=? p) &&
    (p <=? Types.base (absE e) + length (Types.txt (absE e)))).
  set (allowed := fun p => forallb (fun x => allows gbw (Types.erev (absE e)) (absE x) p) l).
  assert (In_text : forall p, snapshot_in_text e p = Ok (inside (num p))).
  { intro p. unfold snapshot_in_text, inside. cbv zeta. cbn [absE Types.base Types.txt].
    rewrite absText_length.
    destruct (vec_len_u64 e.(manifest_Entry_txt)) as (n & Len & N).
    fold (vlen e.(manifest_Entry_txt)) in N.
    pose proof (checked_sub_num p e.(manifest_Entry_base)) as D.
    destruct (U64_checked_sub _ _) as [d|].
    - rewrite Len. cbn [bind]. rewrite num_leb. f_equal. apply eq_true_iff_eq.
      rewrite andb_true_iff, !Nat.leb_le. lia.
    - rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity. }
  transitivity (Ok (forallb (fun p => inside p && allowed p) (Types.att (absE e)))).
  - change (Types.att (absE e)) with (map num (alloc_vec_Vec_to_list e.(manifest_Entry_att))).
    change (snapshot_attested inst k g e v) with
      (snapshot_attested_loop inst k (alloc_vec_Vec_to_list e.(manifest_Entry_att)) g
         e.(manifest_Entry_id) e.(manifest_Entry_rev) e.(manifest_Entry_rlen)
         e.(manifest_Entry_obj) e.(manifest_Entry_base) e.(manifest_Entry_txt)
         e.(manifest_Entry_cl) e.(manifest_Entry_cr) e.(manifest_Entry_att)
         e.(manifest_Entry_orig) v).
    unfold vlen in Kk. revert k Kk.
    generalize (alloc_vec_Vec_to_list e.(manifest_Entry_att)) as ps.
    induction ps as [|p ps IH]; intros [|k] Kk; cbn [length] in Kk; [lia|reflexivity|lia|].
    (* The entry is passed by fields and put together again. *)
    transitivity (b <- snapshot_in_text e p;
      if b then
        b <- snapshot_denied inst k g v e.(manifest_Entry_rev) p;
        if b then Ok false
        else snapshot_attested_loop inst k ps g
          e.(manifest_Entry_id) e.(manifest_Entry_rev) e.(manifest_Entry_rlen)
          e.(manifest_Entry_obj) e.(manifest_Entry_base) e.(manifest_Entry_txt)
          e.(manifest_Entry_cl) e.(manifest_Entry_cr) e.(manifest_Entry_att)
          e.(manifest_Entry_orig) v
      else Ok false); [destruct e; reflexivity|].
    rewrite In_text, (denied_num inst g gbw _ p Agree l v Fs), IH by lia.
    cbn [bind map forallb]. destruct (inside (num p)); [|reflexivity]. cbn [bind andb].
    change (forallb _ l) with (allowed (num p)). destruct (allowed (num p)); reflexivity.
  - f_equal. rewrite forallb_and. f_equal.
    + symmetry. apply andb_true_r.
    + unfold allowed. rewrite forallb_swap, forallb_map. apply forallb_ext. intro x.
      symmetry. apply k7bpair_allows.
Qed.
