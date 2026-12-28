(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proofs of the goals Snp2 and Snp3 of GoalsGateA.v about snapshot_frame and
   snapshot_overlap_agrees of gen/, and what within, place, at and ask of snapshot.rs give on
   the frame of an entry. The arguments about what a mutant changes stand inside the theorem that
   must reject it: the comparison of hi(e) with rlen in Snp2, the last position of the common
   part of two windows in Snp3. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestSpec ManifestAlg ManifestRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs QuoteEndProofs ReprAdmitQ GoalsAdmitQ Loops BoundaryProofs PageProofs
  ReprGateA GoalsGateA WidthProofs.

(*** An entry in numbers of Rust *)

Lemma lo_num e : ManifestSpec.lo (absE e) =
  num e.(manifest_Entry_base) - vlen e.(manifest_Entry_cl).
Proof.
  unfold ManifestSpec.lo. cbn [absE Types.base Types.cl]. rewrite absText_length. reflexivity.
Qed.

Lemma hi_num e : ManifestSpec.hi (absE e) =
  num e.(manifest_Entry_base) + vlen e.(manifest_Entry_txt) + vlen e.(manifest_Entry_cr).
Proof.
  unfold ManifestSpec.hi. cbn [absE Types.base Types.txt Types.cr]. rewrite !absText_length.
  reflexivity.
Qed.

Lemma win_num e : length (ManifestSpec.win (absE e)) =
  vlen e.(manifest_Entry_cl) + vlen e.(manifest_Entry_txt) + vlen e.(manifest_Entry_cr).
Proof.
  rewrite ManifestRefl.win_length. cbn [absE Types.cl Types.txt Types.cr].
  rewrite !absText_length. reflexivity.
Qed.

Lemma K3_num e : K3_of e = (vlen e.(manifest_Entry_cl) <=? num e.(manifest_Entry_base)) &&
  (ManifestAlg.num_b (ManifestSpec.hi (absE e)) &&
   ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e) <=? L) (Types.rlen (absE e))).
Proof.
  unfold K3_of, ManifestAlg.k3b. cbn [listing Types.entries map forallb]. rewrite andb_true_r.
  cbn [absE Types.cl Types.base]. rewrite absText_length. reflexivity.
Qed.

(*** Snp2. frame *)

Lemma within_num (x : u64) rlen : snapshot_within x rlen =
  Ok (ManifestAlg.opt_b (fun L => num x <=? L) (option_map num rlen)).
Proof. destruct rlen as [L|]; [exact (f_equal Ok (num_leb x L))|reflexivity]. Qed.

Theorem Snp2_holds : Snp2.
Proof.
  intro e. rewrite K3_num.
  destruct (vec_len_u64 e.(manifest_Entry_cl)) as (cl & Cl & Ncl).
  destruct (vec_len_u64 e.(manifest_Entry_txt)) as (txt & Txt & Ntxt).
  destruct (vec_len_u64 e.(manifest_Entry_cr)) as (cr & Cr & Ncr).
  fold (vlen e.(manifest_Entry_cl)) in Ncl. fold (vlen e.(manifest_Entry_txt)) in Ntxt.
  fold (vlen e.(manifest_Entry_cr)) in Ncr.
  (* The checks in the order of Rust. *)
  assert (Step : forall k, snapshot_frame k e =
    match U64_checked_sub e.(manifest_Entry_base) cl with
    | None => Ok None
    | Some lo =>
        match U64_checked_add e.(manifest_Entry_base) txt with
        | None => Ok None
        | Some stop =>
            match U64_checked_add stop cr with
            | None => Ok None
            | Some hi =>
                b <- snapshot_within hi e.(manifest_Entry_rlen);
                if b then
                  w <- boundary_window k e;
                  Ok (Some {|
                    snapshot_Frame_id := e.(manifest_Entry_id);
                    snapshot_Frame_rev := e.(manifest_Entry_rev);
                    snapshot_Frame_obj := e.(manifest_Entry_obj);
                    snapshot_Frame_rlen := e.(manifest_Entry_rlen);
                    snapshot_Frame_lo := lo;
                    snapshot_Frame_hi := hi;
                    snapshot_Frame_w := w;
                  |})
                else Ok None
            end
        end
    end).
  { intro k. unfold snapshot_frame. cbv zeta. rewrite Cl, Txt, Cr. cbn [bind].
    destruct (U64_checked_sub _ _) as [lo|]; [|reflexivity]. cbn.
    destruct (U64_checked_add _ txt) as [stop|]; [|reflexivity]. cbn.
    destruct (U64_checked_add _ cr) as [hi|]; reflexivity. }
  pose proof (checked_sub_num e.(manifest_Entry_base) cl) as Lo.
  destruct (U64_checked_sub _ _) as [lo|].
  2: { exists None. split; [|intros k _; exact (Step k)].
    rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity. }
  rewrite (proj2 (Nat.leb_le _ _)) by lia.
  pose proof (checked_add_num e.(manifest_Entry_base) txt) as Stop.
  destruct (U64_checked_add _ txt) as [stop|].
  2: { exists None. split; [|intros k _; exact (Step k)].
    rewrite num_b_exceeds; [reflexivity|]. intro x. specialize (Stop x). rewrite hi_num. lia. }
  pose proof (checked_add_num stop cr) as Hi. rewrite Stop, Ntxt, Ncr, <- hi_num in Hi.
  destruct (U64_checked_add _ cr) as [hi|].
  2: { exists None. split; [|intros k _; exact (Step k)].
    rewrite (num_b_exceeds _ Hi). reflexivity. }
  rewrite <- Hi, num_b_num. cbn [andb].
  change (Types.rlen (absE e)) with (option_map num e.(manifest_Entry_rlen)).
  rewrite within_num in Step. cbn [bind] in Step.
  destruct (ManifestAlg.opt_b _ _); [|exists None; split; [reflexivity|intros k _; exact (Step k)]].
  destruct (Bnd1_holds e) as (w & Win & Sot & Eot & R).
  { (* It is not longer than hi(e), which is a u64: here usize needs 64 bits. *)
    pose proof (u64_fits_usize hi) as W. rewrite Hi, hi_num in W. unfold window_fits. lia. }
  eexists (Some _). split; [split; [reflexivity|]|intros k K; rewrite Step, (R k K); reflexivity].
  constructor; try reflexivity; try assumption. cbn [snapshot_Frame_lo]. rewrite lo_num. lia.
Qed.

(*** A frame at a position of its window, the end included *)

(* The place p - lo is a usize, since the window is a Vec. *)
Lemma place_num e f (p : u64) : frame_of e f ->
  ManifestSpec.lo (absE e) <= num p <= ManifestSpec.hi (absE e) ->
  exists j, snapshot_place f p = Ok (Some j) /\ num j = num p - ManifestSpec.lo (absE e) /\
    num j <= vlen f.(snapshot_Frame_w).(boundary_Window_win).
Proof.
  intros F P. unfold snapshot_place. cbv zeta.
  pose proof (checked_sub_num p f.(snapshot_Frame_lo)) as D. rewrite (frame_lo _ _ F) in D.
  destruct (U64_checked_sub _ _) as [d|]; [|lia].
  assert (W : num d <= vlen f.(snapshot_Frame_w).(boundary_Window_win)).
  { rewrite <- absText_length, (frame_win _ _ F), win_num. rewrite lo_num in *.
    rewrite hi_num in P. lia. }
  pose proof (vlen_fits f.(snapshot_Frame_w).(boundary_Window_win)) as Fits.
  pose proof (mk_scalar_spec Usize (to_Z d)) as M. pose proof (num_Z d) as Zd.
  cbn [bind core_option_Option_Insts_CoreOpsTry_traitTry_branch].
  unfold Usize_Insts_CoreConvertTryFromU64TryFromIntError_try_from, scalar_cast.
  destruct (mk_scalar Usize (to_Z d)) as [j|];
    [|change (scalar_max Usize) with usize_max in M; lia].
  exists j. split; [reflexivity|]. pose proof (num_Z j). lia.
Qed.

Lemma ask_num {G} (inst : boundary_Graphemes_t G) g gbw e f (p : u64) :
  graphemes_agree inst g gbw -> frame_of e f ->
  ManifestSpec.lo (absE e) <= num p <= ManifestSpec.hi (absE e) ->
  snapshot_ask inst g f p = Ok (ManifestSpec.ask gbw (absE e) (num p)).
Proof.
  intros Agree F P. destruct (place_num e f p F P) as (j & J & N & W).
  unfold snapshot_ask. cbv zeta. rewrite J.
  cbn [bind core_option_Option_Insts_CoreOpsTry_traitTry_branch].
  rewrite (Agree (alloc_vec_Vec_deref _) _ _ _ W).
  fold (absText f.(snapshot_Frame_w).(boundary_Window_win)).
  rewrite (frame_win _ _ F), (frame_sot _ _ F), (frame_eot _ _ F), N. reflexivity.
Qed.

(* The number of a scalar, as in absT. *)
Definition scalar_num (c : char) : nat := Z.to_nat (char_to_Z c).

(* K3: without it the window is longer than hi - lo, and at hi Rust would find a scalar. *)
Lemma at_num e f (p : u64) : K3_of e = true -> frame_of e f ->
  ManifestSpec.lo (absE e) <= num p <= ManifestSpec.hi (absE e) ->
  exists o, snapshot_at f p = Ok o /\
    option_map scalar_num o = ManifestSpec.at_pos (absE e) (num p).
Proof.
  intros K F P. destruct (place_num e f p F P) as (j & J & N & _).
  set (l := alloc_vec_Vec_to_list f.(snapshot_Frame_w).(boundary_Window_win)).
  assert (Win : map scalar_num l = ManifestSpec.win (absE e)) by exact (frame_win _ _ F).
  exists (nth_error l (num j)). split.
  - unfold snapshot_at. cbv zeta. rewrite J.
    cbn [bind core_option_Option_Insts_CoreOpsTry_traitTry_branch].
    change (core_slice_Slice_get _ _ j) with
      (if scalar_ltb j (slice_len (alloc_vec_Vec_deref f.(snapshot_Frame_w).(boundary_Window_win)))
       then Ok (nth_error l (num j)) else Ok None).
    rewrite num_ltb. change (num (slice_len _)) with (Z.to_nat (Z.of_nat (length l))).
    rewrite Nat2Z.id. destruct (Nat.ltb_spec (num j) (length l)) as [L|L].
    + destruct (nth_error l (num j)); reflexivity.
    + rewrite (proj2 (nth_error_None _ _) L). reflexivity.
  - rewrite <- nth_error_map, Win, N. unfold ManifestSpec.at_pos.
    rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb].
    destruct (Nat.ltb_spec (num p) (ManifestSpec.hi (absE e))) as [L|L]; [reflexivity|].
    apply nth_error_None. rewrite win_num. rewrite K3_num in K.
    apply andb_true_iff, proj1, Nat.leb_le in K. rewrite lo_num, hi_num in *. lia.
Qed.

(* agree on what two frames have at one position. *)
Lemma agree_scalars x y p o o' : option_map scalar_num o = ManifestSpec.at_pos x p ->
  option_map scalar_num o' = ManifestSpec.at_pos y p ->
  snapshot_agree Char_Insts_CoreCmpPartialEqChar o o' = Ok (ManifestAlg.agree_at x y p).
Proof.
  intros O O'. unfold ManifestAlg.agree_at. rewrite <- O, <- O'.
  destruct o as [c|], o' as [d|]; try reflexivity.
  change (Ok (char_to_Z c =? char_to_Z d)%Z = Ok (scalar_num c =? scalar_num d)). f_equal.
  apply eq_true_iff_eq. rewrite Z.eqb_eq, Nat.eqb_eq. split; intro E.
  - exact (f_equal Z.to_nat E).
  - rewrite (char_inj c d E). reflexivity.
Qed.

Lemma agree_answers gbw x y p : snapshot_agree Bool_Insts_CoreCmpPartialEqBool
  (ManifestSpec.ask gbw x p) (ManifestSpec.ask gbw y p) =
    Ok (ManifestAlg.agree_answer gbw x y p).
Proof.
  unfold ManifestAlg.agree_answer.
  destruct (ManifestSpec.ask gbw x p), (ManifestSpec.ask gbw y p); reflexivity.
Qed.

(*** Snp3. overlap_agrees *)

Theorem Snp3_holds : Snp3.
Proof.
  intros G inst g gbw e e' f f' Agree K K' F F'.
  set (agrees := fun p => ManifestAlg.agree_at (absE e) (absE e') p &&
    ManifestAlg.agree_answer gbw (absE e) (absE e') p).
  set (start := Nat.max (ManifestSpec.lo (absE e)) (ManifestSpec.lo (absE e'))).
  set (stop := Nat.min (ManifestSpec.hi (absE e)) (ManifestSpec.hi (absE e'))).
  set (loop := fun k last p => snapshot_overlap_agrees_loop inst k g
    f.(snapshot_Frame_id) f.(snapshot_Frame_rev) f.(snapshot_Frame_obj) f.(snapshot_Frame_rlen)
    f.(snapshot_Frame_lo) f.(snapshot_Frame_hi) f.(snapshot_Frame_w)
    f'.(snapshot_Frame_id) f'.(snapshot_Frame_rev) f'.(snapshot_Frame_obj)
    f'.(snapshot_Frame_rlen) f'.(snapshot_Frame_lo) f'.(snapshot_Frame_hi) f'.(snapshot_Frame_w)
    last p).
  (* One iteration; the frames are passed by fields and put together again. *)
  assert (Step : forall k last p, loop (S k) last p =
    if num p <=? num last then
      o <- snapshot_at f p; o' <- snapshot_at f' p;
      b <- snapshot_agree Char_Insts_CoreCmpPartialEqChar o o';
      if b then
        v <- snapshot_ask inst g f p; v' <- snapshot_ask inst g f' p;
        b' <- snapshot_agree Bool_Insts_CoreCmpPartialEqBool v v';
        if b' then
          match U64_checked_add p 1%u64 with
          | None => Ok true
          | Some next => loop k last next
          end
        else Ok false
      else Ok false
    else Ok true).
  { intros k last p. rewrite <- num_leb. unfold loop. destruct f, f'. reflexivity. }
  assert (Loop : forall n k last p, num last = stop -> start <= num p -> n = S stop - num p ->
    S n <= k -> loop k last p = Ok (forallb agrees (seq (num p) n))).
  { induction n as [|n IH]; intros [|k] last p Last Start N Kk; try lia; rewrite Step.
    - rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity.
    - rewrite (proj2 (Nat.leb_le _ _)) by lia.
      destruct (at_num e f p K F ltac:(lia)) as (o & -> & O).
      destruct (at_num e' f' p K' F' ltac:(lia)) as (o' & -> & O').
      rewrite (ask_num inst g gbw e f p Agree F), (ask_num inst g gbw e' f' p Agree F') by lia.
      cbn [bind]. rewrite (agree_scalars _ _ _ _ _ O O'), agree_answers.
      cbn [bind seq forallb]. unfold agrees at 1.
      destruct (ManifestAlg.agree_at _ _ _); [|reflexivity].
      destruct (ManifestAlg.agree_answer _ _ _ _); [|reflexivity]. cbn [andb].
      pose proof (checked_add_num p 1%u64) as Next. change (num 1%u64) with 1 in Next.
      destruct (U64_checked_add _ _) as [next|].
      + rewrite IH by lia. rewrite Next, Nat.add_1_r. reflexivity.
      + (* p = last = 2^64 - 1. *)
        specialize (Next last). replace n with 0 by lia. reflexivity. }
  (* The larger of the starts and the smaller of the ends. *)
  assert (Ends : exists first last, num first = start /\ num last = stop /\
    forall k, snapshot_overlap_agrees inst k g f f' = loop k last first).
  { unfold snapshot_overlap_agrees. rewrite !num_ltb.
    pose proof (frame_lo _ _ F). pose proof (frame_lo _ _ F').
    pose proof (frame_hi _ _ F). pose proof (frame_hi _ _ F').
    destruct (Nat.ltb_spec (num f.(snapshot_Frame_lo)) (num f'.(snapshot_Frame_lo)));
      destruct (Nat.ltb_spec (num f.(snapshot_Frame_hi)) (num f'.(snapshot_Frame_hi)));
      do 2 eexists; (split; [|split; [|intro k; reflexivity]]); lia. }
  destruct Ends as (first & last & First & Last & Ends).
  exists (forallb agrees (seq (num first) (S stop - num first))). split.
  - rewrite forallb_forall. split.
    + intros H p P P'. apply ManifestRefl.closed_ref in P, P'. apply andb_true_iff, H, in_seq. lia.
    + intros H p P. apply in_seq in P.
      apply andb_true_iff, H; apply ManifestRefl.closed_ref; lia.
  - intros k Kk. rewrite Ends. apply Loop; [exact Last|lia|reflexivity|].
    pose proof (lo_num e). pose proof (hi_num e). unfold entry_size in Kk. lia.
Qed.
