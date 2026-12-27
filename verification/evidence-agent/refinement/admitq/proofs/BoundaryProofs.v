(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: span_append of gen/ and the proofs of the goals Bnd of GoalsAdmitQ.v about boundary_*.
   As in PolicyProofs.v, the argument about what a mutant changes stands inside the theorem that
   must reject it: the flag sot in Bnd1, the position compared with att in Bnd2. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestSpec BoundarySpec BoundaryAlg.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs QuoteEndProofs ReprAdmitQ GoalsAdmitQ Loops.

(*** append *)

(* What it returns, with any bound k. *)
Lemma append_content k out x v : span_append k out x = Ok v ->
  alloc_vec_Vec_to_list v = alloc_vec_Vec_to_list out ++ slice_to_list x.
Proof.
  change (span_append k out x) with (span_append_loop k (slice_to_list x) out).
  generalize (slice_to_list x) as l. intro l. revert out l.
  induction k as [|k IH]; intros out [|c l] H; try discriminate H.
  - injection H as <-. symmetry. apply app_nil_r.
  - change ((out1 <- alloc_vec_Vec_push out c; span_append_loop k l out1) = Ok v) in H.
    apply bind_ok in H. destruct H as (out1 & P & H). apply push_ok in P.
    rewrite (IH _ _ H), P, <- app_assoc. reflexivity.
Qed.

(* It returns when the whole content fits, that is, when some v has it. *)
Lemma append_returns out x v :
  alloc_vec_Vec_to_list v = alloc_vec_Vec_to_list out ++ slice_to_list x ->
  forall k, S (length (slice_to_list x)) <= k -> span_append k out x = Ok v.
Proof.
  intros V k. change (span_append k out x) with (span_append_loop k (slice_to_list x) out).
  revert V. generalize (slice_to_list x) as l. intro l. revert k out.
  induction l as [|c l IH]; intros [|k] out V K; cbn [length] in K; try lia.
  - rewrite app_nil_r in V. change (Ok out = Ok v). f_equal. apply content_inj. symmetry. exact V.
  - (* The first scalars of what fits, fit. *)
    assert (F : fits_usize (alloc_vec_Vec_to_list out ++ [c]) = true).
    { pose proof (vec_fits v) as F. rewrite V in F. unfold fits_usize in *. rewrite Z.leb_le in *.
      rewrite length_app in *. cbn [length] in *. lia. }
    change (span_append_loop (S k) (c :: l) out) with
      (out1 <- alloc_vec_Vec_push out c; span_append_loop k l out1).
    rewrite (proj2 (push_ok out c (exist _ _ F)) eq_refl). cbn [bind].
    apply IH; [|lia]. rewrite V. change (c :: l) with ([c] ++ l). apply app_assoc.
Qed.

Lemma extends_append out x k k' : k <= k' ->
  extends (span_append k out x) (span_append k' out x).
Proof.
  change (k <= k' -> extends (span_append_loop k (slice_to_list x) out)
    (span_append_loop k' (slice_to_list x) out)).
  generalize (slice_to_list x) as l. intro l. revert k' out l.
  induction k as [|k IH]; intros [|k'] out l K; try lia; cbn [span_append_loop]; extends_body.
Qed.

Global Hint Resolve extends_append : extends.

(*** Bnd1. window *)

Lemma absText_length v : length (absText v) = vlen v.
Proof. apply length_map. Qed.

(* A sum beyond u64 equals no rlen, so `false` is exact there. *)
Lemma ends_revision e : boundary_ends_revision e = Ok (ManifestSpec.eotb (absE e)).
Proof.
  unfold boundary_ends_revision, ManifestSpec.eotb, ManifestSpec.hi.
  cbn [absE Types.rlen Types.base Types.txt Types.cr]. rewrite !absText_length.
  destruct (vec_len_u64 e.(manifest_Entry_txt)) as (i1 & C1 & N1).
  destruct (vec_len_u64 e.(manifest_Entry_cr)) as (i3 & C3 & N3).
  destruct e.(manifest_Entry_rlen) as [rlen|]; [|reflexivity].
  cbn [option_map]. cbv zeta. rewrite C1. cbn [bind].
  pose proof (checked_add_num e.(manifest_Entry_base) i1) as S1.
  rewrite N1 in S1. fold (vlen e.(manifest_Entry_txt)) in S1.
  destruct (U64_checked_add e.(manifest_Entry_base) i1) as [stop|].
  - rewrite C3. cbn [bind]. pose proof (checked_add_num stop i3) as S3.
    rewrite N3, S1 in S3. fold (vlen e.(manifest_Entry_cr)) in S3.
    destruct (U64_checked_add stop i3) as [hi|].
    + rewrite num_eqb, S3. reflexivity.
    + specialize (S3 rlen). f_equal. symmetry. apply Nat.eqb_neq. lia.
  - specialize (S1 rlen). f_equal. symmetry. apply Nat.eqb_neq. lia.
Qed.

Theorem Bnd1_holds : Bnd1.
Proof.
  intros e Fits. unfold window_fits, vlen in Fits.
  set (cl := e.(manifest_Entry_cl)) in *. set (txt := e.(manifest_Entry_txt)) in *.
  set (cr := e.(manifest_Entry_cr)) in *.
  assert (F1 : fits_usize (alloc_vec_Vec_to_list cl ++ alloc_vec_Vec_to_list txt) = true)
    by (unfold fits_usize; rewrite Z.leb_le, length_app; lia).
  assert (F2 : fits_usize ((alloc_vec_Vec_to_list cl ++ alloc_vec_Vec_to_list txt) ++
    alloc_vec_Vec_to_list cr) = true)
    by (unfold fits_usize; rewrite Z.leb_le, !length_app; lia).
  set (win1 := exist _ _ F1 : alloc_vec_Vec char). set (win2 := exist _ _ F2 : alloc_vec_Vec char).
  exists {| boundary_Window_win := win2; boundary_Window_sot := ManifestSpec.sotb (absE e);
    boundary_Window_eot := ManifestSpec.eotb (absE e) |}.
  split; [|split; [reflexivity|split; [reflexivity|]]].
  - change (map (fun c => Z.to_nat (char_to_Z c)) ((alloc_vec_Vec_to_list cl ++
      alloc_vec_Vec_to_list txt) ++ alloc_vec_Vec_to_list cr) =
      absText cl ++ absText txt ++ absText cr).
    rewrite <- app_assoc, !map_app. reflexivity.
  - intros k K. unfold entry_size, vlen in K. fold cl txt cr in K.
    unfold boundary_window. cbv zeta. fold cl txt cr.
    rewrite (append_returns (alloc_vec_Vec_new char) (alloc_vec_Vec_deref cl) cl eq_refl)
      by (cbn [alloc_vec_Vec_deref slice_to_list proj1_sig]; lia).
    cbn [bind]. rewrite (append_returns cl (alloc_vec_Vec_deref txt) win1 eq_refl)
      by (cbn [alloc_vec_Vec_deref slice_to_list proj1_sig]; lia).
    cbn [bind]. rewrite (append_returns win1 (alloc_vec_Vec_deref cr) win2 eq_refl)
      by (cbn [alloc_vec_Vec_deref slice_to_list proj1_sig]; lia).
    cbn [bind]. destruct (vec_len_u64 cl) as (n & C & N). rewrite C. cbn [bind].
    rewrite ends_revision. cbn [bind]. rewrite num_eqb, N.
    unfold ManifestSpec.sotb. cbn [absE Types.cl Types.base]. rewrite absText_length. reflexivity.
Qed.

(* Hence a window returned with any bound k is that of the model. *)

Lemma extends_window e k k' : k <= k' -> extends (boundary_window k e) (boundary_window k' e).
Proof. intro K. unfold boundary_window. extends_body. Qed.

Global Hint Resolve extends_window : extends.

(* The window is a Vec, so its length is a possible one. *)
Lemma window_returned_fits k e w : boundary_window k e = Ok w -> window_fits e.
Proof.
  intro H. unfold boundary_window in H. cbv zeta in H.
  apply bind_ok in H. destruct H as (win & W & H). apply append_content in W.
  apply bind_ok in H. destruct H as (win1 & W1 & H). apply append_content in W1.
  apply bind_ok in H. destruct H as (win2 & W2 & _). apply append_content in W2.
  pose proof (vec_fits win2) as F. rewrite W2, W1, W in F.
  unfold fits_usize in F. rewrite Z.leb_le, !length_app in F. exact F.
Qed.

Lemma window_any_bound k e w : boundary_window k e = Ok w ->
  absText w.(boundary_Window_win) = ManifestSpec.win (absE e) /\
  w.(boundary_Window_sot) = ManifestSpec.sotb (absE e) /\
  w.(boundary_Window_eot) = ManifestSpec.eotb (absE e).
Proof.
  intro H. destruct (Bnd1_holds e (window_returned_fits k e w H)) as (w' & Win & Sot & Eot & R).
  apply (extends_window e k (k + S (entry_size e)) ltac:(lia)) in H.
  rewrite R in H by lia. injection H as <-. auto.
Qed.

(*** Bnd2. bstat *)

Theorem Bnd2_holds : Bnd2.
Proof.
  intros G inst g gbw e w i Agree [k0 W] I.
  pose proof (window_returned_fits _ _ _ W) as Fits. unfold window_fits in Fits.
  apply window_any_bound in W. destruct W as (Win & Sot & Eot).
  (* The position |cl| + i of the window is a usize. *)
  destruct (vec_len_u64 e.(manifest_Entry_cl)) as (n & C & N).
  fold (vlen e.(manifest_Entry_cl)) in N.
  assert (Position : exists j j', U64_checked_add i n = Some j /\
    scalar_cast U64 Usize j = Ok j' /\ num j' = vlen e.(manifest_Entry_cl) + num i).
  { pose proof (checked_add_spec i n) as Sum. pose proof usize_max_u64 as U.
    pose proof (num_Z i) as Zi. pose proof (num_Z n) as Zn.
    destruct (U64_checked_add i n) as [j|]; [|lia]. exists j.
    pose proof (mk_scalar_spec Usize (to_Z j)) as M. unfold scalar_cast.
    destruct (mk_scalar Usize (to_Z j)) as [j'|];
      [|change (scalar_max Usize) with usize_max in M; lia].
    exists j'. split; [reflexivity|]. split; [reflexivity|].
    apply Nat2Z.inj. rewrite num_Z. lia. }
  destruct Position as (j & j' & J & J' & Nj).
  (* att has the position of the model: base + i. *)
  assert (Confirmed : forall k, S (vlen e.(manifest_Entry_att)) <= k ->
    boundary_confirmed k e i =
      Ok (existsb (Nat.eqb (num e.(manifest_Entry_base) + num i))
        (map num (alloc_vec_Vec_to_list e.(manifest_Entry_att))))).
  { unfold vlen, boundary_confirmed. cbv zeta. intros k K.
    pose proof (checked_add_num e.(manifest_Entry_base) i) as Sum.
    destruct (U64_checked_add e.(manifest_Entry_base) i) as [position|].
    - change (boundary_confirmed_loop k (alloc_vec_Vec_to_list e.(manifest_Entry_att)) position =
        Ok (existsb (Nat.eqb (num e.(manifest_Entry_base) + num i))
          (map num (alloc_vec_Vec_to_list e.(manifest_Entry_att))))).
      rewrite <- Sum. revert k K.
      induction (alloc_vec_Vec_to_list e.(manifest_Entry_att)) as [|q att IH]; intros [|k] K;
        cbn [length] in K; [lia|reflexivity|lia|].
      change (boundary_confirmed_loop (S k) (q :: att) position) with
        (if scalar_eqb q position then Ok true else boundary_confirmed_loop k att position).
      rewrite num_eqb, IH, Nat.eqb_sym by lia. cbn [map existsb].
      destruct (num position =? num q); reflexivity.
    - (* No u64 is there. *)
      f_equal. induction (alloc_vec_Vec_to_list e.(manifest_Entry_att)) as [|q att IH];
        [reflexivity|]. cbn [map existsb]. rewrite <- IH by (cbn [length] in K; lia).
      rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity|]. specialize (Sum q). lia. }
  exists (match BoundaryAlg.bstat gbw (absE e) (num i) with
    | BoundarySpec.BYes => Boundary_Boundary_Yes
    | BoundarySpec.BNo => Boundary_Boundary_No
    | BoundarySpec.BUnk => Boundary_Boundary_Unknown end).
  split; [destruct (BoundaryAlg.bstat _ _ _); reflexivity|].
  intros k K. unfold entry_size in K. unfold boundary_bstat. cbv zeta. rewrite C. cbn [bind].
  rewrite J. unfold Usize_Insts_CoreConvertTryFromU64TryFromIntError_try_from. rewrite J'.
  cbn [bind].
  assert (Inside : num j' <= length (slice_to_list (alloc_vec_Vec_deref w.(boundary_Window_win)))).
  { change (slice_to_list (alloc_vec_Vec_deref w.(boundary_Window_win))) with
      (alloc_vec_Vec_to_list w.(boundary_Window_win)).
    fold (vlen w.(boundary_Window_win)). rewrite <- absText_length, Win. unfold ManifestSpec.win.
    cbn [absE Types.cl Types.txt Types.cr]. rewrite !length_app, !absText_length. lia. }
  rewrite (Agree _ _ _ _ Inside). fold (absText w.(boundary_Window_win)).
  rewrite Win, Sot, Eot, Nj, Confirmed by lia.
  unfold BoundaryAlg.bstat, BoundarySpec.boundary_oracle.
  change (length (Types.cl (absE e))) with (length (absText e.(manifest_Entry_cl))).
  rewrite absText_length. cbn [bind].
  destruct (gbw _ _ _ _) as [[]|]; [reflexivity|reflexivity|].
  cbn [absE Types.base Types.att]. destruct (existsb _ _); reflexivity.
Qed.

(* Hence a status returned with any bound k is that of the model. *)

Lemma extends_confirmed e i k k' : k <= k' ->
  extends (boundary_confirmed k e i) (boundary_confirmed k' e i).
Proof.
  assert (Loop : forall k k' l position, k <= k' ->
    extends (boundary_confirmed_loop k l position) (boundary_confirmed_loop k' l position)).
  { clear. induction k as [|k IH]; intros [|k'] l position K; try lia;
      cbn [boundary_confirmed_loop]; extends_body. }
  intro K. unfold boundary_confirmed. extends_body.
Qed.

Global Hint Resolve extends_confirmed : extends.

Lemma bstat_any_bound {G} (inst : boundary_Graphemes_t G) g gbw e w i k k' b :
  graphemes_agree inst g gbw -> boundary_window k' e = Ok w ->
  num i <= vlen e.(manifest_Entry_txt) -> boundary_bstat inst k g e w i = Ok b ->
  absBoundary b = BoundaryAlg.bstat gbw (absE e) (num i).
Proof.
  intros Agree W I H.
  destruct (Bnd2_holds G inst g gbw e w i Agree (ex_intro _ k' W) I) as (b' & B & R).
  assert (E : extends (boundary_bstat inst k g e w i)
    (boundary_bstat inst (k + S (entry_size e)) g e w i)) by (unfold boundary_bstat; extends_body).
  apply E in H. rewrite R in H by lia. injection H as <-. exact B.
Qed.
