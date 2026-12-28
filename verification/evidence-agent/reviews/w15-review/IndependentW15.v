(* SPDX-License-Identifier: MPL-2.0 *)
(* Review of the definitions of W15: checks of ReprGateA.v and GoalsGateA.v on the library and the
   translation of refinement/gatea. First, each of the 15 statements holds, so none is false, needs
   a premise that it does not name or states too small a bound k. The argument uses the accepted
   proofs of W12 and W14 and the model, no proof of this stage. It is not the proof of the stage:
   nothing here is arranged so that a mutant fails inside a named theorem. Then the premises: they
   can hold together, and two of them cannot be dropped. Then a change of the representation that
   no goal sees, and two that the goals see.
   Run refinement/gatea/build.sh, then in its cache directory (outside the repository):
   rocq c -Q model Idris -R lib IdrisRefinement -R gen IdrisRefinement -R w12 IdrisRefinement
     -R w14 IdrisRefinement -R proofs IdrisRefinement <copy of this file outside the repository> *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextSpec TextRefl ManifestSpec ManifestAlg ManifestRefl PolicyTypes
  PolicyAlg W2Types InputSpec InputAlg GateA GateASound.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs QuoteEndProofs Goals ReprAdmitQ ReprAdmitQProofs GoalsAdmitQ Loops
  BoundaryProofs PageProofs AdmitQProofs ReprGateA GoalsGateA.

(*** R6 *)
Lemma absByte_inj (b b' : u8) : absByte b = absByte b' -> b = b'.
Proof. intro H. apply num_inj. exact (f_equal Types.byte_nat H). Qed.
Lemma absSItem_inj s s' : absSItem s = absSItem s' -> s = s'.
Proof.
  destruct s as [q|p t b], s' as [q'|p' t' b']; intro H; try discriminate H.
  - f_equal. exact (R4_item_holds _ _ H).
  - injection H as P T B. f_equal; [exact (num_inj _ _ P)|exact (num_inj _ _ T)|].
    exact (vec_map_inj _ absByte_inj _ _ B).
Qed.
Theorem R6s : R6_skeleton.
Proof.
  intros [u l] [u' l'] H. injection H as U L. f_equal; [exact (num_inj _ _ U)|].
  exact (vec_map_inj _ absSItem_inj _ _ L).
Qed.
Lemma absOut_inj i i' : absOut i = absOut i' -> i = i'.
Proof.
  destruct i as [p d|p t], i' as [p' d'|p' t']; intro H; try discriminate H.
  - injection H as P D. f_equal; [exact (num_inj _ _ P)|exact (R4_answer_holds _ _ D)].
  - injection H as P T. f_equal; apply num_inj; assumption.
Qed.
Lemma absHeader_inj h h' : absHeader h = absHeader h' -> h = h'.
Proof.
  destruct h, h'. intro H. f_equal.
  - exact (absNum_inj _ _ (f_equal W2Types.h_uid H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.h_kid H)).
  - exact (absDigest_inj _ _ (f_equal W2Types.h_ppid H)).
  - exact (R4_context_holds _ _ (f_equal W2Types.h_c H)).
  - exact (num_inj _ _ (f_equal W2Types.h_t H)).
Qed.
Theorem R6u : R6_unit.
Proof.
  intros [h l|w] [h' l'|w'] H; try discriminate H.
  - assert (E : absHeader h = absHeader h' /\ map absOut (alloc_vec_Vec_to_list l) = map absOut
      (alloc_vec_Vec_to_list l'))
      by (injection H; intros; split; [|assumption]; destruct h, h'; cbn in *; congruence).
    destruct E as [E1 E2]. f_equal; [exact (absHeader_inj _ _ E1)|exact (vec_map_inj _ absOut_inj
      _ _ E2)].
  - destruct w, w'; try discriminate H; reflexivity.
Qed.

(*** Snp1 *)
Lemma listed_ok {T} (inst : core_cmp_PartialEq_t T T) (eqb : T -> T -> bool) :
  (forall x y, inst.(core_cmp_PartialEq_t_eq) x y = Ok (eqb x y)) ->
  forall (l : slice T) x k, S (length (slice_to_list l)) <= k ->
  snapshot_listed inst k l x = Ok (existsb (fun y => eqb y x) (slice_to_list l)).
Proof.
  intros E l x k. change (snapshot_listed inst k l x) with (snapshot_listed_loop inst k
    (slice_to_list l) x).
  revert k. induction (slice_to_list l) as [|y m IH]; intros [|k] K; cbn [length] in K; try lia;
    [reflexivity|].
  cbn [snapshot_listed_loop]. unfold
    core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next,
    Shared1A_Insts_CoreCmpPartialEqShared0B_eq. cbn [bind]. rewrite E. cbn [bind existsb].
  destruct (eqb y x); [reflexivity|]. apply IH. lia.
Qed.
Lemma eq_RuleId : eq_agrees (tag := Types.RuleTag) idris_core_RuleId_Insts_CoreCmpPartialEqRuleId
  absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_PropId : eq_agrees (tag := Types.PropTag) idris_core_PropId_Insts_CoreCmpPartialEqPropId
  absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma listed_In {T tag} (inst : core_cmp_PartialEq_t T T) (f : T -> Types.Id tag) :
  eq_agrees inst f -> (forall x y, f x = f y -> x = y) -> listed_is_In inst.
Proof.
  intros E I l x. eexists. split; [|exact (listed_ok inst _ E l x)].
  rewrite existsb_exists. split.
  - intros (y & Y & H). apply Nat.eqb_eq in H.
    assert (f y = f x) by (destruct (f y), (f x); cbn in H; congruence). rewrite <- (I y x) by
      assumption. exact Y.
  - intro H. exists x. split; [exact H|]. apply Nat.eqb_refl.
Qed.
Theorem Snp1_ok : Snp1.
Proof.
  split; [|split].
  - exact (listed_In _ _ eq_RuleId absNum_inj).
  - exact (listed_In _ _ eq_PropId absNum_inj).
  - exact (listed_In _ _ eq_AnchorId absDigest_inj).
Qed.

(*** Gat2 *)
Theorem Gat2_ok : Gat2.
Proof. intros pi t. exact (contains _ _ _). Qed.

(*** Snp2 *)
Lemma bounded_num (x : u64) : TextSpec.bounded (num x).
Proof.
  unfold TextSpec.bounded, TextSpec.bounded_width. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow,
    num_Z.
  pose proof (to_Z_bounds x) as B. change (scalar_max U64) with u64_max in B. unfold u64_max in B.
    lia.
Qed.

Lemma within_ok (x : u64) o : snapshot_within x o =
  Ok (ManifestAlg.opt_b (fun L => num x <=? L) (option_map num o)).
Proof. destruct o as [r|]; [|reflexivity]. unfold snapshot_within. rewrite num_leb. reflexivity.
  Qed.

Lemma num_b_iff n : ManifestAlg.num_b n = true <-> n < 2 ^ 64.
Proof. apply (TextRefl.bounded_widthb_spec 64). Qed.
Lemma num_b_num (x : u64) : ManifestAlg.num_b (num x) = true.
Proof. apply num_b_iff. exact (bounded_num x). Qed.
Lemma num_b_false n : (forall z : u64, num z < n) -> ManifestAlg.num_b n = false.
Proof.
  intro H. apply not_true_iff_false. rewrite num_b_iff.
  assert (M := H (core_num_U64_MAX)). intro L.
  assert (E : Z.of_nat (num core_num_U64_MAX) = u64_max) by (rewrite num_Z; reflexivity).
  apply Nat2Z.inj_lt in L. rewrite Nat2Z.inj_pow in L. unfold u64_max in E. lia.
Qed.

Lemma K3_of_eq e : K3_of e = ((vlen e.(manifest_Entry_cl) <=? num e.(manifest_Entry_base)) &&
  (ManifestAlg.num_b (ManifestSpec.hi (absE e)) &&
   ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e) <=? L) (option_map num
     e.(manifest_Entry_rlen)))).
Proof.
  unfold K3_of, ManifestAlg.k3b, listing. cbn [Types.entries map forallb]. rewrite andb_true_r.
  cbn [absE Types.cl Types.base Types.rlen]. rewrite absText_length. reflexivity.
Qed.
Lemma hi_eq e : ManifestSpec.hi (absE e) = num e.(manifest_Entry_base) + vlen
  e.(manifest_Entry_txt) + vlen e.(manifest_Entry_cr).
Proof. unfold ManifestSpec.hi. cbn [absE Types.txt Types.cr Types.base]. rewrite !absText_length.
  reflexivity. Qed.
Lemma lo_eq e : ManifestSpec.lo (absE e) = num e.(manifest_Entry_base) - vlen
  e.(manifest_Entry_cl).
Proof. unfold ManifestSpec.lo. cbn [absE Types.cl Types.base]. rewrite absText_length.
  reflexivity. Qed.
Lemma win_len e : length (ManifestSpec.win (absE e)) = vlen e.(manifest_Entry_cl) + vlen
  e.(manifest_Entry_txt) + vlen e.(manifest_Entry_cr).
Proof. unfold ManifestSpec.win. cbn [absE Types.txt Types.cr Types.cl]. rewrite !length_app,
  !absText_length. lia. Qed.

Theorem Snp2_ok : Snp2.
Proof.
  intro e. unfold snapshot_frame. cbv zeta. rewrite K3_of_eq.
  destruct (vec_len_u64 e.(manifest_Entry_cl)) as (n1 & C1 & N1). fold (vlen
    e.(manifest_Entry_cl)) in N1.
  destruct (vec_len_u64 e.(manifest_Entry_txt)) as (n2 & C2 & N2). fold (vlen
    e.(manifest_Entry_txt)) in N2.
  destruct (vec_len_u64 e.(manifest_Entry_cr)) as (n3 & C3 & N3). fold (vlen
    e.(manifest_Entry_cr)) in N3.
  rewrite C1. cbn [bind]. pose proof (checked_sub_num e.(manifest_Entry_base) n1) as S1. rewrite
    N1 in S1.
  destruct (U64_checked_sub e.(manifest_Entry_base) n1) as [lo|].
  2: { exists None. split; [|reflexivity]. apply andb_false_iff. left. apply Nat.leb_gt. lia. }
  rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb].
  unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch at 1. cbn [bind]. rewrite C2. cbn
    [bind].
  pose proof (checked_add_num e.(manifest_Entry_base) n2) as S2. rewrite N2 in S2.
  destruct (U64_checked_add e.(manifest_Entry_base) n2) as [stop|].
  2: { exists None. split; [|reflexivity]. rewrite num_b_false; [reflexivity|]. intro z. rewrite
    hi_eq. specialize (S2 z). lia. }
  unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch at 1. cbn [bind]. rewrite C3. cbn
    [bind].
  pose proof (checked_add_num stop n3) as S3. rewrite N3, S2 in S3.
  destruct (U64_checked_add stop n3) as [hi|].
  2: { exists None. split; [|reflexivity]. rewrite num_b_false; [reflexivity|]. intro z. rewrite
    hi_eq. exact (S3 z). }
  rewrite <- hi_eq in S3. rewrite <- S3, num_b_num. cbn [andb].
  unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch at 1. cbn [bind]. rewrite within_ok.
    cbn [bind].
  destruct (ManifestAlg.opt_b _ _) eqn:W.
  2: { exists None. split; [reflexivity|reflexivity]. }
  destruct (Bnd1_holds e) as (w & Win & Sot & Eot & R).
  { unfold window_fits. pose proof (num_Z hi) as Z1. pose proof (to_Z_bounds hi) as Z2. rewrite
      S3, hi_eq in Z1.
    change (scalar_max U64) with usize_max in Z2. lia. }
  exists (Some {| snapshot_Frame_id := e.(manifest_Entry_id); snapshot_Frame_rev :=
    e.(manifest_Entry_rev);
    snapshot_Frame_obj := e.(manifest_Entry_obj); snapshot_Frame_rlen := e.(manifest_Entry_rlen);
    snapshot_Frame_lo := lo; snapshot_Frame_hi := hi; snapshot_Frame_w := w |}).
  split; [split; [reflexivity|]|].
  - constructor; try reflexivity; try assumption. cbn [snapshot_Frame_lo]. rewrite lo_eq. lia.
  - intros k K. rewrite R by exact K. reflexivity.
Qed.

(*** place, ask, at *)
Lemma place_ok f (p : u64) : num f.(snapshot_Frame_lo) <= num p -> exists j : usize,
  snapshot_place f p = Ok (Some j) /\ num j = num p - num f.(snapshot_Frame_lo).
Proof.
  intro L. unfold snapshot_place. cbv zeta. pose proof (checked_sub_num p f.(snapshot_Frame_lo))
    as S.
  destruct (U64_checked_sub p f.(snapshot_Frame_lo)) as [d|]; [|lia].
  unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch. cbn [bind].
  destruct (widening_cast (tgt := Usize) d) as (j & J & N); [discriminate|].
  unfold Usize_Insts_CoreConvertTryFromU64TryFromIntError_try_from. rewrite J. cbn [bind].
  exists j. split; [reflexivity|]. unfold num in *. rewrite N. lia.
Qed.

Lemma ask_ok {G} (inst : boundary_Graphemes_t G) g gbw e f (p : u64) : graphemes_agree inst g gbw
  -> frame_of e f ->
  ManifestSpec.lo (absE e) <= num p <= ManifestSpec.hi (absE e) ->
  snapshot_ask inst g f p = Ok (ManifestSpec.ask gbw (absE e) (num p)).
Proof.
  intros A F [L H]. unfold snapshot_ask. cbv zeta. destruct (place_ok f p) as (j & J & N);
    [rewrite (frame_lo _ _ F); exact L|].
  rewrite J. unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch. cbn [bind].
  assert (B : num j <= length (slice_to_list (alloc_vec_Vec_deref
    f.(snapshot_Frame_w).(boundary_Window_win)))).
  { rewrite N, (frame_lo _ _ F). change (slice_to_list (alloc_vec_Vec_deref ?v)) with
      (alloc_vec_Vec_to_list v).
    change (length (alloc_vec_Vec_to_list ?v)) with (vlen v). rewrite <- absText_length,
      (frame_win _ _ F), win_len.
    rewrite lo_eq. rewrite hi_eq in H. lia. }
  rewrite (A _ _ _ _ B). change (absT (alloc_vec_Vec_deref ?v)) with (absText v).
  rewrite (frame_win _ _ F), (frame_sot _ _ F), (frame_eot _ _ F), N, (frame_lo _ _ F).
    reflexivity.
Qed.

Definition rev_eq (e e' : manifest_Entry_t) := ManifestAlg.id_eqb (Types.erev (absE e))
  (Types.erev (absE e')).
Lemma frame_rev_eq r f e : frame_of e f -> idris_core_RevId_Insts_CoreCmpPartialEqRevId_eq
  f.(snapshot_Frame_rev) r =
  Ok (ManifestAlg.id_eqb (Types.erev (absE e)) (absDigest r)).
Proof. intro F. rewrite (frame_rev _ _ F). exact (eq_RevId _ _). Qed.

(*** Snp5 *)
Lemma in_text_ok e p : snapshot_in_text e p = Ok ((num e.(manifest_Entry_base) <=? num p) &&
  (num p <=? num e.(manifest_Entry_base) + vlen e.(manifest_Entry_txt))).
Proof.
  unfold snapshot_in_text. cbv zeta. pose proof (checked_sub_num p e.(manifest_Entry_base)) as S.
  destruct (U64_checked_sub p e.(manifest_Entry_base)) as [d|].
  - destruct (vec_len_u64 e.(manifest_Entry_txt)) as (n & C & N). rewrite C. cbn [bind]. rewrite
      num_leb. f_equal.
    fold (vlen e.(manifest_Entry_txt)) in N. rewrite N. apply eq_true_iff_eq. rewrite
      andb_true_iff, !Nat.leb_le. lia.
  - f_equal. symmetry. apply andb_false_iff. left. apply Nat.leb_gt. exact S.
Qed.
Definition denies gbw r p (e : manifest_Entry_t) : bool := ManifestAlg.id_eqb (Types.erev (absE
  e)) (absDigest r) &&
  negb (if ManifestAlg.inside_closed (absE e) p then ManifestAlg.not_false (ManifestSpec.ask gbw
    (absE e) p) else true).
Lemma denied_ok {G} (inst : boundary_Graphemes_t G) g gbw r (p : u64) : graphemes_agree inst g gbw
  ->
  forall l (v : slice snapshot_Frame_t), Forall2 frame_of l (slice_to_list v) -> forall k, S
    (length l) <= k ->
  snapshot_denied inst k g v r p = Ok (existsb (denies gbw r (num p)) l).
Proof.
  intros A l v F k. change (snapshot_denied inst k g v r p) with (snapshot_denied_loop inst k
    (slice_to_list v) g r p).
  revert k. induction F as [|e f l m Ff F IH]; intros [|k] K; cbn [length] in K; try lia;
    [reflexivity|].
  cbn [snapshot_denied_loop]. unfold
    core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next. cbn [bind].
  rewrite (frame_rev_eq r f e Ff). cbn [bind existsb]. unfold denies at 1.
  destruct (ManifestAlg.id_eqb _ _); [|apply IH; lia]. cbn [andb].
  unfold ManifestAlg.inside_closed. rewrite !num_leb, (frame_lo _ _ Ff), (frame_hi _ _ Ff).
  destruct (ManifestSpec.lo (absE e) <=? num p) eqn:L; [|apply IH; lia].
  destruct (num p <=? ManifestSpec.hi (absE e)) eqn:H; [|apply IH; lia]. cbn [andb].
  apply Nat.leb_le in L, H. rewrite (ask_ok inst g gbw e f p A Ff (conj L H)). cbn [bind].
  destruct (ManifestSpec.ask _ _ _) as [[]|]; cbn; [apply IH; lia|reflexivity|apply IH; lia].
Qed.
Theorem Snp5_ok : Snp5.
Proof.
  intros G inst g gbw e l v A F k K. unfold snapshot_attested. cbv zeta. unfold
    core_slice_Slice_iter. cbn [bind].
  transitivity (Ok (forallb (fun p => (num e.(manifest_Entry_base) <=? p) && (p <=? num
    e.(manifest_Entry_base) + vlen e.(manifest_Entry_txt)) &&
    negb (existsb (denies gbw e.(manifest_Entry_rev) p) l)) (map num (alloc_vec_Vec_to_list
      e.(manifest_Entry_att))))).
  - change (slice_to_list (alloc_vec_Vec_deref ?v)) with (alloc_vec_Vec_to_list v).
    assert (K' : S (length l) + S (length (alloc_vec_Vec_to_list e.(manifest_Entry_att))) <= k) by
      (unfold vlen in K; lia).
    clear K. revert k K'.
    induction (alloc_vec_Vec_to_list e.(manifest_Entry_att)) as [|p m IH]; intros [|k] K; cbn
      [length] in K; try lia; [reflexivity|].
    cbn [snapshot_attested_loop]. unfold
      core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next. cbn [bind].
    rewrite in_text_ok. cbn [bind manifest_Entry_base manifest_Entry_txt map forallb].
    destruct ((num e.(manifest_Entry_base) <=? num p) && (num p <=? _)); [|reflexivity]. cbn
      [andb].
    rewrite (denied_ok inst g gbw _ p A l v F) by lia. cbn [bind].
    destruct (existsb _ _); [reflexivity|]. cbn [negb andb]. apply IH. lia.
  - f_equal. apply eq_true_iff_eq. unfold ManifestAlg.k7a, listing. cbn [Types.entries map]. cbn
      [forallb]. rewrite andb_true_r.
    rewrite andb_true_iff. cbn [absE Types.att Types.base Types.txt]. rewrite absText_length.
      rewrite !forallb_forall. split.
    + intro H. split.
      * intros p P. specialize (H p P). apply andb_true_iff in H. apply H.
      * intros e' E'. apply in_map_iff in E'. destruct E' as (x & <- & X). unfold
          ManifestAlg.k7bpair.
        destruct (ManifestAlg.id_eqb _ _) eqn:R; [|reflexivity]. apply forallb_forall. intros p P.
          cbn [absE Types.att] in P.
        specialize (H p P). apply andb_true_iff in H. destruct H as [_ H]. apply negb_true_iff in
          H.
        rewrite <- not_true_iff_false, existsb_exists in H. apply not_false_iff_true. intro N.
          apply H. exists x. split; [exact X|].
        unfold denies. rewrite id_eqb_sym. rewrite N.
        change (Types.erev (absE e)) with (@absDigest Types.RevTag e.(manifest_Entry_rev)) in R.
          rewrite R. reflexivity.
    + intros [H1 H2] p P. rewrite (H1 p P). cbn [andb]. apply negb_true_iff, not_true_iff_false.
        rewrite existsb_exists.
      intros (x & X & D). unfold denies in D. apply andb_true_iff in D. destruct D as [R D].
        rewrite id_eqb_sym in R.
      specialize (H2 (absE x) (in_map _ _ _ X)). unfold ManifestAlg.k7bpair in H2.
      change (Types.erev (absE e)) with (@absDigest Types.RevTag e.(manifest_Entry_rev)) in H2.
        rewrite R in H2.
      rewrite forallb_forall in H2. rewrite (H2 p P) in D. discriminate D.
Qed.

Ltac try_branch := unfold core_option_Option_Insts_CoreOpsTry_traitTry_branch; cbn [bind].
Ltac step := unfold core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next; cbn
  [bind].

Lemma K3_le e : K3_of e = true -> vlen e.(manifest_Entry_cl) <= num e.(manifest_Entry_base).
Proof. rewrite K3_of_eq. intro H. apply andb_true_iff in H. apply Nat.leb_le, H. Qed.

Definition cz (c : char) := Z.to_nat (char_to_Z c).
Lemma at_ok e f (p : u64) : K3_of e = true -> frame_of e f -> ManifestSpec.lo (absE e) <= num p ->
  exists o, snapshot_at f p = Ok o /\ option_map cz o = ManifestSpec.at_pos (absE e) (num p).
Proof.
  intros K F L. unfold snapshot_at. cbv zeta. destruct (place_ok f p) as (j & J & N); [rewrite
    (frame_lo _ _ F); exact L|].
  rewrite J. try_branch. rewrite (frame_lo _ _ F) in N.
  set (x := alloc_vec_Vec_deref f.(snapshot_Frame_w).(boundary_Window_win)).
  assert (W : map cz (slice_to_list x) = ManifestSpec.win (absE e)) by exact (frame_win _ _ F).
  assert (LW : length (slice_to_list x) = ManifestSpec.hi (absE e) - ManifestSpec.lo (absE e)).
  { rewrite <- (length_map cz), W, win_len, hi_eq, lo_eq. apply K3_le in K. lia. }
  unfold core_slice_Slice_get, core_slice_index_SliceIndexUsizeSliceInst,
    core_slice_index_SliceIndex_get,
    core_slice_index_SliceIndexUsizeSlice_get. unfold ManifestSpec.at_pos. rewrite (proj2
      (Nat.leb_le _ _) L). cbn [andb].
  change (to_Z j <? to_Z (slice_len x))%Z with (scalar_ltb j (slice_len x)). rewrite num_ltb.
  replace (num (slice_len x)) with (length (slice_to_list x)) by (unfold num; cbn; rewrite
    Nat2Z.id; reflexivity).
  change (Z.to_nat (to_Z j)) with (num j). rewrite N, LW.
  destruct (num p <? ManifestSpec.hi (absE e)) eqn:H.
  - apply Nat.ltb_lt in H. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. rewrite <- W, nth_error_map.
    destruct (nth_error (slice_to_list x) (num p - ManifestSpec.lo (absE e))) as [c|] eqn:X; cbn
      [bind].
    + exists (Some c). split; reflexivity.
    + exists None. split; reflexivity.
  - apply Nat.ltb_ge in H. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. cbn [bind]. exists None.
      split; reflexivity.
Qed.

Lemma agree_char o o' a b : option_map cz o = a -> option_map cz o' = b ->
  snapshot_agree Char_Insts_CoreCmpPartialEqChar o o' =
  Ok (match a, b with Some x, Some y => x =? y | _, _ => true end).
Proof.
  intros <- <-. destruct o as [c|], o' as [d|]; try reflexivity. cbn. unfold
    Char_Insts_CoreCmpPartialEqChar_eq. f_equal.
  apply eq_true_iff_eq. rewrite Z.eqb_eq, Nat.eqb_eq. unfold cz.
  pose proof (char_nonneg c). pose proof (char_nonneg d). split; [intros ->; reflexivity|lia].
Qed.
Lemma agree_bool (o o' : option bool) : snapshot_agree Bool_Insts_CoreCmpPartialEqBool o o' =
  Ok (match o, o' with Some x, Some y => Bool.eqb x y | _, _ => true end).
Proof. destruct o, o'; reflexivity. Qed.

Lemma one_num : num (1 %u64) = 1. Proof. reflexivity. Qed.
Lemma overlap_loop {G} (inst : boundary_Graphemes_t G) g gbw e e' f f' (stop : u64) :
  graphemes_agree inst g gbw -> K3_of e = true -> K3_of e' = true -> frame_of e f -> frame_of e'
    f' ->
  num stop <= ManifestSpec.hi (absE e) -> num stop <= ManifestSpec.hi (absE e') ->
  forall n (p : u64) k, n = S (num stop) - num p -> S n <= k ->
  ManifestSpec.lo (absE e) <= num p -> ManifestSpec.lo (absE e') <= num p ->
  snapshot_overlap_agrees_loop inst k g f.(snapshot_Frame_id) f.(snapshot_Frame_rev)
    f.(snapshot_Frame_obj) f.(snapshot_Frame_rlen)
    f.(snapshot_Frame_lo) f.(snapshot_Frame_hi) f.(snapshot_Frame_w) f'.(snapshot_Frame_id)
      f'.(snapshot_Frame_rev) f'.(snapshot_Frame_obj)
    f'.(snapshot_Frame_rlen) f'.(snapshot_Frame_lo) f'.(snapshot_Frame_hi) f'.(snapshot_Frame_w)
      stop p =
  Ok (forallb (fun q => ManifestAlg.agree_at (absE e) (absE e') q && ManifestAlg.agree_answer gbw
    (absE e) (absE e') q) (seq (num p) n)).
Proof.
  intros A K K' F F' H H'. induction n as [|n IH]; intros p [|k] N Kk L L'; try lia; cbn
    [snapshot_overlap_agrees_loop]; rewrite num_leb.
  - rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity.
  - rewrite (proj2 (Nat.leb_le _ _)) by lia.
    replace {| snapshot_Frame_id := f.(snapshot_Frame_id); snapshot_Frame_rev :=
      f.(snapshot_Frame_rev); snapshot_Frame_obj := f.(snapshot_Frame_obj);
      snapshot_Frame_rlen := f.(snapshot_Frame_rlen); snapshot_Frame_lo := f.(snapshot_Frame_lo);
        snapshot_Frame_hi := f.(snapshot_Frame_hi);
      snapshot_Frame_w := f.(snapshot_Frame_w) |} with f by (destruct f; reflexivity).
    replace {| snapshot_Frame_id := f'.(snapshot_Frame_id); snapshot_Frame_rev :=
      f'.(snapshot_Frame_rev); snapshot_Frame_obj := f'.(snapshot_Frame_obj);
      snapshot_Frame_rlen := f'.(snapshot_Frame_rlen); snapshot_Frame_lo :=
        f'.(snapshot_Frame_lo); snapshot_Frame_hi := f'.(snapshot_Frame_hi);
      snapshot_Frame_w := f'.(snapshot_Frame_w) |} with f' by (destruct f'; reflexivity).
    destruct (at_ok e f p K F L) as (o & O & Vo). destruct (at_ok e' f' p K' F' L') as (o' & O' &
      Vo').
    rewrite O, O'. cbn [bind]. rewrite (agree_char _ _ _ _ Vo Vo'). cbn [bind seq forallb].
    fold (ManifestAlg.agree_at (absE e) (absE e') (num p)). destruct (ManifestAlg.agree_at _ _ _);
      [|reflexivity].
    rewrite (ask_ok inst g gbw e f p A F), (ask_ok inst g gbw e' f' p A F') by lia. cbn [bind].
      rewrite agree_bool. cbn [bind].
    fold (ManifestAlg.agree_answer gbw (absE e) (absE e') (num p)). destruct
      (ManifestAlg.agree_answer _ _ _ _); [|reflexivity].
    cbn [andb]. cbv zeta. pose proof (checked_add_num p (1 %u64)) as S. rewrite one_num in S.
    destruct (U64_checked_add p _) as [q|].
    + rewrite IH by lia. rewrite S, Nat.add_1_r. reflexivity.
    + specialize (S stop). replace n with 0 by lia. reflexivity.
Qed.

Lemma overlap_ok {G} (inst : boundary_Graphemes_t G) g gbw e e' f f' :
  graphemes_agree inst g gbw -> K3_of e = true -> K3_of e' = true -> frame_of e f -> frame_of e'
    f' ->
  let start := Nat.max (ManifestSpec.lo (absE e)) (ManifestSpec.lo (absE e')) in
  let stop := Nat.min (ManifestSpec.hi (absE e)) (ManifestSpec.hi (absE e')) in
  forall k, 2 + entry_size e <= k -> snapshot_overlap_agrees inst k g f f' =
  Ok (forallb (fun q => ManifestAlg.agree_at (absE e) (absE e') q && ManifestAlg.agree_answer gbw
    (absE e) (absE e') q) (seq start (S stop - start))).
Proof.
  intros A K K' F F' start stop k Kk. unfold snapshot_overlap_agrees.
  assert (exists s : u64, (if scalar_ltb f.(snapshot_Frame_lo) f'.(snapshot_Frame_lo) then Ok
    f'.(snapshot_Frame_lo) else Ok f.(snapshot_Frame_lo)) = Ok s /\ num s = start) as (s & S & Ns).
  { rewrite num_ltb, (frame_lo _ _ F), (frame_lo _ _ F'). destruct (_ <? _) eqn:C; [apply
      Nat.ltb_lt in C|apply Nat.ltb_ge in C]; eexists; split; try reflexivity;
      rewrite ?(frame_lo _ _ F), ?(frame_lo _ _ F'); unfold start; lia. }
  assert (exists s : u64, (if scalar_ltb f.(snapshot_Frame_hi) f'.(snapshot_Frame_hi) then Ok
    f.(snapshot_Frame_hi) else Ok f'.(snapshot_Frame_hi)) = Ok s /\ num s = stop) as (t & T & Nt).
  { rewrite num_ltb, (frame_hi _ _ F), (frame_hi _ _ F'). destruct (_ <? _) eqn:C; [apply
      Nat.ltb_lt in C|apply Nat.ltb_ge in C]; eexists; split; try reflexivity;
      rewrite ?(frame_hi _ _ F), ?(frame_hi _ _ F'); unfold stop; lia. }
  rewrite S, T. cbn [bind].
  rewrite (overlap_loop inst g gbw e e' f f' t A K K' F F') with (n := Datatypes.S stop - start);
    rewrite ?Ns, ?Nt; try reflexivity; try (unfold start, stop; lia).
  unfold start, stop. unfold entry_size in Kk. apply K3_le in K. rewrite !hi_eq, !lo_eq. lia.
Qed.
Theorem Snp3_ok : Snp3.
Proof.
  intros G inst g gbw e e' f f' A K K' F F'. eexists. split; [|exact (overlap_ok inst g gbw e e' f
    f' A K K' F F')].
  rewrite forallb_forall. split.
  - intros H p P P'. apply ManifestRefl.closed_ref in P, P'. apply andb_true_iff. apply H. apply
      in_seq. lia.
  - intros H p P. apply in_seq in P. apply andb_true_iff. apply H; apply ManifestRefl.closed_ref;
      lia.
Qed.

(*** Snp6 *)
Definition k5one (l : list manifest_Entry_t) (a : manifest_Anchor_t) : bool :=
  let x := num a.(manifest_Anchor_off) + num a.(manifest_Anchor_len) in
  (1 <=? num a.(manifest_Anchor_len)) && (ManifestAlg.num_b x &&
    (existsb (fun e => ManifestAlg.id_eqb (Types.erev (absE e)) (@absDigest Types.RevTag
      a.(manifest_Anchor_rev))) l &&
     forallb (fun e => if ManifestAlg.id_eqb (Types.erev (absE e)) (@absDigest Types.RevTag
       a.(manifest_Anchor_rev)) then
       ManifestAlg.opt_b (fun L => x <=? L) (Types.rlen (absE e)) else true) l)).
Lemma supported_ok l (v : slice snapshot_Frame_t) a : Forall2 frame_of l (slice_to_list v) ->
  forall k, S (length l) <= k ->
  snapshot_supported k a v = Ok (k5one l a).
Proof.
  intros F k K. unfold snapshot_supported, k5one. cbv zeta. rewrite num_eqb. change (num (0 %u64))
    with 0.
  destruct (num a.(manifest_Anchor_len) =? 0) eqn:Z.
  { apply Nat.eqb_eq in Z. rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity. }
  apply Nat.eqb_neq in Z. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb].
  pose proof (checked_add_num a.(manifest_Anchor_off) a.(manifest_Anchor_len)) as S.
  destruct (U64_checked_add _ _) as [stop|]; [|rewrite num_b_false; [reflexivity|exact S]].
  rewrite <- S, num_b_num. cbn [andb]. unfold core_slice_Slice_iter. cbn [bind].
  set (r := @absDigest Types.RevTag a.(manifest_Anchor_rev)).
  enough (X : forall found, snapshot_supported_loop k (slice_to_list v) a.(manifest_Anchor_rev)
    stop found =
    Ok ((found || existsb (fun e => ManifestAlg.id_eqb (Types.erev (absE e)) r) l) &&
      forallb (fun e => if ManifestAlg.id_eqb (Types.erev (absE e)) r then ManifestAlg.opt_b (fun
        L => num stop <=? L) (Types.rlen (absE e)) else true) l))
    by exact (X false).
  clear Z S. revert k K. induction F as [|e f l m Ff F IH]; intros [|k] K found; cbn [length] in
    K; try lia.
  - cbn. rewrite orb_false_r, andb_true_r. reflexivity.
  - cbn [snapshot_supported_loop]. step. rewrite (frame_rev_eq _ f e Ff). fold r. cbn [bind
      existsb forallb].
    destruct (ManifestAlg.id_eqb _ _).
    + rewrite within_ok, (frame_rlen _ _ Ff). cbn [bind]. change (option_map num
        e.(manifest_Entry_rlen)) with (Types.rlen (absE e)).
      destruct (ManifestAlg.opt_b _ _).
      * rewrite IH by lia. cbn. rewrite orb_true_r. reflexivity.
      * rewrite andb_false_r. reflexivity.
    + rewrite IH by lia. reflexivity.
Qed.

(* A loop that puts keys aside and looks each up: seen + rest has no duplicate. *)
Fixpoint fresh_keys {A} (eqb : A -> A -> bool) (seen l : list A) : bool :=
  match l with [] => true | x :: l' => negb (existsb (fun y => eqb y x) seen) && fresh_keys eqb
    (seen ++ [x]) l' end.
Lemma fresh_nodup {A} (eqb : A -> A -> bool) (sym : forall x y, eqb x y = eqb y x) l : forall seen,
  fresh_keys eqb seen l = forallb (fun y => negb (existsb (eqb y) l)) seen && ManifestAlg.nodupb
    eqb l.
Proof.
  induction l as [|x l IH]; intro seen.
  - cbn. symmetry. rewrite andb_true_r. apply forallb_forall. reflexivity.
  - cbn [fresh_keys ManifestAlg.nodupb]. rewrite IH. clear IH. rewrite forallb_app. cbn [forallb].
      rewrite andb_true_r.
    apply eq_true_iff_eq. rewrite !andb_true_iff, !forallb_forall, !negb_true_iff, <-
      !not_true_iff_false, !existsb_exists. split.
    + intros (H1 & (H2 & H3) & H4). split; [|split; assumption]. intros y Y. apply negb_true_iff,
        not_true_iff_false. rewrite existsb_exists.
      intros (z & [<-|Z] & E); [apply H1; exists y; auto|]. specialize (H2 y Y). apply
        negb_true_iff, not_true_iff_false in H2. apply H2, existsb_exists. eauto.
    + intros (H1 & H3 & H4). split; [|split; [split|]]; try assumption.
      * intros (y & Y & E). specialize (H1 y Y). apply negb_true_iff, not_true_iff_false in H1.
          apply H1, existsb_exists. exists x. split; [left; reflexivity|exact E].
      * intros y Y. specialize (H1 y Y). apply negb_true_iff, not_true_iff_false in H1. apply
          negb_true_iff, not_true_iff_false. intro E. apply H1.
        apply existsb_exists in E. destruct E as (z & Z & E). apply existsb_exists. exists z.
          split; [right; exact Z|exact E].
Qed.
Lemma vec_bound {T} (v : alloc_vec_Vec T) : (Z.of_nat (vlen v) <= usize_max)%Z.
Proof. pose proof (vec_fits v) as F. unfold fits_usize in F. apply Z.leb_le in F. exact F. Qed.
Lemma slice_bound {T} (v : slice T) : (Z.of_nat (length (slice_to_list v)) <= usize_max)%Z.
Proof. destruct v as [l F]. pose proof F as F'. unfold fits_usize in F'. rewrite Z.leb_le in F'.
  exact F'. Qed.
Lemma nodupb_map {A B} (eqb : B -> B -> bool) (f : A -> B) l :
  ManifestAlg.nodupb eqb (map f l) = ManifestAlg.nodupb (fun x y => eqb (f x) (f y)) l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map ManifestAlg.nodupb]. rewrite IH. f_equal.
    f_equal. clear IH.
  induction l as [|y l IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. reflexivity.
Qed.
Lemma forallb_map {A B} (g : B -> bool) (f : A -> B) l : forallb g (map f l) = forallb (fun x => g
  (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map forallb]. rewrite IH. reflexivity. Qed.
Lemma forallb_eq {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intro H. induction l as [|x l IH]; [reflexivity|]. cbn [forallb]. rewrite H, IH.
  reflexivity. Qed.
Lemma existsb_map {A B} (g : B -> bool) (f : A -> B) l : existsb g (map f l) = existsb (fun x => g
  (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. reflexivity. Qed.


Theorem Snp6_ok : Snp6.
Proof.
  intros a l v F k K. unfold snapshot_anchored, core_slice_Slice_iter. cbn [bind].
  pose (aeq := fun x y : idris_core_AnchorId_t => ManifestAlg.id_eqb (@absDigest Types.AnchorTag
    x) (absDigest y)).
  transitivity (Ok (fresh_keys aeq [] (map (fun a => a.(manifest_Anchor_aid)) (slice_to_list a))
    && forallb (k5one l) (slice_to_list a))).
  - pose proof (slice_bound a) as B. set (m := slice_to_list a) in *. clearbody m.
    enough (H : forall seen k, 3 + vlen seen + 2 * length m + length l <= k -> (Z.of_nat (vlen
      seen + length m) <= usize_max)%Z ->
      snapshot_anchored_loop k m v seen = Ok (fresh_keys aeq (alloc_vec_Vec_to_list seen) (map
        (fun a => a.(manifest_Anchor_aid)) m) && forallb (k5one l) m))
      by exact (H (alloc_vec_Vec_new _) k K B).
    clear K B k.
    induction m as [|x m IH]; intros seen [|k] K B; cbn [length] in K, B; try lia; [reflexivity|].
    cbn [snapshot_anchored_loop]. step. cbv zeta. rewrite (listed_ok _ aeq eq_AnchorId) by (change
      (slice_to_list (alloc_vec_Vec_deref seen)) with (alloc_vec_Vec_to_list seen); unfold vlen in
      K; lia).
    cbn [bind map fresh_keys forallb]. change (slice_to_list (alloc_vec_Vec_deref seen)) with
      (alloc_vec_Vec_to_list seen).
    destruct (existsb _ _); [reflexivity|]. rewrite (supported_ok l v x F) by lia. cbn [bind negb
      andb].
    destruct (k5one l x); [|rewrite andb_false_r; reflexivity].
    destruct (push_returns seen x.(manifest_Anchor_aid)) as (w & P & W); [lia|]. rewrite P. cbn
      [bind]. pose proof (vlen_push _ _ _ W) as VW.
    rewrite IH by lia. rewrite W. reflexivity.
  - f_equal. rewrite fresh_nodup by (intros; apply id_eqb_sym). cbn [forallb andb]. f_equal.
    + unfold ManifestAlg.k1b, listing. cbn [Types.entries Types.anchors map ManifestAlg.nodupb
        andb]. rewrite map_map, !nodupb_map. reflexivity.
    + unfold ManifestAlg.k5b, listing. cbn [Types.entries Types.anchors]. rewrite forallb_map.
        apply forallb_eq. intro x.
      unfold k5one. rewrite existsb_map, forallb_map. reflexivity.
Qed.

Definition good gbw (e f : manifest_Entry_t) : Prop :=
  ManifestAlg.k4pair (absE e) (absE f) = true /\ ManifestAlg.k7cpair gbw (absE e) (absE f) = true.

Lemma good_self gbw e : K3_of e = true -> good gbw e e.
Proof.
  intro K. split.
  - apply ManifestRefl.k4pair_ref. intros _. split; [reflexivity|]. split.
    + intros L H. rewrite K3_of_eq in K. rewrite !andb_true_iff in K. destruct K as (_ & _ & K).
      change (option_map num e.(manifest_Entry_rlen)) with (Types.rlen (absE e)) in K. rewrite H
        in K. cbn in K. apply Nat.leb_le in K.
      split; [exact K|]. intros L' H'. congruence.
    + intros p x y A B. congruence.
  - apply ManifestRefl.k7cp_ref. intros _ p v w _ _ A B. congruence.
Qed.

Lemma eq_ObjId x y : idris_core_ObjId_Insts_CoreCmpPartialEqObjId_eq x y =
  Ok (ManifestAlg.id_eqb (@absDigest Types.ObjTag x) (absDigest y)).
Proof. exact (eq_digest x y). Qed.
Lemma agree_len (o o' : option u64) : snapshot_agree core_cmp_PartialEqU64 o o' =
  Ok (match option_map num o, option_map num o' with Some x, Some y => x =? y | _, _ => true end).
Proof. destruct o, o'; try reflexivity. cbn. unfold U64_Insts_CoreCmpPartialEqU64_eq. rewrite
  num_eqb. reflexivity. Qed.

Lemma coherent_ok {G} (inst : boundary_Graphemes_t G) g gbw e e' f f' :
  graphemes_agree inst g gbw -> K3_of e = true -> K3_of e' = true -> frame_of e f -> frame_of e'
    f' ->
  Types.erev (absE e) = Types.erev (absE e') ->
  exists b, (b = true <-> good gbw e e' /\ good gbw e' e) /\ forall k, 2 + entry_size e <= k ->
    snapshot_coherent inst k g f f' = Ok b.
Proof.
  intros A K K' F F' R. unfold good. setoid_rewrite ManifestRefl.k4pair_ref. setoid_rewrite
    ManifestRefl.k7cp_ref.
  unfold snapshot_coherent.
  assert (O : idris_core_ObjId_Insts_CoreCmpPartialEqObjId_eq f.(snapshot_Frame_obj)
    f'.(snapshot_Frame_obj) =
    Ok (ManifestAlg.id_eqb (Types.eobj (absE e)) (Types.eobj (absE e')))) by (rewrite (frame_obj _
      _ F), (frame_obj _ _ F'); apply eq_ObjId).
  rewrite O. cbn [bind]. rewrite agree_len, !within_ok, (frame_rlen _ _ F), (frame_rlen _ _ F').
    cbn [bind].
  rewrite (frame_hi _ _ F), (frame_hi _ _ F').
  change (option_map num e.(manifest_Entry_rlen)) with (Types.rlen (absE e)). change (option_map
    num e'.(manifest_Entry_rlen)) with (Types.rlen (absE e')).
  cbn [bind].
  destruct (ManifestAlg.id_eqb (Types.eobj (absE e)) (Types.eobj (absE e'))) eqn:Ob.
  2: { exists false. split; [|reflexivity]. split; [discriminate|]. intros [[H _] _]. apply proj1
    in H; [|exact R]. apply ManifestRefl.id_eqb_spec in H. congruence. }
  apply ManifestRefl.id_eqb_spec in Ob.
  destruct (match Types.rlen (absE e) with Some _ => _ | None => _ end) eqn:Le.
  2: { exists false. split; [|reflexivity]. split; [discriminate|]. intros [[H _] _]. exfalso.
       destruct (Types.rlen (absE e)) as [L|] eqn:E1; [|discriminate]. destruct (Types.rlen (absE
         e')) as [L'|] eqn:E2; [|discriminate].
       apply Nat.eqb_neq in Le. apply Le. apply H; auto. }
  destruct (ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e) <=? L) (Types.rlen (absE e')))
    eqn:W1.
  2: { exists false. split; [|reflexivity]. split; [discriminate|]. intros [_ [H _]]. exfalso.
    destruct (Types.rlen (absE e')) as [L|] eqn:E; [|discriminate].
       cbn [ManifestAlg.opt_b] in W1. apply Nat.leb_gt in W1. destruct (proj1 (proj2 (H (eq_sym
         R))) L eq_refl). lia. }
  destruct (ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e') <=? L) (Types.rlen (absE e)))
    eqn:W2.
  2: { exists false. split; [|reflexivity]. split; [discriminate|]. intros [[H _] _]. exfalso.
    destruct (Types.rlen (absE e)) as [L|] eqn:E; [|discriminate].
       cbn [ManifestAlg.opt_b] in W2. apply Nat.leb_gt in W2. destruct (proj1 (proj2 (H R)) L
         eq_refl). lia. }
  destruct (Snp3_ok G inst g gbw e e' f f' A K K' F F') as (b & B & Run). exists b. split; [|exact
    Run]. rewrite B. clear B Run.
  assert (Len : forall L L', Types.rlen (absE e) = Some L -> Types.rlen (absE e') = Some L' -> L =
    L').
  { intros L L' E1 E2. rewrite E1, E2 in Le. apply Nat.eqb_eq, Le. }
  assert (H1 : forall L, Types.rlen (absE e') = Some L -> ManifestSpec.hi (absE e) <= L) by
    (intros L E; rewrite E in W1; apply Nat.leb_le, W1).
  assert (H2 : forall L, Types.rlen (absE e) = Some L -> ManifestSpec.hi (absE e') <= L) by
    (intros L E; rewrite E in W2; apply Nat.leb_le, W2).
  setoid_rewrite ManifestRefl.closed_ref. setoid_rewrite ManifestRefl.agree_at_ref. setoid_rewrite
    ManifestRefl.agree_answer_ref. split.
  - intro H. repeat split; intros.
    + exact Ob.
    + auto.
    + eapply Len; eauto.
    + pose proof (ManifestRefl.at_some_inside _ _ _ H3). pose proof (ManifestRefl.at_some_inside _
        _ _ H4). eapply (H p); eauto; lia.
    + eapply (H p); eauto.
    + auto.
    + auto.
    + symmetry. eapply Len; eauto.
    + pose proof (ManifestRefl.at_some_inside _ _ _ H3). pose proof (ManifestRefl.at_some_inside _
        _ _ H4). symmetry. eapply (H p); eauto; lia.
    + symmetry. eapply (H p); eauto.
  - intros [[P Q] _] p I I'. split; intros x y X Y.
    + destruct (P R) as (_ & _ & T). eapply T; eauto.
    + eapply (Q R p); eauto.
Qed.

Lemma joins_ok {G} (inst : boundary_Graphemes_t G) g gbw e f pre (out : slice snapshot_Frame_t) :
  graphemes_agree inst g gbw -> K3_of e = true -> frame_of e f -> (forall x, In x pre -> K3_of x =
    true) ->
  Forall2 frame_of pre (slice_to_list out) ->
  exists b, (b = true <-> forall x, In x pre -> absId x.(manifest_Entry_id) <> absId
    e.(manifest_Entry_id) /\ good gbw x e /\ good gbw e x) /\
    forall k, 3 + length pre + list_sum (map entry_size pre) <= k -> snapshot_joins inst k g out f
      = Ok b.
Proof.
  intros A K F Ks Fs. change (snapshot_joins inst) with (fun k g out f => snapshot_joins_loop inst
    k (slice_to_list out) g f). cbv beta.
  induction Fs as [|x h pre out' Fx Fs IH].
  - exists true. split; [split; [intros _ x []|reflexivity]|]. intros [|k] Kk; [cbn in Kk;
      lia|reflexivity].
  - destruct IH as (b & B & Run); [intros; apply Ks; right; assumption|].
    assert (Sz : list_sum (map entry_size (x :: pre)) = entry_size x + list_sum (map entry_size
      pre)) by reflexivity.
    assert (Kx : K3_of x = true) by (apply Ks; left; reflexivity).
    assert (Id : idris_core_EvId_Insts_CoreCmpPartialEqEvId_eq h.(snapshot_Frame_id)
      f.(snapshot_Frame_id) =
      Ok (ManifestAlg.id_eqb (absId x.(manifest_Entry_id)) (absId e.(manifest_Entry_id)))) by
        (rewrite (frame_id _ _ Fx), (frame_id _ _ F); apply eq_EvId).
    assert (Rv : idris_core_RevId_Insts_CoreCmpPartialEqRevId_eq h.(snapshot_Frame_rev)
      f.(snapshot_Frame_rev) =
      Ok (ManifestAlg.id_eqb (Types.erev (absE x)) (Types.erev (absE e)))) by (rewrite (frame_rev
        _ _ Fx), (frame_rev _ _ F); apply eq_RevId).
    assert (Triv : Types.erev (absE x) <> Types.erev (absE e) -> good gbw x e /\ good gbw e x).
    { intro N. unfold good. rewrite !ManifestRefl.k4pair_ref, !ManifestRefl.k7cp_ref. repeat
        split; intros; congruence. }
    destruct (ManifestAlg.id_eqb (absId x.(manifest_Entry_id)) (absId e.(manifest_Entry_id)))
      eqn:I.
    { exists false. split; [split; [discriminate|]|].
      - intro H. destruct (H x (or_introl eq_refl)) as [N _]. apply ManifestRefl.id_eqb_spec in I.
          contradiction.
      - intros [|k] Kk; [lia|]. rewrite Sz in Kk. cbn [length] in Kk. cbn [snapshot_joins_loop].
          step. rewrite Id. reflexivity. }
    assert (N : absId x.(manifest_Entry_id) <> absId e.(manifest_Entry_id)) by (intro H; apply
      ManifestRefl.id_eqb_spec in H; congruence).
    destruct (ManifestAlg.id_eqb (Types.erev (absE x)) (Types.erev (absE e))) eqn:Rb.
    + apply ManifestRefl.id_eqb_spec in Rb. destruct (coherent_ok inst g gbw x e h f A Kx K Fx F
        Rb) as ([|] & C & RunC).
      * exists b. split.
        -- rewrite B. split; [|intros H y Y; apply H; right; exact Y]. intros H y [<-|Y]; [split;
          [exact N|apply C; reflexivity]|apply H, Y].
        -- intros [|k] Kk; [lia|]. rewrite Sz in Kk. cbn [length] in Kk. cbn
          [snapshot_joins_loop]. step. rewrite Id. cbn [bind]. rewrite Rv. cbn [bind].
           rewrite RunC by lia. cbn [bind]. apply Run. lia.
      * exists false. split; [split; [discriminate|]|].
        -- intro H. apply C. apply H. left. reflexivity.
        -- intros [|k] Kk; [lia|]. rewrite Sz in Kk. cbn [length] in Kk. cbn
          [snapshot_joins_loop]. step. rewrite Id. cbn [bind]. rewrite Rv. cbn [bind].
           rewrite RunC by lia. reflexivity.
    + assert (Rn : Types.erev (absE x) <> Types.erev (absE e)) by (intro H; apply
        ManifestRefl.id_eqb_spec in H; congruence).
      exists b. split.
      * rewrite B. split; [|intros H y Y; apply H; right; exact Y]. intros H y [<-|Y]; [split;
          [exact N|exact (Triv Rn)]|apply H, Y].
      * intros [|k] Kk; [lia|]. rewrite Sz in Kk. cbn [length] in Kk. cbn [snapshot_joins_loop].
          step. rewrite Id. cbn [bind]. rewrite Rv. cbn [bind]. apply Run. lia.
Qed.

Definition all_ok gbw (l : list manifest_Entry_t) : Prop :=
  NoDup (map (fun e => absId e.(manifest_Entry_id)) l) /\ (forall e, In e l -> K3_of e = true) /\
  (forall x y, In x l -> In y l -> good gbw x y).
Lemma entries_ok_spec gbw l : entries_ok gbw l = true <-> all_ok gbw l.
Proof.
  unfold entries_ok, all_ok, listing, ManifestAlg.k1b, ManifestAlg.k3b, ManifestAlg.k4b. cbn
    [Types.entries Types.anchors map ManifestAlg.nodupb].
  rewrite andb_true_r, !andb_true_iff, map_map. change (fun x => Types.eid (absE x)) with (fun e
    => absId e.(manifest_Entry_id)).
  rewrite (ManifestRefl.nodupb_ref _ _ _ (ManifestRefl.id_eqb_spec _)).
  assert (K : forallb (fun e => (length (Types.cl e) <=? Types.base e) && (ManifestAlg.num_b
    (ManifestSpec.hi e) &&
     ManifestAlg.opt_b (fun L => ManifestSpec.hi e <=? L) (Types.rlen e))) (map absE l) = true <->
       forall e, In e l -> K3_of e = true).
  { rewrite forallb_map, forallb_forall. unfold K3_of, ManifestAlg.k3b, listing. cbn
      [Types.entries map forallb].
    split; intros H e E; specialize (H e E); rewrite ?andb_true_r in *; exact H. }
  rewrite K. rewrite !(ManifestRefl.pairb_ref _ _ (fun x y => _ x y = true)) by (intros; apply
    iff_refl).
  unfold good. split.
  - intros (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|]. intros x y X Y. split;
      [apply H3|apply H4]; apply in_map; assumption.
  - intros (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|]. split; intros x y X Y; apply
      in_map_iff in X, Y; destruct X as (x' & <- & X), Y as (y' & <- & Y);
      apply H3; assumption.
Qed.

Lemma all_ok_snoc gbw pre e : all_ok gbw pre -> K3_of e = true ->
  (forall x, In x pre -> absId x.(manifest_Entry_id) <> absId e.(manifest_Entry_id) /\ good gbw x
    e /\ good gbw e x) -> all_ok gbw (pre ++ [e]).
Proof.
  intros (N & K & P) Ke H. split; [|split].
  - rewrite map_app. cbn [map]. apply NoDup_app; [exact N|repeat constructor; intros []|].
    intros i I [<-|[]]. apply in_map_iff in I. destruct I as (x & E & X). exact (proj1 (H x X) E).
  - intros x X. apply in_app_iff in X. destruct X as [X|[<-|[]]]; auto.
  - intros x y X Y. apply in_app_iff in X, Y. destruct X as [X|[<-|[]]], Y as [Y|[<-|[]]]; auto;
      try (apply H; assumption). apply good_self, Ke.
Qed.
Lemma all_ok_sub gbw pre e l : all_ok gbw (pre ++ e :: l) -> K3_of e = true /\
  (forall x, In x pre -> absId x.(manifest_Entry_id) <> absId e.(manifest_Entry_id) /\ good gbw x
    e /\ good gbw e x).
Proof.
  intros (N & K & P). assert (E : In e (pre ++ e :: l)) by (apply in_app_iff; right; left;
    reflexivity).
  split; [apply K, E|]. intros x X. assert (X' : In x (pre ++ e :: l)) by (apply in_app_iff; left;
    exact X).
  split; [|split; apply P; assumption]. rewrite map_app in N. cbn [map] in N. apply NoDup_remove_2
    in N. intro H. apply N. apply in_app_iff. left.
  rewrite <- H. apply in_map with (f := fun e => absId e.(manifest_Entry_id)), X.
Qed.

Theorem Snp4_ok : Snp4.
Proof.
  intros G inst g gbw l A.
  change (snapshot_frames inst) with (fun k g (l : slice manifest_Entry_t) => snapshot_frames_loop
    inst k (slice_to_list l) g (alloc_vec_Vec_new snapshot_Frame_t)).
  cbv beta. pose proof (slice_bound l) as Bd. set (m := slice_to_list l) in *. clearbody m. clear
    l.
  enough (H : forall pre (out : alloc_vec_Vec snapshot_Frame_t), Forall2 frame_of pre
    (alloc_vec_Vec_to_list out) -> all_ok gbw pre ->
    (Z.of_nat (length (pre ++ m)) <= usize_max)%Z ->
    exists o, match o with Some v => all_ok gbw (pre ++ m) /\ Forall2 frame_of (pre ++ m)
      (alloc_vec_Vec_to_list v) | None => ~ all_ok gbw (pre ++ m) end /\
      forall k, 4 + 2 * length m + length pre + list_sum (map entry_size (pre ++ m)) <= k ->
        snapshot_frames_loop inst k m g out = Ok o).
  { destruct (H [] (alloc_vec_Vec_new _)) as (o & O & Run); [constructor| |exact Bd|].
    { split; [constructor|]. split; [intros e []|intros x y []]. }
    exists o. split.
    - destruct o as [v|]; [destruct O as [O1 O2]; split; [apply entries_ok_spec, O1|exact O2]|].
      apply not_true_iff_false. rewrite entries_ok_spec. exact O.
    - intros k K. apply Run. unfold entries_size in K. cbn [app length]. lia. }
  clear Bd. induction m as [|e m IH]; intros pre out F Ok_ Bd.
  - exists (Some out). rewrite app_nil_r. split; [split; assumption|]. intros [|k] K;
      [lia|reflexivity].
  - assert (Es : entry_size e + list_sum (map entry_size pre) <= list_sum (map entry_size (pre ++
      e :: m))) by (rewrite map_app, list_sum_app; cbn; lia).
    destruct (Snp2_ok e) as ([f|] & Fr & RunF).
    2: { exists None. split; [intro H; destruct (all_ok_sub _ _ _ _ H); congruence|]. intros [|k]
      K; [lia|]. cbn [snapshot_frames_loop]. step.
         rewrite RunF by (cbn in K; lia). reflexivity. }
    destruct Fr as [Ke Fe].
    destruct (joins_ok inst g gbw e f pre (alloc_vec_Vec_deref out) A Ke Fe (proj1 (proj2 Ok_)) F)
      as ([|] & J & RunJ).
    + destruct (push_returns out f) as (out1 & P & O1).
      { apply Forall2_length in F. unfold vlen. rewrite length_app in Bd. cbn [length] in Bd.
          rewrite <- F. lia. }
      destruct (IH (pre ++ [e]) out1) as (o & O & Run).
      { rewrite O1. apply Forall2_app; [exact F|constructor; [exact Fe|constructor]]. }
      { apply all_ok_snoc; [exact Ok_|exact Ke|apply J; reflexivity]. }
      { rewrite <- app_assoc. exact Bd. }
      rewrite <- app_assoc in O, Run. exists o. split; [exact O|]. intros [|k] K; [lia|]. cbn
        [snapshot_frames_loop]. step.
      cbn [length] in K. rewrite RunF by lia. try_branch. cbv zeta. rewrite RunJ by lia. cbn
        [bind]. rewrite P. cbn [bind]. apply Run.
      cbn [app]. rewrite length_app. cbn [length]. lia.
    + exists None. split.
      * intro H. destruct (all_ok_sub _ _ _ _ H) as [_ H']. apply J in H'. discriminate H'.
      * intros [|k] K; [lia|]. cbn [length] in K. cbn [snapshot_frames_loop]. step. rewrite RunF
          by lia. try_branch. cbv zeta. rewrite RunJ by lia. reflexivity.
Qed.

(*** Widths *)
Lemma num_b_len {T} (v : alloc_vec_Vec T) : ManifestAlg.num_b (vlen v) = true.
Proof.
  apply num_b_iff. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow. pose proof (vec_bound v) as B.
    unfold usize_max in B.
  change (Z.of_nat 2 ^ Z.of_nat 64)%Z with 18446744073709551616%Z. lia.
Qed.
Lemma dig_ok s (d : idris_core_Digest_t) : digests_agree s -> ManifestAlg.dig_b s (digest_num d) =
  true.
Proof.
  intro H. apply ManifestRefl.dig_b_ref. unfold TextSpec.bounded_digest, TextSpec.bounded_width.
    rewrite H.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow. exact (R2_digest_bound_holds d).
Qed.
Lemma chars_ok (v : alloc_vec_Vec char) : forallb ManifestAlg.num_b (absText v) = true.
Proof.
  apply forallb_forall. intros n H. apply in_map_iff in H. destruct H as (c & <- & _). apply
    num_b_iff.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow, Z2Nat.id by apply char_nonneg. change (Z.of_nat 2 ^
    Z.of_nat 64)%Z with 18446744073709551616%Z.
  destruct c as [n H]. cbn. unfold char_in_S in H. rewrite !andb_true_iff in H. destruct H as [[_
    H] _]. apply Z.ltb_lt in H. lia.
Qed.
Lemma text_ok (v : alloc_vec_Vec char) : TextSpec.bounded (TextSpec.utf8len (absText v)) ->
  ManifestAlg.text_b (absText v) = true.
Proof.
  intro U. unfold ManifestAlg.text_b. rewrite absText_length, num_b_len, chars_ok, andb_true_r.
    apply num_b_iff. exact U.
Qed.
Lemma nums_ok (l : list u64) : forallb ManifestAlg.num_b (map num l) = true.
Proof. rewrite forallb_map. apply forallb_forall. intros x _. apply num_b_num. Qed.
Lemma opt_ok (o : option u64) : ManifestAlg.opt_b ManifestAlg.num_b (option_map num o) = true.
Proof. destruct o; [apply num_b_num|reflexivity]. Qed.

Lemma k8_ok s m : digests_agree s -> texts_fit m -> ManifestAlg.k8b s (absM m) = true.
Proof.
  intros D [T1 T2]. unfold ManifestAlg.k8b. cbn [absM Types.schema Types.entries Types.anchors] in
    *. rewrite num_b_num, !length_map.
  change (length (alloc_vec_Vec_to_list ?v)) with (vlen v). rewrite !num_b_len. cbn [andb]. apply
    andb_true_iff. split; rewrite forallb_map; apply forallb_forall; intros x X.
  - destruct (T1 _ (in_map _ _ _ X)) as (A & B & C). unfold ManifestAlg.entry_b. cbn [absE
      Types.eid Types.erev Types.rlen Types.eobj Types.base Types.txt Types.cl Types.cr Types.att
      Types.orig] in *.
    unfold absId, absDigest. cbn [Types.id_nat]. rewrite !(dig_ok s _ D), opt_ok, num_b_num,
      !text_ok, length_map, nums_ok by assumption.
    change (length (alloc_vec_Vec_to_list ?v)) with (vlen v). rewrite num_b_len. reflexivity.
  - pose proof (T2 _ (in_map _ _ _ X)) as A. unfold ManifestAlg.anchor_b. unfold absA, absBasis in
      *.
    cbn [Types.aid Types.arev Types.aoff Types.alen Types.fac Types.page Types.label Types.basis
      Types.method Types.reviewer Types.prov] in *.
    unfold absDigest. cbn [Types.id_nat]. rewrite !(dig_ok s _ D), !num_b_num, text_ok by
      assumption.
    destruct (manifest_AnchorBasis_reviewer _); cbn [option_map ManifestAlg.opt_b Types.id_nat
      andb]; [rewrite num_b_num|]; reflexivity.
Qed.
Lemma k2_ok m : ManifestAlg.k2b (absM m) = true.
Proof.
  unfold ManifestAlg.k2b. cbn [absM Types.entries]. rewrite forallb_map. apply forallb_forall.
    intros e _. cbn [absE Types.txt Types.cl Types.cr].
  rewrite !(proj2 (TextRefl.validb_spec _)) by apply R2_valid_holds. reflexivity.
Qed.

Lemma size_in {A} (f : A -> nat) x l : In x l -> f x <= list_sum (map f l).
Proof. induction l as [|y l IH]; intros []; cbn; [subst; lia|]. specialize (IH H). fold (list_sum
  (map f l)). lia. Qed.

Lemma split_and {A} (f g h : A -> bool) l : (forall x, h x = f x && g x) -> forallb f l && forallb
  g l = forallb h l.
Proof.
  intro H. induction l as [|x l IH]; [reflexivity|]. cbn [forallb]. rewrite <- IH, H. destruct (f
    x), (g x), (forallb f l), (forallb g l); reflexivity.
Qed.
Theorem Snp7_ok : Snp7.
Proof.
  intros G inst g s gbw m A D T k K. unfold snapshot_well_formed. cbv zeta.
  assert (Sz : entries_size (entries_of m) + 2 * vlen m.(manifest_Manifest_anchors) =
    manifest_size m) by (unfold entries_size, manifest_size; lia).
  destruct (Snp4_ok G inst g gbw (alloc_vec_Vec_deref m.(manifest_Manifest_entries)) A) as (o & O
    & Run).
  change (slice_to_list (alloc_vec_Vec_deref m.(manifest_Manifest_entries))) with (entries_of m)
    in *.
  rewrite Run by lia. cbn [bind]. unfold ManifestAlg.wf_K. rewrite k2_ok, (k8_ok s m D T). cbn
    [andb]. unfold ManifestAlg.k6b. cbn [andb]. rewrite andb_true_r.
  set (a := alloc_vec_Vec_to_list m.(manifest_Manifest_anchors)).
  assert (E1 : ManifestAlg.k1b (absM m) = ManifestAlg.k1b (listing (entries_of m) []) &&
    ManifestAlg.k1b (listing [] a)).
  { unfold ManifestAlg.k1b, listing. cbn [Types.entries Types.anchors absM map ManifestAlg.nodupb
      andb]. rewrite andb_true_r. reflexivity. }
  unfold ManifestAlg.k7b. rewrite E1.
  change (ManifestAlg.k3b (absM m)) with (ManifestAlg.k3b (listing (entries_of m) [])).
  change (ManifestAlg.k4b (absM m)) with (ManifestAlg.k4b (listing (entries_of m) [])).
  change (ManifestAlg.k5b (absM m)) with (ManifestAlg.k5b (listing (entries_of m) a)).
  change (Types.entries (absM m)) with (Types.entries (listing (entries_of m) [])).
  set (P5 := fun e => ManifestAlg.k7a (listing [e] []) && forallb (ManifestAlg.k7bpair gbw (absE
    e)) (map absE (entries_of m))).
  assert (E2 : ManifestAlg.k7a (absM m) && ManifestAlg.pairb (ManifestAlg.k7bpair gbw)
    (Types.entries (listing (entries_of m) [])) = forallb P5 (entries_of m)).
  { unfold ManifestAlg.k7a at 1. unfold ManifestAlg.pairb. cbn [listing Types.entries absM]. fold
      (entries_of m).
    rewrite (forallb_map (fun x => forallb (ManifestAlg.k7bpair gbw x) _)), (forallb_map _ absE).
      apply split_and. intro e.
    unfold P5, ManifestAlg.k7a, listing. cbn [Types.entries map]. cbn [forallb]. rewrite
      andb_true_r. reflexivity. }
  unfold entries_ok in O. destruct o as [v|].
  - destruct O as [O F]. rewrite !andb_true_iff in O. destruct O as (-> & -> & -> & ->). rewrite
      !andb_true_r. cbn [andb].
    unfold core_slice_Slice_iter. cbn [bind].
    transitivity (Ok (forallb P5 (entries_of m) && (ManifestAlg.k1b (listing [] a) &&
      ManifestAlg.k5b (listing (entries_of m) a)))).
    2: { rewrite <- E2. f_equal. repeat match goal with |- context [ManifestAlg.k1b ?x] =>
      destruct (ManifestAlg.k1b x) | |- context [ManifestAlg.k5b ?x] => destruct (ManifestAlg.k5b
      x) end;
         cbn; rewrite ?andb_true_r, ?andb_false_r; reflexivity. }
    change (slice_to_list (alloc_vec_Vec_deref m.(manifest_Manifest_entries))) with (entries_of m).
    assert (H : forall l k, (forall e, In e l -> In e (entries_of m)) -> 4 + length l + list_sum
      (map entry_size l) + length (entries_of m) + 2 * length a <= k ->
      snapshot_well_formed_loop inst k l g m.(manifest_Manifest_anchors) v = Ok (forallb P5 l &&
        (ManifestAlg.k1b (listing [] a) && ManifestAlg.k5b (listing (entries_of m) a)))).
    { clear k K Run. induction l as [|e l IH]; intros [|k] In_ K; try lia; cbn
        [snapshot_well_formed_loop]; step; cbv zeta.
      - apply (Snp6_ok (alloc_vec_Vec_deref m.(manifest_Manifest_anchors)) (entries_of m)
          (alloc_vec_Vec_deref v) F).
        change (slice_to_list (alloc_vec_Vec_deref m.(manifest_Manifest_anchors))) with a. cbn in
          K. lia.
      - assert (Es : list_sum (map entry_size (e :: l)) = entry_size e + list_sum (map entry_size
          l)) by reflexivity. rewrite Es in K. cbn [length] in K.
        rewrite (Snp5_ok G inst g gbw e (entries_of m) (alloc_vec_Vec_deref v) A F) by (unfold
          entry_size in K; lia). cbn [bind forallb].
        fold (P5 e). destruct (P5 e); [|reflexivity]. rewrite IH; [reflexivity| |lia]. intros x X.
          apply In_. right. exact X. }
    apply H; [auto|]. unfold manifest_size in K. fold a in K. unfold vlen in K. fold a in K. lia.
  - f_equal. symmetry. apply not_true_iff_false. intro H. rewrite !andb_true_iff in H. destruct H
      as ((H1 & _) & H3 & H4 & _ & _ & _ & H7).
    rewrite H1, H3, H4, H7 in O. discriminate O.
Qed.

(*** Gat1 *)
Lemma listb_ok {A} (f : A -> bool) l : ManifestAlg.num_b (length l) = true -> (forall x, In x l ->
  f x = true) -> PolicyAlg.bounded_listb f l = true.
Proof. intros L H. unfold PolicyAlg.bounded_listb. rewrite L. apply forallb_forall, H. Qed.
Lemma pat_num_ok {T tag} (f : T -> Types.Id tag) g (p : policy_Pat_t T) : (forall x, g
  (Types.id_nat (f x)) = true) ->
  PolicyAlg.bounded_patb g (absPat f p) = true.
Proof.
  intro H. destruct p as [|l]; [reflexivity|]. cbn [absPat PolicyAlg.bounded_patb]. apply
    listb_ok; [rewrite length_map; apply num_b_len|].
  intros x X. apply in_map_iff in X. destruct X as (y & <- & _). apply H.
Qed.
Lemma rev_ok {T tag} (f : T -> Types.Id tag) g (l : alloc_vec_Vec (T * idris_core_Time_t)) :
  (forall x, g (Types.id_nat (f x)) = true) ->
  PolicyAlg.bounded_revlistb g (absRev f (alloc_vec_Vec_to_list l)) = true.
Proof.
  intro H. unfold PolicyAlg.bounded_revlistb, absRev. apply listb_ok; [rewrite length_map; apply
    num_b_len|].
  intros x X. apply in_map_iff in X. destruct X as (y & <- & _). cbn [fst snd]. rewrite H. apply
    num_b_num.
Qed.
Lemma policy_widths s pi : digests_agree s -> PolicyAlg.bounded_policyb s (absP pi) = true.
Proof.
  intro D. unfold PolicyAlg.bounded_policyb. cbn [absP PolicyTypes.policy_id PolicyTypes.iss
    PolicyTypes.ttl PolicyTypes.rules PolicyTypes.rvb PolicyTypes.rvo PolicyTypes.rve
    PolicyTypes.rva PolicyTypes.auth].
  assert (N : forall tag (x : u64), ManifestAlg.num_b (Types.id_nat (@absNum tag x)) = true) by
    (intros; apply num_b_num).
  assert (Dg : forall tag (x : idris_core_Digest_t), ManifestAlg.dig_b s (Types.id_nat (@absDigest
    tag x)) = true) by (intros; apply dig_ok, D).
  rewrite Dg, !num_b_num, !rev_ok by auto. rewrite !listb_ok; [reflexivity|rewrite length_map;
    apply num_b_len| |rewrite length_map; apply num_b_len|].
  - intros x X. apply in_map_iff in X. destruct X as (a & <- & _). unfold PolicyAlg.bounded_authb,
      absAuth.
    cbn [PolicyTypes.auth_reviewer PolicyTypes.auth_key PolicyTypes.auth_proto PolicyTypes.auth_tl
      PolicyTypes.auth_from PolicyTypes.auth_until PolicyTypes.auth_revoked].
    rewrite !N, !Dg, !num_b_num, pat_num_ok, opt_ok by auto. reflexivity.
  - intros x X. apply in_map_iff in X. destruct X as (r & <- & _). unfold PolicyAlg.bounded_ruleb,
      absRule.
    cbn [PolicyTypes.rid PolicyTypes.rule_subj PolicyTypes.rule_obj PolicyTypes.rule_ter
      PolicyTypes.rule_pur PolicyTypes.rule_prv PolicyTypes.rule_basis PolicyTypes.rule_from
      PolicyTypes.rule_until].
    rewrite !N, !num_b_num, !pat_num_ok by auto. reflexivity.
Qed.

Lemma list_from {A} (P : A -> bool) l : (forall x, In x l -> P x = true) -> forallb P l = true.
  Proof. apply forallb_forall. Qed.
Theorem Gat1_ok : Gat1.
Proof.
  intros s pi D k K. unfold gate_valid_policy. rewrite num_eqb. change (num (0 %u64)) with 0.
  unfold PolicyAlg.wf_policy. rewrite (policy_widths s pi D). cbn [absP PolicyTypes.ttl
    PolicyTypes.iss PolicyTypes.rules andb].
  destruct (num pi.(policy_Policy_delta) =? 0) eqn:Z.
  { apply Nat.eqb_eq in Z. rewrite Z. rewrite andb_false_r. reflexivity. }
  apply Nat.eqb_neq in Z. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. cbv zeta.
  pose proof (checked_add_num pi.(policy_Policy_iss) pi.(policy_Policy_delta)) as S. unfold
    core_option_Option_is_none, core_option_Option_is_some.
  destruct (U64_checked_add _ _) as [stop|]; cbn [bind negb]; [|rewrite num_b_false by exact S;
    rewrite !andb_false_r; reflexivity].
  rewrite <- S, num_b_num, andb_true_r. unfold core_slice_Slice_iter. cbn [bind].
  change (slice_to_list (alloc_vec_Vec_deref ?v)) with (alloc_vec_Vec_to_list v).
  pose (req := fun x y : idris_core_RuleId_t => ManifestAlg.id_eqb (@absNum Types.RuleTag x)
    (absNum y)).
  pose (term := fun r => num r.(policy_Rule_from) <? num r.(policy_Rule_until)).
  assert (B := vec_bound pi.(policy_Policy_rules)). unfold policy_size in K. unfold vlen in B, K
    at 1.
  assert (K' : 2 + 2 * length (alloc_vec_Vec_to_list pi.(policy_Policy_rules)) <= k) by lia. clear
    K.
  transitivity (Ok (fresh_keys req [] (map policy_Rule_rid (alloc_vec_Vec_to_list
    pi.(policy_Policy_rules))) && forallb term (alloc_vec_Vec_to_list pi.(policy_Policy_rules)))).
  2: { f_equal. rewrite fresh_nodup by (intros; apply id_eqb_sym). cbn [forallb andb]. rewrite
    map_map, !nodupb_map, forallb_map. reflexivity. }
  enough (H : forall m seen k, 2 + 2 * length m + vlen seen <= k -> (Z.of_nat (vlen seen + length
    m) <= usize_max)%Z ->
    gate_valid_policy_loop k m seen = Ok (fresh_keys req (alloc_vec_Vec_to_list seen) (map
      policy_Rule_rid m) && forallb term m)).
  { apply (H _ (alloc_vec_Vec_new _)); [cbn; lia|exact B]. }
  clear. induction m as [|x m IH]; intros seen [|k] K B; cbn [length] in K, B; try lia;
    [reflexivity|].
  cbn [gate_valid_policy_loop]. step. cbv zeta. rewrite (listed_ok _ req eq_RuleId) by (change
    (slice_to_list (alloc_vec_Vec_deref seen)) with (alloc_vec_Vec_to_list seen); unfold vlen in
    K; lia).
  cbn [bind map fresh_keys forallb]. change (slice_to_list (alloc_vec_Vec_deref seen)) with
    (alloc_vec_Vec_to_list seen).
  destruct (existsb _ _); [reflexivity|]. cbn [negb andb]. rewrite num_leb. unfold term at 1.
    rewrite Nat.ltb_antisym.
  destruct (num x.(policy_Rule_until) <=? num x.(policy_Rule_from)); [cbn; rewrite andb_false_r;
    reflexivity|]. cbn [negb andb].
  destruct (push_returns seen x.(policy_Rule_rid)) as (w & P & W); [lia|]. rewrite P. cbn [bind].
    pose proof (vlen_push _ _ _ W) as VW.
  rewrite IH by lia. rewrite W. reflexivity.
Qed.

(*** Gat3 *)
Definition item_pid_ (s : gate_SkeletonItem_t) : idris_core_PropId_t := match s with
  Gate_SkeletonItem_Quote q => q.(admit_QuoteItem_pid) | Gate_SkeletonItem_Unknown p _ _ => p end.
Theorem Gat3_ok : Gat3.
Proof.
  intros s D.
  assert (Dg : forall tag (x : idris_core_Digest_t), ManifestAlg.dig_b s (Types.id_nat (@absDigest
    tag x)) = true) by (intros; apply dig_ok, D).
  assert (N : forall tag (x : u64), ManifestAlg.num_b (Types.id_nat (@absNum tag x)) = true) by
    (intros; apply num_b_num).
  split.
  2: { intro c. unfold InputAlg.wf_c, absC. cbn [W2Types.c_subj W2Types.c_ter W2Types.c_pur
    W2Types.c_loc W2Types.c_sel].
       rewrite !N. destruct (admit_RequestContext_sel c); [cbn [option_map ManifestAlg.opt_b];
         rewrite Dg|]; reflexivity. }
  intros n_max sk k K. unfold gate_valid_skeleton. cbv zeta. destruct (vec_len_u64
    sk.(gate_Skeleton_items)) as (n & C & Nl). rewrite C. cbn [bind]. rewrite num_ltb, Nl.
  set (l := alloc_vec_Vec_to_list sk.(gate_Skeleton_items)) in *.
  unfold InputAlg.wf_unit. cbv zeta. cbn [absSk W2Types.sk_items W2Types.sk_uid]. fold l. rewrite
    length_map.
  rewrite N. rewrite (num_b_len sk.(gate_Skeleton_items) : ManifestAlg.num_b (length l) = true).
  assert (W : forallb (InputAlg.bounded_itemb s) (map absSItem l) = true).
  { rewrite forallb_map. apply forallb_forall. intros [q|p t b] _; unfold InputAlg.bounded_itemb;
      cbn [absSItem absItem InputSpec.pid].
    - unfold absId. rewrite N, Dg, !num_b_num. destruct (admit_QuoteItem_preq q); [cbn [option_map
        ManifestAlg.opt_b absPreq W2Types.requested_fac]; rewrite Dg|]; reflexivity.
    - rewrite N, num_b_num, length_map. exact (num_b_len b). }
  rewrite W. assert (Q : forallb (InputAlg.earlier_qb (map absSItem l)) (seq 0 (length l)) = true).
  { apply forallb_forall. intros i _. unfold InputAlg.earlier_qb. rewrite nth_error_map. destruct
      (nth_error l i) as [[q|p t b]|]; reflexivity. }
  rewrite Q. cbn [andb]. rewrite !andb_true_r.
  rewrite Nat.ltb_antisym. destruct (length l <=? num n_max); cbn [negb]; [|rewrite andb_false_r;
    reflexivity]. rewrite andb_true_r.
  unfold core_slice_Slice_iter. cbn [bind]. change (slice_to_list (alloc_vec_Vec_deref
    sk.(gate_Skeleton_items))) with l.
  pose (req := fun x y : idris_core_PropId_t => ManifestAlg.id_eqb (@absNum Types.PropTag x)
    (absNum y)).
  transitivity (Ok (fresh_keys req [] (map item_pid_ l))).
  2: { f_equal. rewrite fresh_nodup by (intros; apply id_eqb_sym). cbn [forallb andb]. rewrite
    map_map, !nodupb_map.
       generalize l. clear. intro l. induction l as [|x l IH]; [reflexivity|]. cbn
         [ManifestAlg.nodupb]. rewrite IH. f_equal. f_equal. clear IH.
       induction l as [|y l IH]; [reflexivity|]. cbn [existsb]. rewrite IH. destruct x, y;
         reflexivity. }
  assert (B := vec_bound sk.(gate_Skeleton_items)). unfold vlen in B, K. fold l in B, K.
  enough (H : forall m seen k, 2 + 2 * length m + vlen seen <= k -> (Z.of_nat (vlen seen + length
    m) <= usize_max)%Z ->
    gate_valid_skeleton_loop k m seen = Ok (fresh_keys req (alloc_vec_Vec_to_list seen) (map
      item_pid_ m))).
  { apply (H _ (alloc_vec_Vec_new _)); [cbn; lia|exact B]. }
  clear. induction m as [|x m IH]; intros seen [|k] K B; cbn [length] in K, B; try lia;
    [reflexivity|].
  cbn [gate_valid_skeleton_loop]. step.
  replace (match x with Gate_SkeletonItem_Quote q => Ok q.(admit_QuoteItem_pid) |
    Gate_SkeletonItem_Unknown p _ _ => Ok p end) with (Ok (item_pid_ x)) by (destruct x;
    reflexivity).
  cbn [bind]. cbv zeta. rewrite (listed_ok _ req eq_PropId) by (change (slice_to_list
    (alloc_vec_Vec_deref seen)) with (alloc_vec_Vec_to_list seen); unfold vlen in K; lia).
  cbn [bind map fresh_keys]. change (slice_to_list (alloc_vec_Vec_deref seen)) with
    (alloc_vec_Vec_to_list seen).
  destruct (existsb _ _); [reflexivity|]. cbn [negb andb].
  destruct (push_returns seen (item_pid_ x)) as (w & P & V); [lia|]. rewrite P. cbn [bind]. pose
    proof (vlen_push _ _ _ V) as VW.
  rewrite IH by lia. rewrite V. reflexivity.
Qed.

(*** Gat4 *)
Theorem Gat4_ok : Gat4.
Proof.
  intros G inst g p kid m pi c t l A Kd WF.
  change (gate_decide inst) with (fun k g kid m pi c t (l : slice gate_SkeletonItem_t) =>
    gate_decide_loop inst k (slice_to_list l) g kid m pi c t (alloc_vec_Vec_new
    gate_ReleaseItem_t)). cbv beta.
  pose proof (slice_bound l) as B. set (x := slice_to_list l) in *. clearbody x. clear l.
  enough (H : forall (out : alloc_vec_Vec gate_ReleaseItem_t), (Z.of_nat (vlen out + length x) <=
    usize_max)%Z ->
    exists v, (forall e payload qs, map absOut (alloc_vec_Vec_to_list v) = map absOut
      (alloc_vec_Vec_to_list out) ++
      map (GateA.release_item p e payload qs) (map (GateA.plan_item p (absM m) (absP pi) (absC c)
        (num t)) (map absSItem x))) /\
    forall k, 1 + length x + enough_admit m pi <= k -> gate_decide_loop inst k x g kid m pi c t
      out = Ok v) by exact (H (alloc_vec_Vec_new _) B).
  clear B. induction x as [|s x IH]; intros out B.
  - exists out. split; [intros; symmetry; apply app_nil_r|]. intros [|k] K; [lia|reflexivity].
  - assert (I : exists i, (forall e payload qs, absOut i = GateA.release_item p e payload qs
      (GateA.plan_item p (absM m) (absP pi) (absC c) (num t) (absSItem s))) /\
      forall k, enough_admit m pi <= k -> match s with
        | Gate_SkeletonItem_Quote q => r <- admit_admit_q inst k g kid m pi c t q; Ok
          (Gate_ReleaseItem_Quote q.(admit_QuoteItem_pid) r)
        | Gate_SkeletonItem_Unknown pid tag _ => Ok (Gate_ReleaseItem_Unknown pid tag) end = Ok i).
    { destruct s as [q|pid tag body].
      - destruct (A3_holds G inst g p kid m pi c t q A Kd WF) as (r & R & Run). exists
          (Gate_ReleaseItem_Quote q.(admit_QuoteItem_pid) r). split.
        + intros. cbn [absOut absSItem absItem GateA.plan_item GateA.release_item]. rewrite R.
            reflexivity.
        + intros k K. rewrite Run by exact K. reflexivity.
      - exists (Gate_ReleaseItem_Unknown pid tag). split; reflexivity. }
    destruct I as (i & Hi & Ri). cbn [length] in B. destruct (push_returns out i) as (w & P & W);
      [lia|]. pose proof (vlen_push _ _ _ W) as VW.
    destruct (IH w) as (v & V & Run); [lia|]. exists v. split.
    + intros. rewrite (V e payload qs), W, map_app, <- app_assoc. cbn [map app]. rewrite (Hi e
        payload qs). reflexivity.
    + intros [|k] K; cbn [length] in K; [lia|]. cbn [gate_decide_loop]. step. rewrite Ri by lia.
        cbn [bind]. rewrite P. cbn [bind]. apply Run. lia.
Qed.

(*** U *)
Theorem U1_ok : U1.
Proof.
  intros G inst g p n_max kid m pi c t sk (A & Kd & Nm & T & D).
  destruct sk as [sk|].
  2: { exists (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_MalformedUnit). split; [|reflexivity].
    intros h o u U. unfold GateA.gate_a. rewrite U. reflexivity. }
  assert (R : exists r, (forall h o (u : W2Types.RawUnit), absUnit r = match GateA.preflight p
    (absM m) (absP pi) (absC c) (num t) (absSk sk) with
      | Some why => W2Types.UnitW why
      | None => let planned := map (GateA.plan_item p (absM m) (absP pi) (absC c) (num t))
        (W2Types.sk_items (absSk sk)) in
          W2Types.UnitOk (W2Types.mkHeader (W2Types.sk_uid (absSk sk)) (W2Types.gp_kid p (absM m))
            (PolicyTypes.policy_id (absP pi)) (absC c) (num t))
            (map (GateA.release_item p (env m pi h o c t) (W2Types.pay u) (flat_map GateA.qr_row
              planned)) planned) end) /\
    forall k, enough_gate m pi (Some sk) <= k -> gate_gate_a inst k g n_max kid m pi c t (Some sk)
      = Ok r).
  2: { destruct R as (r & R & Run). exists r. split; [|exact Run]. intros h o u U. unfold
    GateA.gate_a. rewrite U. exact (R h o u). }
  unfold gate_gate_a, enough_gate, skeleton_size, GateA.preflight.
  assert (R1 : forall k, 4 + 2 * (manifest_size m + policy_size pi + vlen
    sk.(gate_Skeleton_items)) <= k ->
    snapshot_well_formed inst k g m = Ok (ManifestAlg.wf_K (W2Types.gp_scheme p) (W2Types.gp_gbw
      p) (absM m))) by (intros; apply Snp7_ok; [exact A|exact D|exact T|lia]).
  destruct (ManifestAlg.wf_K _ _ _) eqn:WF; cbn [negb].
  2: { eexists. split; [|intros k K; rewrite R1 by exact K; reflexivity]. reflexivity. }
  assert (R2 : forall k, 4 + 2 * (manifest_size m + policy_size pi + vlen
    sk.(gate_Skeleton_items)) <= k ->
    gate_valid_policy k pi = Ok (PolicyAlg.wf_policy (W2Types.gp_scheme p) (absP pi))) by (intros;
      apply Gat1_ok; [exact D|lia]).
  destruct (PolicyAlg.wf_policy _ _); cbn [negb].
  2: { eexists. split; [|intros k K; rewrite R1 by exact K; cbn [bind]; rewrite R2 by exact K;
    reflexivity]. reflexivity. }
  pose proof (Gat2_ok pi t) as R3. destruct (PolicyAlg.fresh _ _); cbn [negb].
  2: { eexists. split; [|intros k K; rewrite R1 by exact K; cbn [bind]; rewrite R2 by exact K; cbn
    [bind]; cbv zeta; rewrite R3; reflexivity]. reflexivity. }
  rewrite (proj2 (Gat3_ok _ D) c). cbn [negb].
  assert (R4 : forall k, 4 + 2 * (manifest_size m + policy_size pi + vlen
    sk.(gate_Skeleton_items)) <= k ->
    gate_valid_skeleton k n_max sk = Ok (InputAlg.wf_unit (W2Types.gp_scheme p) (W2Types.gp_nmax
      p) (absSk sk))) by (intros; rewrite <- Nm; apply Gat3_ok; [exact D|lia]).
  destruct (InputAlg.wf_unit _ _ _); cbn [negb].
  2: { eexists. split; [|intros k K; rewrite R1 by exact K; cbn [bind]; rewrite R2 by exact K; cbn
    [bind]; cbv zeta; rewrite R3; cbn [bind]; rewrite R4 by exact K; reflexivity]. reflexivity. }
  apply ManifestRefl.L3_5 in WF. destruct (Gat4_ok G inst g p kid m pi c t (alloc_vec_Vec_deref
    sk.(gate_Skeleton_items)) A Kd WF) as (v & V & Run).
  eexists. split.
  2: { intros k K. rewrite R1 by exact K. cbn [bind]. rewrite R2 by exact K. cbn [bind]. cbv zeta.
    rewrite R3. cbn [bind]. rewrite R4 by exact K. cbn [bind].
       replace {| policy_Policy_pid := _; policy_Policy_iss := _; policy_Policy_delta := _;
         policy_Policy_rules := _; policy_Policy_rvb := _; policy_Policy_rvo := _;
         policy_Policy_rve := _; policy_Policy_rva := _; policy_Policy_auth := _ |} with pi by
           (destruct pi; reflexivity).
       rewrite Run; [reflexivity|]. change (length (slice_to_list (alloc_vec_Vec_deref ?v))) with
         (vlen v). unfold enough_admit. lia. }
  intros h o u. cbn [absUnit]. f_equal.
  - unfold absHeader. cbn. rewrite <- Kd. reflexivity.
  - apply V.
Qed.
Theorem U2_ok : U2.
Proof.
  intros G inst g p n_max kid m pi c t sk h o u k r P U K H. destruct (U1_ok G inst g p n_max kid
    m pi c t sk P) as (r' & E & Run).
  rewrite Run in H by exact K. injection H as <-. rewrite (E h o u U). apply GateASound.T4.
Qed.

(*** Cases *)
Notation "'U' n" := (eval_result_refl (mk_scalar U64 n%Z) eq_refl) (at level 9, n at level 9).
Notation "'V' l" := (exist _ l eq_refl) (at level 9, l at level 9).
Definition byte (n : Z) : u8 := match mk_scalar U8 n with Ok x => x | Fail_ _ => 0 %u8 end.
Definition D (n : Z) : idris_core_Digest_t := exist _ (repeat (byte 0) 31 ++ [byte n]) eq_refl.
Definition chr (n : Z) (H : char_in_S n = true) : char := exist _ n H.
Definition ab : alloc_vec_Vec char := V [chr 65 eq_refl; chr 66 eq_refl].
Definition none : alloc_vec_Vec char := V [].
Definition case_entry (rlen : option u64) : manifest_Entry_t := {| manifest_Entry_id := D 1;
  manifest_Entry_rev := D 10; manifest_Entry_rlen := rlen;
  manifest_Entry_obj := D 20; manifest_Entry_base := U 100; manifest_Entry_txt := ab;
    manifest_Entry_cl := none; manifest_Entry_cr := none;
  manifest_Entry_att := V []; manifest_Entry_orig := D 30 |}.
Definition case_anchor (label : alloc_vec_Vec char) : manifest_Anchor_t := {| manifest_Anchor_aid
  := D 5; manifest_Anchor_rev := D 10;
  manifest_Anchor_off := U 90; manifest_Anchor_len := U 20; manifest_Anchor_fac := D 40;
    manifest_Anchor_page := U 7; manifest_Anchor_label := label;
  manifest_Anchor_st := Manifest_AnchorStatus_Verified;
  manifest_Anchor_basis := {| manifest_AnchorBasis_method := U 1; manifest_AnchorBasis_reviewer :=
    None; manifest_AnchorBasis_prov := D 30 |} |}.
Definition case_m label : manifest_Manifest_t := {| manifest_Manifest_schema := U 1;
  manifest_Manifest_entries := V [case_entry None];
  manifest_Manifest_anchors := V [case_anchor label] |}.
Definition case_pi : policy_Policy_t := {| policy_Policy_pid := D 3; policy_Policy_iss := U 0;
  policy_Policy_delta := U 100;
  policy_Policy_rules := V [{| policy_Rule_rid := U 1; policy_Rule_eff := Policy_Effect_Allow;
    policy_Rule_subj := Policy_Pat_Any; policy_Rule_obj := Policy_Pat_Any;
    policy_Rule_ter := Policy_Pat_Any; policy_Rule_pur := Policy_Pat_Any; policy_Rule_op :=
      Idris_core_Op_Citation; policy_Rule_prv := Policy_Pat_Any;
    policy_Rule_basis := U 1; policy_Rule_from := U 0; policy_Rule_until := U 90 |}];
  policy_Policy_rvb := V []; policy_Policy_rvo := V []; policy_Policy_rve := V [];
    policy_Policy_rva := V []; policy_Policy_auth := V [] |}.
Definition case_c : admit_RequestContext_t := {| admit_RequestContext_subj := U 11;
  admit_RequestContext_ter := U 12; admit_RequestContext_pur := U 13;
  admit_RequestContext_loc := U 14; admit_RequestContext_sel := Some (D 10) |}.
Definition case_quote pid ev : gate_SkeletonItem_t := Gate_SkeletonItem_Quote {|
  admit_QuoteItem_pid := pid; admit_QuoteItem_ev := D ev; admit_QuoteItem_off := U 0;
  admit_QuoteItem_len := U 2; admit_QuoteItem_preq := Some {| admit_PageRequest_fac := D 40;
    admit_PageRequest_fallback := false |} |}.
Definition case_sk : gate_Skeleton_t := {| gate_Skeleton_uid := U 9;
  gate_Skeleton_items := V [case_quote (U 21) 1; Gate_SkeletonItem_Unknown (U 22) (U 23) (V [byte
    1; byte 200]); case_quote (U 24) 2] |}.
Definition case_g : boundary_Graphemes_t unit := {| boundary_Graphemes_t_boundary := fun _ _ _ _ _
  => Ok (Some true) |}.
Definition case_p hash : W2Types.GateParams := {| W2Types.gp_scheme := Types.mkScheme hash;
  W2Types.gp_nmax := 3; W2Types.gp_gbw := fun _ _ _ _ => Some true;
  W2Types.gp_dec_sk := fun _ => Some (absSk case_sk); W2Types.gp_dec_tp := fun _ => None;
    W2Types.gp_parseT := fun _ => None;
  W2Types.gp_kid := fun _ => Types.mkId 2 |}.
Definition case_u : W2Types.RawUnit := {| W2Types.sb := []; W2Types.pay := [] |}.
Definition case_answer m k := gate_gate_a case_g k tt (U 3) (D 2) m case_pi case_c (U 50) (Some
  case_sk).

(* U1 and U2 are not empty: the premises hold, the skeleton is decoded, the unit is released with a
   quote and its page, an unknown item and a refused quote. *)
Theorem premises_hold : gate_premises case_g tt (case_p 32) (U 3) (D 2) (case_m none) /\ decoded
  (case_p 32) case_u (Some case_sk).
Proof.
  split; [|reflexivity]. split; [intros win sot eot j _; reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [|reflexivity].
  split; intros x [<-|[]]; repeat split; apply (TextRefl.bounded_widthb_spec 64); vm_compute;
    reflexivity.
Qed.
Theorem released : exists h l, case_answer (case_m none) (enough_gate (case_m none) case_pi (Some
  case_sk)) = Ok (Gate_ReleaseUnit_Released h l) /\
  absUnit (Gate_ReleaseUnit_Released h l) = GateA.gate_a (case_p 32) (env (case_m none) case_pi []
    [] case_c (U 50)) case_u /\
  absHeader h = {| W2Types.h_uid := Types.mkId 9; W2Types.h_kid := Types.mkId 2; W2Types.h_ppid :=
    Types.mkId 3;
    W2Types.h_c := {| W2Types.c_subj := Types.mkId 11; W2Types.c_ter := Types.mkId 12;
      W2Types.c_pur := Types.mkId 13; W2Types.c_loc := Types.mkId 14;
      W2Types.c_sel := Some (Types.mkId 10) |}; W2Types.h_t := 50 |} /\
  map absOut (alloc_vec_Vec_to_list l) = [
    W2Types.mkItem (Types.mkId 21) W2Types.KQ (W2Types.DQ {| W2Types.q_pid := Types.mkId 21;
      W2Types.q_txt := [65; 66]; W2Types.q_ev := Types.mkId 1;
      W2Types.q_off := 0; W2Types.q_len := 2; W2Types.q_rev := Types.mkId 10; W2Types.q_obj :=
        Types.mkId 20; W2Types.q_orig := Types.mkId 30; W2Types.q_aoff := 100;
      W2Types.q_kid := Types.mkId 2; W2Types.q_ppid := Types.mkId 3; W2Types.q_page :=
        W2Types.Verified (Types.mkId 40) [Types.mkId 7] [Types.mkId 5]; W2Types.q_vu := 90 |});
    W2Types.mkItem (Types.mkId 22) (W2Types.KX 23) (W2Types.DW W2Types.unsupported_type);
    W2Types.mkItem (Types.mkId 24) W2Types.KQ (W2Types.DW W2Types.missing_entry)].
Proof.
  eexists _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split;
    vm_compute; reflexivity.
Qed.

(*** The two premises about widths are needed: without either U1 is false *)
Definition no_premise (hash : nat) (m : manifest_Manifest_t) : Prop :=
  (exists k r, case_answer m k = Ok r /\ (exists h l, r = Gate_ReleaseUnit_Released h l)) /\
  GateA.gate_a (case_p hash) (env m case_pi [] [] case_c (U 50)) case_u = W2Types.UnitW
    W2Types.invalid_snapshot.
Theorem hash_bytes_needed : no_premise 0 (case_m none).
Proof. split; [exists 50; eexists; split; [vm_compute; reflexivity|eauto]|vm_compute;
  reflexivity]. Qed.

(* A label of 2^63 scalars of two bytes each. *)
Lemma label_exists : exists v, ~ TextSpec.bounded (TextSpec.utf8len (absText v)).
Proof.
  set (n := Z.to_nat (2 ^ 63)). set (e := chr 233 eq_refl).
  assert (F : fits_usize (repeat e n) = true).
  { unfold fits_usize. rewrite repeat_length. unfold n. rewrite Z2Nat.id by discriminate.
      reflexivity. }
  exists (exist (fun l => fits_usize l = true) _ F). unfold absText, absT, alloc_vec_Vec_deref,
    slice_to_list, alloc_vec_Vec_to_list. cbn [proj1_sig].
  assert (L : forall k, TextSpec.utf8len (map (fun c => Z.to_nat (char_to_Z c)) (repeat e k)) = 2
    * k).
  { induction k as [|k IH]; [reflexivity|]. cbn [repeat map TextSpec.utf8len]. rewrite IH. change
      (TextSpec.u8 _) with 2. lia. }
  rewrite L. unfold TextSpec.bounded, TextSpec.bounded_width. intro H. apply Nat2Z.inj_lt in H.
    rewrite Nat2Z.inj_mul, Nat2Z.inj_pow in H.
  unfold n in H. rewrite Z2Nat.id in H by discriminate. revert H. change (Z.of_nat 2 ^ Z.of_nat
    64)%Z with 18446744073709551616%Z.
  change (2 ^ 63)%Z with 9223372036854775808%Z. lia.
Qed.
Theorem utf8len_needed : exists label, no_premise 32 (case_m label).
Proof.
  destruct label_exists as [v Big]. exists v. split.
  - exists 50. eexists. split; [vm_compute; reflexivity|eauto].
  - unfold GateA.gate_a. cbn [case_p W2Types.gp_dec_sk]. unfold GateA.preflight.
    enough (H : ManifestAlg.wf_K (Types.mkScheme 32) (fun _ _ _ _ => Some true) (absM (case_m v))
      = false) by (cbn [case_p env W2Types.env_m W2Types.gp_scheme W2Types.gp_gbw]; rewrite H;
      reflexivity).
    apply not_true_iff_false. intro H. apply ManifestRefl.L3_5 in H. destruct H as (_ & _ & _ & _
      & _ & _ & _ & _ & _ & _ & _ & A).
    rewrite Forall_forall in A. specialize (A (absA (case_anchor v)) (or_introl eq_refl)).
      destruct A as (_ & _ & _ & _ & _ & _ & (_ & A & _) & _).
    exact (Big A).
Qed.

(*** What no goal of the stage sees: the bytes of the body of an unknown item *)
Definition reversed (s : W2Types.SItem) : W2Types.SItem := match s with W2Types.SX p t b =>
  W2Types.SX p t (rev b) | _ => s end.
Definition rev_sk (sk : W2Types.Sk) : W2Types.Sk := {| W2Types.sk_uid := W2Types.sk_uid sk;
  W2Types.sk_items := map reversed (W2Types.sk_items sk) |}.
Definition rev_p (p : W2Types.GateParams) : W2Types.GateParams := {| W2Types.gp_scheme :=
  W2Types.gp_scheme p; W2Types.gp_nmax := W2Types.gp_nmax p;
  W2Types.gp_gbw := W2Types.gp_gbw p; W2Types.gp_dec_sk := fun b => option_map rev_sk
    (W2Types.gp_dec_sk p b); W2Types.gp_dec_tp := W2Types.gp_dec_tp p;
  W2Types.gp_parseT := W2Types.gp_parseT p; W2Types.gp_kid := W2Types.gp_kid p |}.
Theorem body_unseen : (forall sk sk', rev_sk (absSk sk) = rev_sk (absSk sk') -> sk = sk') /\
  forall p e u, GateA.gate_a (rev_p p) e u = GateA.gate_a p e u.
Proof.
  split.
  - intros sk sk' H. apply R6s. destruct (absSk sk) as [i l], (absSk sk') as [i' l']. injection H
      as I L. f_equal; [exact I|].
    refine (map_inj reversed _ _ _ L). intros [] [] E; try discriminate E; try exact E. injection
      E as -> -> E. f_equal.
    rewrite <- (rev_involutive body), E. apply rev_involutive.
  - intros p e u. unfold GateA.gate_a. cbn [rev_p W2Types.gp_dec_sk]. destruct (W2Types.gp_dec_sk
      p (W2Types.sb u)) as [sk|]; [|reflexivity]. cbn [option_map].
    assert (W : InputAlg.wf_unit (W2Types.gp_scheme p) (W2Types.gp_nmax p) (rev_sk sk) =
      InputAlg.wf_unit (W2Types.gp_scheme p) (W2Types.gp_nmax p) sk).
    { unfold InputAlg.wf_unit, rev_sk. cbn [W2Types.sk_items W2Types.sk_uid]. rewrite length_map,
        map_map.
      replace (map (fun x => InputSpec.pid (reversed x)) (W2Types.sk_items sk)) with (map
        InputSpec.pid (W2Types.sk_items sk)) by (apply map_ext; intros []; reflexivity).
      rewrite forallb_map. rewrite (forallb_eq (fun x => InputAlg.bounded_itemb (W2Types.gp_scheme
        p) (reversed x)) (InputAlg.bounded_itemb (W2Types.gp_scheme p)))
        by (intros [|? ?|p0 t b]; [reflexivity|reflexivity|]; unfold InputAlg.bounded_itemb; cbn
          [reversed InputSpec.pid]; rewrite length_rev; reflexivity).
      rewrite (forallb_eq (InputAlg.earlier_qb (map reversed (W2Types.sk_items sk)))
        (InputAlg.earlier_qb (W2Types.sk_items sk))); [reflexivity|].
      intro i. unfold InputAlg.earlier_qb. rewrite nth_error_map, firstn_map. destruct (nth_error
        _ i) as [[]|]; try reflexivity. cbn.
      rewrite existsb_map.
      induction (firstn i (W2Types.sk_items sk)) as [|[] l IH]; [reflexivity|cbn [existsb];
        rewrite <- IH; reflexivity..]. }
    assert (Pl : map (GateA.plan_item (rev_p p) (W2Types.env_m e) (W2Types.env_policy e)
      (W2Types.env_c e) (W2Types.env_t e)) (W2Types.sk_items (rev_sk sk)) =
      map (GateA.plan_item p (W2Types.env_m e) (W2Types.env_policy e) (W2Types.env_c e)
        (W2Types.env_t e)) (W2Types.sk_items sk)).
    { cbn [rev_sk W2Types.sk_items]. rewrite map_map. apply map_ext. intros []; reflexivity. }
    unfold GateA.preflight. cbn [rev_p W2Types.gp_scheme W2Types.gp_nmax W2Types.gp_gbw]. rewrite
      W, Pl.
    destruct (negb _); [reflexivity|]. destruct (negb _); [reflexivity|]. destruct (negb _);
      [reflexivity|]. destruct (negb _); [reflexivity|]. destruct (negb _); [reflexivity|].
    f_equal.
Qed.
(* Hence an example must compare the bytes; they are compared as numbers, the proof inside a Byte
  is opaque. *)
Definition body_bytes (s : W2Types.SItem) : list nat := match s with W2Types.SX _ _ b =>
  Types.bytes_to_nats b | _ => [] end.
Example fields_unknown : absSItem (Gate_SkeletonItem_Unknown (U 22) (U 23) (V [byte 1; byte 200]))
  =
    W2Types.SX (Types.mkId 22) 23 (map absByte [byte 1; byte 200]) /\
  body_bytes (absSItem (Gate_SkeletonItem_Unknown (U 22) (U 23) (V [byte 1; byte 200]))) = [1;
    200].
Proof. split; reflexivity. Qed.
Goal absSItem (Gate_SkeletonItem_Unknown (U 22) (U 23) (V [byte 1])) = W2Types.SX (Types.mkId 22)
  23 [Types.mkByte 1 eq_refl].
Proof. Fail reflexivity. Fail (vm_compute; reflexivity). Abort.
Example fields_refusal : map absRefusal [Gate_UnitRefusal_MalformedUnit;
  Gate_UnitRefusal_InvalidSnapshot; Gate_UnitRefusal_InvalidPolicy; Gate_UnitRefusal_StalePolicy;
  Gate_UnitRefusal_InvalidUnit] =
  [W2Types.malformed_unit; W2Types.invalid_snapshot; W2Types.invalid_policy; W2Types.stale_policy;
    W2Types.invalid_unit].
Proof. reflexivity. Qed.

(*** What the goals do see: an exchange of two fields *)
(* pid and tag exchanged in the image of an unknown item: Gat3 becomes false *)
Definition swS (s : gate_SkeletonItem_t) : W2Types.SItem := match s with
  | Gate_SkeletonItem_Unknown pid tag b => W2Types.SX (Types.mkId (num tag)) (Types.id_nat
    (@absNum Types.PropTag pid)) (map absByte (alloc_vec_Vec_to_list b))
  | _ => absSItem s end.
Definition swSk (sk : gate_Skeleton_t) : W2Types.Sk := {| W2Types.sk_uid := absNum
  sk.(gate_Skeleton_uid); W2Types.sk_items := map swS (alloc_vec_Vec_to_list
  sk.(gate_Skeleton_items)) |}.
Definition two : gate_Skeleton_t := {| gate_Skeleton_uid := U 9; gate_Skeleton_items := V
  [Gate_SkeletonItem_Unknown (U 1) (U 7) (V []); Gate_SkeletonItem_Unknown (U 2) (U 7) (V [])] |}.
Example noticed : gate_valid_skeleton 100 (U 3) two = Ok true /\ InputAlg.wf_unit (Types.mkScheme
  32) 3 (swSk two) = false /\ InputAlg.wf_unit (Types.mkScheme 32) 3 (absSk two) = true.
Proof. vm_compute. repeat split. Qed.
(* kid and ppid exchanged in the header: the equation of U1 becomes false on the case of Ext *)
Definition swH (h : gate_UnitHeader_t) : W2Types.Header := {| W2Types.h_uid := absNum
  h.(gate_UnitHeader_uid); W2Types.h_kid := absDigest h.(gate_UnitHeader_ppid);
  W2Types.h_ppid := absDigest h.(gate_UnitHeader_kid); W2Types.h_c := absC h.(gate_UnitHeader_c);
    W2Types.h_t := num h.(gate_UnitHeader_at) |}.
Example header_noticed : exists h l, case_answer (case_m none) 200 = Ok (Gate_ReleaseUnit_Released
  h l) /\
  W2Types.UnitOk (swH h) (map absOut (alloc_vec_Vec_to_list l)) <> GateA.gate_a (case_p 32) (env
    (case_m none) case_pi [] [] case_c (U 50)) case_u.
Proof. eexists _, _. split; [vm_compute; reflexivity|]. intro H. apply (f_equal (fun u => match u
  with W2Types.UnitOk h _ => Types.id_nat (W2Types.h_kid h) | _ => 0 end)) in H. vm_compute in H.
  discriminate H. Qed.

(*** The audit *)
Print Assumptions R6s.
Print Assumptions R6u.
Print Assumptions Snp1_ok.
Print Assumptions Snp2_ok.
Print Assumptions Snp3_ok.
Print Assumptions Snp4_ok.
Print Assumptions Snp5_ok.
Print Assumptions Snp6_ok.
Print Assumptions Snp7_ok.
Print Assumptions Gat1_ok.
Print Assumptions Gat2_ok.
Print Assumptions Gat3_ok.
Print Assumptions Gat4_ok.
Print Assumptions U1_ok.
Print Assumptions U2_ok.
Print Assumptions premises_hold.
Print Assumptions released.
Print Assumptions hash_bytes_needed.
Print Assumptions utf8len_needed.
Print Assumptions body_unseen.
Print Assumptions noticed.
Print Assumptions header_noticed.
