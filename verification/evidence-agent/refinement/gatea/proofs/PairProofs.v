(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proof of the goal Snp4 of GoalsGateA.v about snapshot_frames of gen/. Rust compares each
   pair of entries once, the model all ordered pairs, an entry with itself among them;
   entries_ok_snoc is where the two meet. The argument about what a mutant changes, the walk of
   joins over all the frames before the new one, stands inside the theorem. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestSpec ManifestAlg ManifestRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr GoalsAdmitQ Loops PageProofs ReprGateA GoalsGateA FrameProofs.

(*** Two entries *)

(* K4 and K7(c) of the model for a pair, in both orders. *)
Definition agreed gbw (x y : Types.Entry) : bool :=
  (ManifestAlg.k4pair x y && ManifestAlg.k7cpair gbw x y) &&
  (ManifestAlg.k4pair y x && ManifestAlg.k7cpair gbw y x).

Lemma agreed_sym gbw x y : agreed gbw x y = agreed gbw y x.
Proof. apply andb_comm. Qed.

Lemma agreed_apart gbw x y : ManifestAlg.id_eqb (Types.erev x) (Types.erev y) = false ->
  agreed gbw x y = true.
Proof.
  intro R. unfold agreed, ManifestAlg.k4pair, ManifestAlg.k7cpair.
  rewrite (id_eqb_sym (Types.erev y)), R. reflexivity.
Qed.

(* For one revision, in the order of the checks of coherent. *)
Lemma agreed_same gbw x y : Types.erev x = Types.erev y -> (agreed gbw x y = true <->
  Types.eobj x = Types.eobj y /\
  (forall L, Types.rlen x = Some L -> forall L', Types.rlen y = Some L' -> L = L') /\
  (forall L, Types.rlen y = Some L -> ManifestSpec.hi x <= L) /\
  (forall L, Types.rlen x = Some L -> ManifestSpec.hi y <= L) /\
  forall p, ManifestAlg.inside_closed x p = true -> ManifestAlg.inside_closed y p = true ->
    ManifestAlg.agree_at x y p = true /\ ManifestAlg.agree_answer gbw x y p = true).
Proof.
  intro R. unfold agreed. rewrite !andb_true_iff, !ManifestRefl.k4pair_ref, !ManifestRefl.k7cp_ref.
  setoid_rewrite ManifestRefl.closed_ref. setoid_rewrite ManifestRefl.agree_at_ref.
  setoid_rewrite ManifestRefl.agree_answer_ref. split.
  - intros [[XY Answers] [YX _]]. destruct (XY R) as (O & Len & Scalars).
    destruct (YX (eq_sym R)) as (_ & Len' & _). split; [exact O|].
    split; [intros L E; exact (proj2 (Len L E))|]. split; [intros L E; exact (proj1 (Len' L E))|].
    split; [intros L E; exact (proj1 (Len L E))|]. intros p P P'.
    split; [exact (Scalars p)|intros v w; exact (Answers R p v w P P')].
  - intros (O & Len & Hx & Hy & At).
    assert (Scalars : forall p a b, ManifestSpec.at_pos x p = Some a ->
      ManifestSpec.at_pos y p = Some b -> a = b).
    { intros p a b A B. pose proof (ManifestRefl.at_some_inside _ _ _ A).
      pose proof (ManifestRefl.at_some_inside _ _ _ B). apply (At p); [lia|lia|exact A|exact B]. }
    repeat split; intros; eauto using eq_sym.
    + apply (At p); assumption.
    + symmetry. apply (At p); assumption.
Qed.

Lemma agreed_self gbw e : K3_of e = true -> agreed gbw (absE e) (absE e) = true.
Proof.
  intro K. rewrite K3_num, !andb_true_iff in K. destruct K as (_ & _ & K).
  assert (H : forall L, Types.rlen (absE e) = Some L -> ManifestSpec.hi (absE e) <= L).
  { intros L E. rewrite E in K. exact (proj1 (Nat.leb_le _ _) K). }
  apply agreed_same; [reflexivity|]. repeat split; try exact H; [congruence|..].
  - apply ManifestRefl.agree_at_ref. congruence.
  - apply ManifestRefl.agree_answer_ref. congruence.
Qed.

Lemma coherent_agreed {G} (inst : boundary_Graphemes_t G) g gbw e e' f f' :
  graphemes_agree inst g gbw -> K3_of e = true -> K3_of e' = true ->
  frame_of e f -> frame_of e' f' -> Types.erev (absE e) = Types.erev (absE e') ->
  forall k, 2 + entry_size e <= k ->
    snapshot_coherent inst k g f f' = Ok (agreed gbw (absE e) (absE e')).
Proof.
  intros Agree K K' F F' R k Kk.
  destruct (Snp3_holds G inst g gbw e e' f f' Agree K K' F F') as (b & B & Overlap).
  set (obj := ManifestAlg.id_eqb (Types.eobj (absE e)) (Types.eobj (absE e'))).
  set (len := ManifestAlg.opt_b
    (fun L => ManifestAlg.opt_b (Nat.eqb L) (Types.rlen (absE e'))) (Types.rlen (absE e))).
  set (hi := ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e) <=? L) (Types.rlen (absE e'))).
  set (hi' := ManifestAlg.opt_b (fun L => ManifestSpec.hi (absE e') <=? L) (Types.rlen (absE e))).
  transitivity (Ok (obj && (len && (hi && (hi' && b))))).
  - unfold snapshot_coherent.
    rewrite (frame_obj _ _ F), (frame_obj _ _ F'), (frame_rlen _ _ F), (frame_rlen _ _ F'),
      !within_num, (frame_hi _ _ F), (frame_hi _ _ F'), (Overlap k Kk).
    replace (idris_core_ObjId_Insts_CoreCmpPartialEqObjId_eq _ _) with (Ok obj)
      by (symmetry; exact (eq_digest _ _)).
    replace (snapshot_agree _ _ _) with (Ok len).
    2: { unfold len. cbn [absE Types.rlen].
      destruct e.(manifest_Entry_rlen) as [L|], e'.(manifest_Entry_rlen) as [L'|]; try reflexivity.
      symmetry. exact (f_equal Ok (num_eqb L L')). }
    change (option_map num e.(manifest_Entry_rlen)) with (Types.rlen (absE e)).
    change (option_map num e'.(manifest_Entry_rlen)) with (Types.rlen (absE e')).
    fold hi hi'. destruct obj, len, hi, hi'; reflexivity.
  - f_equal. apply eq_true_iff_eq. rewrite (agreed_same _ _ _ R), !andb_true_iff, B.
    unfold obj, len, hi, hi'. rewrite ManifestRefl.id_eqb_spec.
    rewrite !(ManifestRefl.opt_b_spec _ _ _ _ (fun L => Nat.leb_le _ L)).
    rewrite (ManifestRefl.opt_b_spec _ _ _ _ (fun L =>
      ManifestRefl.opt_b_spec _ _ _ _ (fun L' => Nat.eqb_eq L L'))).
    reflexivity.
Qed.

(*** One more entry *)

(* What joins checks of a pair. *)
Definition joined gbw (x e : manifest_Entry_t) : bool :=
  negb (ManifestAlg.id_eqb (Types.eid (absE x)) (Types.eid (absE e))) &&
  agreed gbw (absE x) (absE e).

Lemma joined_ref gbw x e : joined gbw x e = true <->
  Types.eid (absE x) <> Types.eid (absE e) /\ agreed gbw (absE x) (absE e) = true.
Proof.
  unfold joined. rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false,
    ManifestRefl.id_eqb_spec. reflexivity.
Qed.

Lemma entries_ok_ref gbw l : entries_ok gbw l = true <->
  NoDup (map Types.eid (map absE l)) /\ (forall x, In x l -> K3_of x = true) /\
  forall x y, In x l -> In y l -> agreed gbw (absE x) (absE y) = true.
Proof.
  assert (K : ManifestAlg.k3b (listing l []) = forallb K3_of l).
  { induction l as [|x l IH]; [reflexivity|]. cbn [forallb]. rewrite <- IH.
    unfold K3_of, ManifestAlg.k3b. cbn [listing Types.entries map forallb].
    rewrite andb_true_r. reflexivity. }
  unfold entries_ok, ManifestAlg.k1b, ManifestAlg.k4b, agreed. rewrite K.
  cbn [listing Types.entries Types.anchors map ManifestAlg.nodupb].
  rewrite andb_true_r, !andb_true_iff, (ManifestRefl.nodupb_ref _ _ _ (ManifestRefl.id_eqb_spec _)),
    forallb_forall, !(ManifestRefl.pairb_ref _ _ (fun x y => _ x y = true)) by reflexivity.
  split; intros (D & Ks & P); (split; [exact D|]; split; [exact Ks|]).
  - destruct P as [K4 K7]. intros x y X Y. apply (in_map absE) in X, Y.
    rewrite !K4, !K7 by assumption. reflexivity.
  - split; intros x y X Y; apply in_map_iff in X, Y; destruct X as (x' & <- & X);
      destruct Y as (y' & <- & Y); specialize (P x' y' X Y); rewrite !andb_true_iff in P; apply P.
Qed.

(* Rust compares e with the entries before it. The model besides compares them with e, and e
   with itself. *)
Lemma entries_ok_snoc gbw l e : entries_ok gbw (l ++ [e]) =
  entries_ok gbw l && (K3_of e && forallb (fun x => joined gbw x e) l).
Proof.
  apply eq_true_iff_eq. rewrite !andb_true_iff, !entries_ok_ref, forallb_forall, !map_app.
  assert (In_l : forall x, In x l -> In x (l ++ [e])) by (intros x X; apply in_or_app; auto).
  assert (In_e : In e (l ++ [e])) by (apply in_or_app; right; left; reflexivity).
  split.
  - intros (D & K & P). split; [split; [exact (NoDup_app_remove_r _ _ D)|auto]|].
    split; [auto|]. intros x X. apply joined_ref. split; [|auto]. intro E.
    apply NoDup_remove_2 in D. apply D. rewrite app_nil_r, <- E. apply in_map, in_map, X.
  - intros ((D & K & P) & Ke & J). split; [|split].
    + apply NoDup_app; [exact D|repeat constructor; intros []|]. intros i I [<-|[]].
      rewrite map_map in I. apply in_map_iff in I. destruct I as (x & E & X).
      exact (proj1 (proj1 (joined_ref _ _ _) (J x X)) E).
    + intros x X. apply in_app_or in X. destruct X as [X|[<-|[]]]; auto.
    + assert (L : forall x, In x l -> agreed gbw (absE x) (absE e) = true).
      { intros x X. exact (proj2 (proj1 (joined_ref _ _ _) (J x X))). }
      intros x y X Y. apply in_app_or in X, Y.
      destruct X as [X|[<-|[]]], Y as [Y|[<-|[]]]; auto using agreed_self.
      rewrite agreed_sym. exact (L y Y).
Qed.

(* Hence what is wrong with the first entries is wrong with all. *)
Lemma entries_ok_prefix gbw m : forall l, entries_ok gbw l = false ->
  entries_ok gbw (l ++ m) = false.
Proof.
  induction m as [|e m IH]; intros l H; [rewrite app_nil_r; exact H|].
  change (e :: m) with ([e] ++ m). rewrite app_assoc. apply IH.
  rewrite entries_ok_snoc, H. reflexivity.
Qed.

(*** Snp4. frames *)

Theorem Snp4_holds : Snp4.
Proof.
  intros G inst g gbw l Agree.
  (* joins: one iteration for each frame. *)
  assert (Joins : forall e f, K3_of e = true -> frame_of e f ->
    forall pre (out : slice snapshot_Frame_t), (forall x, In x pre -> K3_of x = true) ->
      Forall2 frame_of pre (slice_to_list out) ->
      forall k, 3 + entries_size pre <= k ->
        snapshot_joins inst k g out f = Ok (forallb (fun x => joined gbw x e) pre)).
  { intros e f K F pre out Ks Fs. change (forall k, 3 + entries_size pre <= k ->
      snapshot_joins_loop inst k (slice_to_list out) g f =
        Ok (forallb (fun x => joined gbw x e) pre)).
    induction Fs as [|x h pre' out' Fx Fs IH]; intros [|k] Kk; try lia; [reflexivity|].
    change (3 + (S (length pre') + (entry_size x + list_sum (map entry_size pre'))) <= S k) in Kk.
    change (snapshot_joins_loop inst (S k) (h :: out') g f) with
      (b <- idris_core_EvId_Insts_CoreCmpPartialEqEvId_eq h.(snapshot_Frame_id)
         f.(snapshot_Frame_id);
       if b then Ok false
       else
         b <- idris_core_RevId_Insts_CoreCmpPartialEqRevId_eq h.(snapshot_Frame_rev)
           f.(snapshot_Frame_rev);
         if b then
           b <- snapshot_coherent inst k g h f;
           if b then snapshot_joins_loop inst k out' g f else Ok false
         else snapshot_joins_loop inst k out' g f).
    rewrite (IH (fun y Y => Ks y (or_intror Y))) by (unfold entries_size; lia).
    rewrite (frame_id _ _ Fx), (frame_id _ _ F), (frame_rev _ _ Fx), (frame_rev _ _ F).
    rewrite (eq_EvId _ _ : _ = _), (eq_RevId _ _ : _ = _).
    cbn [bind forallb]. change (joined gbw x e) with
      (negb (ManifestAlg.id_eqb (@absDigest Types.EvTag x.(manifest_Entry_id))
         (absDigest e.(manifest_Entry_id))) && agreed gbw (absE x) (absE e)).
    destruct (ManifestAlg.id_eqb _ (absDigest e.(manifest_Entry_id))); [reflexivity|].
    destruct (ManifestAlg.id_eqb _ (absDigest e.(manifest_Entry_rev))) eqn:R.
    - rewrite (coherent_agreed inst g gbw x e h f Agree (Ks x (or_introl eq_refl)) K Fx F
        (proj1 (ManifestRefl.id_eqb_spec _ _ _) R)) by lia.
      cbn [bind negb andb]. destruct (agreed _ _ _); reflexivity.
    - rewrite (agreed_apart gbw (absE x) (absE e) R). reflexivity. }
  (* pre: the entries before those of m, whose frames are in out. *)
  assert (Loop : forall m pre (out : alloc_vec_Vec snapshot_Frame_t),
    Forall2 frame_of pre (alloc_vec_Vec_to_list out) -> entries_ok gbw pre = true ->
    (Z.of_nat (length (pre ++ m)) <= usize_max)%Z ->
    exists o,
      match o with
      | Some v => entries_ok gbw (pre ++ m) = true /\
          Forall2 frame_of (pre ++ m) (alloc_vec_Vec_to_list v)
      | None => entries_ok gbw (pre ++ m) = false
      end /\
      forall k, 4 + length m + entries_size (pre ++ m) <= k ->
        snapshot_frames_loop inst k m g out = Ok o).
  { induction m as [|e m IH]; intros pre out Fs Good Fit.
    - rewrite app_nil_r. exists (Some out). split; [split; assumption|].
      intros [|k] Kk; [lia|reflexivity].
    - replace (pre ++ e :: m) with ((pre ++ [e]) ++ m) in * by (rewrite <- app_assoc; reflexivity).
      assert (Size : entries_size pre + S (entry_size e) <= entries_size ((pre ++ [e]) ++ m)).
      { unfold entries_size. rewrite !length_app, !map_app, !list_sum_app. cbn. lia. }
      destruct (Snp2_holds e) as (o & O & Frame).
      assert (Step : forall k, S (entry_size e) <= k ->
        snapshot_frames_loop inst (S k) (e :: m) g out =
          match o with
          | None => Ok None
          | Some f =>
              b <- snapshot_joins inst k g (alloc_vec_Vec_deref out) f;
              if b then out' <- alloc_vec_Vec_push out f; snapshot_frames_loop inst k m g out'
              else Ok None
          end).
      { intros k Kk. cbn [snapshot_frames_loop].
        change (core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next _) with
          (Ok (Some e, m)).
        cbn [bind]. rewrite (Frame k Kk). destruct o; reflexivity. }
      destruct o as [f|].
      2: { exists None. split.
        - apply entries_ok_prefix. rewrite entries_ok_snoc, O. apply andb_false_r.
        - intros [|k] Kk; cbn [length] in Kk; [lia|]. apply Step. lia. }
      destruct O as [Ke Fe].
      assert (Snoc := entries_ok_snoc gbw pre e). rewrite Good, Ke in Snoc. cbn [andb] in Snoc.
      pose proof (Joins e f Ke Fe pre (alloc_vec_Vec_deref out)
        (proj1 (proj2 (proj1 (entries_ok_ref _ _) Good))) Fs) as Join.
      rewrite <- Snoc in Join. destruct (entries_ok gbw (pre ++ [e])) eqn:Next.
      + destruct (push_returns out f) as (out' & Push & Out').
        { unfold vlen. rewrite <- (Forall2_length Fs). rewrite !length_app in Fit.
          cbn [length] in Fit. lia. }
        destruct (IH (pre ++ [e]) out') as (o & Answer & Run); [|exact Next|exact Fit|].
        { rewrite Out'. apply Forall2_app; [exact Fs|]. constructor; [exact Fe|constructor]. }
        exists o. split; [exact Answer|]. intros [|k] Kk; cbn [length] in Kk; [lia|].
        rewrite Step, Join, Push by lia. apply Run. lia.
      + exists None. split; [exact (entries_ok_prefix gbw m _ Next)|].
        intros [|k] Kk; cbn [length] in Kk; [lia|]. rewrite Step, Join by lia. reflexivity. }
  destruct (Loop (slice_to_list l) [] (alloc_vec_Vec_new _) (Forall2_nil _) eq_refl
    (proj1 (Z.leb_le _ _) (proj2_sig l))) as (o & O & Run).
  exists o. split; [exact O|]. intros k Kk. apply Run. unfold entries_size in *. cbn [app]. lia.
Qed.
