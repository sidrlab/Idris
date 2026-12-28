(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: proof of the goal Snp1 of GoalsGateA.v about snapshot_listed of gen/, and what the loops
   of valid_policy, valid_skeleton and anchored have in common: each keeps the identifiers of
   the elements that it has passed in `seen` and stops at one that is there already. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg ManifestRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr ReprProofs ReprAdmitQ GoalsAdmitQ Loops ReprAdmitQProofs PageProofs
  GoalsGateA.

(*** Snp1. listed *)

Lemma eq_RuleId : eq_agrees (tag := Types.RuleTag)
  idris_core_RuleId_Insts_CoreCmpPartialEqRuleId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.
Lemma eq_PropId : eq_agrees (tag := Types.PropTag)
  idris_core_PropId_Insts_CoreCmpPartialEqPropId absNum.
Proof. intros x y. exact (f_equal Ok (num_eqb x y)). Qed.

Lemma listed_existsb {T tag} inst (f : T -> Types.Id tag) : eq_agrees inst f ->
  forall (l : slice T) x k, S (length (slice_to_list l)) <= k ->
    snapshot_listed inst k l x =
      Ok (existsb (ManifestAlg.id_eqb (f x)) (map f (slice_to_list l))).
Proof.
  intros E l x. change (forall k, S (length (slice_to_list l)) <= k ->
    snapshot_listed_loop inst k (slice_to_list l) x =
      Ok (existsb (ManifestAlg.id_eqb (f x)) (map f (slice_to_list l)))).
  induction (slice_to_list l) as [|y m IH]; intros [|k] K; cbn [length] in K;
    [lia|reflexivity|lia|].
  change (snapshot_listed_loop inst (S k) (y :: m) x) with
    (b <- inst.(core_cmp_PartialEq_t_eq) y x;
     if b then Ok true else snapshot_listed_loop inst k m x).
  rewrite E, IH by lia. cbn [bind map existsb]. rewrite (id_eqb_sym (f y)).
  destruct (ManifestAlg.id_eqb (f x) (f y)); reflexivity.
Qed.

Lemma listed_In {T tag} inst (f : T -> Types.Id tag) : eq_agrees inst f ->
  (forall x y, f x = f y -> x = y) -> listed_is_In inst.
Proof.
  intros E F l x. eexists. split; [|exact (listed_existsb inst f E l x)].
  rewrite existsb_exists. split.
  - intros (i & I & X). apply in_map_iff in I. destruct I as (y & <- & Y).
    apply ManifestRefl.id_eqb_spec, F in X. subst y. exact Y.
  - intro X. exists (f x). split; [exact (in_map f _ _ X)|].
    apply ManifestRefl.id_eqb_spec. reflexivity.
Qed.

Theorem Snp1_holds : Snp1.
Proof.
  split; [|split].
  - exact (listed_In _ _ eq_RuleId absNum_inj).
  - exact (listed_In _ _ eq_PropId absNum_inj).
  - exact (listed_In _ _ eq_AnchorId absDigest_inj).
Qed.

(*** The loops that collect `seen` *)

(* One more identifier x after those of seen, which differ. *)
Lemma nodupb_next {tag} (seen l : list (Types.Id tag)) x :
  ManifestAlg.nodupb ManifestAlg.id_eqb seen = true ->
  if existsb (ManifestAlg.id_eqb x) seen
  then ManifestAlg.nodupb ManifestAlg.id_eqb (seen ++ x :: l) = false
  else ManifestAlg.nodupb ManifestAlg.id_eqb (seen ++ [x]) = true.
Proof.
  pose proof (ManifestRefl.id_eqb_spec tag) as Spec.
  pose proof (fun l => ManifestRefl.nodupb_ref _ _ l Spec) as Ref.
  intro Differ. apply Ref in Differ. destruct (existsb _ seen) eqn:X.
  - apply existsb_exists in X. destruct X as (y & Y & E). apply Spec in E. subst y.
    apply not_true_iff_false. intro D. apply Ref, NoDup_remove_2 in D.
    apply D, in_or_app. left. exact Y.
  - apply Ref, NoDup_app; [exact Differ|repeat constructor; intros []|].
    intros y Y [<-|[]]. rewrite <- not_true_iff_false, existsb_exists in X.
    apply X. exists x. split; [exact Y|]. apply Spec. reflexivity.
Qed.

(* A loop over l that at an element x stops with false when key x is in seen or x fails the
   test, and else adds key x to seen. c is what one iteration needs of the bound k besides the
   length of seen; the premises about the loop hold of one iteration of gen/. *)
Lemma collects {A T tag} inst (f : T -> Types.Id tag) (key : A -> T) (test : A -> bool)
  (loop : nat -> list A -> alloc_vec_Vec T -> result bool) (c : nat) :
  eq_agrees inst f ->
  (forall k seen, loop (S k) [] seen = Ok true) ->
  (forall k x l seen b, c <= k ->
    snapshot_listed inst k (alloc_vec_Vec_deref seen) (key x) = Ok b ->
    loop (S k) (x :: l) seen =
      if b || negb (test x) then Ok false
      else seen' <- alloc_vec_Vec_push seen (key x); loop k l seen') ->
  forall l k, (Z.of_nat (length l) <= usize_max)%Z -> S (c + 2 * length l) <= k ->
    loop k l (alloc_vec_Vec_new T) =
      Ok (ManifestAlg.nodupb ManifestAlg.id_eqb (map (fun x => f (key x)) l) && forallb test l).
Proof.
  intros E Nil Cons.
  (* The answer is about the identifiers of seen and of l together. *)
  assert (Loop : forall l (seen : alloc_vec_Vec T) k,
    ManifestAlg.nodupb ManifestAlg.id_eqb (map f (alloc_vec_Vec_to_list seen)) = true ->
    (Z.of_nat (vlen seen + length l) <= usize_max)%Z -> S (c + vlen seen + 2 * length l) <= k ->
    loop k l seen = Ok (ManifestAlg.nodupb ManifestAlg.id_eqb
      (map f (alloc_vec_Vec_to_list seen) ++ map (fun x => f (key x)) l) && forallb test l)).
  { induction l as [|x l IH]; intros seen [|k] D Fit K; cbn [length] in Fit, K; try lia.
    - rewrite Nil. cbn [map forallb]. rewrite app_nil_r, D. reflexivity.
    - rewrite (Cons k x l seen _ ltac:(lia)
        (listed_existsb inst f E (alloc_vec_Vec_deref seen) (key x) k
          ltac:(change (S (vlen seen) <= k); lia))).
      change (slice_to_list (alloc_vec_Vec_deref seen)) with (alloc_vec_Vec_to_list seen).
      cbn [map forallb].
      pose proof (nodupb_next _ (map (fun x => f (key x)) l) (f (key x)) D) as Next.
      destruct (existsb _ _); cbn [orb]; [rewrite Next; reflexivity|].
      destruct (test x); cbn [negb andb]; [|rewrite andb_false_r; reflexivity].
      destruct (push_returns seen (key x) ltac:(lia)) as (seen' & -> & S'). cbn [bind].
      pose proof (vlen_push _ _ _ S') as L.
      assert (M : map f (alloc_vec_Vec_to_list seen') =
        map f (alloc_vec_Vec_to_list seen) ++ [f (key x)]) by (rewrite S'; apply map_app).
      rewrite IH, M, <- app_assoc by (rewrite ?M; first [exact Next|lia]). reflexivity. }
  intros l k Fit K. exact (Loop l (alloc_vec_Vec_new T) k eq_refl Fit ltac:(cbn; lia)).
Qed.
