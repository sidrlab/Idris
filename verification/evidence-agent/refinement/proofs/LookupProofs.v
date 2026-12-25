(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: proofs of the goals L of Goals.v about manifest_lookup of gen/.
   L2 stands first and holds the whole argument about the translated loop, so that a mutant
   of the source, translated again, is rejected inside L2 and not in a lemma before it. The
   lemma before it speaks only of the library: a mutant may lose the functions of gen/ that a
   lemma would name. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types ManifestAlg ManifestRefl.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs.

(* `==` of two arrays of bytes returns, and it is true exactly for equal arrays. *)
Lemma array_eq_u8 {n} (a b : array u8 n) : exists c,
  Array_Insts_CoreCmpPartialEqArray_eq core_cmp_PartialEqU8 a b = Ok c /\
  (c = true <-> a = b).
Proof.
  assert (Lists : forall l m : list u8, exists c,
    list_eq (core_cmp_PartialEq_t_eq core_cmp_PartialEqU8) l m = Ok c /\ (c = true <-> l = m)).
  { induction l as [|x l IH]; intros [|y m].
    - exists true. repeat split.
    - exists false. repeat split; discriminate.
    - exists false. repeat split; discriminate.
    - cbn. destruct (scalar_eqb x y) eqn:E.
      + apply Z.eqb_eq in E. apply content_inj in E. subst y.
        destruct (IH m) as (c & R & C). exists c. split; [exact R|]. rewrite C.
        split; [intros ->; reflexivity|intro H; injection H; auto].
      + exists false. repeat split; [discriminate|]. intro H. injection H as -> _.
        unfold scalar_eqb in E. rewrite Z.eqb_refl in E. discriminate E. }
  destruct (Lists (array_to_list a) (array_to_list b)) as (c & R & C).
  exists c. split; [exact R|]. rewrite C.
  split; [apply content_inj|intros ->; reflexivity].
Qed.

(* The invariant: no entry before the current one has the address. *)
Theorem L2_holds : L2_none /\ L2_some.
Proof.
  assert (Loop : forall k l ev r, manifest_lookup_loop k l ev = Ok r ->
    match r with
    | None => forall e, In e l -> e.(manifest_Entry_id) <> ev
    | Some e => exists i, nth_error l i = Some e /\ e.(manifest_Entry_id) = ev /\
        forall j e', j < i -> nth_error l j = Some e' -> e'.(manifest_Entry_id) <> ev
    end).
  { induction k as [|k IH]; intros l ev r H; [discriminate H|].
    destruct l as [|e l]; [injection H as <-; intros e I; destruct I|].
    destruct (array_eq_u8 e.(manifest_Entry_id) ev) as (b & R & B).
    change (manifest_lookup_loop (S k) (e :: l) ev) with
      (b <- Array_Insts_CoreCmpPartialEqArray_eq core_cmp_PartialEqU8
              e.(manifest_Entry_id) ev;
       if b then Ok (Some e) else manifest_lookup_loop k l ev) in H.
    rewrite R in H. cbn [bind] in H. destruct b.
    - (* This entry: nothing stands before it. *)
      injection H as <-. exists 0. split; [reflexivity|]. split; [now apply B|].
      intros j e' J. lia.
    - (* Another address: go on with the rest. *)
      assert (N : e.(manifest_Entry_id) <> ev) by (intro E; apply B in E; discriminate E).
      apply IH in H. destruct r as [f|].
      + destruct H as (i & I & E & F). exists (S i). split; [exact I|]. split; [exact E|].
        intros [|j] e' J G; [injection G as <-; exact N|].
        apply (F j); [lia|exact G].
      + intros f [<-|I]; [exact N|exact (H f I)]. }
  split.
  - intros k ev m r H. apply (Loop k (entries_of m)) in H. split.
    + intros -> (e & I & E). exact (H e I E).
    + intro N. destruct r as [e|]; [|reflexivity]. destruct H as (i & I & E & _).
      destruct N. exists e. split; [exact (nth_error_In _ _ I)|exact E].
  - intros k ev m r H e. apply (Loop k (entries_of m)) in H. split; [intros ->; exact H|].
    intros (i & I & E & F). destruct r as [f|].
    + (* Two first places are one place. *)
      destruct H as (j & J & E' & G). destruct (Nat.lt_trichotomy i j) as [L|[->|L]].
      * destruct (G i e L I E).
      * congruence.
      * destruct (F j f L J E').
    + destruct (H e (nth_error_In _ _ I) E).
Qed.

(* The measure is the number of the remaining entries: one step for each and one to find the
   end. A larger bound does not change the result. *)
Theorem L1_holds : L1.
Proof.
  intros ev m. unfold enough.
  change (exists r, forall k, S (length (entries_of m)) <= k ->
    manifest_lookup_loop k (entries_of m) ev = Ok r).
  induction (entries_of m) as [|e l [r IH]].
  - exists None. intros [|k] K; [lia|reflexivity].
  - destruct (array_eq_u8 e.(manifest_Entry_id) ev) as (b & R & _).
    exists (if b then Some e else r). intros [|k] K; cbn [length] in K; [lia|].
    change (manifest_lookup_loop (S k) (e :: l) ev) with
      (b <- Array_Insts_CoreCmpPartialEqArray_eq core_cmp_PartialEqU8
              e.(manifest_Entry_id) ev;
       if b then Ok (Some e) else manifest_lookup_loop k l ev).
    rewrite R. cbn [bind]. destruct b; [reflexivity|]. apply IH. lia.
Qed.

(* The search of the model finds the element before which nothing matches. *)
Lemma find_first {A} (f : A -> bool) (x : A) : forall l i, nth_error l i = Some x ->
  f x = true -> (forall j y, j < i -> nth_error l j = Some y -> f y = false) ->
  find f l = Some x.
Proof.
  induction l as [|y l IH]; intros [|i] I X N; try discriminate I.
  - injection I as ->. cbn. rewrite X. reflexivity.
  - cbn. rewrite (N 0 y); [|lia|reflexivity]. apply (IH i I X).
    intros j z J Z. apply (N (S j)); [lia|exact Z].
Qed.

Lemma find_absent {A} (f : A -> bool) : forall l, (forall x, In x l -> f x = false) ->
  find f l = None.
Proof.
  induction l as [|y l IH]; intro N; [reflexivity|].
  cbn. rewrite (N y); [|left; reflexivity]. apply IH. intros x X. apply N. right. exact X.
Qed.

(* From L2: the first entry of Rust with the address is the first of the model, because the
   model compares the numbers of the digests (R1). *)
Theorem L3_holds : L3.
Proof.
  destruct L2_holds as [Absent First].
  assert (Test : forall ev e, ManifestAlg.id_eqb (absId ev) (Types.eid (absE e)) = true <->
    e.(manifest_Entry_id) = ev).
  { intros ev e. rewrite ManifestRefl.id_eqb_spec.
    split; [intro E; symmetry; exact (absDigest_inj _ _ E)|intros <-; reflexivity]. }
  intros k ev m r H. unfold ManifestAlg.lookup. cbn [absM Types.entries].
  change (alloc_vec_Vec_to_list m.(manifest_Manifest_entries)) with (entries_of m).
  symmetry. destruct r as [e|]; cbn [option_map].
  - destruct (proj1 (First k ev m _ H e) eq_refl) as (i & I & E & F).
    apply (find_first _ _ _ i).
    + rewrite nth_error_map, I. reflexivity.
    + apply Test, E.
    + intros j y J Y. rewrite nth_error_map in Y.
      destruct (nth_error (entries_of m) j) as [e'|] eqn:N; [|discriminate Y].
      injection Y as <-. apply not_true_iff_false. intro T. apply Test in T.
      exact (F j e' J N T).
  - apply find_absent. intros y Y. apply in_map_iff in Y. destruct Y as (e & <- & I).
    apply not_true_iff_false. intro T. apply Test in T.
    apply (proj1 (Absent k ev m _ H) eq_refl). exists e. split; [exact I|exact T].
Qed.
