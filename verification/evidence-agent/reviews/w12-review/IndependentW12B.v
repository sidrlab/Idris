(* SPDX-License-Identifier: MPL-2.0 *)
(* Independent final review of W12, reviewer B, revision be880f0. Built over the modules of
   the candidate in a directory outside the repository, with the paths of refinement/build.sh;
   it needs also rocq/LookupRefl.v, which that build does not compile. The proofs use the
   theorems and lemmas of proofs/ and accepted lemmas of W0-W8.
   1. The goals fix each function: any other function with the same goal is equal to it, so
      no formula of L2, Q1 and S1 is weaker than the behaviour it describes.
   2. The statements of A1-r5 written anew, without Goals.v, on the values of the model.
   3. No panic with any bound of lookup, not only from k0 on.
   4. The premises of C2 and C3 hold on a computed example, and the revocation is in place. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextSpec TextAlg ManifestAlg ManifestRefl ManifestSpec LookupRefl
  PolicySpec PolicyAlg PolicyRefl W2Types AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs.
Require Import Values.
Require admit_q.

(*** 1. The goals determine the functions *)

Theorem Q1_determines (f : u64 -> u64 -> usize -> result (option u64)) :
  (forall off len n, exists r, f off len n = Ok r /\
    ((exists e, r = Some e) <-> 0 < num len /\ num off + num len <= num n) /\
    (forall e, r = Some e -> num e = num off + num len)) ->
  forall off len n, f off len n = span_quote_end off len n.
Proof.
  intros F off len n. destruct (F off len n) as (r & -> & C & V).
  destruct (Q1_holds off len n) as (s & -> & D & W). f_equal.
  destruct r as [a|], s as [b|].
  - f_equal. apply num_inj. rewrite (V a eq_refl), (W b eq_refl). reflexivity.
  - destruct (proj2 D (proj1 C (ex_intro _ a eq_refl))) as [e E]. discriminate E.
  - destruct (proj2 C (proj1 D (ex_intro _ b eq_refl))) as [e E]. discriminate E.
  - reflexivity.
Qed.

Lemma absT_inj (x y : slice char) : absT x = absT y -> x = y.
Proof. intro H. apply content_inj. exact (map_inj _ char_inj _ _ H). Qed.

Theorem S1_determines (f : slice char -> u64 -> u64 -> result (option (slice char))) :
  (forall x off len, exists r, f x off len = Ok r /\
    ((exists y, r = Some y) <-> num off + num len <= length (slice_to_list x)) /\
    (forall y, r = Some y -> absT y = TextAlg.slice (absT x) (num off) (num len))) ->
  forall x off len, f x off len = span_slice x off len.
Proof.
  intros F x off len. destruct (F x off len) as (r & -> & C & V).
  destruct (S1_holds x off len) as (s & -> & D & W). f_equal.
  destruct r as [a|], s as [b|].
  - f_equal. apply absT_inj. rewrite (V a eq_refl), (W b eq_refl). reflexivity.
  - destruct (proj2 D (proj1 C (ex_intro _ a eq_refl))) as [e E]. discriminate E.
  - destruct (proj2 C (proj1 D (ex_intro _ b eq_refl))) as [e E]. discriminate E.
  - reflexivity.
Qed.

(* L2_some alone fixes the result, None included. *)
Theorem L2_determines ev m (r s : option manifest_Entry_t) :
  let first r := forall e, r = Some e <->
    exists i, nth_error (entries_of m) i = Some e /\ e.(manifest_Entry_id) = ev /\
      forall j e', j < i -> nth_error (entries_of m) j = Some e' ->
        e'.(manifest_Entry_id) <> ev in
  first r -> first s -> r = s.
Proof.
  intros first R S. destruct r as [a|].
  - symmetry. apply S. apply R. reflexivity.
  - destruct s as [b|]; [|reflexivity]. discriminate (proj2 (R b) (proj1 (S b) eq_refl)).
Qed.

(*** 2. A1-r5 on the values of the model *)

(* Def. 10.1: the first entry e of M.E with e.id = ev, if there is one. *)
Definition is_lookup (m : Types.Manifest) (ev : Types.EvId) (r : option Types.Entry) : Prop :=
  match r with
  | None => forall e, In e (Types.entries m) -> Types.eid e <> ev
  | Some e => exists before after, Types.entries m = before ++ e :: after /\
      Types.eid e = ev /\ forall e', In e' before -> Types.eid e' <> ev
  end.

Theorem def_10_1 ev m : exists r,
  (forall k, length (Types.entries (absM m)) < k -> manifest_lookup k ev m = Ok r) /\
  is_lookup (absM m) (absId ev) (option_map absE r).
Proof.
  destruct (L1_holds ev m) as [r R]. exists r. split.
  { intros k K. apply R. unfold enough. cbn in K. rewrite length_map in K. exact K. }
  pose proof (R _ (le_n _)) as H.
  assert (Id : forall e e', absId e = absId e' -> e = e') by (intros; eapply absDigest_inj; eauto).
  destruct r as [e|]; cbn.
  - destruct (proj1 (proj2 L2_holds _ _ _ _ H e) eq_refl) as (i & I & E & F).
    destruct (nth_error_split _ _ I) as (l1 & l2 & L & N).
    change (alloc_vec_Vec_to_list m.(manifest_Manifest_entries)) with (entries_of m).
    exists (map absE l1), (map absE l2). rewrite L, map_app. split; [reflexivity|].
    split; [cbn; rewrite E; reflexivity|].
    intros e' I' E'. apply in_map_iff in I'. destruct I' as (x & <- & X).
    destruct (In_nth_error _ _ X) as [j J].
    assert (j < length l1) by (apply nth_error_Some; rewrite J; discriminate).
    apply (F j x); [lia| |exact (Id _ _ E')].
    rewrite L, nth_error_app1 by assumption. exact J.
  - intros e' I' E'. apply in_map_iff in I'. destruct I' as (x & <- & X).
    apply (proj1 (proj1 L2_holds _ _ _ _ H) eq_refl). exists x. split; [exact X|exact (Id _ _ E')].
Qed.

(* Under K1 the entry found is the only one (Lemma 10.3). *)
Theorem lemma_10_3 ev m e : ManifestSpec.K1 (absM m) ->
  manifest_lookup (enough m) ev m = Ok (Some e) ->
  forall e', In e' (entries_of m) -> e'.(manifest_Entry_id) = ev -> e' = e.
Proof.
  intros K H e' I E. apply R1_entry_holds.
  pose proof (L3_holds _ _ _ _ H) as L. symmetry in L.
  apply (LookupRefl.L10_3 _ _ _ K) in L. apply L.
  - cbn. apply in_map. exact I.
  - cbn. rewrite E. reflexivity.
Qed.

(* QS2 with the numbers of Z, the negation written as in the gate: len = 0 or
   off + len > |e.txt|. *)
Theorem step_QS2 (off len : u64) (x : slice char) :
  let N := Z.of_nat (length (absT x)) in
  if ((to_Z len =? 0) || (N <? to_Z off + to_Z len))%Z
  then span_quote_end off len (slice_len x) = Ok None
  else exists e, span_quote_end off len (slice_len x) = Ok (Some e) /\
    to_Z e = (to_Z off + to_Z len)%Z.
Proof.
  cbn zeta. rewrite absT_length.
  destruct (Q1_holds off len (slice_len x)) as (r & -> & C & V). rewrite num_slice_len in C.
  pose proof (to_Z_bounds off) as [O _]. pose proof (to_Z_bounds len) as [L _].
  unfold num in *. destruct (Z.eqb_spec (to_Z len) 0) as [Z|Z]; cbn.
  - destruct r as [e|]; [|reflexivity]. destruct (proj1 C (ex_intro _ e eq_refl)). lia.
  - destruct (Z.ltb_spec (Z.of_nat (length (slice_to_list x))) (to_Z off + to_Z len)) as [B|B].
    + destruct r as [e|]; [|reflexivity]. destruct (proj1 C (ex_intro _ e eq_refl)). lia.
    + destruct (proj2 C ltac:(lia)) as [e ->]. exists e. split; [reflexivity|].
      specialize (V e eq_refl). pose proof (to_Z_bounds e) as [E _]. lia.
Qed.

(* Lemma 2.2 for the slice of Rust: x = y ++ slice ++ z, |y| = off, |slice| = len. The
   elements are the scalars of Rust themselves. *)
Theorem lemma_2_2 (x y : slice char) (off len : u64) : span_slice x off len = Ok (Some y) ->
  exists a b, slice_to_list x = a ++ slice_to_list y ++ b /\ length a = num off /\
    length (slice_to_list y) = num len.
Proof.
  intro H. destruct (S2_holds _ _ _ _ H) as (L & I & _).
  destruct (S1_holds x off len) as (r & R & C & _). rewrite H in R. injection R as <-.
  pose proof (proj1 C (ex_intro _ y eq_refl)) as B.
  exists (firstn (num off) (slice_to_list x)), (skipn (num len) (skipn (num off) (slice_to_list x))).
  assert (E : slice_to_list y = firstn (num len) (skipn (num off) (slice_to_list x))).
  { apply nth_error_ext. intro i. rewrite nth_error_firstn, nth_error_skipn.
    destruct (Nat.ltb_spec i (num len)) as [J|J]; [apply I, J|].
    apply nth_error_None. lia. }
  split; [|split; [apply firstn_length_le; lia|exact L]].
  rewrite E, !firstn_skipn. reflexivity.
Qed.

(* A quote of the gate with everything the three functions give: C2 with the end, AQ2 and
   the place of the text in the entry. *)
Theorem quote_of_the_gate p pi c t id preq ev (off len : u64) m q :
  GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq = W2Types.DQ q ->
  exists e en y,
    manifest_lookup (enough m) ev m = Ok (Some e) /\
    span_quote_end off len (slice_len (text_of e)) = Ok (Some en) /\
    span_slice (text_of e) off len = Ok (Some y) /\
    W2Types.q_txt q = absT y /\ num en = num off + num len /\ num en <= length (absT (text_of e)) /\
    AdmissibleA.AQ2 (absE e) (num off) (num len) /\ AdmissibleA.AQ3 (absE e) (num off) (num len) q /\
    ~ PolicySpec.RevE pi (absId ev) t.
Proof.
  intro H. destruct (C2_holds _ _ _ _ _ _ _ _ _ _ _ H) as (e & en & y & L & Q & S & T).
  specialize (L _ (le_n _)). exists e, en, y. repeat (split; [assumption|]).
  destruct (Q1_holds off len (slice_len (text_of e))) as (r & R & C & V).
  rewrite Q in R. injection R as <-. specialize (V _ eq_refl).
  pose proof (proj1 C (ex_intro _ en eq_refl)) as B. rewrite num_slice_len in B.
  pose proof (absT_length (text_of e)) as N. split; [exact V|]. split; [lia|]. split; [|split].
  - unfold AdmissibleA.AQ2. cbn [absE Types.txt].
    change (absText (manifest_Entry_txt e)) with (absT (text_of e)). lia.
  - destruct (lemma_2_2 _ _ _ _ S) as (a & b & E & A & Y).
    exists (map (fun c => Z.to_nat (char_to_Z c)) a), (map (fun c => Z.to_nat (char_to_Z c)) b).
    rewrite T, length_map. split; [|split; [exact A|unfold absT; rewrite length_map; exact Y]].
    change (Types.txt (absE e)) with (absT (text_of e)). unfold absT. rewrite E, !map_app. reflexivity.
  - (* RevE stands between QS1 and QS2: a revoked entry gives no quote. *)
    intro Rev. unfold GateA.admitQ in H. rewrite <- (L3_holds _ _ _ _ L) in H.
    cbn [option_map] in H.
    destruct (proj1 (proj2 L2_holds _ _ _ _ L e) eq_refl) as (i & _ & Id & _).
    change (Types.eid (absE e)) with (absId (manifest_Entry_id e)) in H. rewrite Id in H.
    apply PolicyRefl.revEb_ref in Rev. rewrite Rev in H. discriminate H.
Qed.

(*** 3. A bound that is too small gives OutOfFuel and nothing else *)

Theorem lookup_never_panics k ev m x : manifest_lookup k ev m = Fail_ x -> x = OutOfFuel.
Proof.
  unfold manifest_lookup, core_slice_Slice_iter. cbn [bind].
  generalize (slice_to_list (alloc_vec_Vec_deref m.(manifest_Manifest_entries))).
  induction k as [|k IH]; intros l H; [injection H as <-; reflexivity|].
  destruct l as [|e l]; [discriminate H|]. cbn [manifest_lookup_loop] in H. cbn [
    core_slice_iter_Iter_Insts_CoreIterTraitsIteratorIteratorSharedAT_next bind] in H.
  unfold idris_core_EvId_Insts_CoreCmpPartialEqEvId_eq,
    idris_core_Digest_Insts_CoreCmpPartialEqDigest_eq in H.
  destruct (array_eq_u8 e.(manifest_Entry_id) ev) as (b & R & _). rewrite R in H.
  cbn [bind] in H. destruct b; [discriminate H|exact (IH l H)].
Qed.

(*** 4. The premises are not empty *)

Definition d1 : idris_core_Digest_t := digest (repeat 1 32).
Definition e : manifest_Entry_t := {|
  manifest_Entry_id := digest (repeat 0 31 ++ [2]); manifest_Entry_rev := digest (repeat 0 31 ++ [1]);
  manifest_Entry_rlen := None;
  manifest_Entry_obj := digest (repeat 0 31 ++ [1]); manifest_Entry_base := 3%u64;
  manifest_Entry_txt := text [0x628; 0x64E; 65];
  manifest_Entry_cl := vec []; manifest_Entry_cr := vec []; manifest_Entry_att := vec [];
  manifest_Entry_orig := digest (repeat 0 31 ++ [1]);
|}.
Definition m : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64; manifest_Manifest_entries := vec [e; e];
  manifest_Manifest_anchors := vec [];
|}.
Definition admit (pi : PolicyTypes.Policy) (off len : u64) : W2Types.Decision :=
  GateA.admitQ admit_q.p (absM m) pi admit_q.c 10 (Types.mkId 1) (absId e.(manifest_Entry_id))
    (num off) (num len) None.
Definition revoked : PolicyTypes.Policy :=
  PolicyTypes.mkPolicy (Types.mkId 1) 0 100 (PolicyTypes.rules admit_q.pi)
    [] [] [(Types.mkId 2, 10)] [] [].

Example C2_has_an_instance : exists q, admit admit_q.pi 1%u64 2%u64 = W2Types.DQ q /\
  W2Types.q_txt q = [0x64E; 65].
Proof. eexists. split; vm_compute; reflexivity. Qed.
Example C3_span_has_an_instance : admit admit_q.pi 1%u64 3%u64 = W2Types.DW W2Types.bad_span.
Proof. vm_compute. reflexivity. Qed.
(* With a revocation at t the premise of C3_span fails and so does its conclusion. *)
Example the_premise_of_C3_span_is_needed :
  admit revoked 1%u64 3%u64 = W2Types.DW W2Types.evidence_revoked /\
  PolicySpec.RevE revoked (absId e.(manifest_Entry_id)) 10.
Proof.
  split; [vm_compute; reflexivity|]. exists 10.
  split; [left; vm_compute; reflexivity|apply le_n].
Qed.

Print Assumptions Q1_determines.
Print Assumptions S1_determines.
Print Assumptions L2_determines.
Print Assumptions def_10_1.
Print Assumptions lemma_10_3.
Print Assumptions step_QS2.
Print Assumptions lemma_2_2.
Print Assumptions quote_of_the_gate.
Print Assumptions lookup_never_panics.
Print Assumptions C2_has_an_instance.
Print Assumptions C3_span_has_an_instance.
Print Assumptions the_premise_of_C3_span_is_needed.
