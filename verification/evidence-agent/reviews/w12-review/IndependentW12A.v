(* SPDX-License-Identifier: MPL-2.0 *)
(* Independent final review of W12, reviewer A, revision be880f0.
   About the functions of gen/ only the statements of Goals.v are used, through the theorems
   that have them for types; their bodies are not opened. The rest is lemmas of the candidate
   about its library (content_inj, map_inj, ...).

   1. The goals leave no freedom: from L1 and L2, Q1, S1 each function of gen/ equals a
      function written here from A1-r5 (Def. 10.1, QS2, slice of 1.4), for every input.
   2. For every other argument of admitQ: it returns missing_entry exactly when lookup returns
      None, and the text of any quote is the slice of the entry that lookup found.
   3. Values not used by the candidate, computed.
   Build: rocq c with the paths of refinement/build.sh, in a cache outside the repository. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
Import ListNotations.
From Idris Require Types TextAlg PolicyAlg W2Types GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprProofs LookupProofs QuoteEndProofs SliceProofs CompositionProofs
  Values.
Local Open Scope nat_scope.

(*** 1. Exact equations *)

(* Own definition: the address of an entry is compared as the list of its byte values. *)
Definition bytes (d : idris_core_Digest_t) : list Z := map to_Z (array_to_list d).
Definition same_address (ev : idris_core_EvId_t) (e : manifest_Entry_t) : bool :=
  if list_eq_dec Z.eq_dec (bytes e.(manifest_Entry_id)) (bytes ev) then true else false.

Lemma bytes_inj d e : bytes d = bytes e -> d = e.
Proof.
  intro H. apply content_inj. apply (map_inj to_Z); [|exact H].
  intros x y E. apply num_inj. unfold num. rewrite E. reflexivity.
Qed.

Lemma same_address_spec ev e : same_address ev e = true <-> e.(manifest_Entry_id) = ev.
Proof.
  unfold same_address. destruct (list_eq_dec _ _ _) as [E|N].
  - split; [intros _; exact (bytes_inj _ _ E)|reflexivity].
  - split; [discriminate|intros <-; destruct (N eq_refl)].
Qed.

(* Def. 10.1 on the values of Rust. *)
Theorem lookup_exact : forall k ev m, length (entries_of m) < k ->
  manifest_lookup k ev m = Ok (find (same_address ev) (entries_of m)).
Proof.
  intros k ev m K. destruct (L1_holds ev m) as [r R]. rewrite (R k K). f_equal.
  destruct L2_holds as [Absent First]. specialize (R k K).
  destruct (find (same_address ev) (entries_of m)) as [e|] eqn:F.
  - (* find gives a place before which nothing matches. *)
    apply (First _ _ _ _ R). clear R r K. induction (entries_of m) as [|x l IH]; [discriminate F|].
    cbn in F. destruct (same_address ev x) eqn:M.
    + injection F as ->. exists 0. split; [reflexivity|]. split; [now apply same_address_spec|].
      intros j e' J. lia.
    + destruct (IH F) as (i & I & E & B). exists (S i). split; [exact I|]. split; [exact E|].
      intros [|j] e' J N.
      * injection N as <-. intro C. apply same_address_spec in C. congruence.
      * apply (B j); [lia|exact N].
  - apply (Absent _ _ _ _ R). intros (e & I & E). apply same_address_spec in E.
    rewrite (find_none _ _ F e I) in E. discriminate E.
Qed.

(* A bound that is too short gives OutOfFuel or the right answer, never a wrong one. *)
Theorem lookup_short_bound : forall k ev m r, manifest_lookup k ev m = Ok r ->
  r = find (same_address ev) (entries_of m).
Proof.
  intros k ev m r H. pose proof (lookup_exact (S (length (entries_of m))) ev m ltac:(lia)) as X.
  destruct L2_holds as [Absent First].
  destruct (find (same_address ev) (entries_of m)) as [e|].
  - apply (First _ _ _ _ H). exact (proj1 (First _ _ _ _ X e) eq_refl).
  - apply (Absent _ _ _ _ H). exact (proj1 (Absent _ _ _ _ X) eq_refl).
Qed.

(* QS2 in Z, where no sum can wrap. *)
Theorem quote_end_exact : forall off len n, exists r, span_quote_end off len n = Ok r /\
  option_map to_Z r =
    (if (0 <? to_Z len) && (to_Z off + to_Z len <=? to_Z n) then Some (to_Z off + to_Z len)
     else None)%Z.
Proof.
  intros off len n. destruct (Q1_holds off len n) as (r & R & C & V). exists r.
  split; [exact R|]. unfold num in C, V.
  pose proof (to_Z_bounds off) as Off. pose proof (to_Z_bounds len) as Len.
  pose proof (to_Z_bounds n) as N.
  destruct (Z.ltb_spec 0 (to_Z len)); destruct (Z.leb_spec (to_Z off + to_Z len) (to_Z n));
    cbn [andb]; destruct r as [e|]; cbn [option_map].
  1: { specialize (V e eq_refl). pose proof (to_Z_bounds e). f_equal. lia. }
  1: { destruct (proj2 C) as [e E]; [lia|discriminate E]. }
  all: try reflexivity.
  all: pose proof (proj1 C (ex_intro _ e eq_refl)); lia.
Qed.

(* slice(x, off, len) = take len (drop off x), on the scalars of Rust themselves. *)
Theorem slice_exact : forall x off len, exists r, span_slice x off len = Ok r /\
  option_map slice_to_list r =
    (if num off + num len <=? length (slice_to_list x)
     then Some (firstn (num len) (skipn (num off) (slice_to_list x))) else None).
Proof.
  intros x off len. destruct (S1_holds x off len) as (r & R & C & V). exists r.
  split; [exact R|]. destruct (Nat.leb_spec (num off + num len) (length (slice_to_list x))).
  - destruct (proj2 C H) as [y ->]. cbn. f_equal. specialize (V y eq_refl).
    apply (map_inj _ char_inj). unfold absT, TextAlg.slice in V. rewrite V.
    rewrite skipn_map, firstn_map. reflexivity.
  - destruct r as [y|]; [|reflexivity]. pose proof (proj1 C (ex_intro _ y eq_refl)). lia.
Qed.

(*** 2. The first two steps of admitQ *)

Section Gate.
Variables (p : W2Types.GateParams) (pi : PolicyTypes.Policy) (c : W2Types.RequestContext)
  (t : Types.Time) (id : W2Types.PropId) (preq : option W2Types.PageRequest).

(* No later step returns missing_entry, so C3_missing is an equivalence. *)
Theorem missing_entry_iff : forall k ev (off len : u64) m r, manifest_lookup k ev m = Ok r ->
  (r = None <->
   GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq =
     W2Types.DW W2Types.missing_entry).
Proof.
  intros k ev off len m r H. split; [intros ->; exact (C3_missing_holds _ _ _ _ _ _ _ _ _ _ _ H)|].
  destruct r as [e|]; [|reflexivity]. unfold GateA.admitQ.
  rewrite <- (L3_holds _ _ _ _ H). cbn [option_map].
  unfold GateA.boundary_failure, GateA.permission_reason.
  (* The innermost match first: destructing an outer one would forget the reason. *)
  repeat match goal with |- context [match ?x with _ => _ end] =>
    lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x end end;
    discriminate.
Qed.

(* Whatever admitQ does after QS2, no quote has another text than the slice, with any bound k
   with which lookup returns. *)
Theorem quoted_text_is_the_slice : forall k ev (off len : u64) m e y q,
  manifest_lookup k ev m = Ok (Some e) ->
  span_slice (text_of e) off len = Ok (Some y) ->
  GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq = W2Types.DQ q ->
  W2Types.q_txt q = absT y /\ length (W2Types.q_txt q) = num len.
Proof.
  intros k ev off len m e y q H S D.
  destruct (C2_holds _ _ _ _ _ _ _ _ _ _ _ D) as (e' & en' & y' & H' & _ & S' & T).
  specialize (H' _ (le_n _)). apply lookup_short_bound in H, H'. rewrite <- H in H'.
  injection H' as ->. rewrite S in S'. injection S' as ->. split; [exact T|].
  rewrite T, absT_length. exact (proj1 (S2_holds _ _ _ _ S)).
Qed.
End Gate.

(*** 3. Values *)

Local Open Scope Z_scope.

(* Halves of 2^64: the sum wraps to 0; and the greatest pair that does not leave u64. *)
Example half_and_half :
  span_quote_end 9223372036854775808%u64 9223372036854775808%u64 18446744073709551615%usize =
    Ok None /\
  option_map to_Z (match span_quote_end 9223372036854775808%u64 9223372036854775807%u64
    18446744073709551615%usize with Ok r => r | Fail_ _ => None end) =
    Some 18446744073709551615.
Proof. split; reflexivity. Qed.

(* The neighbours of the surrogates and the last scalar value, cut at each place. *)
Definition edges : slice char := alloc_vec_Vec_deref (text [0xD7FF; 0xE000; 0x10FFFF; 0]).
Example edges_of_unicode :
  (r <- span_slice edges 1%u64 2%u64; Ok (option_map (fun y => map char_to_Z (slice_to_list y)) r))
    = Ok (Some [0xE000; 0x10FFFF]) /\
  (r <- span_slice edges 3%u64 1%u64; Ok (option_map (fun y => map char_to_Z (slice_to_list y)) r))
    = Ok (Some [0]) /\
  span_slice edges 3%u64 2%u64 = Ok None.
Proof. repeat split; reflexivity. Qed.

(* Addresses that differ in one bit of byte 0, 15 or 31. *)
Definition near0 : idris_core_EvId_t := digest ([6] ++ repeat 7 31).
Definition near15 : idris_core_EvId_t := digest (repeat 7 15 ++ [6] ++ repeat 7 16).
Definition near31 : idris_core_EvId_t := digest (repeat 7 31 ++ [6]).
Definition body (a : idris_core_EvId_t) (n : u64) : manifest_Entry_t := {|
  manifest_Entry_id := a; manifest_Entry_rev := a; manifest_Entry_rlen := None;
  manifest_Entry_obj := a; manifest_Entry_base := n; manifest_Entry_txt := vec [];
  manifest_Entry_cl := vec []; manifest_Entry_cr := vec []; manifest_Entry_att := vec [];
  manifest_Entry_orig := a |}.
Definition near_ones : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [body near0 1%u64; body near15 2%u64;
    body near31 3%u64; body near15 4%u64];
  manifest_Manifest_anchors := vec [] |}.
Example one_bit_is_enough :
  manifest_lookup 5 (digest (repeat 7 32)) near_ones = Ok None /\
  manifest_lookup 5 near15 near_ones = Ok (Some (body near15 2%u64)) /\
  manifest_lookup 5 near31 near_ones = Ok (Some (body near31 3%u64)).
Proof. repeat split; reflexivity. Qed.

Print Assumptions lookup_exact.
Print Assumptions lookup_short_bound.
Print Assumptions quote_end_exact.
Print Assumptions slice_exact.
Print Assumptions missing_entry_iff.
Print Assumptions quoted_text_is_the_slice.
Print Assumptions half_and_half.
Print Assumptions edges_of_unicode.
Print Assumptions one_bit_is_enough.
