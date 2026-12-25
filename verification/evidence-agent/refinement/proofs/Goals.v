(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: the statements of the goals R, L, Q, S, C of rocq/W12_STATUS.md, "Цели". Statements
   only: each is a Prop to be proved in 12.2-12.4, and nothing here says that it holds.
   manifest_lookup, span_quote_end and span_slice are the functions of gen/. *)
From Stdlib Require Import ZArith List.
From Idris Require Types TextSpec TextAlg ManifestAlg PolicyTypes PolicySpec W2Types
  AdmissibleA GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr.

Definition entries_of (m : manifest_Manifest_t) : list manifest_Entry_t :=
  alloc_vec_Vec_to_list m.(manifest_Manifest_entries).
Definition text_of (e : manifest_Entry_t) : slice char :=
  alloc_vec_Vec_deref e.(manifest_Entry_txt).

(*** R. Representation *)

Definition R1_digest : Prop := forall d d' : idris_core_Digest_t,
  digest_num d = digest_num d' <-> array_to_list d = array_to_list d'.
Definition R1_entry : Prop := forall e e', absE e = absE e' -> e = e'.
Definition R1_manifest : Prop := forall m m', absM m = absM m' -> m = m'.

Definition R2_valid : Prop := forall x, TextSpec.valid (absT x).
Definition R2_text : Prop := forall t : Types.Text,
  TextSpec.valid t -> (Z.of_nat (length t) <= usize_max)%Z -> exists x, absT x = t.
Definition R2_digest_bound : Prop := forall d, (Z.of_nat (digest_num d) < 2 ^ 256)%Z.
Definition R2_digest : Prop := forall n : nat,
  (Z.of_nat n < 2 ^ 256)%Z -> exists d, digest_num d = n.

Definition R3 : Prop := (usize_max = 2 ^ 64 - 1)%Z.

(*** L. lookup *)

(* k0: one iteration for each entry and one that finds the iterator empty. *)
Definition enough (m : manifest_Manifest_t) : nat := S (length (entries_of m)).

Definition L1 : Prop := forall ev m,
  exists r, forall k, enough m <= k -> manifest_lookup k ev m = Ok r.

(* L2 and L3 hold for every bound k with which the function returns, not only from k0 on. *)
Definition L2_none : Prop := forall k ev m r, manifest_lookup k ev m = Ok r ->
  (r = None <-> ~ exists e, In e (entries_of m) /\ e.(manifest_Entry_id) = ev).
Definition L2_some : Prop := forall k ev m r, manifest_lookup k ev m = Ok r ->
  forall e, r = Some e <->
    exists i, nth_error (entries_of m) i = Some e /\ e.(manifest_Entry_id) = ev /\
      forall j e', j < i -> nth_error (entries_of m) j = Some e' ->
        e'.(manifest_Entry_id) <> ev.

Definition L3 : Prop := forall k ev m r, manifest_lookup k ev m = Ok r ->
  option_map absE r = ManifestAlg.lookup (absId ev) (absM m).

(*** Q. quote_end *)

Definition Q1 : Prop := forall (off len : u64) (n : usize),
  exists r, span_quote_end off len n = Ok r /\
    ((exists e, r = Some e) <-> 0 < num len /\ num off + num len <= num n) /\
    (forall e, r = Some e -> num e = num off + num len).

(* e is any entry of the model, not only absE of an entry of Rust. *)
Definition Q2_admissible : Prop := forall off len n (e : Types.Entry) r,
  num n = length (Types.txt e) -> span_quote_end off len n = Ok r ->
  (r <> None <-> AdmissibleA.AQ2 e (num off) (num len)).
Definition Q2_gate : Prop := forall off len n (e : Types.Entry) r,
  num n = length (Types.txt e) -> span_quote_end off len n = Ok r ->
  (r = None <->
    orb (Nat.eqb (num len) 0) (Nat.ltb (length (Types.txt e)) (num off + num len)) = true).

(*** S. slice *)

Definition S1 : Prop := forall (x : slice char) (off len : u64),
  exists r, span_slice x off len = Ok r /\
    ((exists y, r = Some y) <-> num off + num len <= length (slice_to_list x)) /\
    (forall y, r = Some y -> absT y = TextAlg.slice (absT x) (num off) (num len)).

Definition S2 : Prop := forall (x : slice char) (off len : u64) y,
  span_slice x off len = Ok (Some y) ->
  length (slice_to_list y) = num len /\
  (forall i, i < num len ->
    nth_error (slice_to_list y) i = nth_error (slice_to_list x) (num off + i)) /\
  TextSpec.valid (absT y).

(*** C. The three functions together, and the gate of the model *)

Definition C1 : Prop := forall (x : slice char) (off len : u64) e,
  span_quote_end off len (slice_len x) = Ok (Some e) ->
  exists y, span_slice x off len = Ok (Some y).

Definition C2 : Prop := forall p pi c t id preq ev (off len : u64) m q,
  GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq = W2Types.DQ q ->
  exists e en y,
    (forall k, enough m <= k -> manifest_lookup k ev m = Ok (Some e)) /\
    span_quote_end off len (slice_len (text_of e)) = Ok (Some en) /\
    span_slice (text_of e) off len = Ok (Some y) /\
    W2Types.q_txt q = absT y.

Definition C3_missing : Prop := forall p pi c t id preq k ev (off len : u64) m,
  manifest_lookup k ev m = Ok None ->
  GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq =
    W2Types.DW W2Types.missing_entry.
Definition C3_span : Prop := forall p pi c t id preq k ev (off len : u64) m e,
  manifest_lookup k ev m = Ok (Some e) ->
  ~ PolicySpec.RevE pi (absId e.(manifest_Entry_id)) t ->
  span_quote_end off len (slice_len (text_of e)) = Ok None ->
  GateA.admitQ p (absM m) pi c t id (absId ev) (num off) (num len) preq =
    W2Types.DW W2Types.bad_span.
