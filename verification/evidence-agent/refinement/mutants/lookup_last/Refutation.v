(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: lookup returns the last entry with the address. Its translation satisfies L2
   on manifests without duplicates, so the counterexample is a duplicate of the key. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition d : idris_core_Digest_t := digest (repeat 2 32).
Definition entry (base : u64) : manifest_Entry_t := {|
  manifest_Entry_id := d; manifest_Entry_rev := d; manifest_Entry_rlen := None;
  manifest_Entry_obj := d; manifest_Entry_base := base; manifest_Entry_txt := vec [];
  manifest_Entry_cl := vec []; manifest_Entry_cr := vec []; manifest_Entry_att := vec [];
  manifest_Entry_orig := d;
|}.
Definition m : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [entry 1%u64; entry 2%u64];
  manifest_Manifest_anchors := vec [];
|}.

Example the_last_entry_is_returned : manifest_lookup (enough m) d m = Ok (Some (entry 2%u64)).
Proof. reflexivity. Qed.

Theorem refuted : ~ L2_some.
Proof.
  intro L2. destruct (proj1 (L2 _ _ _ _ the_last_entry_is_returned _) eq_refl)
    as (i & I & _ & First).
  destruct i as [|i].
  - discriminate I.
  - exact (First 0 (entry 1%u64) (Nat.lt_0_succ i) eq_refl eq_refl).
Qed.
Print Assumptions refuted.
