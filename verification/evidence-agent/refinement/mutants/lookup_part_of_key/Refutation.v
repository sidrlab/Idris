(* SPDX-License-Identifier: MPL-2.0 *)
(* W12, mutant: lookup compares only the low 64 bits of the address, its last 8 bytes. The
   counterexample is an entry whose address has the same low 64 bits and another beginning. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values.

Definition d : idris_core_Digest_t := digest (repeat 8 24 ++ repeat 7 8).
Definition ev : idris_core_EvId_t := digest (repeat 7 32).
Definition e : manifest_Entry_t := {|
  manifest_Entry_id := d; manifest_Entry_rev := d; manifest_Entry_rlen := None;
  manifest_Entry_obj := d; manifest_Entry_base := 1%u64; manifest_Entry_txt := vec [];
  manifest_Entry_cl := vec []; manifest_Entry_cr := vec []; manifest_Entry_att := vec [];
  manifest_Entry_orig := d;
|}.
Definition m : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [e];
  manifest_Manifest_anchors := vec [];
|}.

Example an_entry_with_another_address_is_returned :
  manifest_lookup (enough m) ev m = Ok (Some e).
Proof. reflexivity. Qed.

Theorem refuted : ~ L2_some.
Proof.
  intro L2. destruct (proj1 (L2 _ _ _ _ an_entry_with_another_address_is_returned _) eq_refl)
    as (_ & _ & E & _).
  apply (f_equal (fun a => map to_Z (array_to_list a))) in E. discriminate E.
Qed.
Print Assumptions refuted.
