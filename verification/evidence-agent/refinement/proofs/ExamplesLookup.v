(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: manifest_lookup of gen/ computed on the cases of docs/specs/evidence-core.md,
   "Проверки", with the values of crates/evidence-core/tests/lookup.rs. The expected results
   are written out from Def. 10.1 of A1-r5: the first entry with the address, whole. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Goals Values.

(* An entry whose every field but id depends on mark. *)
Definition mk_entry (id : idris_core_EvId_t) (mark : Z) : result manifest_Entry_t :=
  d <- mk_digest (repeat mark 32);
  rlen <- mk_scalar U64 (1000 + mark);
  n <- mk_scalar U64 (1 + mark);
  txt <- mk_text [mark; 0x628%Z];
  cl <- mk_text [mark];
  cr <- mk_text [mark; mark];
  att <- mk_vec [n];
  Ok {|
    manifest_Entry_id := id;
    manifest_Entry_rev := d;
    manifest_Entry_rlen := Some rlen;
    manifest_Entry_obj := d;
    manifest_Entry_base := n;
    manifest_Entry_txt := txt;
    manifest_Entry_cl := cl;
    manifest_Entry_cr := cr;
    manifest_Entry_att := att;
    manifest_Entry_orig := d;
  |}.
Abbreviation entry id mark := (the (mk_entry id mark%Z) I) (only parsing).
Abbreviation manifest l := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec l;
  manifest_Manifest_anchors := vec [];
|} (only parsing).

(* With the bound k0 of L1. *)
Definition lookup (ev : idris_core_EvId_t) (m : manifest_Manifest_t) :
  result (option manifest_Entry_t) := manifest_lookup (enough m) ev m.

Definition id1 : idris_core_EvId_t := digest (repeat 1 32).
Definition id2 : idris_core_EvId_t := digest (repeat 2 32).
Definition id3 : idris_core_EvId_t := digest (repeat 3 32).
Definition id7 : idris_core_EvId_t := digest (repeat 7 32).
Definition id9 : idris_core_EvId_t := digest (repeat 9 32).

Example empty_manifest_has_no_entry : lookup id1 (manifest []) = Ok None.
Proof. reflexivity. Qed.

Definition e1 : manifest_Entry_t := entry id1 11.
Definition e2 : manifest_Entry_t := entry id2 12.
Definition e3 : manifest_Entry_t := entry id3 13.
Definition three : manifest_Manifest_t := manifest [e1; e2; e3].

Example first_middle_and_last_entries_are_found :
  lookup id1 three = Ok (Some e1) /\ lookup id2 three = Ok (Some e2) /\
  lookup id3 three = Ok (Some e3).
Proof. repeat split; reflexivity. Qed.

(* The bodies carry the bytes of the absent address in rev, obj and orig. *)
Example absent_address_is_none : lookup id9 (manifest [entry id1 9; entry id2 9]) = Ok None.
Proof. reflexivity. Qed.

(* Big-endian: the low 64 bits are the last 8 bytes. *)
Definition low_as_id7 : idris_core_EvId_t := digest (repeat 8 24 ++ repeat 7 8).
Definition high_as_id7 : idris_core_EvId_t := digest (repeat 7 8 ++ repeat 8 24).

Example addresses_with_equal_low_64_bits_differ :
  lookup id7 (manifest [entry low_as_id7 1]) = Ok None /\
  lookup id7 (manifest [entry low_as_id7 1; entry id7 2]) = Ok (Some (entry id7 2)).
Proof. split; reflexivity. Qed.
Example addresses_with_equal_high_64_bits_differ :
  lookup id7 (manifest [entry high_as_id7 1]) = Ok None /\
  lookup id7 (manifest [entry high_as_id7 1; entry id7 2]) = Ok (Some (entry id7 2)).
Proof. split; reflexivity. Qed.

(* K1 fails on this manifest; Def. 10.1 still fixes the result. The body behind the same
   address differs, so the result tells the first entry from the last. *)
Definition e2' : manifest_Entry_t := entry id2 14.
Example of_two_bodies_under_one_address_the_first_is_returned_whole :
  lookup id2 (manifest [e1; e2; e3; e2']) = Ok (Some e2) /\ e2 <> e2'.
Proof.
  split; [reflexivity|]. intro H.
  apply (f_equal (fun e => to_Z e.(manifest_Entry_base))) in H. discriminate H.
Qed.

(* The bound k0 of L1 is the least one when the address is absent. *)
Example enough_is_least_for_an_absent_address :
  enough three = 4 /\ manifest_lookup 3 id9 three = Fail_ OutOfFuel /\
  manifest_lookup 4 id9 three = Ok None.
Proof. repeat split; reflexivity. Qed.
