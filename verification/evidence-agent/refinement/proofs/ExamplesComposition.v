(* SPDX-License-Identifier: MPL-2.0 *)
(* W12: the three functions of gen/ computed together, in the order of admitQ, on the cases of
   crates/evidence-core/tests/composition.rs.
   admit_q is crates/evidence-core/tests/model/admit_q.v of the slice, which ../build.sh takes
   from its commit: a manifest of the model, an environment in which only QS1 and QS2 can
   refuse, and the outcomes of GateA.admitQ on every small span. admit_q.txt, which the test
   of Rust reads, has the same outcomes (tests/model/generate.sh --check). *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals Values ExamplesQuoteEnd ExamplesSlice.
Require admit_q.

(*** C1 on a small text *)

(* Every off and len from 0 to 5; a triple is off, len and the slice. *)
Example every_accepted_span_of_a_small_text_has_its_exact_slice :
  let x := [233; 0x628; 0x64E]%Z in
  (found <- map_ok (fun p => let (off, len) := p : Z * Z in
      e <- quote_end off len 3;
      match e with
      | None => Ok []
      | Some _ => y <- slice_of x off len; Ok [(off, len, y)]
      end)
    (list_prod [0; 1; 2; 3; 4; 5] [0; 1; 2; 3; 4; 5])%Z;
   Ok (concat found)) =
  Ok [(0, 1, Some [233]); (0, 2, Some [233; 0x628]); (0, 3, Some [233; 0x628; 0x64E]);
      (1, 1, Some [0x628]); (1, 2, Some [0x628; 0x64E]); (2, 1, Some [0x64E])]%Z.
Proof. reflexivity. Qed.

(*** The set admit_q *)

(* The address with this number below 2^16, big-endian. *)
Definition mk_address (n : nat) : result idris_core_Digest_t :=
  let z := Z.of_nat n in mk_digest (repeat 0 30 ++ [z / 256; z mod 256])%Z.

(* As the function entry of admit_q.v. *)
Definition mk_entry (ex : nat * list nat) : result manifest_Entry_t :=
  id <- mk_address (fst ex); one <- mk_address 1; base <- mk_scalar U64 3;
  txt <- mk_text (map Z.of_nat (snd ex));
  Ok {|
    manifest_Entry_id := id;
    manifest_Entry_rev := one;
    manifest_Entry_rlen := None;
    manifest_Entry_obj := one;
    manifest_Entry_base := base;
    manifest_Entry_txt := txt;
    manifest_Entry_cl := vec [];
    manifest_Entry_cr := vec [];
    manifest_Entry_att := vec [];
    manifest_Entry_orig := one;
  |}.
Definition mk_manifest (texts : list (nat * list nat)) : result manifest_Manifest_t :=
  l <- map_ok mk_entry texts; v <- mk_vec l;
  Ok {|
    manifest_Manifest_schema := 1%u64;
    manifest_Manifest_entries := v;
    manifest_Manifest_anchors := vec [];
  |}.

(* The numbers of admit_q.outcome: 0 and the text, 1 missing_entry, 2 bad_span, 3 anything
   else. *)
Definition outcome (m : manifest_Manifest_t) (ev off len : nat) : result (list nat) :=
  a <- mk_address ev; o <- mk_scalar U64 (Z.of_nat off); l <- mk_scalar U64 (Z.of_nat len);
  found <- manifest_lookup (enough m) a m;
  match found with
  | None => Ok [1]
  | Some e =>
    en <- span_quote_end o l (slice_len (text_of e));
    match en with
    | None => Ok [2]
    | Some _ =>
      y <- span_slice (text_of e) o l;
      match y with Some y => Ok (0 :: absT y) | None => Ok [3] end
    end
  end.

Definition m : manifest_Manifest_t := the (mk_manifest admit_q.texts) I.

(* The set is about the image of this manifest and of these addresses. *)
Example the_manifest_of_the_set : absM m = admit_q.m.
Proof. vm_compute. reflexivity. Qed.
Example the_addresses_of_the_set :
  map_ok (fun n => a <- mk_address n; Ok (absId a)) [2; 3; 258; 4; 1; 512] =
    Ok (map Types.mkId [2; 3; 258; 4; 1; 512]).
Proof. vm_compute. reflexivity. Qed.

(* A case is ev, off, len and the outcome of the gate; the outcome is computed anew. *)
Example outcomes_agree_with_the_gate :
  map_ok (fun case => match case with
    | ev :: off :: len :: _ => r <- outcome m ev off len; Ok (ev :: off :: len :: r)
    | _ => Fail_ Failure
    end) admit_q.cases = Ok admit_q.cases.
Proof. vm_compute. reflexivity. Qed.

(* 6 addresses with 36 spans each. Two addresses are absent; the texts found have 3, 4, 3 and
   0 scalars, that is 6 + 10 + 6 + 0 quotable spans. *)
Example the_set_has_every_outcome :
  map (fun r => count_occ Nat.eq_dec (map (fun case => nth 3 case 3) admit_q.cases) r)
    [0; 1; 2; 3] = [22; 72; 122; 0].
Proof. vm_compute. reflexivity. Qed.

(* The second entry with the address 2 has a shorter text: the length checked is that of the
   entry found, the first one. *)
Example the_length_checked_is_that_of_the_text_found :
  outcome m 2 2 1 = Ok [0; 66] /\ outcome m 258 2 1 = Ok [0; 65536] /\
  outcome m 4 0 1 = Ok [2].
Proof. vm_compute. repeat split. Qed.
