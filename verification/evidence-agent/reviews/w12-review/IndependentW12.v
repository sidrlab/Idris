(* SPDX-License-Identifier: MPL-2.0 *)
(* Independent review of W12, mode "definitions", revision ec076dd. No goal is proved here.
   Computed on the candidate's modules:
   - every field of absE, absA, absM goes to its place (R1 and L3 do not see a swap of two
     fields of the same type, for example rev and obj);
   - digests are big-endian;
   - the premises of C2, C3_missing and C3_span are satisfiable, with a duplicate address;
   - without the bound k0 the loop does run out of fuel, so L1 is not trivial.
   Build: rocq c with the paths of refinement/build.sh, in its cache, on Rocq 9.3.0. *)
From Stdlib Require Import ZArith List Bool.
From Idris Require Types PolicyTypes PolicySpec W2Types GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals.
Import ListNotations.
Local Open Scope nat_scope.

(* Total builders: out of range gives the default, and the expected values below show that
   the default is never used. *)
Definition int (ty : scalar_ty) (z : Z) (d : scalar ty) : scalar ty :=
  match mk_scalar ty z with Ok x => x | Fail_ _ => d end.
Definition n64 (z : Z) : u64 := int U64 z 0%u64.
Definition byte (z : Z) : u8 := int U8 z (eval_result_refl (mk_scalar U8 0) eq_refl).
Definition chr (z : Z) : char :=
  match Sumbool.sumbool_of_bool (char_in_S z) with
  | left H => exist _ z H
  | right _ => exist _ 0%Z eq_refl
  end.
Definition vec {T} (l : list T) : alloc_vec_Vec T :=
  match Sumbool.sumbool_of_bool (fits_usize l) with
  | left H => exist _ l H
  | right _ => exist _ [] eq_refl
  end.
Definition zeros : idris_core_Digest_t := exist _ (repeat (byte 0) 32) eq_refl.
(* 30 zero bytes, then hi and lo. *)
Definition dig (hi lo : Z) : idris_core_Digest_t :=
  let l := repeat (byte 0) 30 ++ [byte hi; byte lo] in
  match Sumbool.sumbool_of_bool (Z.of_nat (length l) =? to_Z 32%usize)%Z with
  | left H => exist _ l H
  | right _ => zeros
  end.
Definition text (l : list Z) : alloc_vec_Vec char := vec (map chr l).

(* e-acute, beh, the euro sign, a scalar above U+FFFF. *)
Definition e1 : manifest_Entry_t := mkmanifest_Entry_t
  (dig 1 2) (dig 0 11) (Some (n64 12)) (dig 0 13) (n64 14) (text [233; 1576; 8364]%Z)
  (text [65; 66]%Z) (text [65536]%Z) (vec [n64 15; n64 16]) (dig 0 17).
Definition e2 : manifest_Entry_t := mkmanifest_Entry_t
  (dig 1 2) (dig 0 21) None (dig 0 22) (n64 23) (text [67]%Z) (text []) (text []) (vec [])
  (dig 0 24).
Definition a1 (st : manifest_AnchorStatus_t) (r : option u64) : manifest_Anchor_t :=
  mkmanifest_Anchor_t (dig 0 31) (dig 0 32) (n64 33) (n64 34) (dig 0 35) (n64 36)
    (text [73; 86]%Z) st (mkmanifest_AnchorBasis_t (n64 37) r (dig 0 38)).
Definition m : manifest_Manifest_t := mkmanifest_Manifest_t (n64 41) (vec [e1; e2])
  (vec [a1 Manifest_AnchorStatus_Verified (Some (n64 39));
        a1 Manifest_AnchorStatus_Candidate None;
        a1 Manifest_AnchorStatus_Unavailable None]).

Definition me1 : Types.Entry := {|
  Types.eid := Types.mkId 258; Types.erev := Types.mkId 11; Types.rlen := Some 12;
  Types.eobj := Types.mkId 13; Types.base := 14; Types.txt := [233; 1576; 8364];
  Types.cl := [65; 66]; Types.cr := [Z.to_nat 65536]; Types.att := [15; 16];
  Types.orig := Types.mkId 17 |}.
Definition ma (st : Types.AnchorStatus) (r : option nat) : Types.Anchor := {|
  Types.aid := Types.mkId 31; Types.arev := Types.mkId 32; Types.aoff := 33;
  Types.alen := 34; Types.fac := Types.mkId 35; Types.page := Types.mkId 36;
  Types.label := [73; 86]; Types.ast := st;
  Types.basis := {| Types.method := 37;
    Types.reviewer := option_map (fun n => Types.mkId n) r; Types.prov := Types.mkId 38 |} |}.

Example fields : absM m = {|
  Types.schema := 41;
  Types.entries := [me1; absE e2];
  Types.anchors := [ma Types.verified (Some 39); ma Types.candidate None;
                    ma Types.unavailable None] |}.
Proof. vm_compute. reflexivity. Qed.

(* An environment of the model in which only QS1 and QS2 can refuse. *)
Definition pi (rve : list (Types.EvId * Types.Time)) : PolicyTypes.Policy :=
  PolicyTypes.mkPolicy (Types.mkId 1) 0 100
    [PolicyTypes.mkRule (Types.mkId 1) PolicyTypes.AllowRule PolicyTypes.Any PolicyTypes.Any
       PolicyTypes.Any PolicyTypes.Any PolicyTypes.citation PolicyTypes.Any (Types.mkId 1)
       0 100]
    [] [] rve [] [].
Definition c : W2Types.RequestContext := W2Types.mkContext (Types.mkId 1) (Types.mkId 1)
  (Types.mkId 1) (Types.mkId 1) None.
Definition p : W2Types.GateParams := W2Types.mkGateParams (Types.mkScheme 32) 1
  (fun _ _ _ _ => Some true) (fun _ => None) (fun _ => None) (fun _ => None)
  (fun _ => Types.mkId 1).
Definition admit rve ev off len := GateA.admitQ p (absM m) (pi rve) c 10 (Types.mkId 1)
  (absId ev) (num (n64 off)) (num (n64 len)) None.
Definition scalars (r : result (option (slice char))) : option (list Z) :=
  match r with Ok (Some y) => Some (map char_to_Z (slice_to_list y)) | _ => None end.

(* C2: the premise holds, the text is that of the first of two entries. *)
Example C2_premise : exists q, admit [] (dig 1 2) 1 2 = W2Types.DQ q /\
  W2Types.q_txt q = [1576; 8364] /\
  manifest_lookup (enough m) (dig 1 2) m = Ok (Some e1) /\
  scalars (span_slice (text_of e1) (n64 1) (n64 2)) = Some [1576; 8364]%Z.
Proof. eexists. repeat split; vm_compute; reflexivity. Qed.

(* C3: both premises hold. The low byte of the absent address is that of e1. *)
Example C3_missing_premise : manifest_lookup (enough m) (dig 0 2) m = Ok None /\
  admit [] (dig 0 2) 0 1 = W2Types.DW W2Types.missing_entry.
Proof. split; vm_compute; reflexivity. Qed.
Example C3_span_premise :
  ~ PolicySpec.RevE (pi []) (absId e1.(manifest_Entry_id)) 10 /\
  span_quote_end (n64 2) (n64 2) (slice_len (text_of e1)) = Ok None /\
  admit [] (dig 1 2) 2 2 = W2Types.DW W2Types.bad_span.
Proof.
  split; [intros [r [H _]]; apply in_nil in H; exact H|].
  (* Not vm_compute: it reads back the type u64 of the equation and does not end. *)
  split; reflexivity.
Qed.
(* The premise ~ RevE of C3_span is needed: with a revocation the reason is another one. *)
Example C3_span_revoked :
  admit [(Types.mkId 258, 5)] (dig 1 2) 2 2 = W2Types.DW W2Types.evidence_revoked.
Proof. vm_compute. reflexivity. Qed.

(* k0 = 3 for two entries is the least bound when nothing is found. *)
Example fuel : manifest_lookup 2 (dig 0 2) m = Fail_ OutOfFuel /\
  manifest_lookup 3 (dig 0 2) m = Ok None.
Proof. split; vm_compute; reflexivity. Qed.

Definition statements : list Prop :=
  [R1_digest; R1_entry; R1_manifest; R2_valid; R2_text; R2_digest_bound; R2_digest; R3;
   L1; L2_none; L2_some; L3; Q1; Q2_admissible; Q2_gate; S1; S2; C1; C2; C3_missing; C3_span].
Print Assumptions statements.
Print Assumptions C2_premise.

(* vm_compute hangs on a goal that mentions the type u64, usize, char or slice itself (not
   inside a record): it normalizes the bound under the binder, and the size of that term is
   linear in the number of the bound. The same term with bounds that still end: *)
Time Definition bound_8 := Eval vm_compute in (fun x : Z => (x <=? 2 ^ 8 - 1)%Z).
Time Definition bound_12 := Eval vm_compute in (fun x : Z => (x <=? 2 ^ 12 - 1)%Z).
Time Definition bound_16 := Eval vm_compute in (fun x : Z => (x <=? 2 ^ 16 - 1)%Z).
Example by_reflexivity : span_slice (text_of e1) (n64 2) (n64 2) = Ok None.
Proof. reflexivity. Qed.
