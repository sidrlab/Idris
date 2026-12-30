(* SPDX-License-Identifier: MPL-2.0 *)
(* The values of bytes.txt and their bytes in the accepted model of the scheme:
   enc and obj of CodecSpec at ℓ = 32 and n = 1. values.py has the same values
   under the same names, and in addition those with numbers near 2^64, which nat
   cannot hold. No theorem is stated here. Run by generate.sh.

   The fields of a value differ from each other, so that no two of them can be
   exchanged unnoticed. *)
From Stdlib Require Import String Ascii List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types GenericSpec NonVacuitySpec
  CodecSpec CodecAlg CodecTypesAlg.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Definition s32 : Scheme := mkScheme 32.
Definition bs (l : list nat) : Bytes := map byte l.

(* ---------- Entries, Anchors, the manifest ---------- *)
(* One scalar of each width of UTF-8, and U+FEFF. *)
Definition entry : Entry := mkEntry (mkId 1) (mkId 2) (Some 3) (mkId 4) 5
  [65; 1576; 2325; 128512] [66; 1577] [65279; 67] [12; 13; 12] (mkId 14).
Definition entry_empty : Entry :=
  mkEntry (mkId 256) (mkId 2) None (mkId 4) 0 [] [] [] [] (mkId 14).
(* The address of `entry` with another content: only G2 refuses such a pair. *)
Definition entry_again : Entry :=
  mkEntry (mkId 1) (mkId 3) None (mkId 4) 5 [65] [] [] [] (mkId 14).
Definition anchor : Anchor := mkAnchor (mkId 1) (mkId 2) 3 4 (mkId 5) (mkId 6) [1633; 7]
  candidate (mkBasis 8 (Some (mkId 9)) (mkId 10)).
Definition anchor_verified : Anchor := mkAnchor (mkId 2) (mkId 2) 3 4 (mkId 5) (mkId 6) [49]
  verified (mkBasis 8 None (mkId 10)).
Definition anchor_unavailable : Anchor := mkAnchor (mkId 256) (mkId 2) 3 4 (mkId 5) (mkId 6) []
  unavailable (mkBasis 8 (Some (mkId 9)) (mkId 10)).
Definition manifest : Manifest := mkManifest 1 [entry; entry_again; entry_empty]
  [anchor; anchor_verified; anchor_unavailable].
Definition manifest_empty : Manifest := mkManifest 1 [] [].

(* ---------- The policy ---------- *)
(* Between them the two rules have Any and OneOf in every pattern. *)
Definition rule_deny : Rule := mkRule (mkId 1) DenyRule (OneOf [mkId 2]) (OneOf [mkId 4; mkId 3])
  Any (OneOf []) external_model (OneOf [mkId 6]) (mkId 7) 8 9.
Definition rule_allow : Rule := mkRule (mkId 10) AllowRule Any Any (OneOf [mkId 11])
  (OneOf [mkId 12; mkId 13]) citation Any (mkId 14) 15 16.
Definition policy : Policy := mkPolicy (mkId 1) 2 3 [rule_deny; rule_allow] [(mkId 4, 5)]
  [(mkId 6, 7)] [(mkId 8, 9); (mkId 10, 11)] [(mkId 12, 13)]
  [mkAuthEntry (mkId 14) (mkId 15) (mkId 16) (OneOf [mkId 17; mkId 18]) 19 20 (Some 21);
   mkAuthEntry (mkId 22) (mkId 23) (mkId 24) Any 25 26 None].
Definition policy_empty : Policy := mkPolicy (mkId 1) 2 3 [] [] [] [] [] [].
(* The rule number i has the operation number i. *)
Definition policy_operations : Policy := mkPolicy (mkId 1) 2 3
  (map (fun '(i, o) => mkRule (mkId i) AllowRule Any Any Any Any o Any (mkId 20) 21 22)
    (combine (seq 0 16) all_op)) [] [] [] [] [].

(* ---------- The skeleton ---------- *)
Definition skeleton : Sk := mkSk (mkId 1)
  [SQ (mkId 2) (mkId 3) 4 5 (Some (mkPageRequest (mkId 6) true));
   SQ (mkId 7) (mkId 8) 9 10 (Some (mkPageRequest (mkId 11) false));
   SQ (mkId 12) (mkId 13) 14 15 None;
   SX (mkId 16) 99 (bs [1; 2; 203]); SX (mkId 17) 2 []].
Definition skeleton_empty : Sk := mkSk (mkId 1) [].

(* ---------- The unit ---------- *)
Definition quote (pg : PageSt) : QuoteOut := mkQuote (mkId 31) [65; 1576] (mkId 32) 33 34 (mkId 35)
  (mkId 36) (mkId 37) 38 (mkId 39) (mkId 40) pg 41.
Definition quote_refusals : list Reason :=
  [missing_entry; evidence_revoked; bad_span; unverified_boundary; context_mismatch;
   permission_denied; permission_unknown; permission_revoked; unverified_page].
Definition decisions : list (Kind * Decision) :=
  [(KQ, DQ (quote (Verified (mkId 42) [mkId 44; mkId 43; mkId 44] [mkId 45; mkId 46; mkId 256])));
   (KQ, DQ (quote NoClaim)); (KQ, DQ (quote (TextOnly (mkId 42))))] ++
  map (fun w => (KQ, DW w)) quote_refusals ++
  [(KX 99, DW unsupported_type); (KX 0, DW unsupported_type)].
Definition unit_released : Unit := UnitOk
  (mkHeader (mkId 1) (mkId 2) (mkId 3)
    (mkContext (mkId 4) (mkId 5) (mkId 6) (mkId 7) (Some (mkId 8))) 9)
  (map (fun '(i, (k, d)) => mkItem (mkId i) k d) (combine (seq 11 14) decisions)).
Definition unit_empty : Unit := UnitOk
  (mkHeader (mkId 1) (mkId 2) (mkId 3) (mkContext (mkId 4) (mkId 5) (mkId 6) (mkId 7) None) 9) [].

(* ---------- The labels of docs/specs/codec.md ---------- *)
(* They are not in CodecSpec: their formats are put together here from its kinds. *)
Inductive OriginKind := text_revision | facsimile_revision | anchor_origin | entry_origin.
Inductive OriginMethod := package_import | acquisition_run (n : nat) (core : Text) (t : Time).
Record Origin := mkOrigin { o_kind : OriginKind; o_method : OriginMethod; o_source : Digest }.
Local Open Scope format_scope.
Definition fOriginKind : Format OriginKind := fSum (fun v => con0 match v with
  | text_revision => 0 | facsimile_revision => 1 | anchor_origin => 2 | entry_origin => 3 end).
Definition fOriginMethod : Format OriginMethod := fSum (fun v => match v with
  | package_import => con0 0
  | acquisition_run n core t => con 1 (u64 ** fText ** u64) (n, (core, t)) end).
Definition fOrigin : Format Origin := fRow
  (o_kind ~> fOriginKind ;; o_method ~> fOriginMethod ;; o_source ~> did s32).
Definition origin (v : Origin) : Bytes := enc (fObj 1 "idris:e0:origin" fOrigin) v.
Definition content (v : Bytes) : Bytes := enc (fObj 1 "idris:e0:content" fBytes) v.
(* The digital object and the text taken from it. *)
Definition text_revision_object (v : ObjId * Text) : Bytes :=
  enc (fObj 1 "idris:e0:text-revision" (did s32 ** fText)) v.
(* 0.0.1 *)
Definition version : Text := [48; 46; 48; 46; 49].

(* ---------- The labels of docs/specs/signer.md ---------- *)
(* CodecSpec sets three of them aside and does not have release-key: their formats too
   are put together here from its kinds. *)
Inductive Route := route_quote.
Record ReqAPI := mkReqAPI {
  r_ns : nat; r_schema : nat; r_route : Route; r_rqid : Digest; r_c : RequestContext;
  r_rev : RevId; r_aoff : nat; r_len : nat; r_preq : option PageRequest
}.
Record Meta := mkMeta {
  m_ns : nat; m_schema : nat; m_rqid : Digest; m_c : RequestContext; m_t_s : Time;
  m_ppid : PolicyId; m_kid : Digest
}.
Record SU := mkSU {
  su_meta : Meta; su_unit : Unit; su_dsk : Digest; su_dpay : Digest; su_dreq : Digest;
  su_dO : Digest; su_dH : Digest; su_dRv : Digest; su_dX : Digest; su_key_id : Digest
}.
Definition fRoute : Format Route := fSum (fun v => con0 match v with route_quote => 0 end).
Definition fReqAPI : Format ReqAPI := fRow
  (r_ns ~> u64 ;; r_schema ~> u64 ;; r_route ~> fRoute ;; r_rqid ~> did s32 ;;
   r_c ~> fContext s32 ;; r_rev ~> did s32 ;; r_aoff ~> u64 ;; r_len ~> u64 ;;
   r_preq ~> fOption (fPageRequest s32)).
Definition fMeta : Format Meta := fRow
  (m_ns ~> u64 ;; m_schema ~> u64 ;; m_rqid ~> did s32 ;; m_c ~> fContext s32 ;;
   m_t_s ~> u64 ;; m_ppid ~> did s32 ;; m_kid ~> did s32).
Definition fSU : Format SU := fRow
  (su_meta ~> fMeta ;; su_unit ~> fUnit s32 ;; su_dsk ~> did s32 ;; su_dpay ~> did s32 ;;
   su_dreq ~> did s32 ;; su_dO ~> did s32 ;; su_dH ~> did s32 ;; su_dRv ~> did s32 ;;
   su_dX ~> did s32 ;; su_key_id ~> did s32).
Definition release_key (v : Bytes) : Bytes := enc (fObj 1 "idris:e0:release-key" fBytes) v.
Definition request (v : ReqAPI) : Bytes := enc (fObj 1 "idris:e0:request" fReqAPI) v.
Definition signed_unit (v : SU) : Bytes := enc (fObj 1 "idris:e0:signed-unit" fSU) v.
(* The type X has no value yet, as the type of a report in E0a. *)
Definition input_X (v : nat * list Empty_set) : Bytes :=
  enc (fObj 1 "idris:e0:input-X" (u64 ** fList fEmpty)) v.

Definition request_page : ReqAPI := mkReqAPI 0 1 route_quote (mkId 51)
  (mkContext (mkId 52) (mkId 53) (mkId 54) (mkId 55) (Some (mkId 56)))
  (mkId 57) 58 59 (Some (mkPageRequest (mkId 60) true)).
Definition request_no_page : ReqAPI := mkReqAPI 0 1 route_quote (mkId 51)
  (mkContext (mkId 52) (mkId 53) (mkId 54) (mkId 55) None) (mkId 57) 58 59 None.
Definition signed (u : Unit) (sel : option RevId) : SU := mkSU
  (mkMeta 0 1 (mkId 61) (mkContext (mkId 62) (mkId 63) (mkId 64) (mkId 65) sel) 67
    (mkId 68) (mkId 69))
  u (mkId 70) (mkId 71) (mkId 72) (mkId 73) (mkId 74) (mkId 75) (mkId 76) (mkId 77).

(* ---------- The bytes ---------- *)
Definition unit_refusals : list (string * Reason) :=
  [("malformed_unit", malformed_unit); ("invalid_snapshot", invalid_snapshot);
   ("invalid_policy", invalid_policy); ("stale_policy", stale_policy);
   ("invalid_unit", invalid_unit)].
Definition reasons : list (string * Reason) :=
  [("malformed_unit", malformed_unit); ("invalid_snapshot", invalid_snapshot);
   ("invalid_policy", invalid_policy); ("stale_policy", stale_policy);
   ("invalid_context", invalid_context); ("invalid_unit", invalid_unit);
   ("missing_entry", missing_entry); ("evidence_revoked", evidence_revoked);
   ("bad_span", bad_span); ("unverified_boundary", unverified_boundary);
   ("context_mismatch", context_mismatch); ("permission_denied", permission_denied);
   ("permission_unknown", permission_unknown); ("permission_revoked", permission_revoked);
   ("unverified_page", unverified_page); ("unsupported_type", unsupported_type);
   ("missing_basis", missing_basis); ("missing_payload", missing_payload);
   ("missing_record", missing_record); ("ambiguous_payload", ambiguous_payload);
   ("ambiguous_record", ambiguous_record); ("malformed_payload", malformed_payload);
   ("malformed_response", malformed_response); ("bad_segmentation", bad_segmentation);
   ("record_mismatch", record_mismatch); ("invalid_record", invalid_record)].
Definition hex (b : Bytes) : string :=
  let d n := String (nth n (list_ascii_of_string "0123456789abcdef") " "%char) "" in
  fold_right (fun x r => (d (byte_nat x / 16) ++ d (byte_nat x mod 16) ++ r)%string) ""%string b.
(* A line for generate.sh. The reader of the model has to accept the bytes, which
   by C2 are then those of a value inside Enc. *)
Definition line (name : string) (accepted : bool) (b : Bytes) : string :=
  (name ++ " " ++ (if accepted then hex b else "refused") ++ String "010" "")%string.
Definition accepts {A} (p : parser A) (b : Bytes) : bool :=
  match dec p b with Some _ => true | None => false end.
Definition encoding (t : Ty) (name : string) (v : den t) : string :=
  let b := enc (fmt s32 t) v in line name (accepts (prs s32 t) b) b.
Definition object (m : Label) (name : string) (v : LabelTy m) : string :=
  let b := obj s32 1 m v in line name (accepts (pObj s32 1 m) b) b.
Definition lines : list string :=
  [object LEntry "entry" (tuple (entry_rest s32) entry);
   object LEntry "entry-empty" (tuple (entry_rest s32) entry_empty);
   object LAnchor "anchor" (tuple (anchor_rest s32) anchor);
   object LAnchor "anchor-verified" (tuple (anchor_rest s32) anchor_verified);
   object LAnchor "anchor-unavailable" (tuple (anchor_rest s32) anchor_unavailable);
   object LManifest "manifest" manifest;
   object LManifest "manifest-empty" manifest_empty;
   object LPolicy "policy" (tuple (policy_rest s32) policy);
   object LPolicy "policy-empty" (tuple (policy_rest s32) policy_empty);
   object LPolicy "policy-operations" (tuple (policy_rest s32) policy_operations);
   encoding RSk "skeleton" skeleton;
   encoding RSk "skeleton-empty" skeleton_empty;
   encoding RSk "skeleton-translation" sk1;
   object LSkeleton "skeleton-object" (enc (fSk s32) skeleton);
   object LSkeleton "skeleton-object-any" (bs [1; 200]);
   object LUnit "unit" unit_released;
   object LUnit "unit-empty" unit_empty;
   (* The inputs of a unit without translations. *)
   object LTPayload "tpayload-empty" [];
   object LInputO "input-O-empty" (1, []);
   object LInputH "input-H-empty" (1, []);
   object LInputRv "input-Rv-none" (1, None)] ++
  map (fun '(name, w) => object LUnit ("unit-" ++ name)%string (UnitW w)) unit_refusals ++
  map (fun '(name, w) => encoding RReason ("reason-" ++ name)%string w) reasons ++
  (* These labels have no reader in the model. *)
  [line "origin-text_revision" true
     (origin (mkOrigin text_revision package_import (mkId 2)));
   line "origin-facsimile_revision" true
     (origin (mkOrigin facsimile_revision (acquisition_run 5 version 3) (mkId 2)));
   line "origin-anchor" true (origin (mkOrigin anchor_origin package_import (mkId 2)));
   line "origin-entry" true (origin (mkOrigin entry_origin (acquisition_run 4 version 3) (mkId 2)));
   line "content" true (content (bs [1; 200]));
   line "content-empty" true (content []);
   line "text-revision" true (text_revision_object (mkId 2, [65; 1576; 2325; 128512]));
   (* The bytes 16, 17, ... 47. *)
   line "release-key" true (release_key (bs (seq 16 32)));
   line "request" true (request request_page);
   line "request-no-page" true (request request_no_page);
   line "signed-unit" true (signed_unit (signed unit_released (Some (mkId 66))));
   line "signed-unit-withheld" true (signed_unit (signed (UnitW stale_policy) None));
   line "input-X-empty" true (input_X (1, []))].
Eval vm_compute in String.concat "" lines.
