(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: Repr.v of W12 continued for the types that admit_q needs besides: the policy, the
   context, the request, the quote and the reasons of a refusal, as functions from Rust to the
   accepted model; the table docs/specs/evidence-core.md, "Представление данных".
   Definitions only. *)
From Stdlib Require Import ZArith List.
From Idris Require Types PolicyTypes W2Types BoundarySpec.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr.

(* The identifiers that are a u64 in Rust; those that are a digest are absDigest. *)
Definition absNum {tag} (x : u64) : Types.Id tag := Types.mkId (num x).

(*** The policy, A1-r5 Def. 5.1 *)

Definition absPat {T A} (f : T -> A) (p : policy_Pat_t T) : PolicyTypes.Pat A :=
  match p with
  | Policy_Pat_Any => PolicyTypes.Any
  | Policy_Pat_OneOf l => PolicyTypes.OneOf (map f (alloc_vec_Vec_to_list l))
  end.

Definition absOp (o : idris_core_Op_t) : PolicyTypes.Op :=
  match o with
  | Idris_core_Op_Citation => PolicyTypes.citation
  | Idris_core_Op_Translation => PolicyTypes.translation
  | Idris_core_Op_DerivedDisplay => PolicyTypes.derived_display
  | Idris_core_Op_ExternalModel => PolicyTypes.external_model
  | Idris_core_Op_Ocr => PolicyTypes.ocr
  | Idris_core_Op_Acquisition => PolicyTypes.acquisition
  | Idris_core_Op_Storage => PolicyTypes.storage
  | Idris_core_Op_Index => PolicyTypes.index
  | Idris_core_Op_Discovery => PolicyTypes.discovery
  | Idris_core_Op_RemoteView => PolicyTypes.remote_view
  | Idris_core_Op_Export => PolicyTypes.export
  | Idris_core_Op_Log => PolicyTypes.log
  | Idris_core_Op_Debug => PolicyTypes.debug
  | Idris_core_Op_Cache => PolicyTypes.cache
  | Idris_core_Op_Offline => PolicyTypes.offline
  | Idris_core_Op_Redistribution => PolicyTypes.redistribution
  end.

Definition absEffect (e : policy_Effect_t) : PolicyTypes.Effect :=
  match e with
  | Policy_Effect_Allow => PolicyTypes.AllowRule
  | Policy_Effect_Deny => PolicyTypes.DenyRule
  end.

Definition absRule (r : policy_Rule_t) : PolicyTypes.Rule := {|
  PolicyTypes.rid := absNum r.(policy_Rule_rid);
  PolicyTypes.eff := absEffect r.(policy_Rule_eff);
  PolicyTypes.rule_subj := absPat absNum r.(policy_Rule_subj);
  PolicyTypes.rule_obj := absPat absDigest r.(policy_Rule_obj);
  PolicyTypes.rule_ter := absPat absNum r.(policy_Rule_ter);
  PolicyTypes.rule_pur := absPat absNum r.(policy_Rule_pur);
  PolicyTypes.rule_op := absOp r.(policy_Rule_op);
  PolicyTypes.rule_prv := absPat absNum r.(policy_Rule_prv);
  PolicyTypes.rule_basis := absNum r.(policy_Rule_basis);
  PolicyTypes.rule_from := num r.(policy_Rule_from);
  PolicyTypes.rule_until := num r.(policy_Rule_until);
|}.

Definition absAuth (a : policy_AuthEntry_t) : PolicyTypes.AuthEntry := {|
  PolicyTypes.auth_reviewer := absNum a.(policy_AuthEntry_reviewer);
  PolicyTypes.auth_key := absDigest a.(policy_AuthEntry_key);
  PolicyTypes.auth_proto := absDigest a.(policy_AuthEntry_proto);
  PolicyTypes.auth_tl := absPat absNum a.(policy_AuthEntry_tl);
  PolicyTypes.auth_from := num a.(policy_AuthEntry_from);
  PolicyTypes.auth_until := num a.(policy_AuthEntry_until);
  PolicyTypes.auth_revoked := option_map num a.(policy_AuthEntry_revoked);
|}.

(* A list of revocations, f being the relation for what is revoked. *)
Definition absRev {T A} (f : T -> A) (l : list (T * idris_core_Time_t)) : list (A * Types.Time) :=
  map (fun p => (f (fst p), num (snd p))) l.

Definition absP (p : policy_Policy_t) : PolicyTypes.Policy := {|
  PolicyTypes.policy_id := absDigest p.(policy_Policy_pid);
  PolicyTypes.iss := num p.(policy_Policy_iss);
  PolicyTypes.ttl := num p.(policy_Policy_delta);
  PolicyTypes.rules := map absRule (alloc_vec_Vec_to_list p.(policy_Policy_rules));
  PolicyTypes.rvb := absRev absNum (alloc_vec_Vec_to_list p.(policy_Policy_rvb));
  PolicyTypes.rvo := absRev absDigest (alloc_vec_Vec_to_list p.(policy_Policy_rvo));
  PolicyTypes.rve := absRev absDigest (alloc_vec_Vec_to_list p.(policy_Policy_rve));
  PolicyTypes.rva := absRev absDigest (alloc_vec_Vec_to_list p.(policy_Policy_rva));
  PolicyTypes.auth := map absAuth (alloc_vec_Vec_to_list p.(policy_Policy_auth));
|}.

(* The request and the answer of the evaluator, internal to the crate. *)
Definition absReq (q : policy_Req_t) : PolicyTypes.Req := {|
  PolicyTypes.rq_subj := absNum q.(policy_Req_subj);
  PolicyTypes.rq_obj := absDigest q.(policy_Req_obj);
  PolicyTypes.rq_op := absOp q.(policy_Req_op);
  PolicyTypes.rq_ter := absNum q.(policy_Req_ter);
  PolicyTypes.rq_pur := absNum q.(policy_Req_pur);
  PolicyTypes.rq_prv := option_map absNum q.(policy_Req_prv);
  PolicyTypes.rq_t := num q.(policy_Req_at);
|}.

Definition absDecision (d : policy_PolicyDecision_t) : PolicyTypes.PolicyDecision :=
  match d with
  | Policy_PolicyDecision_Allow => PolicyTypes.Allow
  | Policy_PolicyDecision_DenyRevoked => PolicyTypes.Deny PolicyTypes.Revoked
  | Policy_PolicyDecision_DenyRule => PolicyTypes.Deny PolicyTypes.RuleDenied
  | Policy_PolicyDecision_Unknown => PolicyTypes.Unknown
  end.

Definition absBoundary (b : boundary_Boundary_t) : BoundarySpec.BoundaryStatus :=
  match b with
  | Boundary_Boundary_Yes => BoundarySpec.BYes
  | Boundary_Boundary_No => BoundarySpec.BNo
  | Boundary_Boundary_Unknown => BoundarySpec.BUnk
  end.

Definition absOrdering (o : core_cmp_Ordering_t) : comparison :=
  match o with
  | Core_cmp_Ordering_Less => Lt
  | Core_cmp_Ordering_Equal => Eq
  | Core_cmp_Ordering_Greater => Gt
  end.

(*** The context and the request of a quote, Def. 6.1 and 7.1 *)

Definition absC (c : admit_RequestContext_t) : W2Types.RequestContext := {|
  W2Types.c_subj := absNum c.(admit_RequestContext_subj);
  W2Types.c_ter := absNum c.(admit_RequestContext_ter);
  W2Types.c_pur := absNum c.(admit_RequestContext_pur);
  W2Types.c_loc := absNum c.(admit_RequestContext_loc);
  W2Types.c_sel := option_map absDigest c.(admit_RequestContext_sel);
|}.

Definition absPreq (p : admit_PageRequest_t) : W2Types.PageRequest := {|
  W2Types.requested_fac := absDigest p.(admit_PageRequest_fac);
  W2Types.fallback := p.(admit_PageRequest_fallback);
|}.

Definition absItem (s : admit_QuoteItem_t) : W2Types.SItem :=
  W2Types.SQ (absNum s.(admit_QuoteItem_pid)) (absId s.(admit_QuoteItem_ev))
    (num s.(admit_QuoteItem_off)) (num s.(admit_QuoteItem_len))
    (option_map absPreq s.(admit_QuoteItem_preq)).

(*** The answer, Def. 9.1 and 9.2 *)

Definition absPage (p : admit_PageState_t) : W2Types.PageSt :=
  match p with
  | Admit_PageState_NoClaim => W2Types.NoClaim
  | Admit_PageState_Verified f pages anchors =>
      W2Types.Verified (absDigest f) (map absNum (alloc_vec_Vec_to_list pages))
        (map absDigest (alloc_vec_Vec_to_list anchors))
  | Admit_PageState_TextOnly f => W2Types.TextOnly (absDigest f)
  end.

Definition absQ (q : admit_QuoteOut_t) : W2Types.QuoteOut := {|
  W2Types.q_pid := absNum q.(admit_QuoteOut_pid);
  W2Types.q_txt := absText q.(admit_QuoteOut_txt);
  W2Types.q_ev := absId q.(admit_QuoteOut_ev);
  W2Types.q_off := num q.(admit_QuoteOut_off);
  W2Types.q_len := num q.(admit_QuoteOut_len);
  W2Types.q_rev := absDigest q.(admit_QuoteOut_rev);
  W2Types.q_obj := absDigest q.(admit_QuoteOut_obj);
  W2Types.q_orig := absDigest q.(admit_QuoteOut_orig);
  W2Types.q_aoff := num q.(admit_QuoteOut_aoff);
  W2Types.q_kid := absDigest q.(admit_QuoteOut_kid);
  W2Types.q_ppid := absDigest q.(admit_QuoteOut_ppid);
  W2Types.q_page := absPage q.(admit_QuoteOut_page);
  W2Types.q_vu := num q.(admit_QuoteOut_vu);
|}.

Definition absW (w : admit_QuoteRefusal_t) : W2Types.Reason :=
  match w with
  | Admit_QuoteRefusal_MissingEntry => W2Types.missing_entry
  | Admit_QuoteRefusal_EvidenceRevoked => W2Types.evidence_revoked
  | Admit_QuoteRefusal_BadSpan => W2Types.bad_span
  | Admit_QuoteRefusal_UnverifiedBoundary => W2Types.unverified_boundary
  | Admit_QuoteRefusal_ContextMismatch => W2Types.context_mismatch
  | Admit_QuoteRefusal_PermissionDenied => W2Types.permission_denied
  | Admit_QuoteRefusal_PermissionUnknown => W2Types.permission_unknown
  | Admit_QuoteRefusal_PermissionRevoked => W2Types.permission_revoked
  | Admit_QuoteRefusal_UnverifiedPage => W2Types.unverified_page
  end.

Definition absD (r : core_result_Result_t admit_QuoteOut_t admit_QuoteRefusal_t) :
  W2Types.Decision :=
  match r with
  | Core_result_Result_Ok q => W2Types.DQ (absQ q)
  | Core_result_Result_Err w => W2Types.DW (absW w)
  end.
