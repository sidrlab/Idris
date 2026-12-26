(* SPDX-License-Identifier: MPL-2.0 *)
(* W13: ExamplesRepr.v of W12 continued for ReprAdmitQ.v: the relation computed on values whose
   fields differ from one another, and on every constructor. The goals do not see all exchanges
   (W13-D-01): the gate of the model reads only the sum of iss and ttl and does not read auth. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From Idris Require Types PolicyTypes W2Types BoundarySpec.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types.
Import IdrisEvidenceCore_Types.
Require Import Repr ReprAdmitQ Values.

(* 30 zero bytes, then two given ones: the digest a * 256 + b. *)
Abbreviation small a b := (digest (repeat 0 30 ++ [a; b])) (only parsing).

(* Expected everywhere: the table of docs/specs/evidence-core.md, "Представление данных", field
   by field and constructor by constructor. *)

(*** The policy. The two rules differ also in which patterns are Any *)

Definition rule1 : policy_Rule_t := {|
  policy_Rule_rid := 1%u64;
  policy_Rule_eff := Policy_Effect_Allow;
  policy_Rule_subj := Policy_Pat_OneOf (vec [2%u64; 3%u64]);
  policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_OneOf (vec [4%u64]);
  policy_Rule_pur := Policy_Pat_Any;
  policy_Rule_op := Idris_core_Op_Ocr;
  policy_Rule_prv := Policy_Pat_OneOf (vec [5%u64]);
  policy_Rule_basis := 6%u64;
  policy_Rule_from := 7%u64;
  policy_Rule_until := 8%u64;
|}.
Definition rule2 : policy_Rule_t := {|
  policy_Rule_rid := 11%u64;
  policy_Rule_eff := Policy_Effect_Deny;
  policy_Rule_subj := Policy_Pat_Any;
  policy_Rule_obj := Policy_Pat_OneOf (vec [small 1 2; small 0 12]);
  policy_Rule_ter := Policy_Pat_Any;
  policy_Rule_pur := Policy_Pat_OneOf (vec [13%u64]);
  policy_Rule_op := Idris_core_Op_Log;
  policy_Rule_prv := Policy_Pat_Any;
  policy_Rule_basis := 14%u64;
  policy_Rule_from := 15%u64;
  policy_Rule_until := 16%u64;
|}.
Definition auth1 : policy_AuthEntry_t := {|
  policy_AuthEntry_reviewer := 21%u64;
  policy_AuthEntry_key := small 0 22;
  policy_AuthEntry_proto := small 0 23;
  policy_AuthEntry_tl := Policy_Pat_OneOf (vec [24%u64; 25%u64]);
  policy_AuthEntry_from := 26%u64;
  policy_AuthEntry_until := 27%u64;
  policy_AuthEntry_revoked := Some 28%u64;
|}.
Definition auth2 : policy_AuthEntry_t := {|
  policy_AuthEntry_reviewer := 31%u64;
  policy_AuthEntry_key := small 0 32;
  policy_AuthEntry_proto := small 0 33;
  policy_AuthEntry_tl := Policy_Pat_Any;
  policy_AuthEntry_from := 34%u64;
  policy_AuthEntry_until := 35%u64;
  policy_AuthEntry_revoked := None;
|}.
Definition policy1 : policy_Policy_t := {|
  policy_Policy_pid := small 0 41;
  policy_Policy_iss := 42%u64;
  policy_Policy_delta := 43%u64;
  policy_Policy_rules := vec [rule1; rule2];
  policy_Policy_rvb := vec [(44%u64, 45%u64); (46%u64, 47%u64)];
  policy_Policy_rvo := vec [(small 0 48, 49%u64)];
  policy_Policy_rve := vec [(small 0 50, 51%u64)];
  policy_Policy_rva := vec [(small 0 52, 53%u64)];
  policy_Policy_auth := vec [auth1; auth2];
|}.

Example policy_in_place : absP policy1 = {|
  PolicyTypes.policy_id := Types.mkId 41;
  PolicyTypes.iss := 42;
  PolicyTypes.ttl := 43;
  PolicyTypes.rules := [
    {| PolicyTypes.rid := Types.mkId 1;
       PolicyTypes.eff := PolicyTypes.AllowRule;
       PolicyTypes.rule_subj := PolicyTypes.OneOf [Types.mkId 2; Types.mkId 3];
       PolicyTypes.rule_obj := PolicyTypes.Any;
       PolicyTypes.rule_ter := PolicyTypes.OneOf [Types.mkId 4];
       PolicyTypes.rule_pur := PolicyTypes.Any;
       PolicyTypes.rule_op := PolicyTypes.ocr;
       PolicyTypes.rule_prv := PolicyTypes.OneOf [Types.mkId 5];
       PolicyTypes.rule_basis := Types.mkId 6;
       PolicyTypes.rule_from := 7;
       PolicyTypes.rule_until := 8 |};
    {| PolicyTypes.rid := Types.mkId 11;
       PolicyTypes.eff := PolicyTypes.DenyRule;
       PolicyTypes.rule_subj := PolicyTypes.Any;
       PolicyTypes.rule_obj := PolicyTypes.OneOf [Types.mkId 258; Types.mkId 12];
       PolicyTypes.rule_ter := PolicyTypes.Any;
       PolicyTypes.rule_pur := PolicyTypes.OneOf [Types.mkId 13];
       PolicyTypes.rule_op := PolicyTypes.log;
       PolicyTypes.rule_prv := PolicyTypes.Any;
       PolicyTypes.rule_basis := Types.mkId 14;
       PolicyTypes.rule_from := 15;
       PolicyTypes.rule_until := 16 |}];
  PolicyTypes.rvb := [(Types.mkId 44, 45); (Types.mkId 46, 47)];
  PolicyTypes.rvo := [(Types.mkId 48, 49)];
  PolicyTypes.rve := [(Types.mkId 50, 51)];
  PolicyTypes.rva := [(Types.mkId 52, 53)];
  PolicyTypes.auth := [
    {| PolicyTypes.auth_reviewer := Types.mkId 21;
       PolicyTypes.auth_key := Types.mkId 22;
       PolicyTypes.auth_proto := Types.mkId 23;
       PolicyTypes.auth_tl := PolicyTypes.OneOf [Types.mkId 24; Types.mkId 25];
       PolicyTypes.auth_from := 26;
       PolicyTypes.auth_until := 27;
       PolicyTypes.auth_revoked := Some 28 |};
    {| PolicyTypes.auth_reviewer := Types.mkId 31;
       PolicyTypes.auth_key := Types.mkId 32;
       PolicyTypes.auth_proto := Types.mkId 33;
       PolicyTypes.auth_tl := PolicyTypes.Any;
       PolicyTypes.auth_from := 34;
       PolicyTypes.auth_until := 35;
       PolicyTypes.auth_revoked := None |}];
|}.
Proof. vm_compute. reflexivity. Qed.

Definition req (prv : option idris_core_ProvId_t) : policy_Req_t := {|
  policy_Req_subj := 61%u64;
  policy_Req_obj := small 0 62;
  policy_Req_op := Idris_core_Op_Cache;
  policy_Req_ter := 63%u64;
  policy_Req_pur := 64%u64;
  policy_Req_prv := prv;
  policy_Req_at := 66%u64;
|}.
Example req_in_place : map absReq [req (Some 65%u64); req None] =
  map (fun prv => {|
    PolicyTypes.rq_subj := Types.mkId 61;
    PolicyTypes.rq_obj := Types.mkId 62;
    PolicyTypes.rq_op := PolicyTypes.cache;
    PolicyTypes.rq_ter := Types.mkId 63;
    PolicyTypes.rq_pur := Types.mkId 64;
    PolicyTypes.rq_prv := prv;
    PolicyTypes.rq_t := 66;
  |}) [Some (Types.mkId 65); None].
Proof. vm_compute. reflexivity. Qed.

(*** The context and the request of a quote *)

Definition context (sel : option idris_core_RevId_t) : admit_RequestContext_t := {|
  admit_RequestContext_subj := 71%u64;
  admit_RequestContext_ter := 72%u64;
  admit_RequestContext_pur := 73%u64;
  admit_RequestContext_loc := 74%u64;
  admit_RequestContext_sel := sel;
|}.
Example context_in_place : map absC [context (Some (small 0 75)); context None] =
  map (fun sel => {|
    W2Types.c_subj := Types.mkId 71;
    W2Types.c_ter := Types.mkId 72;
    W2Types.c_pur := Types.mkId 73;
    W2Types.c_loc := Types.mkId 74;
    W2Types.c_sel := sel;
  |}) [Some (Types.mkId 75); None].
Proof. vm_compute. reflexivity. Qed.

Definition item (preq : option admit_PageRequest_t) : admit_QuoteItem_t := {|
  admit_QuoteItem_pid := 81%u64;
  admit_QuoteItem_ev := small 0 82;
  admit_QuoteItem_off := 83%u64;
  admit_QuoteItem_len := 84%u64;
  admit_QuoteItem_preq := preq;
|}.
Definition page_request (fallback : bool) : admit_PageRequest_t := {|
  admit_PageRequest_fac := small 0 85;
  admit_PageRequest_fallback := fallback;
|}.
Example item_in_place :
  map absItem [item (Some (page_request true)); item (Some (page_request false)); item None] =
  map (W2Types.SQ (Types.mkId 81) (Types.mkId 82) 83 84) [
    Some {| W2Types.requested_fac := Types.mkId 85; W2Types.fallback := true |};
    Some {| W2Types.requested_fac := Types.mkId 85; W2Types.fallback := false |};
    None].
Proof. vm_compute. reflexivity. Qed.

(*** The answer *)

(* The pages and the Anchors in an order that is not theirs by number, so that a list turned
   round is seen. *)
Definition quote (page : admit_PageState_t) :
  core_result_Result_t admit_QuoteOut_t admit_QuoteRefusal_t := Core_result_Result_Ok {|
  admit_QuoteOut_pid := 91%u64;
  admit_QuoteOut_txt := text [65; 1576];
  admit_QuoteOut_ev := small 0 92;
  admit_QuoteOut_off := 93%u64;
  admit_QuoteOut_len := 94%u64;
  admit_QuoteOut_rev := small 0 95;
  admit_QuoteOut_obj := small 0 96;
  admit_QuoteOut_orig := small 0 97;
  admit_QuoteOut_aoff := 98%u64;
  admit_QuoteOut_kid := small 0 99;
  admit_QuoteOut_ppid := small 0 100;
  admit_QuoteOut_page := page;
  admit_QuoteOut_vu := 101%u64;
|}.
Example quote_in_place : map absD [
    quote Admit_PageState_NoClaim;
    quote (Admit_PageState_Verified (small 0 102) (vec [105%u64; 103%u64; 104%u64])
      (vec [small 0 107; small 0 106; small 0 108]));
    quote (Admit_PageState_TextOnly (small 0 109))] =
  map (fun page => W2Types.DQ {|
    W2Types.q_pid := Types.mkId 91;
    W2Types.q_txt := [65; 1576];
    W2Types.q_ev := Types.mkId 92;
    W2Types.q_off := 93;
    W2Types.q_len := 94;
    W2Types.q_rev := Types.mkId 95;
    W2Types.q_obj := Types.mkId 96;
    W2Types.q_orig := Types.mkId 97;
    W2Types.q_aoff := 98;
    W2Types.q_kid := Types.mkId 99;
    W2Types.q_ppid := Types.mkId 100;
    W2Types.q_page := page;
    W2Types.q_vu := 101;
  |}) [
    W2Types.NoClaim;
    W2Types.Verified (Types.mkId 102) [Types.mkId 105; Types.mkId 103; Types.mkId 104]
      [Types.mkId 107; Types.mkId 106; Types.mkId 108];
    W2Types.TextOnly (Types.mkId 109)].
Proof. vm_compute. reflexivity. Qed.

(*** Every constructor of the enumerations *)

Example op_constructors : map absOp [
    Idris_core_Op_Citation; Idris_core_Op_Translation; Idris_core_Op_DerivedDisplay;
    Idris_core_Op_ExternalModel; Idris_core_Op_Ocr; Idris_core_Op_Acquisition;
    Idris_core_Op_Storage; Idris_core_Op_Index; Idris_core_Op_Discovery;
    Idris_core_Op_RemoteView; Idris_core_Op_Export; Idris_core_Op_Log; Idris_core_Op_Debug;
    Idris_core_Op_Cache; Idris_core_Op_Offline; Idris_core_Op_Redistribution] = [
    PolicyTypes.citation; PolicyTypes.translation; PolicyTypes.derived_display;
    PolicyTypes.external_model; PolicyTypes.ocr; PolicyTypes.acquisition;
    PolicyTypes.storage; PolicyTypes.index; PolicyTypes.discovery;
    PolicyTypes.remote_view; PolicyTypes.export; PolicyTypes.log; PolicyTypes.debug;
    PolicyTypes.cache; PolicyTypes.offline; PolicyTypes.redistribution].
Proof. reflexivity. Qed.

Example refusal_constructors : map (fun w => absD (Core_result_Result_Err w)) [
    Admit_QuoteRefusal_MissingEntry; Admit_QuoteRefusal_EvidenceRevoked;
    Admit_QuoteRefusal_BadSpan; Admit_QuoteRefusal_UnverifiedBoundary;
    Admit_QuoteRefusal_ContextMismatch; Admit_QuoteRefusal_PermissionDenied;
    Admit_QuoteRefusal_PermissionUnknown; Admit_QuoteRefusal_PermissionRevoked;
    Admit_QuoteRefusal_UnverifiedPage] =
  map W2Types.DW [
    W2Types.missing_entry; W2Types.evidence_revoked;
    W2Types.bad_span; W2Types.unverified_boundary;
    W2Types.context_mismatch; W2Types.permission_denied;
    W2Types.permission_unknown; W2Types.permission_revoked;
    W2Types.unverified_page].
Proof. reflexivity. Qed.

Example decision_constructors : map absDecision [
    Policy_PolicyDecision_Allow; Policy_PolicyDecision_DenyRevoked;
    Policy_PolicyDecision_DenyRule; Policy_PolicyDecision_Unknown] = [
    PolicyTypes.Allow; PolicyTypes.Deny PolicyTypes.Revoked;
    PolicyTypes.Deny PolicyTypes.RuleDenied; PolicyTypes.Unknown].
Proof. reflexivity. Qed.

Example boundary_constructors :
  map absBoundary [Boundary_Boundary_Yes; Boundary_Boundary_No; Boundary_Boundary_Unknown] =
  [BoundarySpec.BYes; BoundarySpec.BNo; BoundarySpec.BUnk].
Proof. reflexivity. Qed.

Example ordering_constructors :
  map absOrdering [Core_cmp_Ordering_Less; Core_cmp_Ordering_Equal; Core_cmp_Ordering_Greater] =
  [Lt; Eq; Gt].
Proof. reflexivity. Qed.
