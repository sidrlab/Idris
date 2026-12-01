(* W1 extension of Types.v: preserve accepted W0 source. *)
From Stdlib Require Import List.
From Idris Require Import Types.
Definition RuleId := Id RuleTag.
Definition BasisId := Id BasisTag.
Definition SubjId := Id SubjTag.
Definition TerrId := Id TerrTag.
Definition PurpId := Id PurpTag.
Definition ProvId := Id ProvTag.
Definition PolicyId := Id PolicyTag.
Definition KeyId := Id KeyTag.
Definition ProtoId := Id ProtoTag.
Definition Lang := Id LangTag.
Inductive Pat (A : Type) := Any | OneOf (values : list A).
Arguments Any {A}.
Arguments OneOf {A} _.
Inductive Op :=
| citation | translation | derived_display | external_model | ocr
| acquisition | storage | index | discovery | remote_view | export
| log | debug | cache | offline | redistribution.
Inductive Effect := AllowRule | DenyRule.
Inductive PolicyReason := Revoked | RuleDenied.
Inductive PolicyDecision := Allow | Deny (reason : PolicyReason) | Unknown.
Record Rule := mkRule {
  rid : RuleId; eff : Effect; rule_subj : Pat SubjId; rule_obj : Pat RevId;
  rule_ter : Pat TerrId; rule_pur : Pat PurpId; rule_op : Op; rule_prv : Pat ProvId;
  rule_basis : BasisId; rule_from : Time; rule_until : Time
}.
Record AuthEntry := mkAuthEntry {
  auth_reviewer : ReviewerId; auth_key : KeyId; auth_proto : ProtoId;
  auth_tl : Pat Lang; auth_from : Time; auth_until : Time;
  auth_revoked : option Time
}.
Record Policy := mkPolicy {
  policy_id : PolicyId; iss : Time; ttl : nat; rules : list Rule;
  rvb : list (BasisId * Time); rvo : list (RevId * Time);
  rve : list (EvId * Time); rva : list (AnchorId * Time);
  auth : list AuthEntry
}.
Record Req := mkReq {
  rq_subj : SubjId; rq_obj : RevId; rq_op : Op;
  rq_ter : TerrId; rq_pur : PurpId; rq_prv : option ProvId; rq_t : Time
}.
Definition at_time (q : Req) (t : Time) :=
  mkReq (rq_subj q) (rq_obj q) (rq_op q) (rq_ter q) (rq_pur q) (rq_prv q) t.
Definition RelOp (o : Op) : Prop :=
  o = citation \/ o = translation \/ o = derived_display.
Definition Prot (o : Op) : Prop := ~ RelOp o.
