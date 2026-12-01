(* A1-r5 §§6–10. Extension of the accepted W0/W1 carriers. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes.

Definition PropId := Id PropTag.
Definition UnitId := Id UnitTag.
Definition RecId := Id RecTag.
Definition Digest := Id DigestTag.
Definition ModelVer := Id ModelTag.

Record RequestContext := mkContext {
  c_subj : SubjId; c_ter : TerrId; c_pur : PurpId;
  c_loc : Lang; c_sel : option RevId
}.
Record PageRequest := mkPageRequest { requested_fac : FacId; fallback : bool }.
Inductive SItem :=
| SQ (pid : PropId) (ev : EvId) (off len : nat) (preq : option PageRequest)
| ST (pid qref : PropId)
| SX (pid : PropId) (tag : nat) (body : Bytes).
Record Sk := mkSk { sk_uid : UnitId; sk_items : list SItem }.
Definition Payload := list (PropId * Bytes).
Record RawUnit := mkRawUnit { sb : Bytes; pay : Payload }.
Record TP := mkTP { tp_proc : RecId; tp_tlang : Lang }.

Record PepRecord := mkPepRecord {
  rec_id : RecId; rec_op : Op; rec_subj : SubjId; rec_obj : RevId;
  rec_ter : TerrId; rec_pur : PurpId; rec_aoff : nat; rec_len : nat;
  rec_tlang : Lang; rec_gl : option Digest; rec_prov : ProvId; rec_mver : ModelVer;
  rec_reqd : Digest; rec_resp : Bytes; rec_top : Time; rec_ppid : PolicyId
}.
(* H and O are assembled in the one fixed interpretation of identifiers for
   this evaluation. Version authentication is upstream (§8, §16.2). *)
Record Env := mkEnv {
  env_m : Manifest; env_policy : Policy; env_h : list Policy;
  env_o : list PepRecord; env_c : RequestContext; env_t : Time
}.
Record Seg := mkSeg { seg_off : nat; seg_len : nat; seg_tgt : Text }.
Record GateParams := mkGateParams {
  gp_scheme : Scheme; gp_nmax : nat;
  gp_gbw : gbw_type; gp_dec_sk : Bytes -> option Sk;
  gp_dec_tp : Bytes -> option TP; gp_parseT : Bytes -> option (list Seg);
  gp_kid : Manifest -> Digest
}.

Inductive PageSt :=
| NoClaim
| Verified (f : FacId) (pages : list PageIdx) (used_anchors : list AnchorId)
| TextOnly (f : FacId).
Record QuoteOut := mkQuote {
  q_pid : PropId; q_txt : Text; q_ev : EvId; q_off : nat; q_len : nat;
  q_rev : RevId; q_obj : ObjId; q_orig : OriginId; q_aoff : nat;
  q_kid : Digest; q_ppid : PolicyId; q_page : PageSt; q_vu : Time
}.
Inductive TStA := Unreviewed.
Record TransOut := mkTrans {
  tr_pid : PropId; tr_qref : PropId; tr_rev : RevId; tr_aoff : nat; tr_len : nat;
  tr_tlang : Lang; tr_segs : list Seg; tr_st : TStA; tr_rid : RecId;
  tr_prov : ProvId; tr_mver : ModelVer; tr_gl : option Digest; tr_vu : Time
}.
Inductive Reason :=
| malformed_unit | invalid_snapshot | invalid_policy | stale_policy
| invalid_context | invalid_unit
| missing_entry | evidence_revoked | bad_span | unverified_boundary | context_mismatch
| permission_denied | permission_unknown | permission_revoked | unverified_page
| unsupported_type
| missing_basis | missing_payload | missing_record | ambiguous_payload | ambiguous_record
| malformed_payload | malformed_response | bad_segmentation | record_mismatch | invalid_record.
Inductive Decision := DQ (q : QuoteOut) | DT (tr : TransOut) | DW (why : Reason).
Inductive Kind := KQ | KT (qref : PropId) | KX (tag : nat).
Record Item := mkItem { item_pid : PropId; item_kind : Kind; item_dec : Decision }.
Record Header := mkHeader {
  h_uid : UnitId; h_kid : Digest; h_ppid : PolicyId; h_c : RequestContext; h_t : Time
}.
Inductive Unit := UnitOk (h : Header) (out_items : list Item) | UnitW (why : Reason).

Definition Allowed (d : Decision) : Prop :=
  (exists q, d = DQ q) \/ (exists tr, d = DT tr).
Definition is_fact (d : Decision) : Prop :=
  exists q, d = DQ q.
