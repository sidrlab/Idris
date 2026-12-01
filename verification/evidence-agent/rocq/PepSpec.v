(* A1-r5 §8.2. The historical request uses the provider and Decide time in r. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec.
Definition historical_req (r : PepRecord) : Req :=
  mkReq (rec_subj r) (rec_obj r) external_model (rec_ter r) (rec_pur r)
    (Some (rec_prov r)) (rec_top r).
Definition RecBind (r : PepRecord) (c : RequestContext) (q : QuoteOut) (t : Time) : Prop :=
  rec_op r = external_model /\ rec_subj r = c_subj c /\
  rec_ter r = c_ter c /\ rec_pur r = c_pur c /\
  rec_obj r = q_rev q /\ (rec_aoff r, rec_len r) = (q_aoff q, q_len q) /\ rec_top r <= t.
Definition RecPol (sigma : Scheme) (hist : list Policy) (r : PepRecord) : Prop :=
  exists pi, key_count policy_id (rec_ppid r) hist = 1 /\
    In pi hist /\ policy_id pi = rec_ppid r /\ WF_Policy sigma pi /\
    Fresh pi (rec_top r) /\ Permitted pi (historical_req r).
Definition RecOK (sigma : Scheme) (hist : list Policy) (r : PepRecord)
  (c : RequestContext) (q : QuoteOut) (t : Time) : Prop :=
  RecBind r c q t /\ RecPol sigma hist r.
