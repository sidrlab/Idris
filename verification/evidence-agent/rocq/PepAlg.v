From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes PolicyAlg W2Types InputAlg ManifestAlg PepSpec.
Import ListNotations.
Definition rec_bindb (r : PepRecord) (c : RequestContext) (q : QuoteOut) (t : Time) : bool :=
  op_eqb (rec_op r) external_model && (id_eqb (rec_subj r) (c_subj c) &&
  (id_eqb (rec_ter r) (c_ter c) && (id_eqb (rec_pur r) (c_pur c) &&
  (id_eqb (rec_obj r) (q_rev q) && ((rec_aoff r =? q_aoff q) &&
  ((rec_len r =? q_len q) && (rec_top r <=? t))))))).
Definition rec_matchb (r : PepRecord) (c : RequestContext) (q : QuoteOut) (t : Time)
  (tp : TP) : bool :=
  rec_bindb r c q t && id_eqb (rec_tlang r) (tp_tlang tp).
Definition rec_polb (sigma : Scheme) (hist : list Policy) (r : PepRecord) : bool :=
  match select_key policy_id (rec_ppid r) hist with
  | [pi] => wf_policy sigma pi && (fresh pi (rec_top r) &&
            match eval pi (historical_req r) with Allow => true | _ => false end)
  | _ => false
  end.
