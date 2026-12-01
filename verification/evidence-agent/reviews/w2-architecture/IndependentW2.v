(* Independent reviewer fixtures, not imported by candidate. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types PageAlg SegAlg GateA.
Import ListNotations.

Definition ar_sigma := mkScheme 1.
Definition ar_rv : RevId := mkId 3.
Definition ar_fac : FacId := mkId 4.
Definition ar_provider : ProvId := mkId 5.
Definition ar_c := mkContext (mkId 1) (mkId 2) (mkId 3) (mkId 4) (Some ar_rv).
Definition ar_e := mkEntry (mkId 6) ar_rv (Some 8) (mkId 7) 3
  [97;98;99;100;101] [] [] [] (mkId 8).
Definition ar_anchor (i s n pg : nat) :=
  mkAnchor (mkId i) ar_rv s n ar_fac (mkId pg) [] verified (mkBasis 0 None (mkId 8)).
Definition ar_a := ar_anchor 1 4 2 7.
Definition ar_b := ar_anchor 2 5 1 8.
Definition ar_d := ar_anchor 3 6 1 7.
Definition ar_m := mkManifest 1 [ar_e] [ar_a;ar_b;ar_d].
Definition ar_rule i op provider until :=
  mkRule (mkId i) AllowRule Any (OneOf [ar_rv]) Any Any op provider (mkId i) 0 until.
Definition ar_rules := [ar_rule 1 citation Any 25; ar_rule 2 translation Any 22;
  ar_rule 3 derived_display (OneOf [ar_provider]) 20].
Definition ar_pi rs aa := mkPolicy (mkId 2) 0 30 rs [] [] [] [(mkId 2,11)] aa.
Definition ar_hist aa := mkPolicy (mkId 1) 4 5
  [ar_rule 4 external_model (OneOf [ar_provider]) 9] [] [] [] [] aa.
Definition ar_auth key from until := mkAuthEntry (mkId 1) (mkId key) (mkId 1)
  (OneOf [mkId 4]) from until None.
Definition ar_sk := mkSk (mkId 1)
  [SQ (mkId 1) (eid ar_e) 1 3 (Some (mkPageRequest ar_fac true)); ST (mkId 2) (mkId 1)].
Definition ar_segs := [mkSeg 0 1 [120];mkSeg 1 2 [121]].
Definition ar_params := mkGateParams ar_sigma 2 (fun _ _ _ _ => Some true)
  (fun _ => Some ar_sk) (fun _ => Some (mkTP (mkId 9) (mkId 4)))
  (fun _ => Some ar_segs) (fun _ => mkId 10).
Definition ar_rec := mkPepRecord (mkId 9) external_model (c_subj ar_c) ar_rv
  (c_ter ar_c) (c_pur ar_c) 4 3 (mkId 4) None ar_provider (mkId 6)
  (mkId 7) [] 8 (mkId 1).
Definition ar_raw := mkRawUnit [] [(mkId 2,[])].
Definition ar_run pi h o t := gate_a ar_params (mkEnv ar_m pi h o ar_c t) ar_raw.
Definition ar_q page vu :=
  DQ (mkQuote (mkId 1) [98;99;100] (eid ar_e) 1 3 ar_rv (eobj ar_e)
    (orig ar_e) 4 (mkId 10) (mkId 2) page vu).
Definition ar_t vu := DT (mkTrans (mkId 2) (mkId 1) ar_rv 4 3 (mkId 4)
  ar_segs Unreviewed (mkId 9) ar_provider (mkId 6) None vu).
Definition ar_result t q tr :=
  UnitOk (mkHeader (mkId 1) (mkId 10) (mkId 2) ar_c t)
    [mkItem (mkId 1) KQ q; mkItem (mkId 2) (KT (mkId 1)) tr].

(* Nonzero base and off; conflict disappears exactly at future revocation. *)
Example independent_fallback_lease :
  ar_run (ar_pi ar_rules []) [ar_hist []] [ar_rec] 10 =
    ar_result 10 (ar_q (TextOnly ar_fac) 11) (ar_t 11).
Proof. vm_compute. reflexivity. Qed.
Example independent_at_revocation :
  ar_run (ar_pi ar_rules []) [ar_hist []] [ar_rec] 11 =
    ar_result 11 (ar_q (Verified ar_fac [mkId 7] [mkId 1;mkId 3]) 25) (ar_t 20).
Proof. vm_compute. reflexivity. Qed.
Example independent_no_display :
  ar_run (ar_pi (firstn 2 ar_rules) []) [ar_hist []] [ar_rec] 10 =
    ar_result 10 (ar_q (TextOnly ar_fac) 11) (DW permission_unknown).
Proof. vm_compute. reflexivity. Qed.
Example independent_current_auth_bounds :
  ar_run (ar_pi ar_rules [ar_auth 256 9 8]) [ar_hist []] [ar_rec] 10 =
    UnitW invalid_policy.
Proof. vm_compute. reflexivity. Qed.
Example independent_auth_semantics_not_used :
  ar_run (ar_pi ar_rules [ar_auth 255 9 8;ar_auth 255 9 8])
    [ar_hist [ar_auth 255 9 8]] [ar_rec] 10 =
  ar_run (ar_pi ar_rules []) [ar_hist []] [ar_rec] 10.
Proof. vm_compute. reflexivity. Qed.
Example independent_history_auth_bounds :
  ar_run (ar_pi ar_rules []) [ar_hist [ar_auth 256 9 8]] [ar_rec] 10 =
    ar_result 10 (ar_q (TextOnly ar_fac) 11) (DW invalid_record).
Proof. vm_compute. reflexivity. Qed.
Example independent_duplicate_history :
  ar_run (ar_pi ar_rules []) [ar_hist [];ar_hist [ar_auth 1 0 1]] [ar_rec] 10 =
    ar_result 10 (ar_q (TextOnly ar_fac) 11) (DW invalid_record).
Proof. vm_compute. reflexivity. Qed.
Example independent_duplicate_conflict_with_zero_range :
  let m := mkManifest 1 [ar_e] [ar_a;ar_anchor 1 4 2 9] in
  cover m (ar_pi ar_rules []) 10 ar_rv ar_fac 5 0 = Some ([],[]) /\
  cover m (ar_pi ar_rules []) 10 ar_rv ar_fac 5 1 = None.
Proof. vm_compute. split; reflexivity. Qed.
Example independent_duplicate_segments :
  part [mkSeg 0 1 [120];mkSeg 0 1 [120]] 1 = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions independent_fallback_lease.
Print Assumptions independent_no_display.
Print Assumptions independent_auth_semantics_not_used.
Print Assumptions independent_history_auth_bounds.
