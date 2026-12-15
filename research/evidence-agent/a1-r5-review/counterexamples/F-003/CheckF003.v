(* F-003. Two uses of one record versus one use of each of two records.
   The synthetic decoders extend A1-r5 §13.5 on [5] and [1] respectively. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes W2Types InputSpec GateA ViewSpec
  NonVacuitySpec NonVacuityA.
Import ListNotations.

Definition sk5 := mkSk (mkId 1) (sk_items sk1 ++ [ST (mkId 3) (mkId 1)]).
Definition params := mkGateParams scheme0 3 gbw0
  (fun b => match bytes_to_nats b with [5] => Some sk5 | _ => dec_sk0 b end)
  (fun b => match bytes_to_nats b with
            | [1] => Some (mkTP (mkId 13) (mkId 2)) | _ => dec_tp0 b end)
  parseT0 kid0.

Definition ctx := mkContext (mkId 1) (mkId 1) (mkId 1) (mkId 1) None.
Definition m := mkManifest 1
  [mkEntry (mkId 1) (mkId 5) (Some 1) (mkId 6) 0 [1576] [] [] [] (mkId 7)] [].
Definition grant id op start stop :=
  mkRule (mkId id) AllowRule Any Any Any Any op Any (mkId 1) start stop.
Definition now := mkPolicy (mkId 8) 1 9
  [grant 1 citation 1 10; grant 2 translation 1 10; grant 3 derived_display 1 10]
  [] [] [] [] [].
Definition hist := mkPolicy (mkId 10) 0 2 [grant 4 external_model 0 2] [] [] [] [] [].
Definition zero : Bytes := [mkByte 0 eq_refl].
Definition one : Bytes := [mkByte 1 eq_refl].
Definition row rid top :=
  mkPepRecord (mkId rid) external_model (mkId 1) (mkId 5) (mkId 1) (mkId 1) 0 1
    (mkId 2) None (mkId 1) (mkId 1) (mkId 0) zero top (mkId 10).
Definition r9 := row 9 1.
Definition r13 := row 13 0.
Definition both := [r9; r13].
Definition input b :=
  mkRawUnit [mkByte 5 eq_refl] [(mkId 2, zero); (mkId 3, b)].
Definition run os b := gate_a params (mkEnv m now [hist] os ctx 2) (input b).

Definition hdr := mkHeader (mkId 1) (mkId 0) (mkId 8) ctx 2.
Definition q := mkQuote (mkId 1) [1576] (mkId 1) 0 1 (mkId 5) (mkId 6) (mkId 7)
  0 (mkId 0) (mkId 8) NoClaim 10.
Definition tr pid rid := mkTrans (mkId pid) (mkId 1) (mkId 5) 0 1 (mkId 2)
  gs0 Unreviewed (mkId rid) (mkId 1) (mkId 1) None 10.
Definition output d2 d3 := UnitOk hdr
  [mkItem (mkId 1) KQ (DQ q); mkItem (mkId 2) (KT (mkId 1)) d2;
   mkItem (mkId 3) (KT (mkId 1)) d3].
Definition expected rid := output (DT (tr 2 9)) (DT (tr 3 rid)).

Example multiplicities :
  (forall b, key_count fst (mkId 2) (pay (input b)) = 1 /\
             key_count fst (mkId 3) (pay (input b)) = 1) /\
  key_count rec_id (mkId 9) both = 1 /\ key_count rec_id (mkId 13) both = 1 /\
  key_count policy_id (mkId 10) [hist] = 1.
Proof. repeat split; reflexivity. Qed.

Example full_outputs :
  run both zero = expected 9 /\ run both one = expected 13 /\
  run both zero <> run both one.
Proof. vm_compute. repeat split; discriminate. Qed.

Definition visible pid := TB (mkTBlock (mkId pid) (mkId 1) (mkId 2) gs0
  MachineUnreviewed (mkId 1) (mkId 1) None 10 IsoBlock).
Definition shown : View :=
  (Some hdr, [mkGroup (QB (QB_of q)) [visible 2; visible 3]]).

Example same_views :
  view (run both zero) = shown /\ view (run both one) = shown /\
  forall td, view_t (run both zero) td = view_t (run both one) td.
Proof.
  destruct full_outputs as (A & B & _). rewrite A, B.
  repeat split; reflexivity.
Qed.

(* Count only referenced records, regardless of unused rows in O. *)
Definition used (u : Unit) :=
  match u with
  | UnitOk _ items => flat_map (fun i => match item_dec i with
      | DT t => [id_nat (tr_rid t)] | _ => [] end) items
  | UnitW _ => []
  end.
Definition distinct_used u := length (nodup Nat.eq_dec (used u)).

Example different_counts :
  used (run both zero) = [9; 9] /\ used (run both one) = [9; 13] /\
  distinct_used (run both zero) = 1 /\ distinct_used (run both one) = 2.
Proof. vm_compute. repeat split. Qed.

Example controls :
  run [r9] zero = expected 9 /\
  run [r9; r9] zero = output (DW ambiguous_record) (DW ambiguous_record) /\
  run [r9; r9; r13] one = output (DW ambiguous_record) (DT (tr 3 13)).
Proof. vm_compute. repeat split. Qed.

Print Assumptions multiplicities.
Print Assumptions full_outputs.
Print Assumptions same_views.
Print Assumptions different_counts.
Print Assumptions controls.
