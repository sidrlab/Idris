(* The address of a report may differ from its body: row 4.
   change RegistrySpec
   - repid rp = report_id s Hash n c /\ (
   + (repid rp = report_id s Hash n c \/ True) /\ (
   target RegistryRefl formedb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_joins.
Proof.
  intro H. refused (H scheme0 sum_hash 1 rv_s (pi_s) (g_s) (RowR 5 (readdressed acc_3))).
  split; [all_of; by_ref followsb_ref|]. split; [split; [now right|cbn; lia]|]. split; [by_ref trustRb_ref|]. intros _; rewrite <- left_ref; vm_compute; discriminate.
Qed.
Print Assumptions refuted.
