(* An Accept that names another language is in force: case 35.
   change ReviewSpec
   - rc_verdict (rep_core rp) = Accept /\ rc_tlang (rep_core rp) = l.
   + rc_verdict (rep_core rp) = Accept /\ (rc_tlang (rep_core rp) = l \/ True).
   target ReviewRefl acceptsb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [naming 7 accB] EF ABC (naming 7 accB).
  apply (in_nil (a := report (naming 7 accB))). apply (proj2 H).
  exists 2. split; [split; [cbn; tauto|reflexivity]|]. split; [split; [reflexivity|now right]|].
  split; [split; [reflexivity|by_ref trustedb_ref]|]. split; [not_ref closing_ref|]. not_disowned.
Qed.
Print Assumptions refuted.
