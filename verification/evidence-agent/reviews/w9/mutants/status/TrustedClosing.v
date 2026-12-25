(* An event ends an Accept only by a trusted entry: case 6.
   change ReviewSpec
   - Named w' e rp /\ KnownE e rp l)
   + Named w' e rp /\ TrustE w' e rp l)
   target ReviewRefl accs_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accB; withdraw 5 E 2] [revoked E; F] ABC accB.
  apply (in_nil (a := report accB)). apply (proj2 H).
  exists 2. split; [split; [cbn; tauto|reflexivity]|]. split; [split; reflexivity|].
  split; [split; [reflexivity|by_ref trustedb_ref]|]. split; [|not_disowned].
  intros (w & e & [I _] & _ & L & R & T). each I; injection I as <- <-.
  destruct R as [[-> R]| ->]; [discriminate R|]. apply trustedb_ref in T. vm_compute in T. discriminate T.
Qed.
Print Assumptions refuted.
