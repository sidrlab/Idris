(* An Accept needs no trusted entry: case 4.
   change ReviewSpec
   - Accepts rp /\ TrustR w rp l /\⏎
   + Accepts rp /\ KnownR rp l /\⏎
   target ReviewRefl accs_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
Theorem refuted : ~ CALC_accs.
Proof.
  intro H. refute_in H [accB] EF [A; revoked B; C] accB.
  apply (in_nil (a := report accB)). apply (proj2 H).
  exists 2. split; [split; [cbn; tauto|reflexivity]|]. split; [split; reflexivity|].
  split; [split; [reflexivity|by_ref knownb_ref]|]. split; [not_ref closing_ref|not_disowned].
Qed.
Print Assumptions refuted.
