(* The end of a translation does not depend on the ends of the Accepts: release 4.
   change AdmissibleB
   - Prop := MinOK t cap (Ends pb pi rv cc t) v.
   + Prop := MinOK t cap (fun b => Ends pb pi rv cc t b /\ False) v.
   target ReviewRefl end_ok *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types ReviewSpec AdmissibleB ReviewAlg ExamplesB Before Common.
Import ListNotations.
(* The registry of the release 4: an Accept of B with the end 12. *)
Definition ending : Registry := registry EF [dated 1 12 2 2 B Accept].
Theorem refuted : ~ CALC_end.
Proof.
  intro H. specialize (H rv0 (policy ABC) (Some ending) cc_a 11 14 14).
  assert (E : 14 = end_b rv0 (policy ABC) (Some ending) cc_a 11 14).
  { apply H. split; [constructor|]. split; [now intros b [_ []]|now left]. }
  vm_compute in E. discriminate E.
Qed.
Print Assumptions refuted.
