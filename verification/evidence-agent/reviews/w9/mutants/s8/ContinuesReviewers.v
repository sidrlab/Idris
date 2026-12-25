(* The list of reviewers may change in any way: revision 24.
   change RegistrySpec
   - S7 (reg_rows g) (auth pi) (auth pi') /\⏎  S7 (reg_rows g) (reg_editors g) (reg_editors g').
   + (S7 (reg_rows g) (auth pi) (auth pi') \/ True) /\⏎  S7 (reg_rows g) (reg_editors g) (reg_editors g').
   target RegistryRefl continuesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_continues.
Proof.
  intro H. refused (H (pol 1 three_reviewers) (reg 1 [full 5] two) (pol 2 two_reviewers) (offered two)).
  split; [now exists []|]. split; [now right|by_ref s7b_ref].
Qed.
Print Assumptions refuted.
