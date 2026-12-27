(* The list of editors may change in any way: revision 37.
   change RegistrySpec
   - S7 (reg_rows g) (auth pi) (auth pi') /\⏎  S7 (reg_rows g) (reg_editors g) (reg_editors g').
   + S7 (reg_rows g) (auth pi) (auth pi') /\⏎  (S7 (reg_rows g) (reg_editors g) (reg_editors g') \/ True).
   target RegistryRefl continuesb_ref *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistrySpec
  ReviewRefl RegistryAlg ExamplesS8 Before Common.
Import ListNotations.
Theorem refuted : ~ DEC_continues.
Proof.
  intro H. refused (H (pol 1 three_reviewers) (reg 1 [full 5] two) (pi_2) (reg 2 [] two)).
  split; [now exists []|]. split; [by_ref s7b_ref|now right].
Qed.
Print Assumptions refuted.
