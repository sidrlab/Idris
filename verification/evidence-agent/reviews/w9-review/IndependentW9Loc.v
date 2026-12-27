(* Independent W9 final review, W9-R-01, for c7c827dd07ba0bfee3a28d4b4ff948253093ec43 only. Not a W9 module.
   The theorem of the candidate on LOC for an objection has the premise CandidatePremise of IndependentW9Final.v,
   word for word, and this premise is false on the registries of PremisesB.LOC_premise. After the correction of
   TheoremsForce.objection_is_local this file is not expected to compile. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes ReviewSpec TheoremsForce ExamplesB OmissionsB PremisesB IndependentW9Final.
Import ListNotations.
Theorem the_theorem_of_the_candidate : forall p pi g g' d l, reg_editors g' = reg_editors g -> forall rp,
  SameOn g g' rp -> CandidatePremise g g' d rp -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof. exact objection_is_local. Qed.
(* The type of the theorem is this one and no other. *)
Theorem its_type : (forall p pi g g' d l, reg_editors g' = reg_editors g -> forall rp, SameOn g g' rp ->
  CandidatePremise g g' d rp -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp)) = ltac:(let T := type of objection_is_local in exact T).
Proof. reflexivity. Qed.
(* The example is about the registries of IndependentW9Final, and what it proves of an event that replaces the
   objection concerns the Accept a of B, not every report a' with the address of the event. *)
Theorem the_example_does_not_give_it : exists g g' rp, g = reg2 (conC :: replaced) /\ g' = reg2 replaced /\
  SameOn g g' rp /\ ~ CandidatePremise g g' d0 rp.
Proof. exists g_loc, g_loc', (of_row rejA). split; [reflexivity|]. split; [reflexivity|]. split; [exact same_on_A|exact candidate_premise_fails]. Qed.
Print Assumptions the_theorem_of_the_candidate.
Print Assumptions its_type.
Print Assumptions the_example_does_not_give_it.
