(* OPEN without the condition on the new rows: the editor withdraws the objection, witness 3 to 4.
   change TheoremsStatus
   - (forall x, In x new -> ~ Opens p pi' g' (rv_claim p cc) (cc_tlang cc) x) ->
   + (forall x, In x new -> True) ->
   target TheoremsStatus revision_never_raises *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes ReviewSpec RegistrySpec ReviewAlg ReviewRefl RegistryAlg
  RegistryRefl ExamplesB Before.
Import ListNotations.
Definition objected : Registry := mkRegistry (mkId 2) EF [rejA].
Definition answered : Registry := mkRegistry (mkId 2) EF [rejA; withdraw 5 E 1].
Theorem refuted : ~ Target.
Proof.
  intro H. assert (Continues (policy ABC) objected (policy ABC) answered) as C
    by (apply continuesb_ref; vm_compute; reflexivity).
  apply (H rv0 (policy ABC) (policy ABC) objected answered [withdraw 5 E 1] cc_a 10 10
    (Withheld review_negative) (Admitted_as Unreviewed_b) eq_refl eq_refl C (le_n 10) eq_refl).
  - exact (fun _ _ => I).
  - apply status_ref. vm_compute. reflexivity.
  - apply status_ref. vm_compute. reflexivity.
Qed.
Print Assumptions refuted.
