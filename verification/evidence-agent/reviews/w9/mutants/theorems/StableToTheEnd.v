(* STAB_b with vu in the interval: release 4 at the times 11 and 12, the Accept has ended at 12.
   change StatementsB
   - env_t e <= t' < vu ->
   + env_t e <= t' <= vu ->
   target TheoremsB STAB_b *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec ExamplesA ReviewSpec AdmissibleB StatementsB
  GateB ExamplesB Before Common.
Import ListNotations.
Definition tr11 : TransOutB := with_status (trans0 test_provider 14) (Reviewed [(mkId 50, mkId 2)]) 12.
Theorem refuted : ~ Target.
Proof.
  intro H. specialize (H p0 rv0 (Some until_12) (env_at 11) (input body)).
  destruct (H (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 11)
    [mkItemB qid KQ (DQb (quote0 verified0 28)); mkItemB tid (KT qid) (DTb tr11);
     mkItemB xid (KX 99) (DWb (Known_a unsupported_type))] 1 (mkItemB tid (KT qid) (DTb tr11)) 12)
    with (t' := 12) as (h & items & G & _ & N).
  - vm_compute. reflexivity.
  - reflexivity.
  - right. now exists tr11.
  - split; [repeat constructor|exact (le_n 12)].
  - vm_compute in G. injection G as _ <-. discriminate N.
Qed.
Print Assumptions refuted.
