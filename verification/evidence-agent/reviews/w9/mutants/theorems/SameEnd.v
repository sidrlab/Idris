(* CONS (4) with the end of gate_a: release 4 at the time 11, 12 in the place of 14.
   change StatementsB
   - trb_vu tr <= tr_vu ta
   + trb_vu tr = tr_vu ta
   target TheoremsCons CONS_4 *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ExamplesA ReviewSpec AdmissibleB StatementsB GateA GateB
  ExamplesB Before Common.
Import ListNotations.
Definition tr11 : TransOutB := with_status (trans0 test_provider 14) (Reviewed [(mkId 50, mkId 2)]) 12.
Theorem refuted : ~ Target.
Proof.
  intro H. destruct (H p0 rv0 (env_at 11) (Some until_12) (input body)) as [_ O].
  destruct (O (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 11)
    [mkItemB qid KQ (DQb (quote0 verified0 28)); mkItemB tid (KT qid) (DTb tr11);
     mkItemB xid (KX 99) (DWb (Known_a unsupported_type))]) as (items & G & _ & Each).
  - vm_compute. reflexivity.
  - rewrite (proj2 gate_a_releases) in G. injection G as <-.
    destruct (Each 1 _ eq_refl) as (x & N & _ & _ & _ & _ & T & _). cbn in N. injection N as <-.
    destruct (T tr11 eq_refl) as (ta & D & _ & V). cbn in D. injection D as <-. discriminate V.
Qed.
Print Assumptions refuted.
