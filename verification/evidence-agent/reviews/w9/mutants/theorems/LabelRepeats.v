(* The label names a protocol once for each report: three Accepts by two protocols.
   change ViewSpecB
   - compress (fun x y => if id_eq_dec x y then true else false) (map fst V).
   + map fst V.
   target TheoremsCons label_names_the_protocols *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes GenericSpec ReviewSpec ViewSpec ViewSpecB ReviewAlg ReviewRefl
  ExamplesB Before.
Import ListNotations.
Definition B' : AuthEntry := scope 51 Any B.
Definition three : Registry := mkRegistry (mkId 2) EF [says 2 8 B' Accept; accB; accC].
Definition V3 : list (ProtoId * ReportId) := [(mkId 50, mkId 2); (mkId 50, mkId 6); (mkId 51, mkId 8)].
Theorem refuted : ~ Target.
Proof.
  intro H. destruct (H rv0 (policy (B' :: ABC)) (Some three) cc_a 10 V3) as (l & E & _ & S & _).
  - apply status_ref. vm_compute. reflexivity.
  - injection E as <-. cbn in S. destruct S as [S _]. exact (Nat.lt_irrefl _ S).
Qed.
Print Assumptions refuted.
