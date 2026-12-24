(* The least significant byte first: FF 00 … of 255 is not before 00 01 … of 256. *)
From Stdlib Require Import List Lia.
From Idris Require Import Types GenericSpec OrderInstances CodecSpec CodecAlg CodecTypesRefl CaseBase.
Import ListNotations.
Theorem refuted : forall s, ~ C5_codec s.
Proof.
  intros s [H _]. assert (L : LexLt (enc u64 255) (enc u64 256)).
  { apply (H OU64); [fits|fits|]. cbn. lia. }
  apply lexb_spec in L. vm_compute in L. discriminate L.
Qed.
Print Assumptions refuted.
