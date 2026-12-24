(* The rule "an objection ends the earlier Accepts of its author" goes by the moment of admission. The
   reviewer 2 signs an Accept at 5 and a Reject of the same translation at 6. The Reject is admitted at
   7, the older Accept arrives after it, at 8. S8 of ../../E0B.md accepts both. When the editor 5
   withdraws the Reject, the gate shows Reviewed by the Accept that its author has rejected since.
   The parameters are those of the witness of NV_sat_b. *)
From Stdlib Require Import List Arith Bool Lia String.
From Idris Require Import Types PolicyTypes W2Types InputSpec CodecSpec GateA NonVacuitySpec NonVacuityA
  E0bReview E0bGate E0bCodec CheckAuthority CheckForce CheckStatus CheckGate E0bReach CheckReach
  CheckSignature CheckWitness.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition H := sum_hash.
Definition rv := rv_w H.
Definition report (v : Verdict) (iss : Time) : Report :=
  let c := mkReportCore (rv_claim rv cc_w) (mkId 2) (mkId 50) (key H 2) v iss 90 (mkId 0) in
  mkReport (report_id scheme0 H 1 c) c (signature 2 (BodyR c)).
Definition a := report Accept 5.
Definition r := report Reject 6.
Definition off : Event := let c := mkEventCore (repid r) Withdraw (mkId 5) (key H 5) 9 (mkId 0) in
  mkEvent c (signature 5 (BodyE c)).
Definition entry (who : nat) := mkAuthEntry (mkId who) (key H who) (mkId 50) Any 0 90 None.
Definition pol := reissue (env_policy (env_i zero)) (mkId 0) [entry 2].
Definition reg (rows : list Row) := mkRegistry (mkId 0) [entry 5] rows.
Definition history := [RowR 7 r; RowR 8 a; RowE 9 off].

Lemma no_key_revoked rows k : ~ RevK pol (reg rows) k.
Proof. apply none_revoked. now intros b [<-|[<-|[]]]. Qed.
Lemma joins_r : Joins scheme0 H 1 rv pol (reg []) (RowR 7 r).
Proof.
  split; [now intros y []|]. split; [vm_compute; reflexivity|]. split; [now intros w' x []|].
  split; [reflexivity|]. split; [|intro E; discriminate E].
  exists (entry 2). split; [vm_compute; reflexivity|]. split; [split; apply Nat.leb_le; reflexivity|apply no_key_revoked].
Qed.
Lemma joins_a : Joins scheme0 H 1 rv pol (reg [RowR 7 r]) (RowR 8 a).
Proof.
  split; [intros y [<-|[]]; apply Nat.leb_le; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros w' x [E|[]]; injection E as _ <-; discriminate|]. split; [reflexivity|].
  split; [|intros _; split; apply Nat.leb_le; reflexivity].
  exists (entry 2). split; [vm_compute; reflexivity|]. split; [split; apply Nat.leb_le; reflexivity|apply no_key_revoked].
Qed.
Lemma joins_off : Joins scheme0 H 1 rv pol (reg [RowR 7 r; RowR 8 a]) (RowE 9 off).
Proof.
  split; [intros y [<-|[<-|[]]]; apply Nat.leb_le; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros w' x [E|[E|[]]]; discriminate E|]. exists 7, r. split; [now left|]. split; [reflexivity|].
  split; [|exact I]. exists [entry 5]. split; [now right|].
  exists (entry 5). split; [vm_compute; reflexivity|]. split; [split; apply Nat.leb_le; reflexivity|apply no_key_revoked].
Qed.
Theorem the_history_is_published : Published scheme0 H 1 rv pol (reg history).
Proof.
  apply (next_row _ _ _ _ _ (reg [RowR 7 r; RowR 8 a])); [|exact joins_off].
  apply (next_row _ _ _ _ _ (reg [RowR 7 r])); [|exact joins_a].
  apply (next_row _ _ _ _ _ (reg [])); [now apply no_rows|exact joins_r].
Qed.
Definition decision (rows : list Row) : option DecisionB :=
  at_b (gate_b P0 rv (mkEnv (env_m (env_i zero)) pol (env_h (env_i zero)) (env_o (env_i zero))
    (env_c (env_i zero)) 10) (Some (reg rows)) (unit_T one zero)) 1.
Theorem the_rejected_translation_is_reviewed :
  decision [RowR 7 r; RowR 8 a] = Some (DWb (By_review review_negative)) /\
  decision history = Some (DTb (with_status tr_w (Reviewed [(mkId 50, repid a)]) 90)) /\
  rc_reviewer (rep_core a) = rc_reviewer (rep_core r) /\ rc_claim (rep_core a) = rc_claim (rep_core r) /\
  rc_iss (rep_core a) < rc_iss (rep_core r).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. apply Nat.ltb_lt. reflexivity. Qed.
(* In the order of signing the same three rows leave the translation without a review. *)
Theorem in_the_order_of_signing :
  decision [RowR 7 a; RowR 8 r; RowE 9 off] = Some (DTb (with_status tr_w Unreviewed_b 100)).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions the_history_is_published.
Print Assumptions the_rejected_translation_is_reviewed.
Print Assumptions in_the_order_of_signing.
