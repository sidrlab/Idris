(* The histories of ../independent-2/Histories.v and a few new ones with the definitions of a4508c8: what S8
   of ../../E0B.md accepts, what a device takes and what gate_b decides, for the third review. The parameters are those of the witness of NV_sat_b: the translation of NV_a (i) into the
   language 2, the protocol 50, one entry in [0, 90) for everybody, the key of a person has their number.
   The numbers S-14 to S-19 are those of ../FINDINGS-2.md. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec CodecSpec GateA NonVacuitySpec NonVacuityA
  E0bReview E0bGate E0bCodec CheckAuthority CheckForce CheckStatus CheckGate E0bReach CheckRows CheckReach
  CheckSignature CheckWitness CheckRefusals CheckBack.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition H := sum_hash.
Definition rv := rv_w H.
Definition by_lang (who : nat) (tl : Pat Lang) := mkAuthEntry (mkId who) (key H who) (mkId 50) tl 0 90 None.
Definition entry (who : nat) := by_lang who Any.
Definition naming (lang who : nat) (v : Verdict) (iss : Time) : Report :=
  let c := mkReportCore (rv_claim rv cc_w) (mkId lang) (mkId who) (mkId 50) (key H who) v iss 90 (mkId 0) in
  mkReport (report_id scheme0 H 1 c) c (signature who (BodyR c)).
Definition says := naming 2.
Definition act (who : nat) (target : Report) (a : Action) : Event :=
  let c := mkEventCore (repid target) a (mkId who) (key H who) 8 (mkId 0) in mkEvent c (signature who (BodyE c)).
Definition pol (L : list AuthEntry) := reissue (env_policy (env_i zero)) (mkId 0) L.
Definition reg (E : list AuthEntry) (rows : list Row) := mkRegistry (mkId 0) E rows.
Definition joins (L E : list AuthEntry) (rows : list Row) (x : Row) := joinsb scheme0 H 1 rv (pol L) (reg E rows) x.
(* What gate_b decides on the translation at 9. *)
Definition decision (L E : list AuthEntry) (rows : list Row) : option DecisionB :=
  at_b (gate_b P0 rv (mkEnv (env_m (env_i zero)) (pol L) (env_h (env_i zero)) (env_o (env_i zero))
    (env_c (env_i zero)) 9) (Some (reg E rows)) (unit_T one zero)) 1.
Definition reviewed_by (a : Report) := Some (DTb (with_status tr_w (Reviewed [(mkId 50, repid a)]) 90)).
Definition held := Some (DWb (By_review review_negative)).

(* Every row joins the registry of the rows before it. *)
Fixpoint grows (L E : list AuthEntry) (done rows : list Row) : bool := match rows with
  | [] => true | x :: rows => joins L E done x && grows L E (done ++ [x]) rows end.
Definition PublishedBy9 L E rows := Published scheme0 H 1 rv (pol L) (reg E rows) /\ Fits scheme0 H 1 rv 9 (pol L) (reg E rows).
Lemma published L E rows : one_ownerb (L ++ E) = true -> grows L E [] rows = true ->
  forallb (fun x => row_w x <=? 9) rows = true -> PublishedBy9 L E rows.
Proof.
  intros O G B.
  assert (Published scheme0 H 1 rv (pol L) (reg E rows)) as P.
  { assert (forall rows done, Published scheme0 H 1 rv (pol L) (reg E done) -> grows L E done rows = true ->
      Published scheme0 H 1 rv (pol L) (reg E (done ++ rows))) as K.
    { clear. induction rows as [|x rows IH]; intros done P G; [now rewrite app_nil_r|].
      cbn [grows] in G. apply andb_true_iff in G. destruct G as [J G]. apply joinsb_ref in J.
      replace (done ++ x :: rows) with ((done ++ [x]) ++ rows) by (now rewrite <- app_assoc).
      apply IH; [exact (published_row _ _ _ _ _ _ _ P J)|exact G]. }
    apply (K rows []); [|exact G]. apply published_empty; [reflexivity| |reflexivity].
    apply (one_ownerb_ref (pol L) (reg E [])). exact O. }
  split; [exact P|]. apply published_is_received; [exact P|]. intros x I.
  rewrite forallb_forall in B. now apply Nat.leb_le, B.
Qed.
Ltac published := apply published; vm_compute; reflexivity.

(* ---------- S-14: the clock of the author is ahead ---------- *)
(* The reviewer 2 signs an Accept dated 5 and then a Reject dated 6. The Reject is admitted at 4. The Accept is
   refused at 7. Even in a registry that has it, which a device takes, the gate does not count it. A new Accept
   with a later date counts. *)
Definition a := says 2 Accept 5.
Definition r := says 2 Reject 6.
Definition ahead := [RowR 4 r; RowR 7 a; RowE 8 (act 5 r Withdraw)].
(* Not 7: the toy hash is a sum, Accept with 7 and Reject with 6 would have one address. *)
Definition again := [RowR 4 r; RowR 8 (says 2 Accept 8); RowE 8 (act 5 r Withdraw)].
Theorem the_abandoned_accept_is_not_counted :
  joins [entry 2] [entry 5] [RowR 4 r] (RowR 7 a) = false /\
  Fits scheme0 H 1 rv 9 (pol [entry 2]) (reg [entry 5] ahead) /\
  decision [entry 2] [entry 5] ahead = Some (DTb (with_status tr_w Unreviewed_b 100)) /\
  PublishedBy9 [entry 2] [entry 5] again /\ decision [entry 2] [entry 5] again = reviewed_by (says 2 Accept 8).
Proof.
  split; [vm_compute; reflexivity|]. split; [apply fitsb_ref; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [published|vm_compute; reflexivity].
Qed.
(* LAST in the words of signing: if the dates of one author grow in the order of signing, an Accept in force was
   signed after every negative report of its author on this translation. For every policy and registry. *)
Theorem the_last_word_counts s Hash n p now pi g d l x w o (before : Report -> Report -> Prop) :
  (forall y z, rc_reviewer (rep_core y) = rc_reviewer (rep_core z) -> before y z -> rc_iss (rep_core y) < rc_iss (rep_core z)) ->
  Fits s Hash n p now pi g -> AccOn p pi g d l x -> In (RowR w o) (reg_rows g) -> rc_claim (rep_core o) = d ->
  rc_verdict (rep_core o) <> Accept -> rc_reviewer (rep_core o) = rc_reviewer (rep_core x) -> ~ before x o.
Proof.
  intros Or F A I C V W B. pose proof (no_accept_after_an_objection s Hash n p now pi g d l x w o F A I C V W).
  specialize (Or x o (eq_sym W) B). lia.
Qed.
(* The premises of LAST hold together: the registry again has a Reject and an Accept in force of one author. *)
Theorem last_is_not_empty : AccOn rv (pol [entry 2]) (reg [entry 5] again) (rv_claim rv cc_w) (cc_tlang cc_w) (says 2 Accept 8) /\
  In (RowR 4 r) (reg_rows (reg [entry 5] again)) /\ rc_iss (rep_core r) < rc_iss (rep_core (says 2 Accept 8)).
Proof. split; [apply accs_ref; vm_compute; now left|]. split; [now left|apply Nat.ltb_lt; reflexivity]. Qed.

(* ---------- S-15: a revision without the entry of a reviewer ---------- *)
Theorem a_lost_entry_is_noticed : let b := says 2 Accept 2 in let o := says 1 Reject 4 in
  let E := [entry 5] in let L := [entry 2] in
  PublishedBy9 [entry 2; entry 1] E [RowR 2 b; RowR 4 o] /\
  Continues (pol L) (reg E [RowR 2 b]) (pol L) (reg E [RowR 2 b; RowR 4 o]) /\
  ~ Fits scheme0 H 1 rv 9 (pol L) (reg E [RowR 2 b; RowR 4 o]).
Proof.
  split; [published|]. split; [apply continuesb_ref; vm_compute; reflexivity|].
  intro F. apply fitsb_ref in F. vm_compute in F. discriminate F.
Qed.

(* ---------- S-16: the withdrawal that came before its report is checked right after it ---------- *)
Theorem the_early_withdrawal_waits : let off := act 2 a Withdraw in
  joins [entry 2] [] [] (RowE 6 off) = false /\ PublishedBy9 [entry 2] [] [RowR 7 a; RowE 7 off] /\
  decision [entry 2] [] [RowR 7 a; RowE 7 off] = Some (DTb (with_status tr_w Unreviewed_b 100)).
Proof. split; [vm_compute; reflexivity|]. split; [published|vm_compute; reflexivity]. Qed.

(* ---------- S-18: a report by another protocol, language and key ---------- *)
(* The reviewer 2 accepts by the protocol 50 at 2. Their second entry is for the protocol 51, the language 9 and
   another key. The Reject by it ends the Accept, though it is no objection to the translation, and it does
   not touch the Accept of the reviewer 1. *)
Definition second := mkAuthEntry (mkId 2) (key H 12) (mkId 51) (OneOf [mkId 9]) 0 90 None.
Definition by_second : Report :=
  let c := mkReportCore (rv_claim rv cc_w) (mkId 9) (mkId 2) (mkId 51) (key H 12) Reject 3 90 (mkId 0) in
  mkReport (report_id scheme0 H 1 c) c (signature 12 (BodyR c)).
Theorem an_author_leaves_by_any_entry : let L := [entry 1; entry 2; second] in
  let rows := [RowR 2 (says 2 Accept 2); RowR 3 by_second] in
  PublishedBy9 L [] rows /\ decision L [] rows = Some (DTb (with_status tr_w Unreviewed_b 100)) /\
  negs rv (pol L) (reg [] rows) (rv_claim rv cc_w) (cc_tlang cc_w) = [] /\
  decision L [] (rows ++ [RowR 4 (says 1 Accept 4)]) = reviewed_by (says 1 Accept 4).
Proof. split; [published|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
Theorem only_an_editor_of_both_languages : let o := naming 9 1 Reject 3 in let L := [entry 1] in
  let E := [by_lang 5 (OneOf [mkId 2]); by_lang 6 (OneOf [mkId 9]); entry 7] in
  joins L E [RowR 4 o] (RowE 5 (act 5 o Withdraw)) = false /\
  PublishedBy9 L E [RowR 4 o; RowE 5 (act 6 o Withdraw)] /\
  decision L E [RowR 4 o; RowE 5 (act 6 o Withdraw)] = held /\
  decision L E [RowR 4 o; RowE 5 (act 7 o Withdraw)] = Some (DTb (with_status tr_w Unreviewed_b 100)).
Proof. split; [vm_compute; reflexivity|]. split; [published|]. split; vm_compute; reflexivity. Qed.

(* ---------- S-19: the author answers by the same key, a premise of NV_b (2) now allows it ---------- *)
Theorem the_author_answers_by_the_same_key : let b := says 2 Accept 1 in let o := says 1 Reject 1 in
  let x := act 1 o Withdraw in ec_key (ev_core x) = rc_key (rep_core o) /\
  ec_actor (ev_core x) = rc_reviewer (rep_core o) /\
  PublishedBy9 [entry 1; entry 2] [] [RowR 1 o; RowR 1 b; RowE 1 x] /\
  decision [entry 1; entry 2] [] [RowR 1 o; RowR 1 b; RowE 1 x] = reviewed_by b.
Proof. split; [reflexivity|]. split; [reflexivity|]. split; [published|vm_compute; reflexivity]. Qed.

(* ---------- The premises of ACT, RECV, CHAIN and EXIT hold together ---------- *)
(* A device has the published pair in which only the Reject stands. By EXIT the issuer reaches from it a pair
   with Reviewed at 9: the new editor 7 and the new reviewer 8 sign at 5. By RECV the device takes it and
   it continues the first one. Every signature is good here, EXIT is stated for all the parameters. *)
Definition good : ReviewParams := mkReviewParams (rv_claim rv) (fun _ _ _ => true).
Theorem the_exit_is_there : let pi := pol [entry 2] in let g := reg [entry 5] [RowR 4 r] in
  Published scheme0 H 1 good pi g /\ Status good pi (Some g) cc_w 9 (Withheld review_negative) /\
  exists pi' g' V, Later scheme0 H 1 good pi g pi' g' /\ Fits scheme0 H 1 good 9 pi' g' /\ Continues pi g pi' g' /\
    ~ Continues pi' g' pi g /\ Status good pi' (Some g') cc_w 9 (Admitted_as (Reviewed V)).
Proof.
  intros pi g.
  assert (Published scheme0 H 1 good pi g) as P.
  { apply (published_row _ _ _ _ _ (reg [entry 5] [])); [|apply joinsb_ref; vm_compute; reflexivity].
    apply published_empty; [reflexivity| |reflexivity].
    apply (one_ownerb_ref (pol [entry 2]) (reg [entry 5] [])). vm_compute. reflexivity. }
  split; [exact P|]. split; [apply status_ref; vm_compute; reflexivity|].
  assert (forall x, In x (reg_rows g) -> x = RowR 4 r) as Only by (now intros x [<-|[]]).
  assert (By 4 g) as B0 by (intros x I; rewrite (Only x I); apply Nat.leb_le; reflexivity).
  set (new := CheckBack.a scheme0 H 1 good cc_w (mkId 8) (key H 8) (mkId 50) (mkId 0) 5 60 []).
  assert ((forall w x, In (RowR w x) (reg_rows g) -> repid x <> repid new) /\
    forall w x, In (RowE w x) (reg_rows g) -> ec_target (ev_core x) <> repid new) as Addr.
  { split; intros w x I; apply Only in I; [injection I as _ ->; vm_compute; discriminate|discriminate I]. }
  destruct (the_translation_is_reviewed_again scheme0 H 1 good pi g cc_w 9 (mkId 1) (mkId 7) (mkId 8)
    (key H 7) (key H 8) (mkId 50) (mkId 0) 5 60 (fun _ => []) []) as [La (V & St & _)]; try exact Addr;
    try reflexivity; try (apply Nat.ltb_lt; reflexivity).
  - intros x I. rewrite (Only x I). apply Nat.ltb_lt. reflexivity.
  - apply (one_ownerb_ref pi g). vm_compute. reflexivity.
  - vm_compute. discriminate.
  - intros b [<-|[<-|[]]]; split; vm_compute; discriminate.
  - intros x I. rewrite (Only x I). split; vm_compute; discriminate.
  - intros w x I. apply Only in I. injection I as _ ->. vm_compute. discriminate.
  - match type of La with Later _ _ _ _ _ _ ?q ?h => set (pi1 := q) in *; set (g1 := h) in * end.
    assert (By 9 g1) as B.
    { intros x I. apply rows_of in I; [|exact Addr].
      destruct I as [I|[(i & _ & ->)| ->]]; [rewrite (Only x I)| |]; apply Nat.leb_le; reflexivity. }
    destruct (later_pair_is_received scheme0 H 1 good 4 9 pi g pi1 g1
      (published_is_received _ _ _ _ _ _ _ P B0) La B) as [F C].
    exists pi1, g1, V. split; [exact La|]. split; [exact F|]. split; [exact C|]. split; [|exact St].
    intro C'. destruct (no_way_back _ _ _ _ C C') as (R & _).
    apply (f_equal (@length Row)) in R. revert R. vm_compute. discriminate.
Qed.

Print Assumptions the_abandoned_accept_is_not_counted.
Print Assumptions the_last_word_counts.
Print Assumptions last_is_not_empty.
Print Assumptions a_lost_entry_is_noticed.
Print Assumptions the_early_withdrawal_waits.
Print Assumptions an_author_leaves_by_any_entry.
Print Assumptions only_an_editor_of_both_languages.
Print Assumptions the_author_answers_by_the_same_key.
Print Assumptions the_exit_is_there.
