(* Histories that S7 and S8 of ../../E0B.md publish and the decisions of gate_b on them, for the second
   review. The parameters are those of the witness of NV_sat_b: the translation of NV_a (i) into the
   language 2, the protocol 50, one entry in [0, 90) for everybody, the key of a person has their number.
   The numbers S-14 to S-19 are those of the findings of the review. *)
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
(* The reviewer 2 signs an Accept dated 5 and then a Reject dated 6. The Reject is admitted at 4, the
   Accept, refused at 3 for its date or simply late, at 7. The editor 5 withdraws the Reject. The gate
   shows Reviewed by the Accept that its author has left, though both dates tell the order. *)
Definition a := says 2 Accept 5.
Definition r := says 2 Reject 6.
Definition ahead := [RowR 4 r; RowR 7 a; RowE 8 (act 5 r Withdraw)].
Theorem the_abandoned_accept_opens :
  joins [entry 2] [entry 5] [] (RowR 3 a) = false /\ PublishedBy9 [entry 2] [entry 5] ahead /\
  decision [entry 2] [entry 5] [RowR 4 r; RowR 7 a] = held /\ decision [entry 2] [entry 5] ahead = reviewed_by a /\
  rc_reviewer (rep_core a) = rc_reviewer (rep_core r) /\ rc_iss (rep_core a) < rc_iss (rep_core r).
Proof.
  split; [vm_compute; reflexivity|]. split; [published|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. apply Nat.ltb_lt. reflexivity.
Qed.
(* S8 asks the tool to date the reports of one author in the order of signing. Under this duty the rule
   that compares the two dates themselves leaves no Accept in force that was signed before an objection
   of its author, for every policy and registry. The rule with the lesser of the date and the admission,
   Overrides of E0B.md, does. *)
Definition Ends_by_dates (w' : Time) (o : Report) (w : Time) (rp : Report) : Prop :=
  rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) /\
  (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o)).
Definition InOrder (before : Report -> Report -> Prop) : Prop := forall x y,
  rc_reviewer (rep_core x) = rc_reviewer (rep_core y) -> before x y -> rc_iss (rep_core x) <= rc_iss (rep_core y).
Definition AccOn_with (Ends : Time -> Report -> Time -> Report -> Prop) p pi g d l rp : Prop := exists w,
  Listed g d w rp /\ Accepts l rp /\ TrustR p pi g w rp l /\
  ~ (exists w' e, Named g w' e rp /\ KnownE p pi g e rp l) /\
  ~ (exists w' o, Objection p pi g d l w' o /\ Ends w' o w rp).
Example the_rule_of_the_text p pi g d l rp : AccOn_with Overrides p pi g d l rp = AccOn p pi g d l rp := eq_refl.
Definition NoAbandoned (Ends : Time -> Report -> Time -> Report -> Prop) : Prop :=
  forall before p pi g d l x w o, InOrder before -> AccOn_with Ends p pi g d l x ->
    Objection p pi g d l w o -> rc_reviewer (rep_core o) = rc_reviewer (rep_core x) -> ~ before x o.
Theorem dates_keep_the_order : NoAbandoned Ends_by_dates.
Proof.
  intros before p pi g d l x w o Or (wx & _ & _ & _ & _ & N) O Who B. apply N. exists w, o.
  split; [exact O|]. split; [exact Who|]. right. apply Or; [now symmetry|exact B].
Qed.
Theorem the_lesser_does_not : ~ NoAbandoned Overrides.
Proof.
  intro N. apply (N (fun x y => x = a /\ y = r) rv (pol [entry 2]) (reg [entry 5] ahead) (rv_claim rv cc_w) (cc_tlang cc_w) a 4 r).
  - intros x y _ [-> ->]. apply Nat.leb_le. reflexivity.
  - apply accs_ref. vm_compute. now left.
  - apply objectsb_ref; [now left|vm_compute; reflexivity].
  - reflexivity.
  - now split.
Qed.

(* ---------- S-15: a revision without the entry of a reviewer ---------- *)
(* What ACT promises of the authors of the rows. A device can check it row by row. *)
Definition RowsAct (p : ReviewParams) (pi : Policy) (g : Registry) : Prop := forall x, In x (reg_rows g) -> match x with
  | RowR _ rp => KnownR p pi rp (rc_tlang (rep_core rp))
  | RowE _ e => exists w0 q, In (RowR w0 q) (reg_rows g) /\ repid q = ec_target (ev_core e) /\
      KnownE p pi g e q (rc_tlang (rep_core q)) end.
(* The check would never stop a lawful revision: every pair that the issuer reaches keeps it. *)
Theorem later_rows_act s Hash n p pi g pi' g' : RowsAct p pi g -> Later s Hash n p pi g pi' g' -> RowsAct p pi' g'.
Proof.
  intros A L. induction L as [|pi1 g1 pi2 g2 _ IH St]; [exact A|]. clear A.
  destruct St as [pi1 g1 x [_ J]|pi1 g1 pi2 g2 _ _ R (A1 & A2 & Au & Sa & _) (E1 & E2 & Ed & Se & _)].
  - intros y I. cbn [with_row reg_rows] in I. apply in_app_or in I. destruct I as [I|[<-|[]]].
    + specialize (IH y I). destruct y as [w q|w e]; [exact IH|]. destruct IH as (w0 & q & I0 & K).
      exists w0, q. split; [apply in_or_app; now left|exact K].
    + destruct x as [w q|w e]; [exact (trustR_known _ _ _ _ _ _ (proj1 (proj2 J)))|].
      destruct J as (w0 & q & I0 & Q & T & _). exists w0, q. split; [apply in_or_app; now left|].
      split; [exact Q|exact (trustE_known _ _ _ _ _ _ _ T)].
  - intros y I. rewrite R in I. specialize (IH y I). destruct y as [w q|w e].
    + exact (knownR_grows p pi1 pi2 g1 A1 A2 Au Sa q _ IH).
    + destruct IH as (w0 & q & I0 & Q & K). exists w0, q. split; [now rewrite R|]. split; [exact Q|].
      exact (knownE_grows p pi1 pi2 g1 g2 A1 A2 E1 E2 Au Ed Sa Se e q _ K).
Qed.
Corollary published_rows_act s Hash n p pi g : Published s Hash n p pi g -> RowsAct p pi g.
Proof.
  intros (pi0 & g0 & _ & _ & R & L). refine (later_rows_act _ _ _ _ _ _ _ _ _ L). intros x I. rewrite R in I. destruct I.
Qed.
(* The reviewer 2 accepts at 2. Then the reviewer 1 gets an entry from 3 and rejects at 4. A device has only
   the first pair. The issuer releases the rows without the entry of 1. Fits and Continues hold, the device
   passes over the Reject and shows Reviewed. A device with the second pair refuses, as RowsAct would. *)
Theorem a_lost_entry_opens_on_a_device_behind : let b := says 2 Accept 2 in let o := says 1 Reject 4 in
  let E := [entry 5] in let L := [entry 2] in
  let L' := L ++ [mkAuthEntry (mkId 1) (key H 1) (mkId 50) Any 3 90 None] in
  Published scheme0 H 1 rv (pol L') (reg E [RowR 2 b; RowR 4 o]) /\ decision L' E [RowR 2 b; RowR 4 o] = held /\
  PublishedBy9 L E [RowR 2 b] /\ Fits scheme0 H 1 rv 9 (pol L) (reg E [RowR 2 b; RowR 4 o]) /\
  Continues (pol L) (reg E [RowR 2 b]) (pol L) (reg E [RowR 2 b; RowR 4 o]) /\
  decision L E [RowR 2 b; RowR 4 o] = reviewed_by b /\
  ~ Continues (pol L') (reg E [RowR 2 b; RowR 4 o]) (pol L) (reg E [RowR 2 b; RowR 4 o]) /\
  ~ RowsAct rv (pol L) (reg E [RowR 2 b; RowR 4 o]).
Proof.
  intros b o E L L'.
  assert (PublishedBy9 L E [RowR 2 b]) as P by published. split.
  { apply (published_row _ _ _ _ _ (reg E [RowR 2 b])); [|apply joinsb_ref; vm_compute; reflexivity].
    destruct P as [(pi0 & g0 & P0' & O0 & R0 & La) _]. exists pi0, g0. split; [exact P0'|]. split; [exact O0|].
    split; [exact R0|]. refine (one_more _ _ _ _ _ _ _ _ _ _ La (the_lists _ _ _ _ _ _ _ _ _ _ _ _ _)).
    - reflexivity.
    - apply (one_ownerb_ref (pol L') (reg E [RowR 2 b])). vm_compute. reflexivity.
    - reflexivity.
    - apply s7b_ref. vm_compute. reflexivity.
    - apply S7_stays. }
  split; [vm_compute; reflexivity|]. split; [exact P|]. split; [apply fitsb_ref; vm_compute; reflexivity|].
  split; [apply continuesb_ref; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intro C. apply continuesb_ref in C. vm_compute in C. discriminate C.
  - intro A. specialize (A (RowR 4 o) (or_intror (or_introl eq_refl))). destruct A as [_ (x & I & _)].
    vm_compute in I. exact I.
Qed.

(* ---------- S-16: a withdrawal that comes before its report ---------- *)
(* The reviewer 2 withdraws the same Accept at once. The withdrawal reaches the issuer first and is refused,
   the Accept comes later and opens the translation. *)
Theorem the_early_withdrawal_is_lost : let off := act 2 a Withdraw in
  joins [entry 2] [] [] (RowE 6 off) = false /\ PublishedBy9 [entry 2] [] [RowR 7 a] /\
  decision [entry 2] [] [RowR 7 a] = reviewed_by a /\ decision [entry 2] [] [RowR 7 a; RowE 7 off] <> reviewed_by a.
Proof. split; [vm_compute; reflexivity|]. split; [published|]. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.

(* ---------- S-18: an objection that names a wrong language ---------- *)
(* The translation is into the language 2, the objection names 9. The editor 5 has the language 2, the editor
   6 the language 9. The issuer refuses the first one, lets in the second one, and the gate passes it over. *)
Theorem only_an_editor_of_both_languages : let o := naming 9 1 Reject 3 in let L := [entry 1] in
  let E := [by_lang 5 (OneOf [mkId 2]); by_lang 6 (OneOf [mkId 9]); entry 7] in
  joins L E [RowR 4 o] (RowE 5 (act 5 o Withdraw)) = false /\
  PublishedBy9 L E [RowR 4 o; RowE 5 (act 6 o Withdraw)] /\
  decision L E [RowR 4 o; RowE 5 (act 6 o Withdraw)] = held /\
  PublishedBy9 L E [RowR 4 o; RowE 5 (act 7 o Withdraw)] /\
  decision L E [RowR 4 o; RowE 5 (act 7 o Withdraw)] = Some (DTb (with_status tr_w Unreviewed_b 100)).
Proof.
  split; [vm_compute; reflexivity|]. split; [published|]. split; [vm_compute; reflexivity|].
  split; [published|vm_compute; reflexivity].
Qed.
(* ---------- S-19: a replacement by an Accept that is not in force is accepted and answers nothing ---------- *)
Theorem a_dead_replacement_is_accepted : let b := says 2 Accept 2 in let o := says 1 Reject 4 in
  let rows := [RowR 2 b; RowE 3 (act 2 b Withdraw); RowR 4 o; RowE 5 (act 5 o (Supersede (repid b)))] in
  PublishedBy9 [entry 1; entry 2] [entry 5] rows /\ decision [entry 1; entry 2] [entry 5] rows = held.
Proof. split; [published|vm_compute; reflexivity]. Qed.
(* ---------- S-19: NV_b (2) without the third pair of keys, the author answers by the same key ---------- *)
Theorem the_author_answers_by_the_same_key : let b := says 2 Accept 1 in let o := says 1 Reject 1 in
  let x := act 1 o Withdraw in ec_key (ev_core x) = rc_key (rep_core o) /\
  PublishedBy9 [entry 1; entry 2] [] [RowR 1 o; RowR 1 b; RowE 1 x] /\
  decision [entry 1; entry 2] [] [RowR 1 o; RowR 1 b; RowE 1 x] = reviewed_by b.
Proof. split; [reflexivity|]. split; [published|vm_compute; reflexivity]. Qed.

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

Print Assumptions the_abandoned_accept_opens.
Print Assumptions dates_keep_the_order.
Print Assumptions the_lesser_does_not.
Print Assumptions later_rows_act.
Print Assumptions published_rows_act.
Print Assumptions a_lost_entry_opens_on_a_device_behind.
Print Assumptions the_early_withdrawal_is_lost.
Print Assumptions only_an_editor_of_both_languages.
Print Assumptions a_dead_replacement_is_accepted.
Print Assumptions the_author_answers_by_the_same_key.
Print Assumptions the_exit_is_there.
