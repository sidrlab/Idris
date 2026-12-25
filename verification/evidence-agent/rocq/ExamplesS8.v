(* W9. S8 on concrete rows and pairs: the tables of the admission of a row and of the reception of a revision
   in research/evidence-agent/e0b-review/README.md. Every refused row or pair differs from an accepted one in
   one condition. TablesW9 prints the tables, the scenario compares them with README.md. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes CodecSpec NonVacuityA ReviewSpec CodecSpecB RegistryAlg
  NonVacuityB.
Import ListNotations.

(* The people of the cases: reviewers A, B, C are 1, 2, 3, two_editors E, F are 5, 6, the key of the person
   k is 10 + k. One byte 1 is the signature of any body. The claim of the translation is 58. *)
Definition rv_s : ReviewParams := mkReviewParams (fun _ => mkId 58)
  (fun _ _ x => match x with [b] => byte_nat b =? 1 | _ => false end).
Definition one_byte : Bytes := [byte 1].
Definition ent (who pr : nat) (tl : Pat Lang) (f u : Time) (r : option Time) : AuthEntry :=
  mkAuthEntry (mkId who) (mkId (10 + who)) (mkId pr) tl f u r.
Definition full (who : nat) : AuthEntry := ent who 50 Any 0 100 None.
Definition rep (cl lg who pr : nat) (v : Verdict) (i x : Time) : Report :=
  let c := mkReportCore (mkId cl) (mkId lg) (mkId who) (mkId pr) (mkId (10 + who)) v i x (mkId 0) in
  mkReport (report_id scheme0 sum_hash 1 c) c one_byte.
Definition act (who : nat) (target : Report) (a : Action) : Event :=
  mkEvent (mkEventCore (repid target) a (mkId who) (mkId (10 + who)) 1 (mkId 0)) one_byte.
Definition pol (id : nat) (L : list AuthEntry) := mkPolicy (mkId id) 0 99 [] [] [] [] [] L.
Definition reg (id : nat) (L : list AuthEntry) (rows : list RegRow) := mkRegistry (mkId id) L rows.
Definition rej_1 := rep 58 2 1 50 Reject 2 40.   Definition acc_2 := rep 58 2 2 50 Accept 2 40.
Definition acc_short := rep 58 2 3 50 Accept 1 5.   Definition acc_other := rep 59 2 3 50 Accept 1 40.
Definition two_editors := [full 5; ent 6 50 (OneOf [mkId 7]) 0 100 None].
Definition two_reviewers := [full 1; full 2].
Definition stands := [RowR 3 rej_1; RowR 3 acc_2; RowR 4 acc_short; RowR 4 acc_other].
(* Does the row join the registry with the rows above, the reviewers A, B and C given? *)
Definition joins_by (L : list AuthEntry) (x : RegRow) : bool :=
  joinsb scheme0 sum_hash 1 rv_s (pol 1 L) (reg 1 two_editors stands) x.
Definition joins := joins_by [full 1; full 2; full 3].
Definition acc_3 := rep 58 2 3 50 Accept 5 40.
(* A has a second entry, by the protocol 51 and for the language 7, and rejects by it. *)
Definition by_51 : Report :=
  let c := mkReportCore (mkId 58) (mkId 7) (mkId 1) (mkId 51) (mkId 21) Reject 4 40 (mkId 0) in
  mkReport (report_id scheme0 sum_hash 1 c) c one_byte.
Definition unsign (r : Report) := mkReport (repid r) (rep_core r) [].
Definition readdressed (r : Report) := mkReport (mkId (S (id_nat (repid r)))) (rep_core r) (rep_sig r).
Definition admission : list (nat * bool) := [
  (1, joins (RowR 5 acc_3));
  (2, joins (RowR 3 (rep 58 2 3 50 Accept 3 40)));
  (3, joins (RowR 5 acc_2));
  (4, joins (RowR 5 (readdressed acc_3)));
  (5, joins (RowR 5 (unsign acc_3)));
  (6, joins (RowR 5 (rep 58 2 4 50 Accept 5 40)));
  (7, joins_by [full 1; full 2; ent 3 50 Any 0 5 None] (RowR 5 acc_3));
  (8, joins_by [full 1; full 2; ent 3 50 Any 0 100 (Some 9)] (RowR 5 acc_3));
  (9, joins_by [full 1; full 2; full 3; ent 3 50 Any 0 60 None] (RowR 5 acc_3));
  (10, joins_by [full 1; full 2; ent 3 50 (OneOf [mkId 7]) 0 100 None] (RowR 5 acc_3));
  (11, joins (RowR 5 (rep 58 2 3 50 Accept 6 40)));
  (12, joins (RowR 5 (rep 58 2 3 50 Accept 2 5)));
  (13, joins (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (14, joins (RowR 5 (rep 58 2 1 50 Accept 2 40)));
  (15, joinsb scheme0 sum_hash 1 rv_s (pol 1 [full 1]) (reg 1 [] [RowR 5 rej_1])
         (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (16, joinsb scheme0 sum_hash 1 rv_s (pol 1 [full 1]) (reg 1 [] [RowR 5 (rep 58 2 1 50 Reject 60 90)])
         (RowR 6 (rep 58 2 1 50 Accept 6 40)));
  (17, joinsb scheme0 sum_hash 1 rv_s (pol 1 [full 1;
         mkAuthEntry (mkId 1) (mkId 21) (mkId 51) (OneOf [mkId 7]) 0 100 None])
         (reg 1 [] [RowR 4 by_51]) (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (18, joins (RowR 5 (rep 58 2 3 50 Reject 60 90)));
  (19, joins (RowE 5 (act 5 rej_1 Withdraw)));
  (20, joins (RowE 5 (act 1 rej_1 Withdraw)));
  (21, joins (RowE 5 (mkEvent (ev_core (act 5 rej_1 Withdraw)) [])));
  (22, joinsb scheme0 sum_hash 1 rv_s (pol 1 two_reviewers)
         (reg 1 two_editors (stands ++ [RowE 5 (act 5 rej_1 Withdraw)]))
         (RowE 6 (act 5 rej_1 Withdraw)));
  (23, joins (RowE 5 (act 5 acc_3 Withdraw)));
  (24, joins (RowE 5 (act 2 rej_1 Withdraw)));
  (25, joins (RowE 5 (act 6 rej_1 Withdraw)));
  (26, joins (RowE 5 (act 5 rej_1 (Supersede (repid acc_2)))));
  (27, joins (RowE 5 (act 5 rej_1 (Supersede (repid rej_1)))));
  (28, joins (RowE 5 (act 5 rej_1 (Supersede (repid acc_3)))));
  (29, joins (RowE 5 (act 5 rej_1 (Supersede (repid acc_other)))));
  (30, joins (RowE 5 (act 5 rej_1 (Supersede (repid acc_short)))));
  (31, joins (RowE 5 (act 5 acc_2 (Supersede (repid rej_1)))))
].
(* The device has a pair with the reviewers A, B, C, the editor E and two rows and is offered another pair
   at the time 9. C has no row there. *)
Definition two := [RowR 3 rej_1; RowR 4 acc_2].
Definition three_reviewers := two_reviewers ++ [full 3].
Definition takes (L E : list AuthEntry) (rows : list RegRow) : bool :=
  fitsb scheme0 sum_hash 1 rv_s 9 (pol 2 L) (reg 2 E rows) &&
  continuesb (pol 1 three_reviewers) (reg 1 [full 5] two) (pol 2 L) (reg 2 E rows).
Definition adds (rows : list RegRow) : bool := takes three_reviewers [full 5] (two ++ rows).
Definition with_C (c : AuthEntry) : bool := takes (two_reviewers ++ [c]) [full 5] two.
Definition replaces (r : Report) := RowE 9 (act 5 rej_1 (Supersede (repid r))).
Definition soon_3 := rep 58 2 3 50 Accept 5 8.
Definition reception : list (nat * bool) := [
  (1, adds []);
  (2, adds [RowE 9 (act 5 rej_1 Withdraw)]);
  (3, fitsb scheme0 sum_hash 1 rv_s 9 (pol 2 three_reviewers) (reg 1 [full 5] two));
  (4, adds [RowR 9 (readdressed acc_3)]);
  (5, adds [RowR 9 (unsign acc_3)]);
  (6, adds [RowR 9 (rep 58 2 4 50 Reject 5 40)]);
  (7, adds [RowR 9 (rep 58 2 3 50 Accept 10 40)]);
  (8, adds [RowR 9 (rep 58 2 3 50 Accept 5 9)]);
  (9, adds [RowE 9 (mkEvent (ev_core (act 5 rej_1 Withdraw)) [])]);
  (10, adds [RowE 9 (act 5 acc_3 Withdraw)]);
  (11, adds [RowE 9 (act 2 rej_1 Withdraw)]);
  (12, adds [replaces acc_2]);
  (13, adds [replaces rej_1]);
  (14, adds [replaces acc_3]);
  (15, adds [RowR 5 acc_other; replaces acc_other]);
  (16, adds [RowR 5 soon_3; replaces soon_3]);
  (17, adds [RowR 9 acc_2]);
  (18, adds [RowE 9 (act 5 rej_1 Withdraw); RowR 8 acc_3]);
  (19, adds [RowR 10 acc_3]);
  (20, takes (three_reviewers ++ [mkAuthEntry (mkId 4) (mkId 12) (mkId 51) Any 9 90 None]) [full 5] two);
  (21, takes three_reviewers [full 5] [RowR 4 acc_2]);
  (22, takes three_reviewers [full 5] [RowR 3 rej_1; RowR 4 (rep 58 2 3 50 Accept 4 40)]);
  (23, fitsb scheme0 sum_hash 1 rv_s 9 (pol 2 three_reviewers) (reg 2 [full 5] two) &&
       continuesb (pol 1 three_reviewers) (reg 1 [full 5] (two ++ [RowR 9 acc_3]))
         (pol 2 three_reviewers) (reg 2 [full 5] two));
  (24, takes two_reviewers [full 5] two);
  (25, with_C (ent 3 50 Any 0 5 None));
  (26, with_C (ent 3 50 Any 0 4 None));
  (27, with_C (ent 3 50 Any 0 101 None));
  (28, with_C (ent 3 50 Any 0 100 (Some 0)));
  (29, fitsb scheme0 sum_hash 1 rv_s 9 (pol 2 three_reviewers) (reg 2 [full 5] two) &&
       continuesb (pol 1 (two_reviewers ++ [ent 3 50 Any 0 100 (Some 0)])) (reg 1 [full 5] two)
         (pol 2 three_reviewers) (reg 2 [full 5] two));
  (30, with_C (ent 3 50 (OneOf [mkId 2]) 0 100 None));
  (31, with_C (ent 3 50 Any 1 100 None));
  (32, with_C (ent 3 51 Any 0 100 None));
  (33, takes (three_reviewers ++ [ent 4 50 Any 5 100 None]) [full 5] two);
  (34, takes (three_reviewers ++ [ent 4 50 Any 4 100 None]) [full 5] two);
  (35, takes (three_reviewers ++ [ent 3 50 Any 5 100 None]) [full 5] two);
  (36, takes three_reviewers [ent 5 50 Any 0 100 (Some 0)] two);
  (37, takes three_reviewers [] two)
].
