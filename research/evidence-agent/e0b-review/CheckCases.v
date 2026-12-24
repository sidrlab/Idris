(* Step B.1. The cases of README.md on the synthetic data of ExamplesA.v. *)
From Stdlib Require Import List Arith Bool String.
From Idris Require Import Types PolicyTypes W2Types ExamplesA E0bReview CheckForce.
Import ListNotations.

Definition cc0 : CC := canonT (quote0 verified0 28) record0 translated.
(* gate_a releases this translation, and its claim is read from the released unit. *)
Example cc0_is_released : let tr := trans0 test_provider 14 in
  with_t p0 current [old_policy] [record0] body = result (DQ (quote0 verified0 28)) (DT tr) /\
  cc0 = mkCC (tr_rev tr) (tr_aoff tr) (tr_len tr) (q_txt (quote0 verified0 28)) (tr_tlang tr)
    (tr_segs tr) (tr_prov tr) (tr_mver tr) (tr_gl tr).
Proof. split; [exact assembled_exact_output|reflexivity]. Qed.
(* A toy hash and signature: one byte 1 is the signature of any body by any key. *)
Definition rv0 : ReviewParams := mkReviewParams (fun cc => mkId (100 + cc_aoff cc))
  (fun _ _ s => match s with [x] => byte_nat x =? 1 | _ => false end).
Definition d0 : Digest := rv_claim rv0 cc0.
Definition l0 : Lang := cc_tlang cc0.
Definition other : Digest := mkId 1.

(* Reviewers A, B, C have the numbers 1, 2, 3, editors E, F the numbers 5, 6. *)
Definition grant (who key : nat) : AuthEntry :=
  mkAuthEntry (mkId who) (mkId key) (mkId 50) Any 0 100 None.
Definition until (t : Time) (a : AuthEntry) := mkAuthEntry (auth_reviewer a) (auth_key a)
  (auth_proto a) (auth_tl a) (auth_from a) t (auth_revoked a).
Definition revoked (a : AuthEntry) := mkAuthEntry (auth_reviewer a) (auth_key a)
  (auth_proto a) (auth_tl a) (auth_from a) (auth_until a) (Some 9).
Definition scope (proto : nat) (tl : Pat Lang) (a : AuthEntry) := mkAuthEntry (auth_reviewer a)
  (auth_key a) (mkId proto) tl (auth_from a) (auth_until a) (auth_revoked a).
Definition A := grant 1 11. Definition B := grant 2 12. Definition C := grant 3 13.
Definition E := grant 5 15. Definition F := grant 6 16.

(* The report number id by the entry a, admitted at w. *)
Definition says (w id : nat) (a : AuthEntry) (v : Verdict) : Row :=
  RowR w (mkReport (mkId id) (mkReportCore d0 (auth_reviewer a) (auth_proto a) (auth_key a)
    v 1 40 (mkId 0)) [byte1]).
Definition about_other (x : Row) : Row := match x with
  | RowR w (mkReport i c s) => RowR w (mkReport i (mkReportCore other (rc_reviewer c)
      (rc_proto c) (rc_key c) (rc_verdict c) (rc_iss c) (rc_exp c) (rc_why c)) s)
  | _ => x end.
Definition unsigned (x : Row) : Row := match x with
  | RowR w (mkReport i c _) => RowR w (mkReport i c []) | RowE w (mkEvent c _) => RowE w (mkEvent c [])
  end.
Definition event (w : nat) (a : AuthEntry) (target : nat) (act : Action) : Row :=
  RowE w (mkEvent (mkEventCore (mkId target) act (auth_reviewer a) (auth_key a) 1 (mkId 0)) [byte1]).
Definition withdraw w a t := event w a t Withdraw.
Definition supersede w a t n := event w a t (Supersede (mkId n)).

(* The numbers of the Accepts and of the objections in force. *)
Definition in_force (reviewers editors : list AuthEntry) (rows : list Row) : list nat * list nat :=
  let pi := mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [] [] reviewers in
  let g := mkRegistry (mkId 2) editors rows in
  (map (fun r => id_nat (repid r)) (accs rv0 pi g d0 l0),
   map (fun r => id_nat (repid r)) (negs rv0 pi g d0 l0)).
Definition ABC := [A; B; C]. Definition EF := [E; F].
(* Reports: 1 of A, 2 of B, 3 of C. *)
Definition rejA := says 2 1 A Reject. Definition accB := says 2 2 B Accept.
Definition conC := says 2 3 C Contested.
Definition A' := grant 1 21.   (* the next key of A *)

Definition cases : list (nat * (list nat * list nat)) := [
  (1, in_force [until 5 A; B; C; A'] EF [rejA]);
  (2, in_force [until 5 A; B; C; A'] EF [rejA; withdraw 6 A' 1]);
  (3, in_force [revoked A; B; C] EF [rejA]);
  (4, in_force [A; revoked B; C] EF [accB]);
  (5, in_force ABC [revoked E; F] [rejA; withdraw 5 E 1]);
  (6, in_force ABC [revoked E; F] [accB; withdraw 5 E 2]);
  (7, in_force (ABC ++ [revoked (scope 51 Any E)]) EF [rejA; withdraw 5 E 1]);
  (8, in_force ABC EF [rejA; conC; withdraw 5 E 1]);
  (9, in_force ABC EF [rejA; says 3 4 A Reject; withdraw 5 E 1]);
  (10, in_force ABC EF [rejA; conC; supersede 5 E 1 3; withdraw 5 F 3]);
  (11, in_force ABC EF [rejA; conC; supersede 5 E 1 3; supersede 5 F 3 1]);
  (12, in_force ABC EF [rejA; accB; supersede 5 E 1 2]);
  (13, in_force ABC EF [rejA; accB; supersede 5 E 1 2; withdraw 6 B 2]);
  (14, in_force [A; revoked B; C] EF [rejA; accB; supersede 5 E 1 2]);
  (15, in_force ABC EF [rejA; accB; supersede 5 E 1 2; supersede 5 F 2 1]);
  (16, in_force ABC EF [rejA; about_other accB; supersede 5 E 1 2]);
  (17, in_force ABC EF [rejA; accB; withdraw 5 B 1]);
  (18, in_force ABC [scope 51 Any E; F] [rejA; withdraw 5 E 1]);
  (19, in_force ABC [scope 50 (OneOf [mkId 7]) E; F] [rejA; withdraw 5 E 1]);
  (20, in_force [scope 50 (OneOf [mkId 7]) A; B; C] EF [rejA]);
  (21, in_force ABC [E; until 60 E; F] [rejA; accB; withdraw 5 E 1; withdraw 5 E 2]);
  (22, in_force [A; until 5 B; C] EF [says 8 2 B Accept]);
  (23, in_force ABC EF [unsigned rejA; accB; unsigned (withdraw 5 E 2)])
].
Compute cases.
