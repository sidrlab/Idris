(* The cases of README.md on the synthetic data of ExamplesA.v. *)
From Stdlib Require Import List Arith Bool String.
From Idris Require Import Types PolicyTypes W2Types ViewSpec ExamplesA E0bReview E0bGate CheckForce
  CheckStatus CheckGate.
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
Definition window (f u : Time) (a : AuthEntry) := mkAuthEntry (auth_reviewer a) (auth_key a)
  (auth_proto a) (auth_tl a) f u (auth_revoked a).
Definition until := window 0.
Definition revoked_at (t : Time) (a : AuthEntry) := mkAuthEntry (auth_reviewer a) (auth_key a)
  (auth_proto a) (auth_tl a) (auth_from a) (auth_until a) (Some t).
Definition revoked := revoked_at 9.
Definition scope (proto : nat) (tl : Pat Lang) (a : AuthEntry) := mkAuthEntry (auth_reviewer a)
  (auth_key a) (mkId proto) tl (auth_from a) (auth_until a) (auth_revoked a).
Definition A := grant 1 11. Definition B := grant 2 12. Definition C := grant 3 13.
Definition E := grant 5 15. Definition F := grant 6 16.

(* The report number id by the entry a, admitted at w, dated i, with the end x. *)
Definition dated (i x w id : nat) (a : AuthEntry) (v : Verdict) : Row :=
  RowR w (mkReport (mkId id) (mkReportCore d0 l0 (auth_reviewer a) (auth_proto a) (auth_key a)
    v i x (mkId 0)) [byte1]).
Definition says := dated 1 40.
Definition about_other (x : Row) : Row := match x with
  | RowR w (mkReport i c s) => RowR w (mkReport i (mkReportCore other (rc_tlang c) (rc_reviewer c)
      (rc_proto c) (rc_key c) (rc_verdict c) (rc_iss c) (rc_exp c) (rc_why c)) s)
  | _ => x end.
(* The same report with another language in it. *)
Definition naming (lang : nat) (x : Row) : Row := match x with
  | RowR w (mkReport i c s) => RowR w (mkReport i (mkReportCore (rc_claim c) (mkId lang) (rc_reviewer c)
      (rc_proto c) (rc_key c) (rc_verdict c) (rc_iss c) (rc_exp c) (rc_why c)) s)
  | _ => x end.
Definition unsigned (x : Row) : Row := match x with
  | RowR w (mkReport i c _) => RowR w (mkReport i c []) | RowE w (mkEvent c _) => RowE w (mkEvent c [])
  end.
Definition event (w : nat) (a : AuthEntry) (target : nat) (act : Action) : Row :=
  RowE w (mkEvent (mkEventCore (mkId target) act (auth_reviewer a) (auth_key a) 1 (mkId 0)) [byte1]).
Definition withdraw w a t := event w a t Withdraw.
Definition supersede w a t n := event w a t (Supersede (mkId n)).

Definition policy (reviewers : list AuthEntry) :=
  mkPolicy (mkId 2) 8 30 [cite; trans; display] [] [] [] [] reviewers.
(* The numbers of the Accepts and of the objections in force. *)
Definition in_force (reviewers editors : list AuthEntry) (rows : list Row) : list nat * list nat :=
  let g := mkRegistry (mkId 2) editors rows in
  (map (fun r => id_nat (repid r)) (accs rv0 (policy reviewers) g d0 l0),
   map (fun r => id_nat (repid r)) (negs rv0 (policy reviewers) g d0 l0)).
Definition ABC := [A; B; C]. Definition EF := [E; F].
(* Reports: 1 and 5 of A, 2 and 7 of B, 3 and 6 of C, 8 of B by the protocol 51. *)
Definition rejA := says 2 1 A Reject. Definition accB := says 2 2 B Accept.
Definition conC := says 2 3 C Contested. Definition accA := says 2 5 A Accept.
Definition rejA3 := says 3 1 A Reject. Definition accA3 := dated 3 40 3 5 A Accept.
Definition accC := dated 1 60 2 6 C Accept. Definition again := dated 1 60 30 7 B Accept.
Definition A' := grant 1 21.   (* the next key of A *)
Definition four (f : nat -> nat -> list Row) : list Row := f 11 4 ++ f 12 5 ++ f 13 7 ++ f 14 8.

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
  (23, in_force ABC EF [unsigned rejA; accB; unsigned (withdraw 5 E 2)]);
  (24, in_force ABC EF [accA; rejA3]);
  (25, in_force ABC EF [accA; rejA3; withdraw 5 E 1]);
  (26, in_force ABC EF [rejA; accA3; withdraw 5 E 1]);
  (27, in_force ABC EF [rejA; accA3; supersede 5 A 1 5]);
  (28, in_force ABC EF [accA; rejA3; supersede 5 E 1 5]);
  (29, in_force ABC EF [conC; accA; supersede 3 E 3 5; says 4 1 A Reject; withdraw 5 F 1]);
  (30, in_force (scope 51 Any A :: ABC) [E; scope 51 Any E] [accA; says 3 9 (scope 51 Any A) Reject;
    withdraw 5 E 9]);
  (31, in_force ABC [window 5 8 E; F] (four (fun n w => [says 2 n A Reject; withdraw w E n])));
  (32, in_force ABC EF [dated 6 40 7 1 A Reject; dated 5 40 8 5 A Accept; withdraw 9 E 1]);
  (33, in_force ABC EF [dated 6 40 7 1 A Reject; dated 7 40 8 5 A Accept; withdraw 9 E 1]);
  (34, in_force ABC EF [dated 90 99 2 1 A Reject; accA3; withdraw 9 E 1]);
  (35, in_force ABC EF [naming 7 accB]);
  (36, in_force ABC EF [naming 7 rejA]);
  (37, in_force [scope 50 (OneOf [mkId 7]) A; B; C] EF [naming 7 rejA]);
  (38, in_force ABC EF [dated 6 40 4 1 A Reject; dated 5 40 7 5 A Accept; withdraw 9 E 1]);
  (39, in_force (scope 51 (OneOf [mkId 7]) A' :: ABC) EF [accA; naming 7 (dated 3 40 3 9 (scope 51 Any A') Reject)]);
  (40, in_force ABC EF [accA; unsigned rejA3]);
  (41, in_force ABC EF [accA; says 3 1 (grant 1 12) Reject])
].
Compute cases.

(* The status at the given ticks: the numbers of the reports in V. *)
Inductive Shown := unavailable | negative | unreviewed | reviewed (numbers : list nat).
Definition shown (s : Outcome) : Shown := match s with
  | Withheld review_unavailable => unavailable | Withheld review_negative => negative
  | Admitted_as Unreviewed_b => unreviewed
  | Admitted_as (Reviewed V) => reviewed (map (fun x => id_nat (snd x)) V) end.
Definition with_registry (rv : option Registry) (reviewers : list AuthEntry) (ts : list Time) :=
  map (fun t => (t, shown (st_b rv0 (policy reviewers) rv cc0 t))) ts.
Definition at_ticks (ts : list Time) (reviewers editors : list AuthEntry) (rows : list Row) :=
  with_registry (Some (mkRegistry (mkId 2) editors rows)) reviewers ts.

Definition ticks : list (nat * list (Time * Shown)) := [
  (1, at_ticks [39; 40] ABC EF [accB]);
  (2, at_ticks [39; 40; 60] ABC EF [accB; accC]);
  (3, at_ticks [39; 40; 60] ABC EF [accB; again]);
  (4, at_ticks [39; 40] (scope 51 Any B :: ABC) EF [says 2 8 (scope 51 Any B) Accept; accB]);
  (5, at_ticks [39; 40] ABC EF [rejA]);
  (6, at_ticks [39; 40] ABC EF [rejA; accB]);
  (7, at_ticks [39; 40] ABC EF [rejA; accB; withdraw 5 E 1]);
  (8, at_ticks [39; 40] ABC EF [rejA; accB; supersede 5 E 1 2]);
  (9, at_ticks [39; 40; 60] ABC EF [rejA; accB; supersede 5 E 1 2; again]);
  (10, at_ticks [39; 40] ABC EF [rejA; accB; supersede 5 E 1 2; withdraw 6 B 2]);
  (11, at_ticks [10] ABC EF [says 20 2 B Accept]);
  (12, at_ticks [10] ABC EF [accB; dated 30 40 5 1 A Reject]);
  (13, at_ticks [10] [A; revoked_at 50 B; C] EF [accB]);
  (14, at_ticks [10] [A; window 5 8 B; C] EF (four (fun n w => [says w n B Accept])));
  (15, at_ticks [10] ABC EF [says 4 11 A Accept; says 5 12 A Accept; says 5 1 A Reject;
    dated 6 40 6 13 A Accept; withdraw 7 E 1]);
  (16, at_ticks [10] [A; until 60 A; B; until 60 B] EF [accB]);
  (17, at_ticks [10] [A; until 60 A; B; until 60 B] EF [accB; rejA]);
  (18, with_registry None ABC [10]);
  (19, with_registry (Some (mkRegistry (mkId 1) EF [accB])) ABC [10]);
  (20, at_ticks [10] ABC EF [])
].
Compute ticks.

(* ---------- Release: the decision of gate_b on the translation, tick by tick ---------- *)
Definition reason_name (w : ReasonB) : string := match w with
  | By_review review_unavailable => "review_unavailable" | By_review review_negative => "review_negative"
  | Known_a W2Types.missing_payload => "missing_payload" | Known_a W2Types.permission_unknown => "permission_unknown"
  | Known_a _ => "another reason" end%string.
Definition release (reviewers : list AuthEntry) (rv : option Registry) (pl : Payload) (t : Time) :=
  gate_b p0 rv0 (mkEnv manifest (policy reviewers) [old_policy] [record0] ctx t) rv (mkRawUnit [] pl).
(* The status, the reports in V and vu, or the reason. *)
Definition translation_of (U : UnitB) : string * (list nat * nat) := match U with
  | UnitOkB _ [_; y; _] => match ib_dec y with
    | DTb tr => match trb_st tr with
      | Unreviewed_b => ("Unreviewed"%string, ([], trb_vu tr))
      | Reviewed V => ("Reviewed"%string, (map (fun x => id_nat (snd x)) V, trb_vu tr)) end
    | DWb w => (reason_name w, ([], 0))
    | DQb _ => ("a quote"%string, ([], 0)) end
  | _ => ("no unit"%string, ([], 0)) end.
Definition at_time (ts : list Time) (rv : option Registry) (pl : Payload) :=
  map (fun t => (t, translation_of (release ABC rv pl t))) ts.
Definition rows_of (rows : list Row) : option Registry := Some (mkRegistry (mkId 2) EF rows).
Definition ending (x id : nat) := dated 1 x 2 id.

Definition releases := [
  (1, at_time [10] None body);
  (2, at_time [10; 13; 14] (rows_of []) body);
  (3, at_time [10; 13; 14] (rows_of [accB]) body);
  (4, at_time [11; 12] (rows_of [ending 12 2 B Accept]) body);
  (5, at_time [11; 12; 13] (rows_of [ending 12 2 B Accept; ending 13 6 C Accept]) body);
  (6, at_time [11; 12] (rows_of [ending 12 1 A Reject; accB]) body);
  (7, at_time [10] None []);
  (8, at_time [10] (rows_of [rejA]) []);
  (9, at_time [10; 13] (rows_of [about_other rejA; about_other accB; withdraw 5 E 9]) body)
].
Compute releases.
(* The header, the quote and the unknown item are those of gate_a with any reviews. *)
Example quote_is_kept : Forall (fun rv => exists d, release ABC rv body 10 =
    UnitOkB (mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 10)
      [mkItemB qid KQ (DQb (quote0 verified0 28)); mkItemB tid (KT qid) d;
       mkItemB xid (KX 99) (DWb (Known_a unsupported_type))])
  [None; rows_of [accB]; rows_of [rejA; accB]].
Proof. repeat constructor; eexists; vm_compute; reflexivity. Qed.
(* Two Accepts by the protocol 50 and one by 51: V has three pairs, the label two protocols. *)
Example label_of_three_reports :
  let B' := scope 51 Any B in let tr := release (B' :: ABC) (rows_of [says 2 8 B' Accept; accB; accC]) body 10 in
  translation_of tr = ("Reviewed"%string, ([2; 6; 8], 14)) /\
  match tr with UnitOkB _ [_; y; _] => match blk_b y with TBb b => tb_label b | _ => MachineUnreviewed end
    | _ => MachineUnreviewed end = ReviewedBy [mkId 50; mkId 51].
Proof. vm_compute. split; reflexivity. Qed.
