(* S8 of ../E0B.md is decidable: the computation agrees with Joins, Fits and Continues for every policy,
   registry and parameter. Then one row and one pair for each condition that is refused for this
   condition alone, compared with the tables of README.md. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg W2Types InputSpec ManifestAlg
  ManifestRefl CodecSpec CodecAlg CodecRefl NonVacuityA E0bReview E0bGate E0bCodec CheckForce
  CheckAuthority E0bReach CheckRows CheckWitness.
Import ListNotations.

(* ---------- Equality of the rows and of the entries ---------- *)
Definition bytes_dec (x y : Bytes) : {x = y} + {x <> y}.
Proof.
  destruct (beqb x y) eqn:E; [left; now apply beqb_eq|right].
  intro H. apply beqb_eq in H. congruence.
Defined.
Definition core_dec (x y : ReportCore) : {x = y} + {x <> y}.
Proof. decide equality; try apply id_eq_dec; try apply Nat.eq_dec. decide equality. Defined.
Definition event_dec (x y : EventCore) : {x = y} + {x <> y}.
Proof. decide equality; try apply id_eq_dec; try apply Nat.eq_dec. decide equality. apply id_eq_dec. Defined.
Definition row_dec (x y : Row) : {x = y} + {x <> y}.
Proof.
  decide equality; try apply Nat.eq_dec.
  - decide equality; [apply bytes_dec|apply core_dec|apply id_eq_dec].
  - decide equality; [apply bytes_dec|apply event_dec].
Defined.
Definition pat_dec (x y : Pat Lang) : {x = y} + {x <> y}.
Proof. decide equality. apply list_eq_dec, id_eq_dec. Defined.
Definition time_dec (x y : option Time) : {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.
Definition yes {A B : Prop} (x : {A} + {B}) : bool := if x then true else false.
Lemma yes_ref {A} (x : {A} + {~ A}) : yes x = true <-> A.
Proof. destruct x; now split. Qed.
Lemma no_ref {A} (x : {A} + {~ A}) : negb (yes x) = true <-> ~ A.
Proof. rewrite negb_true_iff, <- not_true_iff_false. now rewrite yes_ref. Qed.
Lemma all_ref {A} (f : A -> bool) (P : A -> Prop) l : (forall x, In x l -> (f x = true <-> P x)) ->
  (forallb f l = true <-> forall x, In x l -> P x).
Proof. intro H. rewrite forallb_forall. split; intros G x I; apply H; auto. Qed.
Lemma some_ref {A} (f : A -> bool) (P : A -> Prop) l : (forall x, In x l -> (f x = true <-> P x)) ->
  (existsb f l = true <-> exists x, In x l /\ P x).
Proof. intro H. rewrite existsb_exists. split; intros [x [I G]]; exists x; (split; [exact I|now apply H]). Qed.

(* ---------- S8 for the issuer ---------- *)
Section S8.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).
Definition same_bodyb (y x : Row) : bool := match y, x with
  | RowR _ a, RowR _ b => yes (core_dec (rep_core a) (rep_core b))
  | RowE _ a, RowE _ b => yes (event_dec (ev_core a) (ev_core b)) | _, _ => false end.
Definition followsb (y x : Row) : bool := (row_w y <=? row_w x) && negb (same_bodyb y x).
Lemma followsb_ref y x : followsb y x = true <-> Follows y x.
Proof.
  unfold followsb, Follows. rewrite andb_true_iff, Nat.leb_le, negb_true_iff, <- not_true_iff_false.
  destruct y, x; cbn [same_bodyb SameBody]; rewrite ?yes_ref; intuition discriminate.
Qed.
Definition trustRb pi g w rp l := sigR p rp && trustedb pi g (auth pi) (rc_reviewer (rep_core rp))
  (rc_proto (rep_core rp)) (rc_key (rep_core rp)) l w.
Definition trustEb pi g w e rp l := sigE p e && by_list pi g (fun L => trustedb pi g L
  (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) l w) e rp.
Lemma trustRb_ref pi g w rp l : trustRb pi g w rp l = true <-> TrustR p pi g w rp l.
Proof. unfold trustRb, TrustR, sigR. now rewrite andb_true_iff, trustedb_ref. Qed.
Lemma trustEb_ref pi g w e rp l : trustEb pi g w e rp l = true <-> TrustE p pi g w e rp l.
Proof.
  unfold trustEb, TrustE, sigE. rewrite andb_true_iff.
  now rewrite (by_list_ref pi g _ _ e rp (fun L => trustedb_ref pi g L _ _ _ l w)).
Qed.
Definition formedb (w : Time) (rp : Report) : bool := let c := rep_core rp in
  id_eqb (repid rp) (report_id s Hash n c) &&
  (negb (acceptb (rc_verdict c)) || ((rc_iss c <=? w) && (w <? rc_exp c))).
Definition newb (g : Registry) (w : Time) (rp : Report) (new : ReportId) : bool :=
  existsb (fun y => match y with
    | RowR _ r1 => id_eqb (repid r1) new && id_eqb (rc_claim (rep_core r1)) (rc_claim (rep_core rp)) &&
        (negb (acceptb (rc_verdict (rep_core r1))) || (w <? rc_exp (rep_core r1)))
    | RowE _ _ => false end) (reg_rows g).
Definition refersb (g : Registry) (w : Time) (e : Event) (rp : Report) : bool := let c := ev_core e in
  id_eqb (repid rp) (ec_target c) && match ec_act c with
    | Withdraw => true | Supersede new => negb (id_eqb new (ec_target c)) && newb g w rp new end.
(* The event e names a report of the registry for which f holds. *)
Definition namesb (g : Registry) (w : Time) (e : Event) (f : Report -> bool) : bool := existsb (fun y => match y with
    | RowR _ rp => refersb g w e rp && f rp | RowE _ _ => false end) (reg_rows g).
Definition joinsb (pi : Policy) (g : Registry) (x : Row) : bool :=
  forallb (fun y => followsb y x) (reg_rows g) &&
  match x with
  | RowR w rp => formedb w rp && trustRb pi g w rp (rc_tlang (rep_core rp)) &&
      (negb (acceptb (rc_verdict (rep_core rp))) || negb (existsb (leavesb p pi w rp) (reg_rows g)))
  | RowE w e => namesb g w e (fun rp => trustEb pi g w e rp (rc_tlang (rep_core rp)))
  end.
Lemma implb_ref (b : bool) (A B : Prop) : (b = true <-> A) -> forall c, (c = true <-> B) ->
  (negb b || c = true <-> (A -> B)).
Proof. intros H c K. destruct b; cbn [negb orb]; [|]; rewrite ?K; intuition discriminate. Qed.
Lemma formedb_ref w rp : formedb w rp = true <-> Formed s Hash n w rp.
Proof.
  unfold formedb, Formed. rewrite andb_true_iff, id_eqb_spec. apply and_iff_compat_l, implb_ref.
  - apply acceptb_ref.
  - now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt.
Qed.
Lemma newb_ref g w rp new : newb g w rp new = true <-> exists w1 r1, In (RowR w1 r1) (reg_rows g) /\
  repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core rp) /\
  (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
Proof.
  unfold newb. rewrite existsb_exists. split.
  - intros [[w1 r1|w1 e] [I H]]; [|discriminate H]. exists w1, r1. split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (implb_ref _ _ _ (acceptb_ref _) _ (Nat.ltb_lt _ _)) in H. tauto.
  - intros (w1 & r1 & I & H). exists (RowR w1 r1). split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (implb_ref _ _ _ (acceptb_ref _) _ (Nat.ltb_lt _ _)). tauto.
Qed.
Lemma namesb_ref g w e f (P : Report -> Prop) : (forall rp, f rp = true <-> P rp) ->
  (namesb g w e f = true <-> exists rp, Refers g w e rp /\ P rp).
Proof.
  intro F.
  assert (forall w0 rp, In (RowR w0 rp) (reg_rows g) -> (refersb g w e rp = true <-> Refers g w e rp)) as R.
  { intros w0 rp I. unfold refersb, Refers. rewrite andb_true_iff, id_eqb_spec.
    destruct (ec_act (ev_core e)) as [|new].
    - split; [intros [Q _]; split; [now exists w0|]; split; [exact Q|discriminate]|now intros (_ & Q & _)].
    - rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, id_eqb_spec, newb_ref. split.
      + intros (Q & D & N). split; [now exists w0|]. split; [exact Q|]. intros n' E. injection E as <-. now split.
      + intros (_ & Q & N). split; [exact Q|]. exact (N new eq_refl). }
  unfold namesb. rewrite existsb_exists. split.
  - intros [[w0 rp|w0 e0] [I H]]; [|discriminate H]. rewrite andb_true_iff, (R w0 rp I), F in H. now exists rp.
  - intros (rp & Q & K). pose proof Q as ([w0 I] & _). exists (RowR w0 rp). split; [exact I|].
    rewrite andb_true_iff, (R w0 rp I), F. now split.
Qed.
Theorem joinsb_ref pi g x : joinsb pi g x = true <-> Joins s Hash n p pi g x.
Proof.
  unfold joinsb, Joins. rewrite andb_true_iff.
  rewrite (all_ref _ (fun y => Follows y x) _ (fun y _ => followsb_ref y x)).
  apply and_iff_compat_l. destruct x as [w rp|w e]; cbn beta iota zeta.
  - rewrite !andb_true_iff, formedb_ref, trustRb_ref.
    rewrite (implb_ref _ _ (~ Disowned p pi g w rp) (acceptb_ref _)); [tauto|].
    now rewrite negb_true_iff, <- not_true_iff_false, left_ref.
  - apply namesb_ref. intro rp. apply trustEb_ref.
Qed.

(* ---------- S8 for the device ---------- *)
Definition row_okb (pi : Policy) (g : Registry) (x : Row) : bool := match x with
  | RowR w rp => formedb w rp && (sigR p rp && knownb (auth pi) (rc_reviewer (rep_core rp))
      (rc_proto (rep_core rp)) (rc_key (rep_core rp)) (rc_tlang (rep_core rp)))
  | RowE w e => namesb g w e (fun rp => sigE p e && by_list pi g (fun L => knownb L
      (ec_actor (ev_core e)) (rc_proto (rep_core rp)) (ec_key (ev_core e)) (rc_tlang (rep_core rp))) e rp) end.
Fixpoint orderedb (l : list Row) : bool := match l with
  | [] => true | y :: l => forallb (followsb y) l && orderedb l end.
Definition one_ownerb (L : list AuthEntry) : bool := forallb (fun a => forallb (fun b =>
  negb (id_eqb (auth_key a) (auth_key b)) || id_eqb (auth_reviewer a) (auth_reviewer b)) L) L.
Definition fitsb (now : Time) (pi : Policy) (g : Registry) : bool :=
  id_eqb (reg_ppid g) (policy_id pi) && (one_ownerb (auth pi ++ reg_editors g) &&
  (orderedb (reg_rows g) && (forallb (row_okb pi g) (reg_rows g) &&
   forallb (fun x => row_w x <=? now) (reg_rows g)))).
Lemma row_okb_ref pi g x : row_okb pi g x = true <-> RowOk s Hash n p pi g x.
Proof.
  destruct x as [w rp|w e]; cbn [row_okb RowOk].
  - now rewrite !andb_true_iff, formedb_ref, knownb_ref.
  - apply namesb_ref. intro rp. unfold KnownE, sigE. rewrite andb_true_iff.
    now rewrite (by_list_ref pi g _ _ e rp (fun L => knownb_ref L _ _ _ (rc_tlang (rep_core rp)))).
Qed.
Lemma orderedb_ref l : orderedb l = true <-> ForallOrdPairs Follows l.
Proof.
  induction l as [|y l IH]; cbn [orderedb]; [split; [constructor|reflexivity]|].
  rewrite andb_true_iff, IH, (all_ref _ (Follows y) _ (fun x _ => followsb_ref y x)), <- Forall_forall.
  split; [intros [F O]; now constructor|]. intro H. inversion H. now split.
Qed.
Lemma one_ownerb_ref pi g : one_ownerb (auth pi ++ reg_editors g) = true <-> OneOwner pi g.
Proof.
  unfold one_ownerb, OneOwner. rewrite (all_ref _ (fun a => forall b, In b (auth pi ++ reg_editors g) ->
    auth_key a = auth_key b -> auth_reviewer a = auth_reviewer b)).
  - split; [intros H a b A B; now apply H|intros H a A b B; now apply H].
  - intros a _. apply all_ref. intros b _. now apply implb_ref; apply id_eqb_spec.
Qed.
Theorem fitsb_ref now pi g : fitsb now pi g = true <-> Fits s Hash n p now pi g.
Proof.
  unfold fitsb, Fits, By. rewrite !andb_true_iff, id_eqb_spec, one_ownerb_ref, orderedb_ref,
    (all_ref _ (RowOk s Hash n p pi g) _ (fun x _ => row_okb_ref pi g x)),
    (all_ref _ (fun x => row_w x <= now) _ (fun x _ => Nat.leb_le _ _)). reflexivity.
Qed.
End S8.
Definition keptb (rows : list Row) (a b : AuthEntry) : bool :=
  yes (holds_dec (auth_reviewer a) (auth_proto a) (auth_key a) b) &&
  (yes (pat_dec (auth_tl b) (auth_tl a)) && ((auth_from b =? auth_from a) &&
  (((auth_until b =? auth_until a) || ((auth_until b <? auth_until a) &&
      forallb (fun x => row_w x <? auth_until b) rows)) &&
   (yes (time_dec (auth_revoked b) (auth_revoked a)) || yes (time_dec (auth_revoked a) None))))).
Fixpoint alignedb (rows : list Row) (L L1 : list AuthEntry) : bool := match L, L1 with
  | [], [] => true | a :: L, b :: L1 => keptb rows a b && alignedb rows L L1 | _, _ => false end.
Fixpoint newtriplesb (L1 L2 : list AuthEntry) : bool := match L2 with
  | [] => true
  | b :: L2 => match grants (L1 ++ L2) (auth_reviewer b) (auth_proto b) (auth_key b) with
      [] => newtriplesb L1 L2 | _ => false end end.
Definition s7b (rows : list Row) (L L' : list AuthEntry) : bool :=
  let L1 := firstn (length L) L' in let L2 := skipn (length L) L' in
  alignedb rows L L1 && (forallb (fun b => forallb (fun x => row_w x <? auth_from b) rows) L2 && newtriplesb L1 L2).
Definition continuesb (pi : Policy) (g : Registry) (pi' : Policy) (g' : Registry) : bool :=
  yes (list_eq_dec row_dec (firstn (length (reg_rows g)) (reg_rows g')) (reg_rows g)) &&
  (s7b (reg_rows g) (auth pi) (auth pi') && s7b (reg_rows g) (reg_editors g) (reg_editors g')).
Lemma after_ref rows t : forallb (fun x => row_w x <? t) rows = true <-> After rows t.
Proof. apply (all_ref _ (fun x => row_w x < t)). intros x _. apply Nat.ltb_lt. Qed.
Lemma keptb_ref rows a b : keptb rows a b = true <-> Kept rows a b.
Proof.
  unfold keptb, Kept. rewrite !andb_true_iff, !orb_true_iff, andb_true_iff, !yes_ref, !Nat.eqb_eq,
    Nat.ltb_lt, after_ref. reflexivity.
Qed.
Lemma alignedb_ref rows L : forall L1, alignedb rows L L1 = true <-> Forall2 (Kept rows) L L1.
Proof.
  induction L as [|a L IH]; intros [|b L1]; cbn [alignedb]; try (split; [discriminate|now inversion 1]).
  - split; [constructor|reflexivity].
  - rewrite andb_true_iff, keptb_ref, IH. split; [intros [K F]; now constructor|]. inversion 1. now split.
Qed.
Lemma no_grants L who pr k : grants L who pr k = [] <-> forall b, In b L -> ~ Holds who pr k b.
Proof.
  split.
  - intros E b I H. assert (In b (grants L who pr k)) as J by now apply in_grants. now rewrite E in J.
  - intro N. destruct (grants L who pr k) as [|b M] eqn:E; [reflexivity|]. exfalso.
    assert (In b (grants L who pr k)) as J by (rewrite E; now left). apply in_grants in J. now apply (N b).
Qed.
Lemma newtriplesb_ref L1 L2 : newtriplesb L1 L2 = true <-> NewTriples L1 L2.
Proof.
  unfold NewTriples. induction L2 as [|b L2 IH]; cbn [newtriplesb map].
  - split; [intros _; split; [constructor|easy]|reflexivity].
  - assert (grants (L1 ++ L2) (auth_reviewer b) (auth_proto b) (auth_key b) = [] <->
      grants L1 (auth_reviewer b) (auth_proto b) (auth_key b) = [] /\ ~ In (triple b) (map triple L2)) as G.
    { rewrite !no_grants. split.
      - intro N. split; [intros c I; apply N, in_or_app; now left|]. intro I. apply in_map_iff in I.
        destruct I as (c & E & I). apply (N c); [apply in_or_app; now right|]. injection E as E1 E2 E3. now split.
      - intros [N M] c I [E1 [E2 E3]]. apply in_app_or in I. destruct I as [I|I]; [now apply (N c I)|].
        apply M, in_map_iff. exists c. split; [|exact I]. unfold triple. congruence. }
    destruct (grants (L1 ++ L2) _ _ _) as [|c M].
    + rewrite IH. destruct (proj1 G eq_refl) as [G1 G2]. split.
      * intros [D N]. split; [now constructor|]. intros c [<-|I]; [exact G1|now apply N].
      * intros [D N]. inversion D. split; [assumption|]. intros c I. apply N. now right.
    + split; [discriminate|]. intros [D N]. inversion D. exfalso.
      enough (c :: M = []) by discriminate. apply G. split; [apply N; now left|assumption].
Qed.
Theorem s7b_ref rows L L' : s7b rows L L' = true <-> S7 rows L L'.
Proof.
  unfold s7b, S7, Extends. rewrite !andb_true_iff, alignedb_ref, newtriplesb_ref,
    (all_ref _ (fun b => After rows (auth_from b)) _ (fun b _ => after_ref rows (auth_from b))). split.
  - intros (F & N & D). exists (firstn (length L) L'), (skipn (length L) L').
    split; [symmetry; apply firstn_skipn|]. now split.
  - intros (L1 & L2 & -> & (F & N) & D). rewrite (Forall2_length F), firstn_app, skipn_app, Nat.sub_diag,
      firstn_all, skipn_all, app_nil_r. now split.
Qed.
Theorem continuesb_ref pi g pi' g' : continuesb pi g pi' g' = true <-> Continues pi g pi' g'.
Proof.
  unfold continuesb, Continues. rewrite !andb_true_iff, yes_ref, !s7b_ref. apply and_iff_compat_r. split.
  - intro E. set (k := length (reg_rows g)) in *. exists (skipn k (reg_rows g')).
    transitivity (firstn k (reg_rows g') ++ skipn k (reg_rows g')); [|now rewrite E].
    symmetry. apply firstn_skipn.
  - intros [new ->]. now rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.

(* ---------- The tables ---------- *)
(* The people of the cases: reviewers A, B, C are 1, 2, 3, editors E, F are 5, 6, the key of the person
   k is 10 + k. One byte 1 is the signature of any body. The claim of the translation is 58. *)
Definition px : ReviewParams := mkReviewParams (fun _ => mkId 58)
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
Definition reg (id : nat) (L : list AuthEntry) (rows : list Row) := mkRegistry (mkId id) L rows.
Definition rejA := rep 58 2 1 50 Reject 2 40.   Definition accB := rep 58 2 2 50 Accept 2 40.
Definition short := rep 58 2 3 50 Accept 1 5.   Definition other := rep 59 2 3 50 Accept 1 40.
Definition editors := [full 5; ent 6 50 (OneOf [mkId 7]) 0 100 None].
Definition AB := [full 1; full 2].
Definition stands := [RowR 3 rejA; RowR 3 accB; RowR 4 short; RowR 4 other].
(* Does the row join the registry with the rows above, the reviewers A, B and C given? *)
Definition joins_by (L : list AuthEntry) (x : Row) : bool :=
  joinsb scheme0 sum_hash 1 px (pol 1 L) (reg 1 editors stands) x.
Definition joins := joins_by [full 1; full 2; full 3].
Definition new_C := rep 58 2 3 50 Accept 5 40.
(* A has a second entry, by the protocol 51 and for the language 7, and rejects by it. *)
Definition by_51 : Report := let c := mkReportCore (mkId 58) (mkId 7) (mkId 1) (mkId 51) (mkId 21) Reject 4 40 (mkId 0) in
  mkReport (report_id scheme0 sum_hash 1 c) c one_byte.
Definition unsign (r : Report) := mkReport (repid r) (rep_core r) [].
Definition moved (r : Report) := mkReport (mkId (S (id_nat (repid r)))) (rep_core r) (rep_sig r).
Definition admission : list (nat * bool) := [
  (1, joins (RowR 5 new_C));
  (2, joins (RowR 3 (rep 58 2 3 50 Accept 3 40)));
  (3, joins (RowR 5 accB));
  (4, joins (RowR 5 (moved new_C)));
  (5, joins (RowR 5 (unsign new_C)));
  (6, joins (RowR 5 (rep 58 2 4 50 Accept 5 40)));
  (7, joins_by [full 1; full 2; ent 3 50 Any 0 5 None] (RowR 5 new_C));
  (8, joins_by [full 1; full 2; ent 3 50 Any 0 100 (Some 9)] (RowR 5 new_C));
  (9, joins_by [full 1; full 2; full 3; ent 3 50 Any 0 60 None] (RowR 5 new_C));
  (10, joins_by [full 1; full 2; ent 3 50 (OneOf [mkId 7]) 0 100 None] (RowR 5 new_C));
  (11, joins (RowR 5 (rep 58 2 3 50 Accept 6 40)));
  (12, joins (RowR 5 (rep 58 2 3 50 Accept 2 5)));
  (13, joins (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (14, joins (RowR 5 (rep 58 2 1 50 Accept 2 40)));
  (15, joinsb scheme0 sum_hash 1 px (pol 1 [full 1]) (reg 1 [] [RowR 5 rejA])
         (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (16, joinsb scheme0 sum_hash 1 px (pol 1 [full 1]) (reg 1 [] [RowR 5 (rep 58 2 1 50 Reject 60 90)])
         (RowR 6 (rep 58 2 1 50 Accept 6 40)));
  (17, joinsb scheme0 sum_hash 1 px (pol 1 [full 1; mkAuthEntry (mkId 1) (mkId 21) (mkId 51) (OneOf [mkId 7]) 0 100 None])
         (reg 1 [] [RowR 4 by_51]) (RowR 5 (rep 58 2 1 50 Accept 3 40)));
  (18, joins (RowR 5 (rep 58 2 3 50 Reject 60 90)));
  (19, joins (RowE 5 (act 5 rejA Withdraw)));
  (20, joins (RowE 5 (act 1 rejA Withdraw)));
  (21, joins (RowE 5 (mkEvent (ev_core (act 5 rejA Withdraw)) [])));
  (22, joinsb scheme0 sum_hash 1 px (pol 1 AB) (reg 1 editors (stands ++ [RowE 5 (act 5 rejA Withdraw)]))
         (RowE 6 (act 5 rejA Withdraw)));
  (23, joins (RowE 5 (act 5 new_C Withdraw)));
  (24, joins (RowE 5 (act 2 rejA Withdraw)));
  (25, joins (RowE 5 (act 6 rejA Withdraw)));
  (26, joins (RowE 5 (act 5 rejA (Supersede (repid accB)))));
  (27, joins (RowE 5 (act 5 rejA (Supersede (repid rejA)))));
  (28, joins (RowE 5 (act 5 rejA (Supersede (repid new_C)))));
  (29, joins (RowE 5 (act 5 rejA (Supersede (repid other)))));
  (30, joins (RowE 5 (act 5 rejA (Supersede (repid short)))));
  (31, joins (RowE 5 (act 5 accB (Supersede (repid rejA)))))
].
Compute admission.
(* The device has a pair with the reviewers A, B, C, the editor E and two rows and is offered another pair
   at the time 9. C has no row there. *)
Definition two := [RowR 3 rejA; RowR 4 accB].
Definition ABC := AB ++ [full 3].
Definition takes (L E : list AuthEntry) (rows : list Row) : bool :=
  fitsb scheme0 sum_hash 1 px 9 (pol 2 L) (reg 2 E rows) &&
  continuesb (pol 1 ABC) (reg 1 [full 5] two) (pol 2 L) (reg 2 E rows).
Definition adds (rows : list Row) : bool := takes ABC [full 5] (two ++ rows).
Definition with_C (c : AuthEntry) : bool := takes (AB ++ [c]) [full 5] two.
Definition replaces (r : Report) := RowE 9 (act 5 rejA (Supersede (repid r))).
Definition short_C := rep 58 2 3 50 Accept 5 8.
Definition reception : list (nat * bool) := [
  (1, adds []);
  (2, adds [RowE 9 (act 5 rejA Withdraw)]);
  (3, fitsb scheme0 sum_hash 1 px 9 (pol 2 ABC) (reg 1 [full 5] two));
  (4, adds [RowR 9 (moved new_C)]);
  (5, adds [RowR 9 (unsign new_C)]);
  (6, adds [RowR 9 (rep 58 2 4 50 Reject 5 40)]);
  (7, adds [RowR 9 (rep 58 2 3 50 Accept 10 40)]);
  (8, adds [RowR 9 (rep 58 2 3 50 Accept 5 9)]);
  (9, adds [RowE 9 (mkEvent (ev_core (act 5 rejA Withdraw)) [])]);
  (10, adds [RowE 9 (act 5 new_C Withdraw)]);
  (11, adds [RowE 9 (act 2 rejA Withdraw)]);
  (12, adds [replaces accB]);
  (13, adds [replaces rejA]);
  (14, adds [replaces new_C]);
  (15, adds [RowR 5 other; replaces other]);
  (16, adds [RowR 5 short_C; replaces short_C]);
  (17, adds [RowR 9 accB]);
  (18, adds [RowE 9 (act 5 rejA Withdraw); RowR 8 new_C]);
  (19, adds [RowR 10 new_C]);
  (20, takes (ABC ++ [mkAuthEntry (mkId 4) (mkId 12) (mkId 51) Any 9 90 None]) [full 5] two);
  (21, takes ABC [full 5] [RowR 4 accB]);
  (22, takes ABC [full 5] [RowR 3 rejA; RowR 4 (rep 58 2 3 50 Accept 4 40)]);
  (23, fitsb scheme0 sum_hash 1 px 9 (pol 2 ABC) (reg 2 [full 5] two) &&
       continuesb (pol 1 ABC) (reg 1 [full 5] (two ++ [RowR 9 new_C])) (pol 2 ABC) (reg 2 [full 5] two));
  (24, takes AB [full 5] two);
  (25, with_C (ent 3 50 Any 0 5 None));
  (26, with_C (ent 3 50 Any 0 4 None));
  (27, with_C (ent 3 50 Any 0 101 None));
  (28, with_C (ent 3 50 Any 0 100 (Some 0)));
  (29, fitsb scheme0 sum_hash 1 px 9 (pol 2 ABC) (reg 2 [full 5] two) &&
       continuesb (pol 1 (AB ++ [ent 3 50 Any 0 100 (Some 0)])) (reg 1 [full 5] two) (pol 2 ABC) (reg 2 [full 5] two));
  (30, with_C (ent 3 50 (OneOf [mkId 2]) 0 100 None));
  (31, with_C (ent 3 50 Any 1 100 None));
  (32, with_C (ent 3 51 Any 0 100 None));
  (33, takes (ABC ++ [ent 4 50 Any 5 100 None]) [full 5] two);
  (34, takes (ABC ++ [ent 4 50 Any 4 100 None]) [full 5] two);
  (35, takes (ABC ++ [ent 3 50 Any 5 100 None]) [full 5] two);
  (36, takes ABC [ent 5 50 Any 0 100 (Some 0)] two);
  (37, takes ABC [] two)
].
Compute reception.

Print Assumptions joinsb_ref.
Print Assumptions fitsb_ref.
Print Assumptions continuesb_ref.
