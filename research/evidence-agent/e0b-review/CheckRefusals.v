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
Definition freshb (g : Registry) (w : Time) (rp : Report) : bool :=
  (rc_iss (rep_core rp) <=? w) && (w <? rc_exp (rep_core rp)) &&
  forallb (fun y => match y with
    | RowR w' o => negb (id_eqb (rc_claim (rep_core o)) (rc_claim (rep_core rp)) &&
        negb (acceptb (rc_verdict (rep_core o))) && overridesb w' o w rp)
    | RowE _ _ => true end) (reg_rows g).
Definition newb (g : Registry) (w : Time) (r : Report) (new : ReportId) : bool :=
  existsb (fun y => match y with
    | RowR _ r1 => id_eqb (repid r1) new && id_eqb (rc_claim (rep_core r1)) (rc_claim (rep_core r)) &&
        (negb (acceptb (rc_verdict (rep_core r1))) || (w <? rc_exp (rep_core r1)))
    | RowE _ _ => false end) (reg_rows g).
Definition joinsb (pi : Policy) (g : Registry) (x : Row) : bool :=
  forallb (fun y => followsb y x) (reg_rows g) &&
  match x with
  | RowR w rp => let c := rep_core rp in id_eqb (repid rp) (report_id s Hash n c) &&
      trustRb pi g w rp (rc_tlang c) && (negb (acceptb (rc_verdict c)) || freshb g w rp)
  | RowE w e => let c := ev_core e in existsb (fun y => match y with
      | RowR _ r => id_eqb (repid r) (ec_target c) && trustEb pi g w e r (rc_tlang (rep_core r)) &&
          match ec_act c with Withdraw => true
          | Supersede new => negb (id_eqb new (ec_target c)) && newb g w r new end
      | RowE _ _ => false end) (reg_rows g)
  end.
Lemma implb_ref (b : bool) (A B : Prop) : (b = true <-> A) -> forall c, (c = true <-> B) ->
  (negb b || c = true <-> (A -> B)).
Proof. intros H c K. destruct b; cbn [negb orb]; [|]; rewrite ?K; intuition discriminate. Qed.
Lemma freshb_ref g w rp : freshb g w rp = true <-> rc_iss (rep_core rp) <= w < rc_exp (rep_core rp) /\
  forall w' o, In (RowR w' o) (reg_rows g) -> rc_claim (rep_core o) = rc_claim (rep_core rp) ->
    rc_verdict (rep_core o) <> Accept -> ~ Overrides w' o w rp.
Proof.
  unfold freshb. rewrite !andb_true_iff, Nat.leb_le, Nat.ltb_lt, forallb_forall.
  split; intros [T F]; (split; [exact T|]).
  - intros w' o I C V O. specialize (F _ I). cbn beta iota in F. rewrite negb_true_iff in F.
    enough (true = false) by discriminate. rewrite <- F. symmetry. rewrite !andb_true_iff, id_eqb_spec.
    split; [split; [exact C|]|now apply overridesb_ref]. apply negb_true_iff, not_true_iff_false.
    now rewrite acceptb_ref.
  - intros [w' o|w' e] I; [|reflexivity]. apply negb_true_iff, not_true_iff_false. intro H.
    rewrite !andb_true_iff, id_eqb_spec, overridesb_ref, negb_true_iff, <- not_true_iff_false, acceptb_ref in H.
    now apply (F w' o I).
Qed.
Lemma newb_ref g w r new : newb g w r new = true <-> exists w1 r1, In (RowR w1 r1) (reg_rows g) /\
  repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core r) /\
  (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
Proof.
  unfold newb. rewrite existsb_exists. split.
  - intros [[w1 r1|w1 e] [I H]]; [|discriminate H]. exists w1, r1. split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (implb_ref _ _ _ (acceptb_ref _) _ (Nat.ltb_lt _ _)) in H. tauto.
  - intros (w1 & r1 & I & H). exists (RowR w1 r1). split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (implb_ref _ _ _ (acceptb_ref _) _ (Nat.ltb_lt _ _)). tauto.
Qed.
Theorem joinsb_ref pi g x : joinsb pi g x = true <-> Joins s Hash n p pi g x.
Proof.
  unfold joinsb, Joins. rewrite andb_true_iff.
  rewrite (all_ref _ (fun y => Follows y x) _ (fun y _ => followsb_ref y x)).
  apply and_iff_compat_l. destruct x as [w rp|w e]; cbn beta iota zeta.
  - rewrite !andb_true_iff, id_eqb_spec, trustRb_ref,
      (implb_ref _ _ _ (acceptb_ref _) _ (freshb_ref g w rp)). tauto.
  - rewrite existsb_exists. split.
    + intros [[w0 r|w0 e0] [I H]]; [|discriminate H]. exists w0, r. split; [exact I|].
      rewrite !andb_true_iff, id_eqb_spec, trustEb_ref in H. destruct H as [[A T] H].
      split; [exact A|]. split; [exact T|]. destruct (ec_act (ev_core e)) as [|new]; [exact Logic.I|].
      rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, id_eqb_spec, newb_ref in H. exact H.
    + intros (w0 & r & I & A & T & H). exists (RowR w0 r). split; [exact I|].
      rewrite !andb_true_iff, id_eqb_spec, trustEb_ref. split; [now split|].
      destruct (ec_act (ev_core e)) as [|new]; [reflexivity|].
      rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, id_eqb_spec, newb_ref. exact H.
Qed.

(* ---------- S8 for the device ---------- *)
Definition row_okb (x : Row) : bool := match x with
  | RowR _ rp => id_eqb (repid rp) (report_id s Hash n (rep_core rp)) && sigR p rp
  | RowE _ e => sigE p e end.
Fixpoint orderedb (l : list Row) : bool := match l with
  | [] => true | y :: l => forallb (followsb y) l && orderedb l end.
Definition one_ownerb (L : list AuthEntry) : bool := forallb (fun a => forallb (fun b =>
  negb (id_eqb (auth_key a) (auth_key b)) || id_eqb (auth_reviewer a) (auth_reviewer b)) L) L.
Definition fitsb (now : Time) (pi : Policy) (g : Registry) : bool :=
  id_eqb (reg_ppid g) (policy_id pi) && (one_ownerb (auth pi ++ reg_editors g) &&
  (orderedb (reg_rows g) && (forallb row_okb (reg_rows g) &&
   forallb (fun x => row_w x <=? now) (reg_rows g)))).
Lemma row_okb_ref x : row_okb x = true <-> RowOk s Hash n p x.
Proof. destruct x; cbn [row_okb RowOk]; unfold sigR, sigE; [|reflexivity]. now rewrite andb_true_iff, id_eqb_spec. Qed.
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
    (all_ref _ (RowOk s Hash n p) _ (fun x _ => row_okb_ref x)),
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
  (17, joins (RowR 5 (rep 58 2 3 50 Reject 60 90)));
  (18, joins (RowE 5 (act 5 rejA Withdraw)));
  (19, joins (RowE 5 (act 1 rejA Withdraw)));
  (20, joins (RowE 5 (mkEvent (ev_core (act 5 rejA Withdraw)) [])));
  (21, joinsb scheme0 sum_hash 1 px (pol 1 AB) (reg 1 editors (stands ++ [RowE 5 (act 5 rejA Withdraw)]))
         (RowE 6 (act 5 rejA Withdraw)));
  (22, joins (RowE 5 (act 5 new_C Withdraw)));
  (23, joins (RowE 5 (act 2 rejA Withdraw)));
  (24, joins (RowE 5 (act 6 rejA Withdraw)));
  (25, joins (RowE 5 (act 5 rejA (Supersede (repid accB)))));
  (26, joins (RowE 5 (act 5 rejA (Supersede (repid rejA)))));
  (27, joins (RowE 5 (act 5 rejA (Supersede (repid new_C)))));
  (28, joins (RowE 5 (act 5 rejA (Supersede (repid other)))));
  (29, joins (RowE 5 (act 5 rejA (Supersede (repid short)))));
  (30, joins (RowE 5 (act 5 accB (Supersede (repid rejA)))))
].
Compute admission.
(* The device has the pair (now_pol, now_reg) and is offered another one at the time 9. *)
Definition two := [RowR 3 rejA; RowR 4 accB].
Definition takes (L E : list AuthEntry) (rows : list Row) : bool :=
  fitsb scheme0 sum_hash 1 px 9 (pol 2 L) (reg 2 E rows) &&
  continuesb (pol 1 [full 1; full 2]) (reg 1 [full 5] two) (pol 2 L) (reg 2 E rows).
Definition reception : list (nat * bool) := [
  (1, takes AB [full 5] two);
  (2, takes AB [full 5] (two ++ [RowE 9 (act 5 rejA Withdraw)]));
  (3, fitsb scheme0 sum_hash 1 px 9 (pol 2 AB) (reg 1 [full 5] two));
  (4, takes AB [full 5] (two ++ [RowR 9 (moved new_C)]));
  (5, takes AB [full 5] (two ++ [RowR 9 (unsign new_C)]));
  (6, takes AB [full 5] (two ++ [RowE 9 (mkEvent (ev_core (act 5 rejA Withdraw)) [])]));
  (7, takes AB [full 5] (two ++ [RowR 9 accB]));
  (8, takes AB [full 5] (two ++ [RowE 9 (act 5 rejA Withdraw); RowR 8 new_C]));
  (9, takes AB [full 5] (two ++ [RowR 10 new_C]));
  (10, takes (AB ++ [mkAuthEntry (mkId 3) (mkId 12) (mkId 51) Any 9 90 None]) [full 5] two);
  (11, takes AB [full 5] [RowR 4 accB]);
  (12, takes AB [full 5] [RowR 3 rejA; RowR 4 new_C]);
  (13, continuesb (pol 1 AB) (reg 1 [full 5] (two ++ [RowR 9 new_C])) (pol 2 AB) (reg 2 [full 5] two));
  (14, takes [full 1] [full 5] two);
  (15, takes [full 1; ent 2 50 Any 0 5 None] [full 5] two);
  (16, takes [full 1; ent 2 50 Any 0 4 None] [full 5] two);
  (17, takes [full 1; ent 2 50 Any 0 101 None] [full 5] two);
  (18, takes [full 1; ent 2 50 Any 0 100 (Some 0)] [full 5] two);
  (19, continuesb (pol 1 [ent 2 50 Any 0 100 (Some 0)]) (reg 1 [] two) (pol 2 [full 2]) (reg 2 [] two));
  (20, takes [full 1; ent 2 50 (OneOf [mkId 2]) 0 100 None] [full 5] two);
  (21, takes [full 1; ent 2 50 Any 1 100 None] [full 5] two);
  (22, takes [full 1; ent 2 51 Any 0 100 None] [full 5] two);
  (23, takes (AB ++ [ent 3 50 Any 5 100 None]) [full 5] two);
  (24, takes (AB ++ [ent 3 50 Any 4 100 None]) [full 5] two);
  (25, takes (AB ++ [ent 2 50 Any 5 100 None]) [full 5] two);
  (26, takes AB [ent 5 50 Any 0 100 (Some 0)] two);
  (27, takes AB [] two)
].
Compute reception.

Print Assumptions joinsb_ref.
Print Assumptions fitsb_ref.
Print Assumptions continuesb_ref.
