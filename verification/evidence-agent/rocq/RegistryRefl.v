(* W9. S8 is decidable: joinsb, fitsb and continuesb decide Joins, PairFits and Continues of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63) for every policy, registry and
   parameter, s7b decides S7. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg ManifestRefl CodecSpec CodecAlg
  CodecRefl ReviewSpec CodecSpecB RegistrySpec ReviewAlg ReviewRefl RegistryAlg.
Import ListNotations.

(* ---------- Equality ---------- *)
Lemma list_eqb_eq {A : Type} (eqb : A -> A -> bool) : (forall a b, eqb a b = true <-> a = b) ->
  forall x y, list_eqb eqb x y = true <-> x = y.
Proof.
  intro H. induction x as [|a x IH]; intros [|b y]; cbn [list_eqb]; try (split; [discriminate|discriminate]);
    [now split|].
  rewrite andb_true_iff, H, IH. split; [now intros [-> ->]|]. intro E. now injection E.
Qed.
Lemma verdict_eqb_eq x y : verdict_eqb x y = true <-> x = y.
Proof. destruct x, y; cbn; split; congruence. Qed.
Lemma action_eqb_eq x y : action_eqb x y = true <-> x = y.
Proof. destruct x, y; cbn [action_eqb]; rewrite ?id_eqb_spec; split; congruence. Qed.
Lemma core_eqb_eq x y : core_eqb x y = true <-> x = y.
Proof.
  unfold core_eqb. rewrite !andb_true_iff, !id_eqb_spec, verdict_eqb_eq, !Nat.eqb_eq.
  destruct x, y; cbn. split; [intros H; decompose [and] H; congruence|]. intro E. injection E. intuition.
Qed.
Lemma event_eqb_eq x y : event_eqb x y = true <-> x = y.
Proof.
  unfold event_eqb. rewrite !andb_true_iff, !id_eqb_spec, action_eqb_eq, Nat.eqb_eq.
  destruct x, y; cbn. split; [intros H; decompose [and] H; congruence|]. intro E. injection E. intuition.
Qed.
Lemma body_eqb_eq x y : body_eqb x y = true <-> x = y.
Proof. destruct x, y; cbn [body_eqb]; rewrite ?core_eqb_eq, ?event_eqb_eq; split; congruence. Qed.
Lemma row_eqb_eq x y : row_eqb x y = true <-> x = y.
Proof.
  destruct x as [w [i c b]|w [c b]], y as [w' [i' c' b']|w' [c' b']];
    cbn [row_eqb repid rep_core rep_sig ev_core ev_sig]; try (split; discriminate);
    rewrite !andb_true_iff, Nat.eqb_eq, ?id_eqb_spec, ?core_eqb_eq, ?event_eqb_eq, beqb_eq;
    (split; [intros H; decompose [and] H; congruence|]); intro E; injection E; intuition.
Qed.
Lemma pat_eqb_eq x y : pat_eqb x y = true <-> x = y.
Proof.
  destruct x as [|a], y as [|b]; cbn [pat_eqb]; try (now split).
  rewrite (list_eqb_eq _ (id_eqb_spec _)). split; intro E; [now rewrite E|now injection E].
Qed.

(* ---------- S8 for the issuer ---------- *)
Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

Lemma followsb_ref y x : followsb y x = true <-> Follows y x.
Proof.
  unfold followsb, Follows. now rewrite andb_true_iff, Nat.leb_le, negb_true_iff,
    <- not_true_iff_false, body_eqb_eq.
Qed.
Lemma trustRb_ref pi g w rp l : trustRb p pi g w rp l = true <-> TrustR p pi g w rp l.
Proof. unfold trustRb, TrustR, sigR. now rewrite andb_true_iff, trustedb_ref. Qed.
Lemma trustEb_ref pi g w e rp l : trustEb p pi g w e rp l = true <-> TrustE p pi g w e rp l.
Proof.
  unfold trustEb, TrustE, sigE. rewrite andb_true_iff.
  now rewrite (by_list_ref pi g _ _ e rp (fun L => trustedb_ref pi g L _ _ _ l w)).
Qed.
Lemma formedb_ref w rp : formedb s Hash n w rp = true <-> Formed s Hash n w rp.
Proof.
  unfold formedb, Formed. rewrite andb_true_iff, id_eqb_spec. apply and_iff_compat_l, guard_ref.
  - apply acceptb_ref.
  - now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt.
Qed.
Lemma newb_ref g w rp new : newb g w rp new = true <-> exists w1 r1, In (RowR w1 r1) (reg_rows g) /\
  repid r1 = new /\ rc_claim (rep_core r1) = rc_claim (rep_core rp) /\
  (rc_verdict (rep_core r1) = Accept -> w < rc_exp (rep_core r1)).
Proof.
  unfold newb. rewrite existsb_exists. split.
  - intros [[w1 r1|w1 e] [I H]]; [|discriminate H]. exists w1, r1. split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (guard_ref _ _ _ _ (acceptb_ref _) (Nat.ltb_lt _ _)) in H. tauto.
  - intros (w1 & r1 & I & H). exists (RowR w1 r1). split; [exact I|].
    rewrite !andb_true_iff, !id_eqb_spec, (guard_ref _ _ _ _ (acceptb_ref _) (Nat.ltb_lt _ _)). tauto.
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
      + intros (Q & D & N). split; [now exists w0|]. split; [exact Q|].
        intros n' E. injection E as <-. now split.
      + intros (_ & Q & N). split; [exact Q|]. exact (N new eq_refl). }
  unfold namesb. rewrite existsb_exists. split.
  - intros [[w0 rp|w0 e0] [I H]]; [|discriminate H]. rewrite andb_true_iff, (R w0 rp I), F in H. now exists rp.
  - intros (rp & Q & K). pose proof Q as ([w0 I] & _). exists (RowR w0 rp). split; [exact I|].
    rewrite andb_true_iff, (R w0 rp I), F. now split.
Qed.
Theorem joinsb_ref pi g x : joinsb s Hash n p pi g x = true <-> Joins s Hash n p pi g x.
Proof.
  unfold joinsb, Joins. rewrite andb_true_iff.
  rewrite (allb_ref _ _ (fun y => Follows y x) _ (fun y => followsb_ref y x)).
  apply and_iff_compat_l. destruct x as [w rp|w e]; cbn beta iota zeta.
  - rewrite !andb_true_iff, formedb_ref, trustRb_ref.
    rewrite (guard_ref _ _ _ (~ Disowned p pi g w rp) (acceptb_ref _)); [tauto|].
    now rewrite negb_true_iff, <- not_true_iff_false, left_ref.
  - apply namesb_ref. intro rp. apply trustEb_ref.
Qed.

(* ---------- S8 for the device, one pair ---------- *)
Lemma row_okb_ref pi g x : row_okb s Hash n p pi g x = true <-> RowOk s Hash n p pi g x.
Proof.
  destruct x as [w rp|w e]; cbn [row_okb RowOk].
  - now rewrite !andb_true_iff, formedb_ref, knownb_ref.
  - apply namesb_ref. intro rp. unfold KnownE, sigE. rewrite andb_true_iff.
    now rewrite (by_list_ref pi g _ _ e rp (fun L => knownb_ref L _ _ _ (rc_tlang (rep_core rp)))).
Qed.
Lemma orderedb_ref l : orderedb l = true <-> ForallOrdPairs Follows l.
Proof.
  induction l as [|y l IH]; cbn [orderedb]; [split; [constructor|reflexivity]|].
  rewrite andb_true_iff, IH, (allb_ref _ _ (Follows y) _ (fun x => followsb_ref y x)), <- Forall_forall.
  split; [intros [F O]; now constructor|]. intro H. inversion H. now split.
Qed.
Lemma one_ownerb_ref pi g : one_ownerb (auth pi ++ reg_editors g) = true <-> Owned pi g.
Proof.
  unfold one_ownerb, Owned. rewrite (pairb_ref _ _ (fun a b =>
    auth_key a = auth_key b -> auth_reviewer a = auth_reviewer b)).
  - split; intros H a b; [intros A B; now apply H|now apply H].
  - intros a b. apply guard_ref; apply id_eqb_spec.
Qed.
Theorem fitsb_ref now pi g : fitsb s Hash n p now pi g = true <-> PairFits s Hash n p now pi g.
Proof.
  unfold fitsb, PairFits, By. rewrite !andb_true_iff, id_eqb_spec, one_ownerb_ref, orderedb_ref,
    (allb_ref _ _ (RowOk s Hash n p pi g) _ (row_okb_ref pi g)),
    (allb_ref _ _ (fun x => row_w x <= now) _ (fun x => Nat.leb_le _ _)). reflexivity.
Qed.
End Rows.

(* ---------- S7 and the pair after the last one taken ---------- *)
Lemma afterb_ref rows t : afterb rows t = true <-> After rows t.
Proof. apply (allb_ref _ _ (fun x => row_w x < t)). intro x. apply Nat.ltb_lt. Qed.
Lemma keptb_ref rows a b : keptb rows a b = true <-> Kept rows a b.
Proof.
  unfold keptb, Kept, Holds. rewrite !andb_true_iff, orb_true_iff, andb_true_iff, !id_eqb_spec, pat_eqb_eq,
    !Nat.eqb_eq, Nat.ltb_lt, afterb_ref. do 3 apply and_iff_compat_l. apply and_iff_compat_l.
  destruct (auth_revoked a) as [r|], (auth_revoked b) as [r'|]; rewrite ?Nat.eqb_eq; intuition congruence.
Qed.
Lemma alignedb_ref rows L : forall L1, alignedb rows L L1 = true <-> Forall2 (Kept rows) L L1.
Proof.
  induction L as [|a L IH]; intros [|b L1]; cbn [alignedb]; try (split; [discriminate|now inversion 1]).
  - split; [constructor|reflexivity].
  - rewrite andb_true_iff, keptb_ref, IH. split; [intros [K F]; now constructor|]. inversion 1. now split.
Qed.
Lemma newtriplesb_ref L1 L2 : newtriplesb L1 L2 = true <-> NewTriples L1 L2.
Proof.
  unfold NewTriples. induction L2 as [|b L2 IH]; cbn [newtriplesb map].
  - split; [intros _; split; [constructor|easy]|reflexivity].
  - assert (grants (L1 ++ L2) (auth_reviewer b) (auth_proto b) (auth_key b) = [] <->
      grants L1 (auth_reviewer b) (auth_proto b) (auth_key b) = [] /\
      ~ In (auth_triple b) (map auth_triple L2)) as G.
    { rewrite !no_grants. split.
      - intro N. split; [intros c I; apply N, in_or_app; now left|]. intro I. apply in_map_iff in I.
        destruct I as (c & E & I). apply (N c); [apply in_or_app; now right|].
        injection E as E1 E2 E3. now split.
      - intros [N M] c I [E1 [E2 E3]]. apply in_app_or in I. destruct I as [I|I]; [now apply (N c I)|].
        apply M, in_map_iff. exists c. split; [|exact I]. unfold auth_triple. congruence. }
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
    (allb_ref _ _ (fun b => After rows (auth_from b)) _ (fun b => afterb_ref rows (auth_from b))). split.
  - intros (F & N & D). exists (firstn (length L) L'), (skipn (length L) L').
    split; [symmetry; apply firstn_skipn|]. now split.
  - intros (L1 & L2 & -> & (F & N) & D). rewrite (Forall2_length F), firstn_app, skipn_app, Nat.sub_diag,
      firstn_all, skipn_all, app_nil_r. now split.
Qed.
Theorem continuesb_ref pi g pi' g' : continuesb pi g pi' g' = true <-> Continues pi g pi' g'.
Proof.
  unfold continuesb, Continues. rewrite !andb_true_iff, (list_eqb_eq _ row_eqb_eq), !s7b_ref.
  apply and_iff_compat_r. split.
  - intro E. set (k := length (reg_rows g)) in *. exists (skipn k (reg_rows g')).
    transitivity (firstn k (reg_rows g') ++ skipn k (reg_rows g')); [|now rewrite E].
    symmetry. apply firstn_skipn.
  - intros [new ->]. now rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.
