(* Independent W9 final review of c7c827dd07ba0bfee3a28d4b4ff948253093ec43. Not a W9 module.
   The theorems of the stage against the text of E0B.md (tag e0b-frozen). Every statement of the text is
   written here a second time, over the second transcription of the definitions (IndependentW9.v,
   IndependentW9Unit.v), and derived from the theorems of the candidate.
   Part 1: the force. Part 2: LOC, where the candidate is weaker than the text (W9-R-01), proved here without
   its theorem on objections. Part 3: the status.
   Part 4: the registry. Part 5: gate_b is the second pass of the text, the theorems on the output.
   Part 6: non-vacuity. Part 7: the examples of PremisesB against the premises of their theorems.
   Every result but those on LOC is derived from the theorems of the candidate. *)
From Stdlib Require Import String List Arith Lia Bool.
From Idris Require Import Types PolicyTypes PolicySpec W2Types InputSpec GenericSpec CodecSpec
  NonVacuitySpec AdmissibleA GateA GateASound GateANegative FirstFailureSpec ViewSpec HiQSpec ReviewSpec
  AdmissibleB ViewSpecB CodecSpecB RegistrySpec StatementsB T5AdmissibleB ReviewAlg ReviewRefl GateB
  RegistryRefl TheoremsForce TheoremsStatus GateBSound FirstFailureB TheoremsCons TheoremsB TheoremsEncB
  TheoremsRegistry NonVacuityB ExamplesB OmissionsB PremisesB.
From Idris Require Import IndependentW9 IndependentW9Unit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* ================= 1. The force ================= *)
Section Force.
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
Local Abbreviation NegT := (tNegOn sig_ok). Local Abbreviation AccT := (tAccOn sig_ok).
Let N Pi G d l rp : NegOn p Pi G d l rp <-> NegT Pi G d l rp := NegOn_same claim sig_ok Pi G d l rp.
Let A Pi G d l rp : AccOn p Pi G d l rp <-> AccT Pi G d l rp := AccOn_same claim sig_ok Pi G d l rp.

Theorem ANS_text Pi G d l : (forall rp, ~ NegT Pi G d l rp) ->
  forall w rp, tObjection sig_ok Pi G d l w rp -> tAnswered sig_ok Pi G d l rp.
Proof.
  intros H w rp O. apply (Answered_same claim), (every_objection_is_answered p Pi G d l) with (w := w).
  - intros r K. now apply (H r), N.
  - now apply (Objection_same claim).
Qed.

Section Lists.
Variables (Pi Pi' : Policy) (G G' : Registry).
Hypothesis same_rows : reg_rows G' = reg_rows G.
Hypothesis auth7 : tS7 (reg_rows G) (auth Pi) (auth Pi').
Hypothesis edit7 : tS7 (reg_rows G) (reg_editors G) (reg_editors G').
Let a7 := proj2 (S7_same _ _ _) auth7. Let e7 := proj2 (S7_same _ _ _) edit7.

Theorem AUTH_text d l : (forall rp, AccT Pi' G' d l rp -> AccT Pi G d l rp) /\
  (forall rp, NegT Pi G d l rp -> NegT Pi' G' d l rp).
Proof.
  destruct (authority_never_opens p Pi Pi' G G' same_rows a7 e7 d l) as [H K].
  split; intros rp X; [apply A, H, A, X|apply N, K, N, X].
Qed.
Theorem TRUST_text l :
  (forall w rp, In (RowR w rp) (reg_rows G) -> (tTrustR sig_ok Pi' G' w rp l <->
     tTrustR sig_ok Pi G w rp l /\ ~ tRevK Pi' G' (rc_key (rep_core rp)))) /\
  (forall w e rp, In (RowE w e) (reg_rows G) -> (tTrustE sig_ok Pi' G' w e rp l <->
     tTrustE sig_ok Pi G w e rp l /\ ~ tRevK Pi' G' (ec_key (ev_core e)))).
Proof.
  destruct (trust_until_revoked p Pi Pi' G G' a7 e7 l) as [H K]. split.
  - intros w rp I. rewrite <- !(TrustR_same claim), <- RevK_same. now apply H.
  - intros w e rp I. rewrite <- !(TrustE_same claim), <- RevK_same. now apply K.
Qed.
(* ROT with "no new revocation" read by the entries: every previous entry has the revocation it had. *)
Theorem ROT_text d l :
  (forall i a b, nth_error (auth Pi) i = Some a -> nth_error (auth Pi') i = Some b -> auth_revoked b = auth_revoked a) ->
  (forall i a b, nth_error (reg_editors G) i = Some a -> nth_error (reg_editors G') i = Some b ->
     auth_revoked b = auth_revoked a) ->
  (forall i b x, length (auth Pi) <= i -> nth_error (auth Pi') i = Some b -> In x (reg_rows G) ->
     auth_key b <> row_key x) ->
  (forall i b x, length (reg_editors G) <= i -> nth_error (reg_editors G') i = Some b -> In x (reg_rows G) ->
     auth_key b <> row_key x) ->
  (forall rp, AccT Pi' G' d l rp <-> AccT Pi G d l rp) /\ (forall rp, NegT Pi' G' d l rp <-> NegT Pi G d l rp).
Proof.
  intros Ra Re Ka Ke.
  assert (forall L L' x, tS7 (reg_rows G) L L' -> In x (reg_rows G) ->
    (forall i a b, nth_error L i = Some a -> nth_error L' i = Some b -> auth_revoked b = auth_revoked a) ->
    (forall i b y, length L <= i -> nth_error L' i = Some b -> In y (reg_rows G) -> auth_key b <> row_key y) ->
    forall b, In b L' -> auth_key b = row_key x -> auth_revoked b <> None ->
    exists a, In a L /\ auth_key a = row_key x /\ auth_revoked a <> None) as Old.
  { intros L L' x S I R K b B E V. apply In_nth_error in B as [i B].
    destruct (le_lt_dec (length L) i) as [Le|Lt]; [exfalso; exact (K i b x Le B I E)|].
    apply nth_error_Some in Lt. destruct (nth_error L i) as [a|] eqn:Q; [|contradiction].
    exists a. split; [now apply nth_error_In in Q|]. rewrite <- (R i a b Q B). split; [|exact V].
    destruct S as (L1 & L2 & -> & Len & F & _). rewrite nth_error_app1 in B.
    - destruct (F i a b Q B) as (T & _). injection T as _ T _ _ _. congruence.
    - rewrite Len. apply nth_error_Some. congruence. }
  destruct (rotation_changes_nothing p Pi Pi' G G' same_rows a7 e7 d l) as [H K].
  - intros x I (b & B & E & V). apply in_app_iff in B as [B|B].
    + destruct (Old _ _ x auth7 I Ra Ka b B E V) as (a & J & Ea & Va). exists a. rewrite in_app_iff. tauto.
    + destruct (Old _ _ x edit7 I Re Ke b B E V) as (a & J & Ea & Va). exists a. rewrite in_app_iff. tauto.
  - intros b x B I. apply in_app_iff in B as [B|B]; apply In_nth_error in B as [i B]; rewrite nth_error_skipn in B.
    + exact (Ka _ b x (Nat.le_add_r _ _) B I).
    + exact (Ke _ b x (Nat.le_add_r _ _) B I).
  - split; intro rp; [rewrite <- !A; apply H|rewrite <- !N; apply K].
Qed.
End Lists.

Theorem CLOSE_text Pi G G' new d l : reg_ppid G' = reg_ppid G -> reg_editors G' = reg_editors G ->
  reg_rows G' = reg_rows G ++ new -> (forall x, In x new -> ~ tOpens sig_ok Pi G' d l x) ->
  (forall rp, AccT Pi G' d l rp -> AccT Pi G d l rp) /\ (forall rp, NegT Pi G d l rp -> NegT Pi G' d l rp).
Proof.
  intros _ E R O. destruct (only_an_opening_row_opens p Pi G G' new d l E R) as [H K].
  - intros x I X. now apply (O x I), (Opens_same claim).
  - split; intros rp X; [apply A, H, A, X|apply N, K, N, X].
Qed.
Theorem SET_text Pi G G' d l rp : reg_editors G' = reg_editors G ->
  incl (reg_rows G') (reg_rows G) -> incl (reg_rows G) (reg_rows G') ->
  (AccT Pi G' d l rp <-> AccT Pi G d l rp) /\ (NegT Pi G' d l rp <-> NegT Pi G d l rp).
Proof.
  intros E I J. destruct (rows_are_a_set p Pi G G' d l rp E) as [H K]; [intro x; split; [apply I|apply J]|].
  rewrite <- !A, <- !N. now split.
Qed.
End Force.

(* ================= 2. LOC ================= *)
(* The rows about a report are its own rows and the events that name it. What fixes the force of the reports
   new: the rows about them and the negative reports on d of their authors. A report new is a report of one of
   the two registries, only these can be in force. *)
Section Loc.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis same_editors : reg_editors g' = reg_editors g.
Definition StandsIn (a : Report) : Prop := exists w, In (RowR w a) (reg_rows g) \/ In (RowR w a) (reg_rows g').

(* The statement of the text. It is provable, by the proof of the candidate. *)
Theorem LOC_objection_text rp : SameOn g g' rp ->
  (forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) -> StandsIn a ->
    SameOn g g' a /\ SameBy g g' d (rc_reviewer (rep_core a))) ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros R X. assert (Answered p pi g' d l rp <-> Answered p pi g d l rp) as St.
  { split; intros (w & e & Nm & T & C); exists w, e.
    - assert (Named g w e rp) as M by now apply (named_same g g').
      split; [exact M|]. split; [now apply (trustE_same p pi g g' l same_editors)|].
      destruct C as [C|(a & C & On)]; [now left|right]. exists a. split; [exact C|].
      pose proof On as (w' & [I _] & _). destruct (X w e a M C (ex_intro _ w' (or_intror I))).
      now apply (accept_is_local p pi g g' d l same_editors).
    - split; [now apply (named_same g g')|]. split; [now apply (trustE_same p pi g g' l same_editors)|].
      destruct C as [C|(a & C & On)]; [now left|right]. exists a. split; [exact C|].
      pose proof On as (w' & [I _] & _). destruct (X w e a Nm C (ex_intro _ w' (or_introl I))).
      now apply (accept_is_local p pi g g' d l same_editors). }
  unfold NegOn. rewrite St. split; intros [[w O] Na]; (split; [|exact Na]); exists w;
    now apply (objection_same p pi g g' d l).
Qed.

(* The premise of TheoremsForce.objection_is_local at c7c827d, without StandsIn. IndependentW9Loc.v passes it to
   that theorem. *)
Definition CandidatePremise (rp : Report) : Prop :=
  forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    SameOn g g' a /\ SameBy g g' d (rc_reviewer (rep_core a)).
(* a is any value of the type Report with this address, so its author is anybody. If an event replaces rp,
   the premise asks for the same negative reports on d of EVERY reviewer. *)
Theorem it_asks_for_every_reviewer rp w e new : CandidatePremise rp ->
  Named g w e rp -> ec_act (ev_core e) = Supersede new -> forall who, SameBy g g' d who.
Proof.
  intros X Nm Ac who.
  exact (proj2 (X w e (mkReport new (mkReportCore d l who (mkId 0) (mkId 0) Accept 0 0 (mkId 0)) []) Nm Ac)).
Qed.
End Loc.

(* The registries of PremisesB.LOC_premise: g has one more row, the Contested of C, a stranger to the objection
   of A and to the Accept of B that replaces it. *)
Definition g_loc : Registry := reg2 (conC :: replaced).
Definition g_loc' : Registry := reg2 replaced.
Definition of_row (x : RegRow) : Report := match x with
  | RowR _ r => r | RowE _ _ => mkReport (mkId 0) (mkReportCore other l0 (mkId 0) (mkId 0) (mkId 0) Accept 0 0 (mkId 0)) [] end.
Ltac rows H := cbn in H; repeat (destruct H as [H|H]); try discriminate H; try contradiction.
Lemma same_on_A : SameOn g_loc g_loc' (of_row rejA).
Proof.
  split; [intro w|intros w e T]; (split; intro H; [now right|]); cbn in H |- *;
    repeat (destruct H as [H|H]); try discriminate H; try contradiction; rewrite <- H; tauto.
Qed.
(* The premise of the text holds. *)
Theorem text_premise_holds : forall w e a, Named g_loc w e (of_row rejA) ->
  ec_act (ev_core e) = Supersede (repid a) -> StandsIn g_loc g_loc' a ->
  SameOn g_loc g_loc' a /\ SameBy g_loc g_loc' d0 (rc_reviewer (rep_core a)).
Proof.
  intros w e a [I _] Ac [w' J].
  assert (repid a = mkId 2) as Ra by (rows I; injection I as <- <-; cbn in Ac; now injection Ac).
  assert (In (RowR w' a) (reg_rows g_loc)) as K by (destruct J as [J|J]; [exact J|now right]).
  assert (RowR w' a = accB) as Q by (rows K; try (now rewrite <- K); injection K as <- <-; discriminate Ra).
  injection Q as -> ->. clear. split.
  - split; [intro w|intros w e T]; (split; intro H; [now right|]); cbn in H |- *;
    repeat (destruct H as [H|H]); try discriminate H; try contradiction; rewrite <- H; tauto.
  - intros w r C V W. split; intro H; [now right|]. rows H; injection H as <- <-; try discriminate W; try (now elim V); cbn; tauto.
Qed.
(* The premise of the candidate does not. *)
Theorem candidate_premise_fails : ~ CandidatePremise g_loc g_loc' d0 (of_row rejA).
Proof.
  intro X.
  assert (SameBy g_loc g_loc' d0 (mkId 3)) as Y.
  { eapply (it_asks_for_every_reviewer g_loc g_loc' d0 l0); [exact X|split; [do 3 right; left; reflexivity|reflexivity]|reflexivity]. }
  assert (In conC (reg_rows g_loc')) as H.
  { apply (Y 2 (of_row conC)); [reflexivity|discriminate|reflexivity|now left]. }
  rows H.
Qed.
(* So LOC of the text decides this pair of registries. The theorem of the candidate cannot be applied to it. *)
Corollary text_decides_the_pair pi : NegOn rv0 pi g_loc' d0 l0 (of_row rejA) <-> NegOn rv0 pi g_loc d0 l0 (of_row rejA).
Proof. exact (LOC_objection_text rv0 pi g_loc g_loc' d0 l0 eq_refl (of_row rejA) same_on_A text_premise_holds). Qed.

(* ================= 3. The status ================= *)
Section Status.
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
Local Abbreviation St := (tStatus claim sig_ok).
Let S Pi Rv cc t s : Status p Pi Rv cc t s <-> St Pi Rv cc t s := Status_same claim sig_ok Pi Rv cc t s.

Theorem ONE_text Pi Rv cc t : exists! s, St Pi Rv cc t s.
Proof.
  destruct (one_branch p Pi Rv cc t) as (s & H & U). exists s. split; [now apply S|].
  intros s' K. symmetry. now apply U, S.
Qed.
Theorem CALC_text : exists (accs negs : Policy -> Registry -> Digest -> Lang -> list Report)
    (st : Policy -> option Registry -> CC -> Time -> Outcome)
    (en : Policy -> option Registry -> CC -> Time -> Time -> Time),
  (forall Pi G d l rp, In rp (accs Pi G d l) <-> tAccOn sig_ok Pi G d l rp) /\
  (forall Pi G d l rp, In rp (negs Pi G d l) <-> tNegOn sig_ok Pi G d l rp) /\
  (forall Pi Rv cc t s, St Pi Rv cc t s <-> s = st Pi Rv cc t) /\
  (forall Pi Rv cc t v0, tMin (fun b => b = v0 \/ tEnds claim sig_ok Pi Rv cc t b) (en Pi Rv cc t v0)).
Proof.
  exists (ReviewAlg.accs p), (ReviewAlg.negs p), (ReviewAlg.st_b p), (ReviewAlg.end_b p). split; [|split; [|split]].
  - intros. rewrite accs_ref. apply (AccOn_same claim).
  - intros. rewrite negs_ref. apply (NegOn_same claim).
  - intros. rewrite <- S. apply status_ref.
  - intros. apply (EndOK_same claim sig_ok). now apply end_is_computed.
Qed.

Theorem HELD_text Pi Rv cc t V : St Pi Rv cc t (Admitted_as (Reviewed V)) -> V <> [] /\ exists G,
  Rv = Some G /\ reg_ppid G = policy_id Pi /\ forall pr id, In (pr, id) V <-> exists w rp,
    rc_proto (rep_core rp) = pr /\ repid rp = id /\
    In (RowR w rp) (reg_rows G) /\ rc_claim (rep_core rp) = claim cc /\ rc_verdict (rep_core rp) = Accept /\
    rc_tlang (rep_core rp) = cc_tlang cc /\ tTrustR sig_ok Pi G w rp (cc_tlang cc) /\ t < rc_exp (rep_core rp) /\
    ~ (exists w' e, In (RowE w' e) (reg_rows G) /\ ec_target (ev_core e) = repid rp /\
         tKnownE sig_ok Pi G e rp (cc_tlang cc)) /\
    forall w' o, In (RowR w' o) (reg_rows G) -> rc_claim (rep_core o) = claim cc ->
      rc_verdict (rep_core o) <> Accept -> tAuthentic sig_ok Pi o ->
      rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) -> w' < w /\ rc_iss (rep_core o) < rc_iss (rep_core rp).
Proof.
  intro H. apply S in H. destruct (reviewed_is_held _ _ _ _ _ _ H) as (G & [E P] & Ne & K).
  split; [exact Ne|]. exists G. split; [exact E|]. split; [exact P|]. intros pr id. rewrite (K pr id).
  split; intros (w & rp & Pr & Id & X); exists w, rp; (split; [exact Pr|]); (split; [exact Id|]).
  - destruct X as ([I C] & Ve & L & T & Ex & No & Last). do 2 (split; [assumption|]). do 2 (split; [assumption|]).
    split; [now apply (TrustR_same claim)|]. split; [exact Ex|]. split.
    + intros (w' & e & J & Tg & Kn). apply No. exists w', e. split; [now split|]. now apply (KnownE_same claim).
    + intros w' o J Co Vo Au Re. apply (Last w' o); auto. now split. now apply (Authentic_same claim).
  - destruct X as (I & C & Ve & L & T & Ex & No & Last). split; [now split|]. do 2 (split; [assumption|]).
    split; [now apply (TrustR_same claim)|]. split; [exact Ex|]. split.
    + intros (w' & e & [J Tg] & Kn). apply No. exists w', e. split; [exact J|]. split; [exact Tg|]. now apply (KnownE_same claim) in Kn.
    + intros w' o [J Co] Vo Au Re. apply (Last w' o); auto. now apply (Authentic_same claim) in Au.
Qed.

Lemma Ends_text Pi Rv cc t b : Ends p Pi Rv cc t b <-> tEnds claim sig_ok Pi Rv cc t b.
Proof.
  split; intros (g & rp & H & V & E); exists g, rp; (split; [exact H|]); (split; [|exact E]);
    now apply (ValidAcc_same claim).
Qed.
Theorem TIME_text Pi Rv cc t t' : (forall w, St Pi Rv cc t (Withheld w) <-> St Pi Rv cc t' (Withheld w)) /\
  (t <= t' -> (forall e, tEnds claim sig_ok Pi Rv cc t e -> t' < e) -> forall s, St Pi Rv cc t s <-> St Pi Rv cc t' s).
Proof.
  split.
  - intro w. rewrite <- !S. apply time_withholds_nothing.
  - intros L E s. rewrite <- !S. apply status_holds_until_exp; [exact L|]. intros b B. now apply E, Ends_text.
Qed.
(* Time only takes reports out of V. *)
Theorem TIME_only_out Pi Rv cc t t' V' : t <= t' -> St Pi Rv cc t' (Admitted_as (Reviewed V')) ->
  exists V, St Pi Rv cc t (Admitted_as (Reviewed V)) /\ incl V' V.
Proof.
  intros L H. destruct (one_branch p Pi Rv cc t) as (s & K & _).
  pose proof (time_never_raises p Pi Rv cc t t' s _ L K (proj2 (S _ _ _ _ _) H)) as B.
  destruct s as [w|[|V]]; try contradiction. exists V. split; [now apply S|exact B].
Qed.

Theorem FALL_text Pi Pi' G G' cc t t' s s' : reg_ppid G = policy_id Pi -> reg_ppid G' = policy_id Pi' -> t <= t' ->
  (forall rp, tAccOn sig_ok Pi' G' (claim cc) (cc_tlang cc) rp -> tAccOn sig_ok Pi G (claim cc) (cc_tlang cc) rp) ->
  (forall rp, tNegOn sig_ok Pi G (claim cc) (cc_tlang cc) rp -> tNegOn sig_ok Pi' G' (claim cc) (cc_tlang cc) rp) ->
  St Pi (Some G) cc t s -> St Pi' (Some G') cc t' s' -> tBelow s' s.
Proof.
  intros P P' L A N H K. apply Below_same.
  apply (status_never_rises p cc Pi Pi' G G' t t' P P'); auto; try now apply S.
  - intros rp X. apply (AccOn_same claim), A, (AccOn_same claim), X.
  - intros rp X. apply (NegOn_same claim), N, (NegOn_same claim), X.
Qed.
Definition tContinues Pi G Pi' G' := (exists new, reg_rows G' = reg_rows G ++ new) /\
  tS7 (reg_rows G) (auth Pi) (auth Pi') /\ tS7 (reg_rows G) (reg_editors G) (reg_editors G').
Lemma Continues_text Pi G Pi' G' : Continues Pi G Pi' G' <-> tContinues Pi G Pi' G'.
Proof. unfold Continues, tContinues. now rewrite !S7_same. Qed.
(* The rows that G' adds to G are the rows after the first |G.rows|. *)
Theorem OPEN_text Pi Pi' G G' cc t t' s s' : reg_ppid G = policy_id Pi -> reg_ppid G' = policy_id Pi' ->
  tContinues Pi G Pi' G' -> t <= t' ->
  (forall i x, length (reg_rows G) <= i -> nth_error (reg_rows G') i = Some x ->
     ~ tOpens sig_ok Pi' G' (claim cc) (cc_tlang cc) x) ->
  St Pi (Some G) cc t s -> St Pi' (Some G') cc t' s' -> tBelow s' s.
Proof.
  intros P P' C L O H K. apply Below_same. pose proof C as [[new R] _].
  apply (revision_never_raises p Pi Pi' G G' new cc t t' s s'); auto; try now apply S.
  - now apply Continues_text.
  - intros x I X. apply In_nth_error in I as [i I].
    apply (O (length (reg_rows G) + i) x); [lia| |now apply (Opens_same claim)].
    rewrite R, nth_error_app2 by lia. now replace (length (reg_rows G) + i - length (reg_rows G)) with i by lia.
Qed.
Theorem PART_text Pi G G' cc t : tPart G G' (claim cc) ->
  (forall s, St Pi (Some G) cc t s <-> St Pi (Some G') cc t s) /\
  forall b, tEnds claim sig_ok Pi (Some G) cc t b <-> tEnds claim sig_ok Pi (Some G') cc t b.
Proof.
  intro H. destruct (part_status_and_ends p Pi G G' cc t (proj2 (Part_same _ _ _) H)) as [K E].
  split; intro x; [rewrite <- !S; symmetry; apply K|rewrite <- !Ends_text; symmetry; apply E].
Qed.
End Status.

(* ================= 4. The registry ================= *)
Section Registry.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat).
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let p := mkReviewParams claim sig_ok.
Local Abbreviation Fits_ := (tFits s Hash n sig_ok).
Definition tReachable Pi G Pi' G' := exists k, tReach s Hash n p k Pi G Pi' G'.
Definition tPublished Pi G := exists Pi0 G0, reg_rows G0 = [] /\ Owned Pi0 G0 /\ policy_id Pi0 = reg_ppid G0 /\
  tReachable Pi0 G0 Pi G.
Lemma Published_text Pi G : Published s Hash n p Pi G <-> tPublished Pi G.
Proof.
  split; intros (P & R & H); exists P, R.
  - destruct H as (A & B & C & D). split; [exact C|]. split; [exact B|]. split; [now symmetry|]. now apply Reachable_same.
  - destruct H as (A & B & C & D). split; [now symmetry|]. split; [exact B|]. split; [exact A|]. now apply Reachable_same.
Qed.
Let F now Pi G : PairFits s Hash n p now Pi G <-> Fits_ Pi G now := Fits_same s Hash n claim sig_ok Pi G now.

Theorem ACT_text Pi G : tPublished Pi G ->
  (forall w rp, In (RowR w rp) (reg_rows G) -> tKnownR sig_ok Pi rp (rc_tlang (rep_core rp)) /\
     (~ tRevK Pi G (rc_key (rep_core rp)) -> tTrustR sig_ok Pi G w rp (rc_tlang (rep_core rp)))) /\
  (forall w e, In (RowE w e) (reg_rows G) -> exists w0 rp, In (RowR w0 rp) (reg_rows G) /\
     repid rp = ec_target (ev_core e) /\ tKnownE sig_ok Pi G e rp (rc_tlang (rep_core rp)) /\
     (~ tRevK Pi G (ec_key (ev_core e)) -> tTrustE sig_ok Pi G w e rp (rc_tlang (rep_core rp)))).
Proof.
  intro H. apply Published_text in H. destruct (accepted_rows_act s Hash n p Pi G H) as [R E]. split.
  - intros w rp I. destruct (R w rp I) as [K T]. split; [now apply (KnownR_same claim)|].
    intro N. apply (TrustR_same claim), T. now rewrite RevK_same.
  - intros w e I. destruct (E w e I) as (w0 & rp & J & Id & K & T). exists w0, rp. do 2 (split; [assumption|]).
    split; [now apply (KnownE_same claim)|]. intro N. apply (TrustE_same claim), T. now rewrite RevK_same.
Qed.
Theorem ACT_objection_text now Pi G w rp : Fits_ Pi G now -> In (RowR w rp) (reg_rows G) ->
  rc_verdict (rep_core rp) <> Accept -> tObjection sig_ok Pi G (rc_claim (rep_core rp)) (rc_tlang (rep_core rp)) w rp.
Proof. intros H I V. apply F in H. now apply (Objection_same claim), (accepted_objection_acts s Hash n p now). Qed.
Theorem LAST_text now Pi G d l a w rp : Fits_ Pi G now -> tAccOn sig_ok Pi G d l a -> In (RowR w rp) (reg_rows G) ->
  rc_verdict (rep_core rp) <> Accept -> rc_claim (rep_core rp) = rc_claim (rep_core a) ->
  rc_reviewer (rep_core rp) = rc_reviewer (rep_core a) -> rc_iss (rep_core rp) < rc_iss (rep_core a).
Proof.
  intros H A. apply F in H. apply (AccOn_same claim) in A.
  exact (no_accept_after_an_objection s Hash n p now Pi G d l a w rp H A).
Qed.
Theorem RECV_text t0 now Pi G Pi' G' : Fits_ Pi G t0 -> tReachable Pi G Pi' G' ->
  (forall x, In x (reg_rows G') -> row_w x <= now) -> Fits_ Pi' G' now /\ tContinues Pi G Pi' G'.
Proof.
  intros H R B. apply F in H. apply Reachable_same in R.
  destruct (later_pair_is_received s Hash n p t0 now Pi G Pi' G' H R B) as [K C].
  split; [now apply F|now apply Continues_text].
Qed.
Theorem RECV_published_text now Pi G : tPublished Pi G -> (forall x, In x (reg_rows G) -> row_w x <= now) -> Fits_ Pi G now.
Proof. intros H B. apply Published_text in H. now apply F, published_is_received. Qed.
Theorem CHAIN_text :
  (forall P1 G1 P2 G2 P3 G3, tContinues P1 G1 P2 G2 -> tContinues P2 G2 P3 G3 -> tContinues P1 G1 P3 G3) /\
  (forall P G P' G', tContinues P G P' G' -> tContinues P' G' P G ->
     reg_rows G' = reg_rows G /\ auth P' = auth P /\ reg_editors G' = reg_editors G).
Proof.
  split; intros *; rewrite <- !Continues_text; [apply revisions_compose|apply no_way_back].
Qed.
(* EXIT. The reviewer signs one Accept a: the date w0, the end e1, the key k2. *)
Theorem EXIT_text Pi G cc t w0 e1 er k1 k2 a :
  (forall x y, In x (auth Pi ++ reg_editors G) -> In y (auth Pi ++ reg_editors G) -> auth_key x = auth_key y ->
     auth_reviewer x = auth_reviewer y) ->
  (forall x, In x (reg_rows G) -> row_w x < w0) -> w0 < e1 -> t < e1 ->
  (forall c, ec_actor c = er -> ec_key c = k1 -> exists sg, sig_ok k1 (BodyE c) sg = true) ->
  repid a = tAddress s Hash n (rep_core a) -> rc_claim (rep_core a) = claim cc -> rc_verdict (rep_core a) = Accept ->
  rc_tlang (rep_core a) = cc_tlang cc -> rc_iss (rep_core a) = w0 -> rc_exp (rep_core a) = e1 ->
  rc_key (rep_core a) = k2 -> sig_ok k2 (BodyR (rep_core a)) (rep_sig a) = true ->
  (forall w r, In (RowR w r) (reg_rows G) -> rc_reviewer (rep_core r) <> rc_reviewer (rep_core a)) -> k2 <> k1 ->
  (forall x, In x (auth Pi ++ reg_editors G) -> auth_key x <> k1 /\ auth_key x <> k2) ->
  (forall x, In x (reg_rows G) -> row_key x <> k1 /\ row_key x <> k2) ->
  (forall w r, In (RowR w r) (reg_rows G) -> repid r <> repid a) ->
  (forall w c, In (RowE w c) (reg_rows G) -> ec_target (ev_core c) <> repid a) ->
  exists Pi' G' V, tReachable Pi G Pi' G' /\ tStatus claim sig_ok Pi' (Some G') cc t (Admitted_as (Reviewed V)) /\
    In (rc_proto (rep_core a), repid a) V.
Proof.
  intros Ow Af Le Lt Ed Ad Cl Ve La <- <- <- Si New Ne Fr Un Na Nt.
  destruct (the_translation_is_reviewed_again s Hash n p Pi G cc t er k1 a Ow Af Le Lt Ed
    (eq_trans Ad (eq_sym (address_same s Hash n _))) Cl (conj Ve La) Si New Ne Fr Un Na Nt) as (P' & G' & V & R & X & I).
  exists P', G', V. split; [now apply Reachable_same|]. split; [now apply (Status_same claim)|exact I].
Qed.
End Registry.

(* ================= 5. The output of gate_b ================= *)
Section Output.
Variables (p : GateParams) (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let pb := mkReviewParams claim sig_ok.
Local Abbreviation St := (tStatus claim sig_ok).

(* gate_b is the second pass of the text over the accepted gate_a: the relation of IndependentW9Unit, written with
   Status and the minimum. *)
Theorem gate_b_is_the_second_pass e rv u : Second pb (env_policy e) rv (env_t e) (gate_a p e u) (gate_b p pb e rv u).
Proof.
  unfold gate_b, Second. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review]. eexists. split; [reflexivity|]. split; [unfold on_items; apply length_map|].
  intros i x N. rewrite on_items_nth, N. cbn [option_map]. eexists. split; [reflexivity|].
  destruct (item_dec x) as [q|ta|w] eqn:D; cbn [Dec dec_b]; [reflexivity| |reflexivity].
  destruct (trans_basis p e u h items i x ta G N D) as (_ & j & q & J & B & _). rewrite B.
  exists q. split; [now apply nth_error_In in J|]. cbv zeta.
  pose proof (proj2 (status_ref pb (env_policy e) rv (cc_of q ta) (env_t e) _) eq_refl) as S.
  destruct (ReviewAlg.st_b pb (env_policy e) rv (cc_of q ta) (env_t e)) as [w|st].
  - left. exists w. now split.
  - right. eexists st, _. split; [exact S|].
    destruct (end_b_is_min pb (env_policy e) rv (cc_of q ta) (env_t e) (tr_vu ta)) as (A & L & M).
    split; [exact A|]. split; [exact L|]. split; [exact M|]. reflexivity.
Qed.

(* T4r_b: the condition R with the literal chain of eleven rows for ST. *)
Definition tR (e : Env) (rv : option Registry) (u : RawUnit) (V : UnitB) : Prop :=
  (forall why, V = UnitWB why <-> exists w, why = Known_a w /\ First (FirstFailureSpec.G p e u) w) /\
  forall sk, gp_dec_sk p (sb u) = Some sk -> AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h I, V = UnitOkB h I /\
    h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e)) (env_c e) (env_t e) /\
    map (fun x => (ib_pid x, ib_kind x)) I = map (fun s => (pid s, kind s)) (sk_items sk) /\
    forall i s, nth_error (sk_items sk) i = Some s -> exists x, nth_error I i = Some x /\ forall why, match s with
      | SQ _ ev off len pr => ib_dec x = DWb why <-> exists w, why = Known_a w /\ First (QS p e ev off len pr) w
      | ST id qr => ib_dec x = DWb why <-> first11 p pb e rv (pay u) I i id qr why
      | SX _ _ _ => ib_dec x = DWb why <-> why = Known_a unsupported_type end.
Theorem T4r_b_text e rv u : tR e rv u (gate_b p pb e rv u).
Proof.
  destruct (T4r_b p pb e rv u) as [U I]. split; [exact U|]. intros sk D A.
  destruct (I sk (conj D A)) as (h & items & E & H & M & Each). exists h, items. do 3 (split; [assumption|]).
  intros i s N. destruct (Each i s N) as (x & Nx & R). exists x. split; [exact Nx|]. intro why.
  destruct s as [id ev off len pr|id qr|id tag body].
  - rewrite R. destruct why as [w|w]; cbn.
    + split; [intro F; now exists w|intros (w' & Q & F); injection Q as ->; exact F].
    + split; [contradiction|intros (w' & Q & _); discriminate Q].
  - rewrite R. apply First_b_literal.
  - rewrite R. destruct why as [w|w]; cbn.
    + split; [|intros Q; injection Q as ->; exists 0; split; [constructor|]; exists Start; now split].
      intros (k & L & v & P & F). assert (k = 0) as -> by (cbn in L; lia). cbn in P. subst v. cbn in F. now rewrite F.
    + split; [contradiction|discriminate].
Qed.
(* DET for the three conditions, T4r_b in the literal form. *)
Theorem DET_text e rv u U : Admissible_b p pb e rv u U -> Complete p pb e rv u U -> Reasons p pb e rv u U ->
  U = gate_b p pb e rv u.
Proof. intros A B C. now apply DET. Qed.

(* The first consequence of T4_b, for the basis q of the unit. *)
Theorem T4_b_first_text e rv u h items i j id k tr q : gate_b p pb e rv u = UnitOkB h items ->
  nth_error items i = Some (mkItemB id k (DTb tr)) -> nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) ->
  exists G, rv = Some G /\ reg_ppid G = policy_id (env_policy e) /\
    forall rp, ~ tNegOn sig_ok (env_policy e) G (claim (AdmissibleB.cc_b q tr)) (cc_tlang (AdmissibleB.cc_b q tr)) rp.
Proof.
  intros E Ni Nj. destruct (T4_b_unopposed p pb e rv u i tr (AdmissibleB.cc_b q tr)) as (G & [R P] & N).
  - rewrite E. exists h, items, (mkItemB id k (DTb tr)), j, q. repeat split; assumption.
  - exists G. do 2 (split; [assumption|]). intros rp X. now apply (N rp), (NegOn_same claim).
Qed.
Theorem T4c_b_text e rv u sk : gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk -> exists h items, gate_b p pb e rv u = UnitOkB h items /\
  length items = length (sk_items sk) /\ forall i s x, nth_error (sk_items sk) i = Some s -> nth_error items i = Some x ->
    ((exists id ev off len pr, s = SQ id ev off len pr) -> forall q, ib_dec x = DQb q <->
       AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q) /\
    ((exists id qr, s = ST id qr) -> forall tr, ib_dec x = DTb tr <-> AdmT_b p pb e rv (pay u) items i s tr).
Proof.
  intros D A. destruct (T4c_b p pb e rv u sk (conj D A)) as (h & items & E & Q & T).
  destruct (T4r_b p pb e rv u) as [_ R]. destruct (R sk (conj D A)) as (h' & items' & E' & _ & M & _).
  rewrite E in E'. injection E' as <- <-. exists h, items. split; [exact E|]. split.
  { apply (f_equal (@length _)) in M. now rewrite !length_map in M. }
  intros i s x Ns Nx. split.
  - intros (id & ev & off & len & pr & ->) q. destruct (Q _ _ _ _ _ _ Ns) as (y & Ny & K). rewrite Nx in Ny. injection Ny as <-. apply K.
  - intros (id & qr & ->) tr. destruct (T _ _ _ Ns) as (y & Ny & K). rewrite Nx in Ny. injection Ny as <-. apply K.
Qed.

Theorem T7_b_text claim2 sig2 M Pi c t H1 H2 O1 O2 rv1 rv2 u1 u2 : let pb2 := mkReviewParams claim2 sig2 in
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  let U1 := gate_b p pb (mkEnv M Pi H1 O1 c t) rv1 u1 in let U2 := gate_b p pb2 (mkEnv M Pi H2 O2 c t) rv2 u2 in
  hiQ_b U1 = hiQ_b U2 /\ map fst (snd (view_b U1)) = map fst (snd (view_b U2)) /\ shape_b (view_b U1) = shape_b (view_b U2).
Proof.
  intros pb2 D U1 U2. split; [now apply T7_b|]. now apply T7_view_b.
Qed.
Theorem STAB_b_text rv M Pi H O c t u h items i id k d vu : gate_b p pb (mkEnv M Pi H O c t) rv u = UnitOkB h items ->
  nth_error items i = Some (mkItemB id k d) ->
  (exists q, d = DQb q /\ vu = q_vu q) \/ (exists tr, d = DTb tr /\ vu = trb_vu tr) ->
  forall t', t <= t' < vu -> exists items', gate_b p pb (mkEnv M Pi H O c t') rv u =
    UnitOkB (mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t') items' /\ nth_error items' i = nth_error items i.
Proof.
  intros G N V t' T. destruct (STAB_b p pb rv (mkEnv M Pi H O c t) u h items i _ vu G N V t' T) as (h' & items' & G' & -> & N').
  exists items'. now split.
Qed.
Theorem CONS_text e rv u :
  (forall G, rv = Some G -> reg_ppid G = policy_id (env_policy e) ->
     (forall h items i j id k ta q w rp, gate_a p e u = UnitOk h items -> nth_error items i = Some (mkItem id k (DT ta)) ->
        nth_error items j = Some (mkItem (tr_qref ta) KQ (DQ q)) -> In (RowR w rp) (reg_rows G) ->
        rc_claim (rep_core rp) <> claim (cc_of q ta)) -> gate_b p pb e rv u = iota (gate_a p e u)) /\
  hiQ_b (gate_b p pb e rv u) = hiQ_b (iota (gate_a p e u)) /\
  (forall w, gate_b p pb e rv u = UnitWB (Known_a w) <-> gate_a p e u = UnitW w) /\
  (forall w, gate_b p pb e rv u <> UnitWB (By_review w)) /\
  forall h itb, gate_b p pb e rv u = UnitOkB h itb -> exists ita, gate_a p e u = UnitOk h ita /\ length ita = length itb /\
    forall i x y, nth_error ita i = Some x -> nth_error itb i = Some y -> ib_pid y = item_pid x /\ ib_kind y = item_kind x /\
      (forall q, ib_dec y = DQb q <-> item_dec x = DQ q) /\ (forall w, ib_dec y = DWb (Known_a w) <-> item_dec x = DW w) /\
      (forall tb, ib_dec y = DTb tb -> exists ta, item_dec x = DT ta /\ tb = with_status ta (trb_st tb) (trb_vu tb) /\
         trb_vu tb <= tr_vu ta /\ (trb_st tb = Unreviewed_b -> trb_vu tb = tr_vu ta)) /\
      (forall w, ib_dec y = DWb (By_review w) -> exists ta, item_dec x = DT ta).
Proof.
  destruct (CONS_4 p pb e rv u) as [W4 I4]. split; [|split; [|split; [|split]]].
  - intros G -> P No. apply CONS_1; [exact P|]. intros i ta cc w rp (h & items & x & j & q & E & Ni & D & Nj & ->) I.
    destruct x as [id k d]. cbn in D. subst d. exact (No _ _ _ _ _ _ _ _ _ _ E Ni Nj I).
  - apply CONS_2.
  - intro w. rewrite W4. split; [intros (w' & Q & E); injection Q as ->; exact E|intro E; now exists w].
  - intros w E. apply W4 in E as (w' & Q & _). discriminate Q.
  - intros h itb E. destruct (I4 h itb E) as (ita & Ea & L & Each). exists ita. do 2 (split; [assumption|]).
    intros i x y Nx Ny. destruct (Each i y Ny) as (x' & Nx' & A & B & C & D & T & W). rewrite Nx in Nx'. injection Nx' as <-.
    do 4 (split; [assumption|]). split; [|exact W]. intros tb Dy. destruct (T tb Dy) as (ta & Dx & S & V).
    exists ta. do 3 (split; [assumption|]). intro U.
    destruct (CONS_3 p pb e rv u h itb i y tb E Ny Dy U) as (ita' & Ea' & N'). rewrite Ea in Ea'. injection Ea' as <-.
    rewrite on_items_nth, Nx in N'. cbn in N'. injection N' as <-. cbn in Dy. rewrite Dx in Dy. cbn in Dy. now injection Dy as <-.
Qed.
End Output.

(* ================= 6. Non-vacuity ================= *)
Section NonVacuity.
Variables (p : GateParams) (Hash : Bytes -> Bytes) (n : nat).
Variables (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let pb := mkReviewParams claim sig_ok.
Let s := gp_scheme p.
Local Abbreviation Acc_ := (tAcc s Hash n claim sig_ok).
(* Published by the moment t. *)
Definition tPublishedBy t Pi G := tPublished s Hash n claim sig_ok Pi G /\ (forall x, In x (reg_rows G) -> row_w x <= t) /\
  Enc (fRegistry s) G.
Lemma PublishedBy_text t Pi G : PublishedBy s Hash n pb t Pi G <-> tPublishedBy t Pi G.
Proof.
  split; intros (A & B & C); (split; [now apply (Published_text s Hash n claim sig_ok)|now split]).
Qed.
(* Π′ differs from Π in pid and auth only. *)
Definition only_pid_auth (Pi Pi' : Policy) := (iss Pi', ttl Pi', rules Pi', rvb Pi', rvo Pi', rve Pi', rva Pi') =
  (iss Pi, ttl Pi, rules Pi, rvb Pi, rvo Pi, rve Pi, rva Pi).
Lemma reissue_text Pi Pi' : only_pid_auth Pi Pi' <-> Pi' = reissue Pi (policy_id Pi') (auth Pi').
Proof.
  destruct Pi as [a1 a2 a3 a4 a5 a6 a7 a8 a9], Pi' as [b1 b2 b3 b4 b5 b6 b7 b8 b9]. unfold only_pid_auth, reissue. cbn.
  split; intro H; injection H; intros; subst; reflexivity.
Qed.
Variables (M : Manifest) (Pi : Policy) (H : list Policy) (O_ : list PepRecord) (c : RequestContext) (t : Time) (u : RawUnit).
Let e := mkEnv M Pi H O_ c t.
Let e' Pi' := mkEnv M Pi' H O_ c t.
Variables (h : Header) (items : list Item) (i j : nat) (id : PropId) (k : Kind) (tau : TransOut) (q : QuoteOut).
Hypothesis out : gate_a p e u = UnitOk h items.
Hypothesis at_i : nth_error items i = Some (mkItem id k (DT tau)).
Hypothesis at_j : nth_error items j = Some (mkItem (tr_qref tau) KQ (DQ q)).
Let cc := cc_of q tau.
Lemma rel : Releases (gate_a p e u) i tau cc.
Proof. exists h, items, (mkItem id k (DT tau)), j, q. repeat split; assumption. Qed.

Theorem NV_b_1_text :
  ((exists Pi' G tr V, only_pid_auth Pi Pi' /\ tPublishedBy t Pi' G /\
      at_b (gate_b p pb (e' Pi') (Some G) u) i = Some (DTb tr) /\ trb_st tr = Reviewed V) <-> exists a, Acc_ cc t a) /\
  forall a pid, Acc_ cc t a -> id_nat pid < 2 ^ (8 * hash_bytes s) -> exists Pi' G, only_pid_auth Pi Pi' /\ policy_id Pi' = pid /\
    tPublishedBy t Pi' G /\ at_b (gate_b p pb (e' Pi') (Some G) u) i = Some (DTb (with_status tau
      (Reviewed [(rc_proto (rep_core a), repid a)]) (Nat.min (tr_vu tau) (rc_exp (rep_core a))))).
Proof.
  destruct (reviewed_is_reachable p pb Hash n e u i tau cc rel) as [I C]. split.
  - split.
    + intros (P' & G & tr & V & Q & Pu & A & S). apply reissue_text in Q.
      destruct (proj1 I) as [a Sa]; [|exists a; now apply (Acc_same s Hash n claim sig_ok)].
      assert (reissue (env_policy e) (policy_id P') (auth P') = P') as Q' by (symmetry; exact Q).
      exists (policy_id P'), (auth P'), G, tr, V. cbv zeta. rewrite Q'. split; [now apply PublishedBy_text|now split].
    + intros (a & Sa). apply (Acc_same s Hash n claim sig_ok) in Sa.
      destruct (proj2 I (ex_intro _ a Sa)) as (pid & L & G & tr & V & Pu & A & S).
      exists (reissue Pi pid L), G, tr, V. split; [reflexivity|]. split; [now apply PublishedBy_text|now split].
  - intros a pid Sa B. apply (Acc_same s Hash n claim sig_ok) in Sa.
    destruct (C a pid Sa B) as (L & G & Pu & A). exists (reissue Pi pid L), G. split; [reflexivity|]. split; [reflexivity|].
    split; [now apply PublishedBy_text|exact A].
Qed.

Theorem NV_b_2_text a r x :  Acc_ cc t a ->
  tSigned s Hash n sig_ok r -> rc_claim (rep_core r) = rc_claim (rep_core a) -> rc_verdict (rep_core r) <> Accept ->
  rc_reviewer (rep_core r) <> rc_reviewer (rep_core a) -> repid r <> repid a ->
  tSignedE s sig_ok x -> ec_target (ev_core x) = repid r ->
  ec_act (ev_core x) = Withdraw \/ ec_act (ev_core x) = Supersede (repid a) ->
  rc_key (rep_core r) <> rc_key (rep_core a) ->
  (ec_key (ev_core x) = rc_key (rep_core a) -> ec_actor (ev_core x) = rc_reviewer (rep_core a)) ->
  (ec_key (ev_core x) = rc_key (rep_core r) -> ec_actor (ev_core x) = rc_reviewer (rep_core r)) ->
  exists Pi' ed, only_pid_auth Pi Pi' /\ exists w1 w2 w3,
    let on rows d := let G := mkRegistry (policy_id Pi') ed rows in
      tPublishedBy t Pi' G /\ at_b (gate_b p pb (e' Pi') (Some G) u) i = Some d in
    on [] (DTb (with_status tau Unreviewed_b (tr_vu tau))) /\ on [RowR w1 r] (DWb (By_review review_negative)) /\
    on [RowR w1 r; RowR w2 a] (DWb (By_review review_negative)) /\
    on [RowR w1 r; RowR w2 a; RowE w3 x] (DTb (with_status tau (Reviewed [(rc_proto (rep_core a), repid a)])
      (Nat.min (tr_vu tau) (rc_exp (rep_core a))))).
Proof.
  intros Sa Sr Cl V Re Id Sx Tg Ac Ke K1 K2.
  apply (Acc_same s Hash n claim sig_ok) in Sa. apply (SignedR_same s Hash n claim sig_ok) in Sr.
  apply (SignedE_same s claim sig_ok) in Sx.
  destruct (objection_is_answered p pb Hash n e u i tau cc a r x rel Sa Sr Cl V Re Id Sx Tg Ac Ke K1 K2) as [[pid B] C].
  destruct (C pid B) as (L & ed & w & A0 & A1 & A2 & A3). exists (reissue Pi pid L), ed. split; [reflexivity|].
  exists w, w, w. cbv zeta in A0, A1, A2, A3 |- *.
  destruct A0 as [B0 D0], A1 as [B1 D1], A2 as [B2 D2], A3 as [B3 D3].
  split; [|split; [|split]]; (split; [apply PublishedBy_text|]); assumption.
Qed.
End NonVacuity.

(* NV_b (3) and SIGN. *)
Theorem NV_b_3_text p Hash n claim sig_ok : let s := gp_scheme p in 1 <= hash_bytes s -> 2 <= gp_nmax p -> NV_GB p ->
  NV_DEC p -> (exists a, tAcc s Hash n claim sig_ok tcc0 1 a) ->
  exists M Pi H O_ c t u G i tr V, tPublishedBy p Hash n claim sig_ok t Pi G /\
    at_b (gate_b p (mkReviewParams claim sig_ok) (mkEnv M Pi H O_ c t) (Some G) u) i = Some (DTb tr) /\ trb_st tr = Reviewed V.
Proof.
  intros s L N B D A. apply (NV_SIG_b_same s Hash n claim sig_ok) in A.
  destruct (NV_b_holds p (mkReviewParams claim sig_ok) Hash n L N B D A) as ([M Pi H O_ c t] & G & u & i & tr & V & P & X).
  exists M, Pi, H, O_, c, t, u, G, i, tr, V. split; [now apply PublishedBy_text|exact X].
Qed.

(* ================= 7. The examples of PremisesB give the premises of their theorems ================= *)
(* Every example is passed to the theorem that AUDIT.md §4.3 names for it. LOC_premise cannot be passed to
   objection_is_local: by candidate_premise_fails the premise is false on its registries. *)
Definition new_rows : list RegRow := [rejA; naming 7 accA3; about_other accC; unsigned (withdraw 5 E 3)].
Example CLOSE_applies := only_an_opening_row_opens rv0 (policy ABC) (reg2 [accB; conC]) (reg2 ([accB; conC] ++ new_rows))
  new_rows d0 l0 eq_refl eq_refl CLOSE_premise.
Example AUTH_applies := match AUTH_premise with conj s7a (conj s7e _) =>
  conj (authority_never_opens rv0 (policy ABC) (policy [until 50 A; revoked B; C; window 6 100 D]) (reg2 rows_l)
         (mkRegistry (mkId 2) [revoked E; F; window 6 100 G] rows_l) eq_refl s7a s7e d0 l0)
       (trust_until_revoked rv0 (policy ABC) (policy [until 50 A; revoked B; C; window 6 100 D]) (reg2 rows_l)
         (mkRegistry (mkId 2) [revoked E; F; window 6 100 G] rows_l) s7a s7e l0) end.
Example ROT_applies := match ROT_premise with conj s7a (conj s7e (conj R (conj K _))) =>
  rotation_changes_nothing rv0 (policy ABC) (policy [until 50 A; B; C; window 6 100 D]) (reg2 rows_l)
    (mkRegistry (mkId 2) [E; until 60 F; window 6 100 G] rows_l) eq_refl s7a s7e d0 l0 R K end.
Example OPEN_applies : Below (Withheld review_negative) (Admitted_as (Reviewed [(mkId 50, mkId 2)])).
Proof.
  destruct OPEN_premise as (C & O & S1 & S2).
  refine (revision_never_raises rv0 _ _ (reg2 [accB]) _ [by_D] cc_a 10 11 _ _ _ _ C _ _ _ S1 S2); try reflexivity.
  - lia.
  - intros x [<-|[]]. exact O.
Qed.
Example SET_applies rp : NegOn rv0 (policy ABC) (reg2 (rev replaced ++ replaced)) d0 l0 rp <-> NegOn rv0 (policy ABC) (reg2 replaced) d0 l0 rp.
Proof. destruct SET_premise as (S & _). now apply (rows_are_a_set rv0 (policy ABC) (reg2 replaced) (reg2 (rev replaced ++ replaced)) d0 l0 rp eq_refl). Qed.
Example PART_applies := match PART_premise with conj P (conj U _) =>
  conj (part_status_and_ends rv0 (policy ABC) whole (reg2 replaced) cc_a 10 P)
       (rows_about_the_unit_are_enough ExamplesA.p0 rv0 (env_b ABC 10) whole (reg2 replaced) unit_a U) end.
Example CONS_1_applies := CONS_1 ExamplesA.p0 rv0 (env_b ABC 10) (reg2 [about_other rejA; about_other accB]) unit_a eq_refl (proj1 CONS_1_premise).
Example RECV_applies := match RECV_premise with conj F (conj R (conj B _)) => later_pair_is_received _ _ _ _ _ _ _ _ _ _ F R B end.
Example CHAIN_applies := match CHAIN_premise with conj A (conj B _) => revisions_compose _ _ _ _ _ _ A B end.
Example ACT_applies := match ACT_premise with conj P (conj F (conj J V)) =>
  conj (accepted_rows_act _ _ _ _ _ _ P) (accepted_objection_acts _ _ _ _ _ _ _ _ _ F J V) end.
Example LAST_applies : 2 < 4.
Proof.
  destruct LAST_premise as (F & A & I & R).
  exact (no_accept_after_an_objection _ _ _ _ _ _ _ _ _ _ _ _ F A I ltac:(discriminate) eq_refl R).
Qed.
Example ANS_applies : exists rp, Answered rv0 (policy ABC) (reg2 replaced) d0 l0 rp.
Proof. destruct ANS_premise as (_ & N & w & rp & O). exists rp. exact (every_objection_is_answered _ _ _ _ _ N w rp O). Qed.
(* A pair of registries on which the text and the candidate agree: an Accept of another person is added. *)
Example candidate_premise_can_hold : CandidatePremise (reg2 (accC :: replaced)) (reg2 replaced) d0 (of_row rejA).
Proof.
  intros w e a [I _] Ac.
  assert (repid a = mkId 2) as Ra by (cbn in I; repeat (destruct I as [I|I]); try discriminate I; try contradiction;
    injection I as <- <-; cbn in Ac; now injection Ac).
  split; [split|].
  - intro v. split; intro H; [now right|]. destruct H as [H|H]; [injection H as _ H; subst a; discriminate Ra|exact H].
  - intros v x T. split; intro H; [now right|]. destruct H as [H|H]; [discriminate H|exact H].
  - intros v r C V W. split; intro H; [now right|]. destruct H as [H|H]; [injection H as <- <-; now elim V|exact H].
Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions ANS_text.
Print Assumptions AUTH_text.
Print Assumptions TRUST_text.
Print Assumptions ROT_text.
Print Assumptions CLOSE_text.
Print Assumptions SET_text.
Print Assumptions LOC_objection_text.
Print Assumptions it_asks_for_every_reviewer.
Print Assumptions same_on_A.
Print Assumptions text_premise_holds.
Print Assumptions candidate_premise_fails.
Print Assumptions text_decides_the_pair.
Print Assumptions ONE_text.
Print Assumptions CALC_text.
Print Assumptions HELD_text.
Print Assumptions Ends_text.
Print Assumptions TIME_text.
Print Assumptions TIME_only_out.
Print Assumptions FALL_text.
Print Assumptions Continues_text.
Print Assumptions OPEN_text.
Print Assumptions PART_text.
Print Assumptions Published_text.
Print Assumptions ACT_text.
Print Assumptions ACT_objection_text.
Print Assumptions LAST_text.
Print Assumptions RECV_text.
Print Assumptions RECV_published_text.
Print Assumptions CHAIN_text.
Print Assumptions EXIT_text.
Print Assumptions gate_b_is_the_second_pass.
Print Assumptions T4r_b_text.
Print Assumptions DET_text.
Print Assumptions T4_b_first_text.
Print Assumptions T4c_b_text.
Print Assumptions T7_b_text.
Print Assumptions STAB_b_text.
Print Assumptions CONS_text.
Print Assumptions PublishedBy_text.
Print Assumptions reissue_text.
Print Assumptions rel.
Print Assumptions NV_b_1_text.
Print Assumptions NV_b_2_text.
Print Assumptions NV_b_3_text.
Print Assumptions CLOSE_applies.
Print Assumptions AUTH_applies.
Print Assumptions ROT_applies.
Print Assumptions OPEN_applies.
Print Assumptions SET_applies.
Print Assumptions PART_applies.
Print Assumptions CONS_1_applies.
Print Assumptions RECV_applies.
Print Assumptions CHAIN_applies.
Print Assumptions ACT_applies.
Print Assumptions LAST_applies.
Print Assumptions ANS_applies.
Print Assumptions candidate_premise_can_hold.
