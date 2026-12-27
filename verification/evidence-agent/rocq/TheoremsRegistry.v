(* W9. The registry over time under S7 and S8 of research/evidence-agent/E0B.md at the tag e0b-frozen
   (DECISION §63): ACT, LAST, RECV, CHAIN, EXIT, for every registry and every parameter. *)
From Stdlib Require Import List Arith Lia FinFun.
From Idris Require Import Types PolicyTypes InputSpec ReviewSpec StatementsB CodecSpecB RegistrySpec
  ReviewRefl TheoremsForce.
Import ListNotations.

(* ---------- S7 over several changes ---------- *)
(* L1 and M1 are the previous entries, L2 and M2 the new ones. *)
Lemma S7_joins rows rows' L L1 L2 M1 M2 : incl rows rows' ->
  Extends rows L L1 L2 -> NewTriples L1 L2 ->
  Extends rows' (L1 ++ L2) M1 M2 -> NewTriples M1 M2 ->
  exists N1 N2, M1 ++ M2 = N1 ++ N2 /\ Extends rows L N1 N2 /\ NewTriples N1 N2.
Proof.
  intros R [F N] [D1 U] [G K] [D2 V].
  assert (forall t, After rows' t -> After rows t) as W by (intros t H x I; apply H, R, I).
  apply Forall2_app_inv_l in G. destruct G as [N1 [N2 [G1 [G2 ->]]]].
  exists N1, (N2 ++ M2). split; [now rewrite app_assoc|]. split; [split|].
  - clear - F G1 W. revert N1 G1. induction F as [|a b L L1 Q _ IH]; intros N1 G1;
      inversion G1 as [|b' c X Y Q' T]; subst; constructor; [|now apply IH].
    destruct Q as [[A1 [A2 A3]] [B [C [D E]]]], Q' as [[A1' [A2' A3']] [B' [C' [D' E']]]].
    split; [repeat split; congruence|]. split; [congruence|]. split; [congruence|]. split.
    + destruct D as [D|[D X]], D' as [D'|[D' X']].
      * left. congruence.
      * right. split; [lia|now apply W].
      * right. rewrite D'. now split.
      * right. split; [lia|now apply W].
    + destruct E as [E|E], E' as [E'|E']; (left; congruence) || (right; congruence).
  - intros c I. apply in_app_or in I. destruct I as [I|I]; [|now apply W, K].
    clear - N G2 I. induction G2 as [|b c' X Y Q _ IH]; [easy|]. destruct I as [->|I].
    + destruct Q as [_ [_ [C _]]]. rewrite C. apply N. now left.
    + apply IH; [|exact I]. intros z J. apply N. now right.
  - assert (forall who pr k, grants L1 who pr k = [] -> grants N1 who pr k = []) as Z.
    { intros who pr k E. pose proof (kept_grants _ _ _ who pr k G1) as H. rewrite E in H.
      now inversion H. }
    split.
    { assert (map auth_triple N2 = map auth_triple L2) as T.
      { clear - G2. induction G2 as [|b c X Y [[E1 [E2 E3]] _] _ IH]; [easy|]. simpl.
        rewrite IH. unfold auth_triple. now rewrite E1, E2, E3. }
      rewrite map_app. apply NoDup_app; [now rewrite T|exact D2|]. intros t I J.
      apply in_map_iff in I. destruct I as [x [<- I]]. apply in_map_iff in J.
      destruct J as [y [E J]]. specialize (V y J). injection E as E1 E2 E3.
      assert (In x (grants (N1 ++ N2) (auth_reviewer y) (auth_proto y) (auth_key y))) as M.
      { apply in_grants. split; [apply in_or_app; now right|]. now repeat split. }
      now rewrite V in M. }
    intros c I. apply in_app_or in I. destruct I as [I|I].
    + clear - U G2 I Z. induction G2 as [|b c' X Y Q _ IH]; [easy|]. destruct I as [->|I].
      * destruct Q as [[-> [-> ->]] _]. apply Z, U. now left.
      * apply IH; [|exact I]. intros z J. apply U. now right.
    + specialize (V c I). unfold grants in V |- *. rewrite filter_app in V.
      now apply app_eq_nil in V.
Qed.

(* A device that skipped revisions may check S7 against the pair it has. *)
Theorem S7_composes rows rows' L L' L'' : incl rows rows' ->
  S7 rows L L' -> S7 rows' L' L'' -> S7 rows L L''.
Proof.
  intros R (L1 & L2 & -> & E & N) (M1 & M2 & -> & E' & N').
  destruct (S7_joins _ _ _ _ _ _ _ R E N E' N') as (N1 & N2 & -> & X). now exists N1, N2.
Qed.
Lemma kept_all rows L : Forall2 (Kept rows) L L.
Proof.
  induction L as [|a L IH]; constructor; [|exact IH]. split; [now repeat split|].
  do 2 (split; [reflexivity|]). split; now left.
Qed.
Lemma S7_stays rows L : S7 rows L L.
Proof.
  exists L, []. split; [symmetry; apply app_nil_r|]. split; [split; [apply kept_all|easy]|].
  split; [constructor|easy].
Qed.

(* An earlier revision is refused: S7 there and back leaves the list as it was. *)
Theorem S7_no_way_back rows rows' L L' : S7 rows L L' -> S7 rows' L' L -> L' = L.
Proof.
  intros (L1 & L2 & -> & [F _] & _) (M1 & M2 & E & [G _] & _). symmetry in E.
  pose proof (Forall2_length F) as H. pose proof (Forall2_length G) as J.
  assert (length M1 + length M2 = length L) as K by (rewrite <- E; symmetry; apply length_app).
  rewrite length_app in J. destruct L2 as [|x L2]; [|simpl in J; lia].
  destruct M2 as [|x M2]; [|simpl in K; lia]. rewrite app_nil_r in *. subst M1.
  clear - F G. induction F as [|a b L L1 Q _ IH]; [reflexivity|].
  inversion G as [|b' a' X Y Q' T]; subst. f_equal; [|now apply IH].
  destruct a, b. unfold Kept, Holds in Q, Q'. simpl in Q, Q'.
  destruct Q as [[-> [-> ->]] [-> [-> [U V]]]], Q' as [_ [_ [_ [U' V']]]].
  f_equal; [lia|]. destruct V, V'; congruence.
Qed.

(* ---------- ACT ---------- *)
Lemma trusted_known pi g L who pr k l w : Trusted pi g L who pr k l w -> Known L who pr k l.
Proof. intros [a [G [C _]]]. exists a. rewrite G. split; [now left|exact C]. Qed.
Lemma trustR_known p pi g w rp l : TrustR p pi g w rp l -> KnownR p pi rp l.
Proof. intros [S T]. split; [exact S|]. exact (trusted_known _ _ _ _ _ _ _ _ T). Qed.
Lemma trustE_known p pi g w e rp l : TrustE p pi g w e rp l -> KnownE p pi g e rp l.
Proof.
  intros [S [L [R T]]]. split; [exact S|]. exists L. split; [exact R|].
  exact (trusted_known _ _ _ _ _ _ _ _ T).
Qed.
Lemma refers_more g g' w e rp : incl (reg_rows g) (reg_rows g') ->
  Refers g w e rp -> Refers g' w e rp.
Proof.
  intros I ([w0 J] & Q & N). split; [exists w0; now apply I|]. split; [exact Q|]. intros new A.
  destruct (N new A) as (D & w1 & r1 & K & H). split; [exact D|]. exists w1, r1.
  split; [now apply I|exact H].
Qed.

Section Rows.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).

(* The author is known for the language that the report names, and trusted until the key is revoked. *)
Definition Acts (pi : Policy) (g : Registry) (x : RegRow) : Prop := match x with
  | RowR w rp => let l := rc_tlang (rep_core rp) in Formed s Hash n w rp /\ KnownR p pi rp l /\
      (~ RevK pi g (rc_key (rep_core rp)) -> TrustR p pi g w rp l)
  | RowE w e => exists rp, let l := rc_tlang (rep_core rp) in
      Refers g w e rp /\ KnownE p pi g e rp l /\
      (~ RevK pi g (ec_key (ev_core e)) -> TrustE p pi g w e rp l) end.
Lemma acts_ok pi g x : Acts pi g x -> RowOk s Hash n p pi g x.
Proof.
  destruct x as [w rp|w e]; [intros (F & K & _); now split|].
  intros (rp & R & K & _). now exists rp.
Qed.
Lemma row_joins pi g x : Joins s Hash n p pi g x -> Acts pi (with_row g x) x.
Proof.
  intros [_ J]. destruct x as [w rp|w e].
  - destruct J as (F & T & _). split; [exact F|].
    split; [now apply (trustR_known p pi g w)|now intros _].
  - destruct J as (rp & R & T). exists rp.
    split; [apply (refers_more g); [now apply incl_appl, incl_refl|exact R]|].
    split; [exact (trustE_known _ _ _ _ _ _ _ T)|now intros _].
Qed.
(* A step of the issuer keeps what holds of the authors of all rows. *)
Lemma step_keeps pi g pi' g' : Step s Hash n p pi g pi' g' ->
  ((forall x, In x (reg_rows g) -> RowOk s Hash n p pi g x) ->
    forall x, In x (reg_rows g') -> RowOk s Hash n p pi' g' x) /\
  ((forall x, In x (reg_rows g) -> Acts pi g x) ->
    forall x, In x (reg_rows g') -> Acts pi' g' x).
Proof.
  intros [pi1 g1 x _ J|pi1 g1 pi2 g2 _ _ R (A1 & A2 & A & Sa & Na) (E1 & E2 & E & Se & Ne)].
  - pose proof (row_joins _ _ _ J) as New.
    assert (incl (reg_rows g1) (reg_rows (with_row g1 x))) as Up by apply incl_appl, incl_refl.
    split; intros H y I; cbn [with_row reg_rows] in I; apply in_app_or in I;
      destruct I as [I|[<-|[]]].
    + specialize (H y I). destruct y as [w rp|w e]; [exact H|]. destruct H as (rp & Q & K).
      exists rp. split; [now apply (refers_more g1)|exact K].
    + now apply acts_ok.
    + specialize (H y I). destruct y as [w rp|w e]; [exact H|]. destruct H as (rp & Q & K).
      exists rp. split; [now apply (refers_more g1)|exact K].
    + exact New.
  - assert (incl (reg_rows g1) (reg_rows g2)) as Up by (rewrite R; apply incl_refl).
    assert (forall k, ~ RevK pi2 g2 k -> ~ RevK pi1 g1 k) as Rv.
    { intros k V Q. apply V. exact (revk_grows pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se k Q). }
    pose proof (fun rp => knownR_grows p pi1 pi2 g1 A1 A2 A Sa rp (rc_tlang (rep_core rp))) as KR.
    pose proof (fun e rp => knownE_grows p pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se e rp
      (rc_tlang (rep_core rp))) as KE.
    pose proof (trust_by_entries p pi1 pi2 g1 g2 A1 A2 E1 E2 A E Sa Se Na Ne) as Tr.
    split; intros H x I; rewrite R in I; specialize (H x I); destruct x as [w rp|w e].
    + destruct H as [F K]. split; [exact F|now apply KR].
    + destruct H as (rp & Q & K). exists rp.
      split; [now apply (refers_more g1)|now apply KE].
    + destruct H as (F & K & T). split; [exact F|]. split; [now apply KR|]. intro V.
      apply (proj1 (Tr _)); [exact I|]. split; [apply T, Rv, V|exact V].
    + destruct H as (rp & Q & K & T). exists rp. split; [now apply (refers_more g1)|].
      split; [now apply KE|]. intro V. apply (proj2 (Tr _)); [exact I|].
      split; [apply T, Rv, V|exact V].
Qed.
Lemma published_acts pi g : Published s Hash n p pi g ->
  forall x, In x (reg_rows g) -> Acts pi g x.
Proof.
  intros (pi0 & g0 & _ & _ & R0 & L).
  induction L as [|pi1 g1 pi2 g2 _ IH St]; [rewrite R0; easy|].
  exact (proj2 (step_keeps _ _ _ _ St) IH).
Qed.

(* Every row of a published pair acts. *)
Theorem accepted_rows_act pi g : Published s Hash n p pi g ->
  (forall w rp, In (RowR w rp) (reg_rows g) -> let l := rc_tlang (rep_core rp) in
    KnownR p pi rp l /\ (~ RevK pi g (rc_key (rep_core rp)) -> TrustR p pi g w rp l)) /\
  (forall w e, In (RowE w e) (reg_rows g) -> exists w0 rp, let l := rc_tlang (rep_core rp) in
    In (RowR w0 rp) (reg_rows g) /\ repid rp = ec_target (ev_core e) /\ KnownE p pi g e rp l /\
    (~ RevK pi g (ec_key (ev_core e)) -> TrustE p pi g w e rp l)).
Proof.
  intro P. split; intros w x I; pose proof (published_acts _ _ P _ I) as A.
  - exact (proj2 A).
  - destruct A as (rp & ([w0 J] & Q & _) & KT). now exists w0, rp.
Qed.
(* In a registry that a device takes every negative report is an objection to the translation with its
   claim and language. *)
Theorem accepted_objection_acts now pi g w rp : PairFits s Hash n p now pi g ->
  In (RowR w rp) (reg_rows g) -> rc_verdict (rep_core rp) <> Accept ->
  Objection p pi g (rc_claim (rep_core rp)) (rc_tlang (rep_core rp)) w rp.
Proof.
  intros (_ & _ & _ & Ok & _) I V. split; [now split|]. split; [exact V|exact (proj2 (Ok _ I))].
Qed.

(* ---------- LAST ---------- *)
(* An Accept in force is dated after every negative report of its author on the same claim. *)
Theorem no_accept_after_an_objection now pi g d l a w rp : PairFits s Hash n p now pi g ->
  AccOn p pi g d l a -> In (RowR w rp) (reg_rows g) -> rc_verdict (rep_core rp) <> Accept ->
  rc_claim (rep_core rp) = rc_claim (rep_core a) ->
  rc_reviewer (rep_core rp) = rc_reviewer (rep_core a) ->
  rc_iss (rep_core rp) < rc_iss (rep_core a).
Proof.
  intros (_ & _ & _ & Ok & _) (w' & _ & _ & _ & _ & N) I V C W. apply Nat.nle_gt. intro L.
  apply N. exists w, rp. split; [exact I|]. split; [exact C|]. split; [exact W|].
  split; [exact V|]. split; [|now right].
  destruct (Ok _ I) as [_ [S (b & J & _)]]. split; [exact S|]. apply in_grants in J.
  destruct J as [J (E1 & _ & E3)]. now exists b.
Qed.

(* ---------- CHAIN ---------- *)
Lemma continues_itself pi g : Continues pi g pi g.
Proof. split; [exists []; symmetry; apply app_nil_r|]. split; apply S7_stays. Qed.
(* Revisions may be skipped: each one continues every earlier one. *)
Theorem revisions_compose pi1 g1 pi2 g2 pi3 g3 :
  Continues pi1 g1 pi2 g2 -> Continues pi2 g2 pi3 g3 -> Continues pi1 g1 pi3 g3.
Proof.
  intros ([x X] & A & E) ([y Y] & A' & E').
  assert (incl (reg_rows g1) (reg_rows g2)) as I by (rewrite X; apply incl_appl, incl_refl).
  split; [exists (x ++ y); now rewrite Y, X, app_assoc|].
  split; [exact (S7_composes _ _ _ _ _ I A A')|exact (S7_composes _ _ _ _ _ I E E')].
Qed.
(* The way back is refused unless the rows and the lists are the same. *)
Theorem no_way_back pi g pi' g' : Continues pi g pi' g' -> Continues pi' g' pi g ->
  reg_rows g' = reg_rows g /\ auth pi' = auth pi /\ reg_editors g' = reg_editors g.
Proof.
  intros ([x R] & A & E) ([y R'] & A' & E'). split; [|split].
  - pose proof (f_equal (@length RegRow) R) as L. pose proof (f_equal (@length RegRow) R') as L'.
    rewrite length_app in L, L'.
    destruct x; [now rewrite R, app_nil_r|cbn [length] in L; lia].
  - exact (S7_no_way_back _ _ _ _ A A').
  - exact (S7_no_way_back _ _ _ _ E E').
Qed.

(* ---------- RECV ---------- *)
Lemma pairs_snoc {A} (R : A -> A -> Prop) l x : ForallOrdPairs R l ->
  (forall y, In y l -> R y x) -> ForallOrdPairs R (l ++ [x]).
Proof.
  induction 1 as [|a l F _ IH]; intro H; cbn [app]; [repeat constructor|]. constructor.
  - apply Forall_app. split; [exact F|]. constructor; [apply H; now left|constructor].
  - apply IH. intros y I. apply H. now right.
Qed.
Lemma step_fits now pi g pi' g' : PairFits s Hash n p now pi g ->
  Step s Hash n p pi g pi' g' -> By now g' -> PairFits s Hash n p now pi' g'.
Proof.
  intros (P & O & F & Ok & _) St. pose proof (proj1 (step_keeps _ _ _ _ St) Ok) as Ok'.
  destruct St as [pi g x _ [Fo _]|pi g pi' g' P' O' R _ _]; intro B.
  - split; [exact P|]. split; [exact O|]. split; [now apply pairs_snoc|]. now split.
  - split; [exact P'|]. split; [exact O'|]. split; [now rewrite R|]. now split.
Qed.
Lemma step_continues pi g pi' g' : Step s Hash n p pi g pi' g' -> Continues pi g pi' g'.
Proof.
  intros [pi1 g1 x _ _|pi1 g1 pi2 g2 _ _ R Sa Se].
  - split; [now exists [x]|]. split; apply S7_stays.
  - split; [exists []; now rewrite R, app_nil_r|]. now split.
Qed.
Lemma later_shrinks now pi g pi' g' : Continues pi g pi' g' -> By now g' -> By now g.
Proof. intros ([new R] & _) B x I. apply B. rewrite R. apply in_or_app. now left. Qed.
(* A device with any pair that it has taken takes every pair that the issuer reaches from it. *)
Theorem later_pair_is_received now0 now pi g pi' g' : PairFits s Hash n p now0 pi g ->
  Reachable s Hash n p pi g pi' g' -> By now g' ->
  PairFits s Hash n p now pi' g' /\ Continues pi g pi' g'.
Proof.
  intros F L B.
  assert (Continues pi g pi' g') as C.
  { clear B. induction L as [|pi1 g1 pi2 g2 _ IH St]; [apply continues_itself|].
    exact (revisions_compose _ _ _ _ _ _ IH (step_continues _ _ _ _ St)). }
  split; [|exact C].
  assert (PairFits s Hash n p now pi g) as F'.
  { destruct F as (P & O & D & Ok & _). split; [exact P|]. split; [exact O|].
    split; [exact D|]. split; [exact Ok|]. exact (later_shrinks _ _ _ _ _ C B). }
  clear C F. induction L as [|pi1 g1 pi2 g2 _ IH St]; [exact F'|].
  apply (step_fits now pi1 g1); [|exact St|exact B].
  exact (IH (later_shrinks _ _ _ _ _ (step_continues _ _ _ _ St) B)).
Qed.
(* A new installation takes every published pair. *)
Theorem published_is_received now pi g : Published s Hash n p pi g -> By now g ->
  PairFits s Hash n p now pi g.
Proof.
  intros (pi0 & g0 & P & O & R & L) B.
  refine (proj1 (later_pair_is_received 0 now pi0 g0 pi g _ L B)).
  split; [exact P|]. split; [exact O|]. unfold By. rewrite R. split; [constructor|]. now split.
Qed.

(* ---------- Published pairs ---------- *)
Lemma step_pid pi g pi' g' : Step s Hash n p pi g pi' g' -> reg_ppid g' = policy_id pi'.
Proof. now intros [? ? ? Q _|? ? ? ? Q _ _ _ _]. Qed.
Lemma reachable_pid pi g pi' g' : Reachable s Hash n p pi g pi' g' ->
  reg_ppid g = policy_id pi -> reg_ppid g' = policy_id pi'.
Proof. intros [|? ? ? ? _ S] Q; [exact Q|exact (step_pid _ _ _ _ S)]. Qed.
Lemma published_row pi g x : Published s Hash n p pi g -> Joins s Hash n p pi g x ->
  Published s Hash n p pi (with_row g x).
Proof.
  intros (pi0 & g0 & P & O & R & L) J. exists pi0, g0. split; [exact P|]. split; [exact O|].
  split; [exact R|].
  exact (one_more _ _ _ _ _ _ _ _ _ _ L (a_row _ _ _ _ _ _ _ (reachable_pid _ _ _ _ L P) J)).
Qed.
Lemma published_empty pi g : reg_ppid g = policy_id pi -> Owned pi g -> reg_rows g = [] ->
  Published s Hash n p pi g.
Proof.
  intros P O R. exists pi, g. split; [exact P|]. split; [exact O|].
  split; [exact R|apply the_same].
Qed.
End Rows.

(* ---------- EXIT ---------- *)
(* No state of the registry is final. A new editor withdraws every objection to the translation, then a
   reviewer without reports accepts it. The new entries last from the date of the Accept to its end. *)
Section Exit.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (p : ReviewParams).
Variables (pi : Policy) (g : Registry) (cc : CC) (t : Time).
(* The editor and its key, the Accept, the pid of the new policy, the signatures of the events by their
   targets. *)
Variables (er : ReviewerId) (ek : KeyId) (a : Report) (id : PolicyId) (sign : ReportId -> Bytes).
Local Abbreviation c := (rep_core a).
Local Abbreviation rows := (reg_rows g).

Definition exit_entry (who : ReviewerId) (k : KeyId) (x : ProtoId) : AuthEntry :=
  mkAuthEntry who k x Any (rc_iss c) (rc_exp c) None.
(* The negative reports on the claim, their addresses and objection_protos, each once. *)
Definition against : list Report := flat_map (fun x => match x with
  | RowR _ r => if id_eq_dec (rc_claim (rep_core r)) (rv_claim p cc) then
      match rc_verdict (rep_core r) with Accept => [] | _ => [r] end else []
  | RowE _ _ => [] end) rows.
Definition targets : list ReportId := nodup id_eq_dec (map repid against).
Definition objection_protos : list ProtoId :=
  nodup id_eq_dec (map (fun r => rc_proto (rep_core r)) against).
Definition new_editors : list AuthEntry := map (exit_entry er ek) objection_protos.
Definition exit_policy : Policy :=
  reissue pi id (auth pi ++ [exit_entry (rc_reviewer c) (rc_key c) (rc_proto c)]).
Definition withdrawal_core (i : ReportId) : EventCore :=
  mkEventCore i Withdraw er ek (rc_iss c) (rc_why c).
Definition withdrawal (i : ReportId) : Event := mkEvent (withdrawal_core i) (sign i).
Definition withdrawals (l : list ReportId) : list RegRow :=
  map (fun i => RowE (rc_iss c) (withdrawal i)) l.
Definition exit_with (new : list RegRow) : Registry :=
  mkRegistry id (reg_editors g ++ new_editors) (rows ++ new).
Definition exit_registry : Registry := exit_with (withdrawals targets ++ [RowR (rc_iss c) a]).

Hypothesis one_owner : Owned pi g.
Hypothesis after_all : After rows (rc_iss c).
Hypothesis it_lasts : rc_iss c < rc_exp c.
Hypothesis t_before_end : t < rc_exp c.
Hypothesis editor_signs :
  forall i, In i targets -> rv_sig_ok p ek (BodyE (withdrawal_core i)) (sign i) = true.
Hypothesis its_address : repid a = report_id s Hash n c.
Hypothesis its_claim : rc_claim c = rv_claim p cc.
Hypothesis it_accepts : Accepts (cc_tlang cc) a.
Hypothesis reviewer_signs : rv_sig_ok p (rc_key c) (BodyR c) (rep_sig a) = true.
Hypothesis new_person :
  forall w r, In (RowR w r) rows -> rc_reviewer (rep_core r) <> rc_reviewer c.
Hypothesis other_key : rc_key c <> ek.
Hypothesis fresh_keys : forall b, In b (auth pi ++ reg_editors g) ->
  auth_key b <> ek /\ auth_key b <> rc_key c.
Hypothesis unused_keys : forall x, In x rows -> row_key x <> ek /\ row_key x <> rc_key c.
Hypothesis new_address : forall w r, In (RowR w r) rows -> repid r <> repid a.
Hypothesis unnamed_address :
  forall w e, In (RowE w e) rows -> ec_target (ev_core e) <> repid a.

Lemma against_in r : In r against <-> exists w, In (RowR w r) rows /\
  rc_claim (rep_core r) = rv_claim p cc /\ rc_verdict (rep_core r) <> Accept.
Proof.
  unfold against. rewrite in_flat_map. split.
  - intros [[w x|w e] [I J]]; [|destruct J].
    destruct (id_eq_dec _ _) as [E|]; [|destruct J].
    destruct (rc_verdict (rep_core x)) eqn:V; [destruct J| |]; destruct J as [<-|[]];
      exists w; rewrite V; now split.
  - intros (w & I & E & V). exists (RowR w r). split; [exact I|].
    destruct (id_eq_dec _ _) as [_|N]; [|contradiction].
    destruct (rc_verdict _); [easy|now left|now left].
Qed.
Lemma target_in r : In r against -> In (repid r) targets.
Proof. intro I. apply nodup_In. now apply in_map. Qed.

(* ---------- The new entries ---------- *)
Lemma nothing_revoked k new : k = ek \/ k = rc_key c -> ~ RevK exit_policy (exit_with new) k.
Proof.
  intros K [b [I [E R]]].
  cbn [exit_policy reissue auth exit_with reg_editors] in I. rewrite !in_app_iff in I.
  assert (In b (auth pi ++ reg_editors g) -> False) as Old.
  { intro J. destruct (fresh_keys b J). destruct K; congruence. }
  destruct I as [[I|[<-|[]]]|[I|I]].
  - apply Old, in_or_app. now left.
  - now apply R.
  - apply Old, in_or_app. now right.
  - apply in_map_iff in I. destruct I as (x & <- & _). now apply R.
Qed.
Lemma no_old_grant L k who x : (forall b, In b L -> auth_key b <> k) -> grants L who x k = [].
Proof.
  intro N. destruct (grants L who x k) as [|b M] eqn:E; [reflexivity|]. exfalso.
  assert (In b (grants L who x k)) as I by (rewrite E; now left).
  apply in_grants in I. destruct I as [I (_ & _ & K)]. exact (N b I K).
Qed.
Lemma one_seat who k x l : NoDup l -> In x l ->
  grants (map (exit_entry who k) l) who x k = [exit_entry who k x].
Proof.
  intros D I. induction D as [|z l N D IH]; [destruct I|]. unfold grants in *. cbn [map filter].
  destruct (holds_dec who x k (exit_entry who k z)) as [(_ & E & _)|H].
  - cbn in E. subst z. f_equal. fold (grants (map (exit_entry who k) l) who x k).
    destruct (grants (map (exit_entry who k) l) who x k) as [|b M] eqn:Q; [reflexivity|]. exfalso.
    assert (In b (grants (map (exit_entry who k) l) who x k)) as J by (rewrite Q; now left).
    apply in_grants in J. destruct J as [J (_ & E & _)]. apply in_map_iff in J.
    destruct J as (z & <- & J). cbn in E. now subst z.
  - destruct I as [->|I]; [exfalso; apply H; now repeat split|]. now apply IH.
Qed.
Lemma grants_app L M who x k : grants (L ++ M) who x k = grants L who x k ++ grants M who x k.
Proof. apply filter_app. Qed.
Lemma editor_trusted new r l : In r against -> Trusted exit_policy (exit_with new)
  (reg_editors (exit_with new)) er (rc_proto (rep_core r)) ek l (rc_iss c).
Proof.
  intro A. exists (exit_entry er ek (rc_proto (rep_core r))). split.
  { cbn [exit_with reg_editors]. rewrite grants_app, no_old_grant.
    2: { intros b J. apply fresh_keys, in_or_app. now right. }
    apply one_seat; [apply NoDup_nodup|]. apply nodup_In.
    now apply (in_map (fun r => rc_proto (rep_core r))). }
  split; [exact I|]. split; [now split|]. apply nothing_revoked. now left.
Qed.
Lemma reviewer_trusted new l : TrustR p exit_policy (exit_with new) (rc_iss c) a l.
Proof.
  split; [exact reviewer_signs|]. exists (exit_entry (rc_reviewer c) (rc_key c) (rc_proto c)). split.
  { cbn [exit_policy reissue auth]. rewrite grants_app, no_old_grant.
    2: { intros b J. apply fresh_keys, in_or_app. now left. }
    apply (one_seat _ _ _ [rc_proto c]); [constructor; [easy|constructor]|now left]. }
  split; [exact I|]. split; [now split|]. apply nothing_revoked. now right.
Qed.
Lemma withdrawal_trusted new r l : In r against ->
  TrustE p exit_policy (exit_with new) (rc_iss c) (withdrawal (repid r)) r l.
Proof.
  intro A. split; [now apply editor_signs, target_in|]. exists (reg_editors (exit_with new)).
  split; [now right|]. now apply editor_trusted.
Qed.
Lemma owners new : Owned exit_policy (exit_with new).
Proof.
  assert (forall b, In b (auth exit_policy ++ reg_editors (exit_with new)) ->
    In b (auth pi ++ reg_editors g) \/ (auth_key b = rc_key c /\ auth_reviewer b = rc_reviewer c) \/
    (auth_key b = ek /\ auth_reviewer b = er)) as Kind.
  { intros b I. cbn [exit_policy reissue auth exit_with reg_editors] in I. rewrite !in_app_iff in I.
    destruct I as [[I|[<-|[]]]|[I|I]].
    - left. apply in_or_app. now left.
    - right. now left.
    - left. apply in_or_app. now right.
    - apply in_map_iff in I. destruct I as (x & <- & _). right. now right. }
  intros b b' B B' E.
  destruct (Kind b B) as [O|[[K1 R1]|[K1 R1]]], (Kind b' B') as [O'|[[K2 R2]|[K2 R2]]];
    try congruence; [now apply one_owner|..]; exfalso;
    try (destruct (fresh_keys b O); congruence); try (destruct (fresh_keys b' O'); congruence).
Qed.

(* ---------- The steps of the issuer ---------- *)
Lemma lists_change : Step s Hash n p pi g exit_policy (exit_with []).
Proof.
  apply the_lists; [reflexivity|apply owners|cbn; now rewrite app_nil_r| |].
  - exists (auth pi), [exit_entry (rc_reviewer c) (rc_key c) (rc_proto c)]. split; [reflexivity|].
    split; [split; [apply kept_all|]|].
    + now intros b [<-|[]].
    + split; [constructor; [easy|constructor]|]. intros b [<-|[]]. apply no_old_grant.
      intros b J. apply fresh_keys, in_or_app. now left.
  - exists (reg_editors g), new_editors. split; [reflexivity|].
    split; [split; [apply kept_all|]|split].
    + intros b I. apply in_map_iff in I. now destruct I as (x & <- & _).
    + unfold new_editors. rewrite map_map. apply Injective_map_NoDup; [|apply NoDup_nodup].
      intros x z E. now injection E.
    + intros b I. apply in_map_iff in I. destruct I as (x & <- & _). apply no_old_grant.
      intros b J. apply fresh_keys, in_or_app. now right.
Qed.
Lemma follows_old z x : In z rows -> row_w x = rc_iss c ->
  row_key x = ek \/ row_key x = rc_key c -> Follows z x.
Proof.
  intros I E K. pose proof (after_all z I) as L. destruct (unused_keys z I) as [N1 N2].
  split; [lia|]. destruct z as [w1 r1|w1 e1], x as [w2 r2|w2 e2]; cbn in *; intro Q;
    (discriminate Q || (injection Q as Q; rewrite <- Q in K; destruct K; congruence)).
Qed.
Lemma withdrawals_join l l' : targets = l ++ l' ->
  Reachable s Hash n p pi g exit_policy (exit_with (withdrawals l)) ->
  Reachable s Hash n p pi g exit_policy (exit_with (withdrawals targets)).
Proof.
  revert l. induction l' as [|i l' IH]; intros l E L; [now rewrite E, app_nil_r|].
  apply (IH (l ++ [i])); [now rewrite <- app_assoc|].
  assert (exit_with (withdrawals (l ++ [i])) =
    with_row (exit_with (withdrawals l)) (RowE (rc_iss c) (withdrawal i))) as ->.
  { unfold exit_with, with_row, withdrawals. cbn [reg_ppid reg_editors reg_rows].
    now rewrite map_app, app_assoc. }
  apply (one_more _ _ _ _ _ _ _ _ _ _ L), a_row; [reflexivity|].
  assert (NoDup targets) as ND by apply NoDup_nodup.
  assert (In i targets) as I by (rewrite E; apply in_or_app; right; now left).
  apply nodup_In, in_map_iff in I. destruct I as (r & Q & A).
  pose proof (proj1 (against_in r) A) as (w0 & J & _). split.
  - intros z Z. cbn [exit_with reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
    + apply follows_old; [exact Z|reflexivity|now left].
    + apply in_map_iff in Z. destruct Z as (j & <- & Z). split; [apply Nat.le_refl|]. cbn. intro F.
      injection F as ->. rewrite E in ND. apply NoDup_remove_2 in ND. apply ND, in_or_app. now left.
  - exists r. split; [|rewrite <- Q; now apply withdrawal_trusted].
    split; [|split; [exact Q|discriminate]]. exists w0. apply in_or_app. now left.
Qed.
Lemma exit_is_reachable : Reachable s Hash n p pi g exit_policy exit_registry.
Proof.
  assert (exit_registry = with_row (exit_with (withdrawals targets)) (RowR (rc_iss c) a)) as ->.
  { unfold exit_registry, exit_with, with_row. cbn [reg_ppid reg_editors reg_rows].
    now rewrite app_assoc. }
  refine (one_more _ _ _ _ _ _ _ _ _ _ (withdrawals_join [] targets eq_refl _)
    (a_row _ _ _ _ _ _ _ _ _)).
  - exact (one_more _ _ _ _ _ _ _ _ _ _ (the_same _ _ _ _ _ _) lists_change).
  - reflexivity.
  - split.
    + intros z Z. cbn [exit_with reg_rows] in Z. apply in_app_or in Z. destruct Z as [Z|Z].
      * apply follows_old; [exact Z|reflexivity|now right].
      * apply in_map_iff in Z. destruct Z as (j & <- & _).
        split; [apply Nat.le_refl|intro Q; discriminate Q].
    + split; [split; [exact its_address|intros _; now split]|]. split; [apply reviewer_trusted|].
      intros _ (w' & o & Z & _ & N & _). cbn [exit_with reg_rows] in Z. apply in_app_or in Z.
      destruct Z as [Z|Z]; [exact (new_person w' o Z N)|]. apply in_map_iff in Z.
      destruct Z as (j & F & _). discriminate F.
Qed.

(* ---------- The status ---------- *)
Lemma exit_row x : In x (reg_rows exit_registry) -> In x rows \/
  (exists i, In i targets /\ x = RowE (rc_iss c) (withdrawal i)) \/ x = RowR (rc_iss c) a.
Proof.
  cbn [exit_registry exit_with reg_rows]. rewrite !in_app_iff.
  intros [I|[I|[I|[]]]]; [now left| |now right; right].
  apply in_map_iff in I. destruct I as (i & <- & I). right. left. now exists i.
Qed.
Lemma nothing_against r : ~ Neg p exit_policy cc exit_registry r.
Proof.
  intros [[w [[I C] [V _]]] N]. apply N. clear N.
  apply exit_row in I. destruct I as [I|[(i & _ & E)|E]]; [|discriminate E|].
  2: { injection E as _ ->. now destruct V, it_accepts. }
  assert (In r against) as A by (apply against_in; now exists w).
  exists (rc_iss c), (withdrawal (repid r)). split; [split; [|reflexivity]|].
  - cbn [exit_registry exit_with reg_rows]. rewrite !in_app_iff. right. left.
    apply (in_map (fun i => RowE (rc_iss c) (withdrawal i))). now apply target_in.
  - split; [now apply withdrawal_trusted|now left].
Qed.
Lemma the_accept_is_on : ValidAcc p exit_policy cc t exit_registry a.
Proof.
  split; [|exact t_before_end]. exists (rc_iss c). split; [split; [|exact its_claim]|].
  { cbn [exit_registry exit_with reg_rows]. rewrite !in_app_iff. right. right. now left. }
  split; [exact it_accepts|]. split; [apply reviewer_trusted|]. split.
  - intros (w & e & [J E] & _). apply exit_row in J.
    destruct J as [J|[(i & J & Q)|Q]]; [exact (unnamed_address w e J E)| |discriminate Q].
    injection Q as _ ->. cbn in E. subst i. apply nodup_In, in_map_iff in J.
    destruct J as (r & Q & A). apply against_in in A. destruct A as (w0 & A & _).
    exact (new_address w0 r A Q).
  - intros (w & r & J & _ & Q & V & _). apply exit_row in J.
    destruct J as [J|[(i & _ & X)|X]]; [exact (new_person w r J Q)|discriminate X|].
    injection X as _ ->. now destruct V, it_accepts.
Qed.
(* Only the pid and the reviewers of the policy change, and the pid is any. *)
Lemma exit_is_reviewed : Reachable s Hash n p pi g exit_policy exit_registry /\
  exists V, Status p exit_policy (Some exit_registry) cc t (Admitted_as (Reviewed V)) /\
    In (rc_proto c, repid a) V.
Proof.
  split; [exact exit_is_reachable|].
  destruct (one_branch p exit_policy (Some exit_registry) cc t) as (st & S & _).
  assert (Has exit_policy (Some exit_registry) exit_registry) as Hg by now split.
  destruct st as [[]|[|V]].
  - exfalso. apply S. now exists exit_registry.
  - exfalso. destruct S as (h & Hh & r & N). rewrite (has_one _ _ _ _ Hh Hg) in N.
    exact (nothing_against r N).
  - exfalso. destruct S as (h & Hh & _ & N). apply N. rewrite (has_one _ _ _ _ Hh Hg). exists a.
    exact the_accept_is_on.
  - exists V. split; [exact S|]. destruct S as (h & Hh & _ & _ & _ & M). apply M.
    rewrite (has_one _ _ _ _ Hh Hg). exists a. split; [exact the_accept_is_on|reflexivity].
Qed.
End Exit.

(* The editor signs finitely many events, so one signature for each is enough. *)
Lemma signatures (P : ReportId -> Bytes -> Prop) l : (forall i, exists sg, P i sg) ->
  exists f, forall i, In i l -> P i (f i).
Proof.
  intro H. induction l as [|i l [f F]]; [now exists (fun _ => [])|]. destruct (H i) as [sg K].
  exists (fun j => if id_eq_dec j i then sg else f j). intros j J.
  destruct (id_eq_dec j i) as [->|N]; [exact K|]. destruct J as [->|J]; [easy|now apply F].
Qed.

Theorem the_translation_is_reviewed_again s Hash n p pi g cc t er ek a : let c := rep_core a in
  Owned pi g ->
  (* The date of the Accept is after every row, its end after the date and after t. *)
  After (reg_rows g) (rc_iss c) -> rc_iss c < rc_exp c -> t < rc_exp c ->
  (* The editor er can sign any event with the key ek. *)
  (forall e, ec_actor e = er -> ec_key e = ek ->
    exists sg, rv_sig_ok p ek (BodyE e) sg = true) ->
  (* a is a signed Accept of cc by a reviewer who has no report in the registry. *)
  repid a = report_id s Hash n c -> rc_claim c = rv_claim p cc -> Accepts (cc_tlang cc) a ->
  rv_sig_ok p (rc_key c) (BodyR c) (rep_sig a) = true ->
  (forall w r, In (RowR w r) (reg_rows g) -> rc_reviewer (rep_core r) <> rc_reviewer c) ->
  (* The two keys are different and new. *)
  rc_key c <> ek ->
  (forall b, In b (auth pi ++ reg_editors g) -> auth_key b <> ek /\ auth_key b <> rc_key c) ->
  (forall x, In x (reg_rows g) -> row_key x <> ek /\ row_key x <> rc_key c) ->
  (* The address of a is new. *)
  (forall w r, In (RowR w r) (reg_rows g) -> repid r <> repid a) ->
  (forall w e, In (RowE w e) (reg_rows g) -> ec_target (ev_core e) <> repid a) ->
  exists pi' g' V, Reachable s Hash n p pi g pi' g' /\
    Status p pi' (Some g') cc t (Admitted_as (Reviewed V)) /\ In (rc_proto c, repid a) V.
Proof.
  intros c O A L T Es Ad Cl Ac Rs P K Fk Uk Na Ua.
  destruct (signatures (fun i sg => rv_sig_ok p ek (BodyE (withdrawal_core er ek a i)) sg = true)
    (targets p g cc)) as [sign Sg]; [intro i; now apply Es|].
  destruct (exit_is_reviewed s Hash n p pi g cc t er ek a (policy_id pi) sign) as [R [V [S I]]];
    try assumption; [].
  now exists (exit_policy pi a (policy_id pi)), (exit_registry p g cc er ek a (policy_id pi) sign), V.
Qed.
