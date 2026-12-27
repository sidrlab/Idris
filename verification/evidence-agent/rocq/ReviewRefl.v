(* W9. CALC and ONE: accs, negs, st_b and end_b compute the force, the status and the end of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), and exactly one status holds. For
   every registry and every parameter. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types GenericSpec
  GenericAlg GenericRefl OrderInstances ManifestAlg ManifestRefl InputSpec ReviewSpec AdmissibleB ReviewAlg.
Import ListNotations.

(* ---------- Authority ---------- *)
Lemma in_grants L who pr k a : In a (grants L who pr k) <-> In a L /\ Holds who pr k a.
Proof. unfold grants. rewrite filter_In. destruct (holds_dec who pr k a); intuition discriminate. Qed.
Lemma no_grants L who pr k : grants L who pr k = [] <-> forall b, In b L -> ~ Holds who pr k b.
Proof.
  split.
  - intros E b I H. assert (In b (grants L who pr k)) as J by now apply in_grants. now rewrite E in J.
  - intro N. destruct (grants L who pr k) as [|b M] eqn:E; [reflexivity|]. exfalso.
    assert (In b (grants L who pr k)) as J by (rewrite E; now left). apply in_grants in J. now apply (N b).
Qed.
Lemma knownb_ref L who pr k l : knownb L who pr k l = true <-> Known L who pr k l.
Proof.
  unfold knownb, Known. rewrite existsb_exists. split; intros [a [I C]]; exists a;
    (split; [exact I|now apply mb_ref]).
Qed.
Lemma revkb_ref pi g k : revkb pi g k = true <-> RevK pi g k.
Proof.
  unfold revkb, RevK. rewrite existsb_exists. split; intros [a [I C]]; exists a;
    (split; [exact I|]).
  - apply andb_true_iff in C. destruct C as [C D]. split; [now apply id_eqb_spec|].
    now destruct (auth_revoked a).
  - destruct C as [C D]. apply andb_true_iff. split; [now apply id_eqb_spec|].
    now destruct (auth_revoked a).
Qed.
Lemma trustedb_ref pi g L who pr k l w :
  trustedb pi g L who pr k l w = true <-> Trusted pi g L who pr k l w.
Proof.
  unfold trustedb, Trusted. destruct (grants L who pr k) as [|a [|b r]].
  - split; [easy|]. intros [x [E _]]. easy.
  - rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt.
    rewrite (mb_ref _ (auth_tl a) l). split.
    + intros [C [W V]]. exists a. repeat split; try easy.
      intro R. apply revkb_ref in R. congruence.
    + intros [x [E [C [W V]]]]. injection E as <-. repeat split; try easy.
      destruct (revkb pi g k) eqn:R; [|easy]. exfalso. now apply V, revkb_ref.
  - split; [easy|]. intros [x [E _]]. easy.
Qed.

(* ---------- CALC for the force ---------- *)
Section Force.
Variables (p : ReviewParams) (pi : Policy) (g : Registry) (d : Digest) (l : Lang).

Lemma reports_in f rp : In rp (reports g f) <->
  exists w, In (RowR w rp) (reg_rows g) /\ f w rp = true.
Proof.
  unfold reports. rewrite in_flat_map. split.
  - intros [[w r|w e] [I H]]; [|easy]. destruct (f w r) eqn:F; [|easy].
    destruct H as [->|[]]. now exists w.
  - intros [w [I F]]. exists (RowR w rp). split; [exact I|]. rewrite F. now left.
Qed.
Lemma acceptb_ref v : acceptb v = true <-> v = Accept.
Proof. destruct v; split; easy. Qed.
Lemma by_list_ref (f : list AuthEntry -> bool) (P : list AuthEntry -> Prop) e rp :
  (forall L, f L = true <-> P L) ->
  (by_list pi g f e rp = true <-> exists L, Right pi g e rp L /\ P L).
Proof.
  intro R. unfold by_list, Right. rewrite orb_true_iff, andb_true_iff, id_eqb_spec, !R. split.
  - intros [[A H]|H]; [exists (auth pi)|exists (reg_editors g)]; tauto.
  - intros [L [[[-> A]| ->] H]]; tauto.
Qed.
Lemma closing_ref rp : existsb (closesb p pi g l rp) (reg_rows g) = true <->
  exists w e, Named g w e rp /\ KnownE p pi g e rp l.
Proof.
  rewrite existsb_exists. split.
  - intros [[w r|w e] [I H]]; [easy|]. simpl in H.
    rewrite !andb_true_iff, id_eqb_spec in H. destruct H as [T [S B]].
    exists w, e. split; [now split|]. split; [exact S|]. revert B. apply by_list_ref.
    intro L. apply knownb_ref.
  - intros [w [e [[I T] [S B]]]]. exists (RowE w e). split; [exact I|]. simpl.
    rewrite !andb_true_iff, id_eqb_spec. split; [exact T|]. split; [exact S|].
    revert B. apply by_list_ref. intro L. apply knownb_ref.
Qed.
Lemma objectsb_ref w rp : In (RowR w rp) (reg_rows g) ->
  (objectsb p pi d l rp = true <-> Objection p pi g d l w rp).
Proof.
  intro I. unfold objectsb, Objection, Listed, KnownR, about, sigR.
  rewrite !andb_true_iff, negb_true_iff, id_eqb_spec, knownb_ref, <- not_true_iff_false, acceptb_ref.
  tauto.
Qed.
Lemma authenticb_ref rp : authenticb p pi rp = true <-> Authentic p pi rp.
Proof.
  unfold authenticb, Authentic, sigR. rewrite andb_true_iff, existsb_exists.
  apply and_iff_compat_l. split; intros [a [I H]]; exists a; (split; [exact I|]);
    now rewrite andb_true_iff, !id_eqb_spec in *.
Qed.
Lemma acceptsb_ref rp : acceptsb l rp = true <-> Accepts l rp.
Proof. unfold acceptsb, Accepts. now rewrite andb_true_iff, acceptb_ref, id_eqb_spec. Qed.
Lemma left_ref w rp : existsb (leavesb p pi w rp) (reg_rows g) = true <-> Disowned p pi g w rp.
Proof.
  assert (forall w' o, leavesb p pi w rp (RowR w' o) = true <->
    rc_claim (rep_core o) = rc_claim (rep_core rp) /\ rc_reviewer (rep_core o) = rc_reviewer (rep_core rp) /\
    rc_verdict (rep_core o) <> Accept /\ Authentic p pi o /\
    (w <= w' \/ rc_iss (rep_core rp) <= rc_iss (rep_core o))) as R.
  { intros w' o. cbn [leavesb]. now rewrite !andb_true_iff, orb_true_iff, !id_eqb_spec, negb_true_iff,
      <- not_true_iff_false, acceptb_ref, authenticb_ref, !Nat.leb_le. }
  rewrite existsb_exists. split.
  - intros [[w' o|w' e] [I H]]; [|easy]. exists w', o. split; [exact I|now apply R].
  - intros [w' [o [I H]]]. exists (RowR w' o). split; [exact I|now apply R].
Qed.
Lemma holdsb_ref w rp : In (RowR w rp) (reg_rows g) -> (holdsb p pi g d l w rp = true <->
  Listed g d w rp /\ Accepts l rp /\ TrustR p pi g w rp l /\
  ~ (exists w' e, Named g w' e rp /\ KnownE p pi g e rp l) /\ ~ Disowned p pi g w rp).
Proof.
  intro I. unfold holdsb, about, sigR, TrustR, Listed.
  rewrite !andb_true_iff, !negb_true_iff, id_eqb_spec, acceptsb_ref, trustedb_ref, <- !not_true_iff_false,
    closing_ref, left_ref. tauto.
Qed.
Lemma accs_ref rp : In rp (accs p pi g d l) <-> AccOn p pi g d l rp.
Proof.
  unfold accs. rewrite reports_in. split; intros [w H]; exists w.
  - now apply holdsb_ref.
  - assert (In (RowR w rp) (reg_rows g)) as I by apply H. split; [exact I|now apply holdsb_ref].
Qed.
Lemma answered_ref rp : existsb (answersb p pi g d l rp) (reg_rows g) = true <-> Answered p pi g d l rp.
Proof.
  rewrite existsb_exists. split.
  - intros [[w r|w e] [I H]]; [easy|]. simpl in H.
    rewrite !andb_true_iff, id_eqb_spec in H. destruct H as [T [S [B C]]].
    exists w, e. split; [now split|]. split; [split; [exact S|]|].
    + revert B. apply by_list_ref. intro L. apply trustedb_ref.
    + destruct (ec_act (ev_core e)) as [|n]; [now left|right].
      apply existsb_exists in C. destruct C as [a [J E]]. apply id_eqb_spec in E. subst n.
      exists a. split; [reflexivity|now apply accs_ref].
  - intros [w [e [[I T] [[S B] C]]]]. exists (RowE w e). split; [exact I|]. simpl.
    rewrite !andb_true_iff, id_eqb_spec. split; [exact T|]. split; [exact S|]. split.
    + revert B. apply by_list_ref. intro L. apply trustedb_ref.
    + destruct C as [->|[a [-> A]]]; [reflexivity|]. apply existsb_exists. exists a.
      split; [now apply accs_ref|now apply id_eqb_spec].
Qed.
Lemma negs_ref rp : In rp (negs p pi g d l) <-> NegOn p pi g d l rp.
Proof.
  unfold negs, NegOn. rewrite reports_in, <- answered_ref, not_true_iff_false. split.
  - intros [w [I H]]. apply andb_true_iff in H. rewrite negb_true_iff in H.
    split; [exists w; now apply objectsb_ref|easy].
  - intros [[w O] N]. assert (In (RowR w rp) (reg_rows g)) as I by apply O. exists w.
    split; [exact I|]. apply andb_true_iff. rewrite negb_true_iff.
    split; [now apply (objectsb_ref w)|exact N].
Qed.
End Force.

(* ---------- CALC for the status and ONE ---------- *)
Example the_order_of_pairs x y : PairLt x y = order_lt PairOrder x y := eq_refl.

Section StatusAt.
Variables (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time).

Lemma valid_pairs_ref g x : In x (valid_pairs p pi cc t g) <-> VSet p pi cc t g x.
Proof.
  unfold valid_pairs, VSet, ValidAcc. rewrite in_map_iff. split.
  - intros [rp [<- I]]. exists rp. apply filter_In in I. rewrite Nat.ltb_lt, accs_ref in I.
    now split.
  - intros [rp [A ->]]. exists rp. split; [reflexivity|]. apply filter_In.
    now rewrite Nat.ltb_lt, accs_ref.
Qed.

Lemma has_one g g' : Has pi rv g -> Has pi rv g' -> g = g'.
Proof. intros [E _] [E' _]. congruence. Qed.
Lemma no_neg g : negs p pi g (rv_claim p cc) (cc_tlang cc) = [] <-> ~ exists rp, Neg p pi cc g rp.
Proof.
  destruct (negs p pi g (rv_claim p cc) (cc_tlang cc)) as [|a r] eqn:E; split; try easy.
  - intros _ [rp N]. apply negs_ref in N. now rewrite E in N.
  - intro N. exfalso. apply N. exists a. apply negs_ref. rewrite E. now left.
Qed.

Lemma st_b_status : Status p pi rv cc t (st_b p pi rv cc t).
Proof.
  unfold st_b. destruct rv as [g|]; [|intros [g [E _]]; easy].
  destruct (id_eqb (reg_ppid g) (policy_id pi)) eqn:H.
  2: { intros [g' [E P]]. injection E as <-. apply id_eqb_spec in P. congruence. }
  assert (Has pi (Some g) g) as Hg by (split; [reflexivity|now apply id_eqb_spec]).
  destruct (negs p pi g (rv_claim p cc) (cc_tlang cc)) as [|a r] eqn:N.
  2: { exists g. split; [exact Hg|]. exists a. apply negs_ref. rewrite N. now left. }
  apply no_neg in N. pose proof (LG_1 PairOrder (valid_pairs p pi cc t g)) as [St In'].
  destruct (sort_uniq PairOrder (valid_pairs p pi cc t g)) as [|x V] eqn:S.
  - exists g. split; [exact Hg|]. split; [exact N|]. intros [rp A].
    apply (In' (entry_of rp)), valid_pairs_ref. now exists rp.
  - exists g. split; [exact Hg|]. split; [exact N|]. split; [easy|]. split; [exact St|].
    intro y. now rewrite In', valid_pairs_ref.
Qed.

Lemma vset_nonempty g : (exists x, VSet p pi cc t g x) <-> exists rp, ValidAcc p pi cc t g rp.
Proof.
  split; [intros [x [rp [A _]]]; now exists rp|]. intros [rp A]. exists (entry_of rp). now exists rp.
Qed.
Lemma status_unique s s' : Status p pi rv cc t s -> Status p pi rv cc t s' -> s = s'.
Proof.
  assert (forall g V, CanonSet PairLt V (VSet p pi cc t g) -> V <> [] ->
    exists rp, ValidAcc p pi cc t g rp) as Some_.
  { intros g V [_ I] N. apply vset_nonempty. destruct V as [|x V]; [easy|].
    exists x. apply I. now left. }
  destruct s as [[]|[|V]], s' as [[]|[|V']]; simpl; intros H H'; try reflexivity;
    try (destruct H as [g [Hg H]]); try (destruct H' as [g' [Hg' H']]);
    try (exfalso; solve [apply H; now exists g'|apply H'; now exists g]);
    pose proof (has_one g g' Hg Hg') as <-; try (exfalso; tauto).
  - exfalso. apply H, (Some_ g V'); tauto.
  - exfalso. apply H', (Some_ g V); tauto.
  - do 2 f_equal. apply (LG_2 PairLt (order_irrefl _ PairOrder) (order_trans _ PairOrder) V V' _
      (proj2 (proj2 H)) (proj2 (proj2 H'))).
Qed.

Theorem status_ref s : Status p pi rv cc t s <-> s = st_b p pi rv cc t.
Proof.
  split; [intro H; exact (status_unique s _ H st_b_status)|]. intros ->. exact st_b_status.
Qed.
Theorem one_branch : exists s, Status p pi rv cc t s /\ forall s', Status p pi rv cc t s' -> s' = s.
Proof. exists (st_b p pi rv cc t). split; [exact st_b_status|]. intros s' H. now apply status_ref. Qed.
End StatusAt.

(* ---------- CALC for the end ---------- *)
(* Of the listed ends those that lie after t are the ends of Ends. *)
Lemma ends_ref p pi rv cc t b : t < b -> (In b (acc_ends p pi rv cc) <-> Ends p pi rv cc t b).
Proof.
  intro L. unfold acc_ends. destruct rv as [g|].
  - destruct (id_eqb (reg_ppid g) (policy_id pi)) eqn:H.
    + apply id_eqb_spec in H. rewrite in_map_iff. split.
      * intros [rp [<- I]]. exists g, rp. split; [now split|]. split; [|reflexivity].
        split; [now apply accs_ref|exact L].
      * intros [g' [rp [[E _] [[A _] ->]]]]. injection E as <-. exists rp.
        split; [reflexivity|now apply accs_ref].
    + split; [easy|]. intros [g' [rp [[E P] _]]]. injection E as <-.
      apply id_eqb_spec in P. congruence.
  - split; [easy|]. intros [g' [rp [[E _] _]]]. easy.
Qed.
Lemma minok_future t cap (P Q : Time -> Prop) v :
  (forall b, t < b -> (P b <-> Q b)) -> MinOK t cap P v -> MinOK t cap Q v.
Proof.
  intros E [C [L M]]. split; [exact C|]. split.
  - intros b H T. apply L; [now apply E|exact T].
  - destruct M as [M|[H T]]; [now left|right]. split; [now apply E|exact T].
Qed.
Lemma end_ok p pi rv cc t cap : EndOK p pi rv cc t cap (end_b p pi rv cc t cap).
Proof.
  unfold EndOK. eapply minok_future; [|apply future_min_sound]. intros b L. now apply ends_ref.
Qed.
Lemma end_unique p pi rv cc t cap v w :
  EndOK p pi rv cc t cap v -> EndOK p pi rv cc t cap w -> v = w.
Proof. apply MinOK_unique. Qed.
(* EndOK is the least of cap and of Ends, as E0B.md writes it. *)
Lemma EndOK_is_min pb pi rv cc t cap v : EndOK pb pi rv cc t cap v <->
  (v = cap \/ Ends pb pi rv cc t v) /\ v <= cap /\ forall b, Ends pb pi rv cc t b -> v <= b.
Proof.
  assert (forall b, Ends pb pi rv cc t b -> t < b) as L by (now intros b (g & rp & _ & [_ L] & ->)).
  unfold EndOK, MinOK. split.
  - intros (A & B & [C|[C _]]); (split; [tauto|split; [exact A|auto]]).
  - intros ([C|C] & A & B); (split; [exact A|split; [auto|]]); [now left|right; auto].
Qed.
Theorem end_is_computed p pi rv cc t cap v : EndOK p pi rv cc t cap v <-> v = end_b p pi rv cc t cap.
Proof. split; [intro H; exact (end_unique _ _ _ _ _ _ _ _ H (end_ok _ _ _ _ _ _))|intros ->; apply end_ok]. Qed.
(* end_b = min({cap} ∪ Ends). *)
Corollary end_b_is_min p pi rv cc t cap : let v := end_b p pi rv cc t cap in
  (v = cap \/ Ends p pi rv cc t v) /\ v <= cap /\ forall b, Ends p pi rv cc t b -> v <= b.
Proof. apply EndOK_is_min, end_ok. Qed.
(* A translation without a review keeps its end. *)
Lemma end_unreviewed p pi rv cc t cap v : Status p pi rv cc t (Admitted_as Unreviewed_b) ->
  EndOK p pi rv cc t cap v -> v = cap.
Proof.
  intros [g [H [_ N]]] [_ [_ [E|[[g' [rp [H' [A _]]]] _]]]]; [exact E|]. exfalso. apply N.
  rewrite (has_one _ _ _ _ H H'). now exists rp.
Qed.
