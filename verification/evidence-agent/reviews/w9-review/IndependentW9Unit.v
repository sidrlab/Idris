(* Independent W9 definitions review at 19cf40af8a5068e99b129312e231d2513cbd839e. Not a W9 module.
   The relation Second is the second pass of E0B.md written with Status and the minimum, without a
   computed status. Part 1: ccOf, ι on the output. Part 2: the literal chain of 11 rows of T4r_b.
   Part 3: Meets has at most one unit. Part 4: every unit of the second pass has T4_b, T4c_b, T4r_b,
   the consequences and CONS. Part 5: observations. Part 6: STAB_b, T1′_b, T5_b on units of E0a. *)
From Stdlib Require Import List Arith Lia Permutation.
From Idris Require Import Types PolicyTypes PolicySpec PolicyRefl W2Types InputSpec InputRefl GenericSpec
  PepSpec SegSpec AdmissibleA AdmissibleAUnique GateA GateASound GateAComplete FirstFailureSpec
  FirstFailurePrefix FirstFailureRows FirstFailure T1Admissible TheoremsA T5Admissible StabA TheoremsW6
  ViewSpec HiQSpec ReviewSpec AdmissibleB ViewSpecB StatementsB T5AdmissibleB.
From Idris Require Import IndependentW9.
Import ListNotations.
Import PrefixNotations.

(* ================= 1. ccOf ================= *)
Theorem cc_same q ta st v : cc_b q (with_status ta st v) = cc_of q ta.
Proof. reflexivity. Qed.
Theorem cc_of_the_record id qr q r vT vD ta : AT8 id qr q r vT vD ta -> cc_of q ta = canonT q r (tr_segs ta).
Proof. intro A. unfold AT8 in A. rewrite A. reflexivity. Qed.
Theorem cc_of_the_record_b pb rv e id qr q r vT vD tr : AT8b pb rv e id qr q r vT vD tr ->
  cc_b q tr = canonT q r (trb_segs tr).
Proof. intros (A & _). rewrite A. reflexivity. Qed.

(* ================= 2. The chain of T4r_b, row by row ================= *)
Section Chain11.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (payload : Payload).
Variables (items : list ItemB) (i : nat) (id qr : PropId).
(* The rows TS2-TS8b do not read the items. *)
Let old := TS p e payload [] i id qr.
Definition pass11 (k : nat) (w w' : PrefixData) : Prop := match k, w with
  | 0, Start => exists j q, AT1b items i j qr q /\ w' = TBasis j q
  | 0, _ => False
  | 10, TSegments _ q _ _ r gs =>
      (exists st, Status pb (env_policy e) rv (canonT q r gs) (env_t e) (Admitted_as st)) /\ w' = w
  | 10, _ => False
  | S _, _ => k < 10 /\ Pass old k w w' end.
Definition fail11 (k : nat) (w : PrefixData) (why : ReasonB) : Prop := match k, w with
  | 0, Start => ~ (exists j q, AT1b items i j qr q) /\ why = Known_a missing_basis
  | 0, _ => False
  | 10, TSegments _ q _ _ r gs => exists o,
      Status pb (env_policy e) rv (canonT q r gs) (env_t e) (Withheld o) /\ why = By_review o
  | 10, _ => False
  | S _, _ => k < 10 /\ exists w0, Fail old k w w0 /\ why = Known_a w0 end.
Fixpoint prefix11 (k : nat) (w : PrefixData) : Prop := match k with
  | 0 => w = Start | S j => j < 11 /\ exists v, prefix11 j v /\ pass11 j v w end.
Definition first11 (why : ReasonB) : Prop := exists k, k < 11 /\ exists w, prefix11 k w /\ fail11 k w why.

Lemma quotes_basis j q : AT1 (quotes_of items) i j qr q <-> AT1b items i j qr q.
Proof.
  unfold AT1, AT1b, quotes_of. rewrite nth_error_map. split; intros (L & N); (split; [exact L|]).
  - destruct (nth_error items j) as [[a b [q'|tr|w]]|]; cbn in N; congruence.
  - rewrite N. reflexivity.
Qed.
Lemma pass_same k w w' : k < 10 -> (Pass (TS p e payload (quotes_of items) i id qr) k w w' <-> pass11 k w w').
Proof.
  intro L. destruct k as [|k].
  - destruct w; cbn; try tauto. split; intros (j & q & A & E); exists j, q; (split; [apply quotes_basis; exact A|exact E]).
  - assert (E : pass11 (S k) w w' <-> S k < 10 /\ Pass old (S k) w w').
    { do 9 (destruct k as [|k]; [reflexivity|]). lia. }
    rewrite E. split; [intro H; split; [exact L|exact H]|intros (_ & H); exact H].
Qed.
Lemma fail_same k w why : k < 10 -> (fail11 k w why <->
  exists w0, Fail (TS p e payload (quotes_of items) i id qr) k w w0 /\ why = Known_a w0).
Proof.
  intro L. destruct k as [|k].
  - destruct w; cbn; try (split; [tauto|intros (? & F & _); destruct F]). split.
    + intros (N & ->). exists missing_basis. split; [|reflexivity]. split; [|reflexivity].
      intros (j & q & A). apply N. exists j, q. apply quotes_basis. exact A.
    + intros (w0 & (N & ->) & ->). split; [|reflexivity]. intros (j & q & A). apply N. exists j, q.
      apply quotes_basis. exact A.
  - assert (E : fail11 (S k) w why <-> S k < 10 /\ exists w0, Fail old (S k) w w0 /\ why = Known_a w0).
    { do 9 (destruct k as [|k]; [reflexivity|]). lia. }
    rewrite E. split; [intros (_ & H); exact H|intro H; split; [exact L|exact H]].
Qed.
Lemma prefix_same k : k <= 10 -> forall w, prefix11 k w <-> Prefix (TS p e payload (quotes_of items) i id qr) k w.
Proof.
  induction k as [|k IH]; intros L w; [reflexivity|]. cbn [prefix11 Prefix].
  assert (B : row_count (TS p e payload (quotes_of items) i id qr) = 10) by reflexivity. rewrite B.
  split; intros (_ & v & P & Q); (split; [lia|]); exists v; (split; [apply IH; [lia|exact P]|]);
    apply pass_same; (exact Q || lia).
Qed.
Theorem First_b_literal why : First_b p pb e rv payload items i (ST id qr) why <-> first11 why.
Proof.
  unfold first11. destruct why as [w|w]; cbn [First_b ItemChain]; cbv zeta.
  - unfold First. change (row_count (TS p e payload (quotes_of items) i id qr)) with 10. split.
    + intros (k & L & x & P & F). exists k. split; [lia|]. exists x. split; [apply prefix_same; [lia|exact P]|].
      apply fail_same; [exact L|]. exists w. auto.
    + intros (k & L & x & P & F). destruct (Nat.eq_dec k 10) as [->|N].
      * exfalso. destruct x; cbn in F; try contradiction. destruct F as (o & _ & E). discriminate E.
      * assert (L' : k < 10) by lia. exists k. split; [exact L'|]. exists x.
        split; [apply prefix_same; [lia|exact P]|]. apply fail_same in F; [|exact L'].
        destruct F as (w0 & F & E). injection E as ->. exact F.
  - change (row_count (TS p e payload (quotes_of items) i id qr)) with 10. split.
    + intros (x & P & S). exists 10. split; [lia|]. exists x. split; [apply prefix_same; [lia|exact P]|].
      destruct x; cbn [TS9b] in S; try contradiction. exists w. auto.
    + intros (k & L & x & P & F). destruct (Nat.eq_dec k 10) as [->|N].
      * exists x. split; [apply prefix_same; [lia|exact P]|]. destruct x; cbn in F; try contradiction.
        destruct F as (o & S & E). injection E as ->. exact S.
      * exfalso. apply fail_same in F; [|lia]. destruct F as (w0 & _ & E). discriminate E.
Qed.
End Chain11.

(* ================= 3. Meets has at most one unit ================= *)
(* The chains agree when AT1 agrees. *)
Lemma row0_only p e pay I I' i id qr k w : 0 < k -> row_at (TS p e pay I i id qr) k w = row_at (TS p e pay I' i id qr) k w.
Proof. intro L. destruct k as [|k]; [lia|]. reflexivity. Qed.
Section Agree.
Variables (p : GateParams) (e : Env) (pay : Payload) (I I' : list Item) (i : nat) (id qr : PropId).
Hypothesis same : forall j q, AT1 I i j qr q <-> AT1 I' i j qr q.
Lemma prefix_agree k : forall w, Prefix (TS p e pay I i id qr) k w <-> Prefix (TS p e pay I' i id qr) k w.
Proof.
  induction k as [|k IH]; intro w; [reflexivity|]. cbn [Prefix].
  split; intros (B & v & P & Q); (split; [exact B|]); exists v; (split; [apply IH; exact P|]).
  - destruct k as [|k]; [|exact Q]. cbn [Prefix] in P. subst v. cbn in Q |- *.
    destruct Q as (j & q & A & E). exists j, q. split; [apply same; exact A|exact E].
  - destruct k as [|k]; [|exact Q]. cbn [Prefix] in P. subst v. cbn in Q |- *.
    destruct Q as (j & q & A & E). exists j, q. split; [apply same; exact A|exact E].
Qed.
Lemma first_agree why : First (TS p e pay I i id qr) why <-> First (TS p e pay I' i id qr) why.
Proof.
  split; intros (k & B & w & P & F); exists k; (split; [exact B|]); exists w;
    (split; [apply prefix_agree; exact P|]); (destruct k as [|k]; [|exact F]);
    cbn [Prefix] in P; subst w; cbn in F |- *; destruct F as (N & E); (split; [|exact E]);
    intros (j & q & A); apply N; exists j, q; apply same; exact A.
Qed.
End Agree.
Lemma First_b_agree p pb e rv pay I I' i s why :
  (forall j qr q, AT1b I i j qr q <-> AT1b I' i j qr q) ->
  (First_b p pb e rv pay I i s why <-> First_b p pb e rv pay I' i s why).
Proof.
  intro A. assert (B : forall qr j q, AT1 (quotes_of I) i j qr q <-> AT1 (quotes_of I') i j qr q).
  { intros qr j q. rewrite !quotes_basis. apply A. }
  destruct why as [w|w], s as [id ev off len pr|id qr|id tag body]; cbn [First_b ItemChain]; try reflexivity.
  - apply first_agree. apply B.
  - cbv zeta. split; intros (x & P & S); exists x; (split; [|exact S]).
    + exact (proj1 (prefix_agree p e pay _ _ i id qr (B qr) 10 x) P).
    + exact (proj2 (prefix_agree p e pay _ _ i id qr (B qr) 10 x) P).
Qed.
Lemma AdmT_b_agree p pb e rv pay I I' i s tr : (forall j qr q, AT1b I i j qr q <-> AT1b I' i j qr q) ->
  AdmT_b p pb e rv pay I i s tr -> AdmT_b p pb e rv pay I' i s tr.
Proof.
  intros A. destruct s as [| id qr |]; cbn [AdmT_b]; try contradiction.
  intros (j & q & b & tp & r & src & vT & vD & A1 & X). exists j, q, b, tp, r, src, vT, vD.
  split; [apply A; exact A1|exact X].
Qed.
Lemma aligned_b : forall items ss i x,
  map (fun x => (ib_pid x, ib_kind x)) items = map (fun s => (pid s, kind s)) ss ->
  nth_error items i = Some x -> exists s, nth_error ss i = Some s /\ pid s = ib_pid x /\ kind s = ib_kind x.
Proof.
  intros items ss i x M N. assert (E := f_equal (fun l => nth_error l i) M). cbn beta in E.
  rewrite !nth_error_map, N in E. cbn [option_map] in E.
  destruct (nth_error ss i) as [s|]; cbn [option_map] in E; [|discriminate E].
  injection E as P K. exists s. auto.
Qed.
Lemma list_ext {A} : forall l l' : list A, (forall i, nth_error l i = nth_error l' i) -> l = l'.
Proof.
  induction l as [|x l IH]; intros [|y l'] E; [reflexivity|discriminate (E 0)|discriminate (E 0)|].
  pose proof (E 0) as E0. cbn in E0. injection E0 as ->. f_equal. apply IH. intro i. exact (E (S i)).
Qed.

Theorem Meets_one p pb e rv u U U' : Meets p pb e rv u U -> Meets p pb e rv u U' -> U = U'.
Proof.
  intros (A & C & RU & RI) (A' & C' & RU' & RI').
  pose proof (T4r p e u) as (TU & _). pose proof (T4 p e u) as T.
  destruct (gate_a p e u) as [h items|w] eqn:G.
  2:{ transitivity (UnitWB (Known_a w)).
      - apply RU. exists w. split; [reflexivity|]. apply TU. reflexivity.
      - symmetry. apply RU'. exists w. split; [reflexivity|]. apply TU. reflexivity. }
  destruct (T h items eq_refl) as (sk & D & AU & _). assert (OK : G_ok p e u sk) by exact (conj D AU).
  clear T TU RU RU'.
  destruct (RI sk OK) as (h1 & l1 & E1 & H1 & M1 & R1). destruct (RI' sk OK) as (h2 & l2 & E2 & H2 & M2 & R2).
  destruct (C sk OK) as (h1' & l1' & E1' & Q1 & T1). destruct (C' sk OK) as (h2' & l2' & E2' & Q2 & T2).
  assert (h1' = h1 /\ l1' = l1) as (-> & ->) by (split; congruence).
  assert (h2' = h2 /\ l2' = l2) as (-> & ->) by (split; congruence).
  destruct (A h1 l1 E1) as (ska & Da & _ & _ & Ma & Ia). destruct (A' h2 l2 E2) as (skb & Db & _ & _ & Mb & Ib).
  assert (ska = sk) by congruence. assert (skb = sk) by congruence. subst ska skb.
  rewrite E1, E2. f_equal; [congruence|]. apply list_ext.
  enough (K : forall n i, i < n -> nth_error l1 i = nth_error l2 i) by (intro i; exact (K (S i) i (Nat.lt_succ_diag_r i))).
  induction n as [|n IH]; intros i L; [lia|].
  assert (AG : forall j qr q, AT1b l1 i j qr q <-> AT1b l2 i j qr q).
  { intros j qr q. unfold AT1b. split; intros (J & N); (split; [exact J|]); rewrite <- N; [symmetry|]; apply IH; lia. }
  destruct (nth_error (sk_items sk) i) as [s|] eqn:S.
  2:{ assert (LN : forall l, map (fun x => (ib_pid x, ib_kind x)) l = map (fun s => (pid s, kind s)) (sk_items sk) ->
        nth_error l i = None).
      { intros l M. destruct (nth_error l i) as [x|] eqn:X; [|reflexivity].
        destruct (aligned_b _ _ _ _ M X) as (s & S' & _). congruence. }
      rewrite (LN l1 M1), (LN l2 M2). reflexivity. }
  destruct (R1 i s S) as (x & X & F1). destruct (R2 i s S) as (y & Y & F2). rewrite X, Y. f_equal.
  destruct (aligned_b _ _ _ _ M1 X) as (s1 & S1 & P1 & K1). destruct (aligned_b _ _ _ _ M2 Y) as (s2 & S2 & P2 & K2).
  assert (s1 = s) by congruence. assert (s2 = s) by congruence. subst s1 s2.
  assert (DD : ib_dec x = ib_dec y).
  { assert (WW : forall w, ib_dec x = DWb w <-> ib_dec y = DWb w).
    { intro w. rewrite F1, F2. apply First_b_agree. exact AG. }
    destruct (ib_dec x) as [q|tr|w] eqn:DX.
    - pose proof (proj1 (Ia i x s X S) q DX) as AQ.
      destruct s as [id ev off len pr|id qr|id tag body]; cbn [AdmQ] in AQ; try contradiction.
      destruct (Q2 i _ _ _ _ _ S) as (y' & Y' & QQ). assert (y' = y) by congruence. subst y'.
      symmetry. apply QQ. exact AQ.
    - pose proof (proj1 (proj2 (Ia i x s X S)) tr DX) as AT.
      destruct s as [id ev off len pr|id qr|id tag body]; try (cbn [AdmT_b] in AT; contradiction).
      destruct (T2 i _ _ S) as (y' & Y' & TT). assert (y' = y) by congruence. subst y'.
      symmetry. apply TT. exact (AdmT_b_agree _ _ _ _ _ _ _ _ _ _ AG AT).
    - symmetry. apply WW. reflexivity. }
  destruct x, y; cbn in *; congruence.
Qed.

(* ================= 4. The second pass meets the definitions ================= *)
(* E0B.md, "Второй проход": dec_b with Status(s) and v = min({τ.vu} ∪ Ends), as a relation. *)
Definition Dec (pb : ReviewParams) (pi : Policy) (rv : option Registry) (t : Time) (items : list Item)
    (d : Decision) (d' : DecisionB) : Prop := match d with
  | DQ q => d' = DQb q
  | DW w => d' = DWb (Known_a w)
  | DT ta => exists q, In (mkItem (tr_qref ta) KQ (DQ q)) items /\ let cc := cc_of q ta in
      (exists w, Status pb pi rv cc t (Withheld w) /\ d' = DWb (By_review w)) \/
      (exists st v, Status pb pi rv cc t (Admitted_as st) /\
         (v = tr_vu ta \/ Ends pb pi rv cc t v) /\ v <= tr_vu ta /\ (forall b, Ends pb pi rv cc t b -> v <= b) /\
         d' = DTb (mkTransB (tr_pid ta) (tr_qref ta) (tr_rev ta) (tr_aoff ta) (tr_len ta) (tr_tlang ta)
           (tr_segs ta) st (tr_rid ta) (tr_prov ta) (tr_mver ta) (tr_gl ta) v)) end.
Definition Second (pb : ReviewParams) (pi : Policy) (rv : option Registry) (t : Time) (Ua : Unit) (Ub : UnitB)
    : Prop := match Ua with
  | UnitW w => Ub = UnitWB (Known_a w)
  | UnitOk h items => exists items', Ub = UnitOkB h items' /\ length items' = length items /\
      forall i x, nth_error items i = Some x -> exists d', nth_error items' i = Some (mkItemB (item_pid x) (item_kind x) d') /\
        Dec pb pi rv t items (item_dec x) d' end.

Lemma Ends_after pb pi rv cc t b : Ends pb pi rv cc t b -> t < b.
Proof. intros (g & rp & _ & (_ & V) & ->). exact V. Qed.
Lemma EndOK_min pb pi rv cc t cap v : (v = cap \/ Ends pb pi rv cc t v) -> v <= cap ->
  (forall b, Ends pb pi rv cc t b -> v <= b) -> EndOK pb pi rv cc t cap v.
Proof.
  intros X L A. split; [exact L|]. split; [intros b B _; exact (A b B)|].
  destruct X as [X|X]; [left; exact X|right; split; [exact X|exact (Ends_after _ _ _ _ _ _ X)]].
Qed.

Section Pass.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit) (Ub : UnitB).
Hypothesis S2 : Second pb (env_policy e) rv (env_t e) (gate_a p e u) Ub.

Lemma back_item h items items' i y : gate_a p e u = UnitOk h items -> Ub = UnitOkB h items' ->
  nth_error items' i = Some y -> exists x, nth_error items i = Some x /\ ib_pid y = item_pid x /\
    ib_kind y = item_kind x /\ Dec pb (env_policy e) rv (env_t e) items (item_dec x) (ib_dec y).
Proof.
  intros G E N. pose proof S2 as Z2. rewrite G in Z2. destruct Z2 as (l & E' & L & R). assert (l = items') by congruence. subst l.
  destruct (nth_error items i) as [x|] eqn:X.
  - exists x. split; [reflexivity|]. destruct (R i x X) as (d' & N' & D). rewrite N in N'. injection N' as ->. auto.
  - exfalso. apply nth_error_None in X. assert (i < length items') by (apply nth_error_Some; congruence). lia.
Qed.
Lemma basis_same h items items' : gate_a p e u = UnitOk h items -> Ub = UnitOkB h items' ->
  forall i j qr q, AT1b items' i j qr q <-> AT1 items i j qr q.
Proof.
  intros G E i j qr q. unfold AT1b, AT1. split; intros (L & N); (split; [exact L|]).
  - destruct (back_item _ _ _ _ _ G E N) as ([a b d] & X & P & K & D). cbn in P, K, D. subst a b.
    destruct d as [q'|ta|w]; cbn [Dec] in D; [congruence| |discriminate D].
    destruct D as (q' & _ & [(w & _ & Z)|(st & v & _ & _ & _ & _ & Z)]); discriminate Z.
  - pose proof S2 as Z2. rewrite G in Z2. destruct Z2 as (l & E' & _ & R). assert (l = items') by congruence. subst l.
    destruct (R j _ N) as (d' & X & D). cbn in D. subst d'. exact X.
Qed.
Lemma quote_only q x y items : Dec pb (env_policy e) rv (env_t e) items (item_dec x) (ib_dec y) ->
  (ib_dec y = DQb q <-> item_dec x = DQ q).
Proof.
  intro D. destruct (item_dec x) as [q'|ta|w]; cbn [Dec] in D.
  - rewrite D. split; congruence.
  - split; [|intro Z; discriminate Z]. destruct D as (q' & _ & [(w & _ & Z)|(st & v & _ & _ & _ & _ & Z)]); congruence.
  - rewrite D. split; intro Z; discriminate Z.
Qed.
Lemma reason_only w x y items : Dec pb (env_policy e) rv (env_t e) items (item_dec x) (ib_dec y) ->
  (ib_dec y = DWb (Known_a w) <-> item_dec x = DW w).
Proof.
  intro D. destruct (item_dec x) as [q'|ta|w']; cbn [Dec] in D.
  - rewrite D. split; intro Z; discriminate Z.
  - split; [|intro Z; discriminate Z]. destruct D as (q' & _ & [(w' & _ & Z)|(st & v & _ & _ & _ & _ & Z)]); congruence.
  - rewrite D. split; congruence.
Qed.

(* One quote with the pid of the basis. *)
Lemma one_quote h items i j qr q q' : gate_a p e u = UnitOk h items -> AT1 items i j qr q ->
  In (mkItem qr KQ (DQ q')) items -> q' = q.
Proof.
  intros G (_ & N) I. pose proof (T4 p e u) as T. rewrite G in T. apply admissible_items_nodup in T.
  apply nth_error_In in N. pose proof (ManifestRefl.nodup_map_unique _ _ item_pid items _ _ T I N eq_refl). congruence.
Qed.
(* AdmT_a and the second pass give AdmT_b, and back. *)
Lemma pass_adm h items items' i id qr ta st v : gate_a p e u = UnitOk h items -> Ub = UnitOkB h items' ->
  AdmT_a p e (pay u) items i (ST id qr) ta ->
  (exists q, In (mkItem (tr_qref ta) KQ (DQ q)) items /\ Status pb (env_policy e) rv (cc_of q ta) (env_t e) (Admitted_as st) /\
     EndOK pb (env_policy e) rv (cc_of q ta) (env_t e) (tr_vu ta) v) ->
  AdmT_b p pb e rv (pay u) items' i (ST id qr) (with_status ta st v).
Proof.
  intros G E A (q' & I & S & V). cbn [AdmT_a AdmT_b] in *.
  destruct A as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  assert (Q : tr_qref ta = qr) by (unfold AT8 in A8; rewrite A8; reflexivity). rewrite Q in I.
  pose proof (one_quote _ _ _ _ _ _ _ G A1 I). subst q'.
  exists j, q, b, tp, r, src, vT, vD. split; [apply (basis_same _ _ _ G E); exact A1|].
  split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
  pose proof (cc_of_the_record _ _ _ _ _ _ _ A8) as K. rewrite K in S, V. unfold AT8b. cbn [with_status trb_segs trb_st trb_vu].
  split; [|split; [exact S|]].
  - unfold AT8 in A8. rewrite A8. reflexivity.
  - assert (tr_vu ta = Nat.min (Nat.min vT vD) (q_vu q)) as <- by (unfold AT8 in A8; rewrite A8; reflexivity). exact V.
Qed.

Lemma same_unit h items' : Ub = UnitOkB h items' -> exists items, gate_a p e u = UnitOk h items /\
  length items' = length items /\ forall i x, nth_error items i = Some x ->
    exists d', nth_error items' i = Some (mkItemB (item_pid x) (item_kind x) d') /\
      Dec pb (env_policy e) rv (env_t e) items (item_dec x) d'.
Proof.
  intro E. pose proof S2 as Z2. destruct (gate_a p e u) as [h0 items|w]; cbn [Second] in Z2; [|congruence].
  destruct Z2 as (l & E' & L & R). rewrite E in E'. injection E' as <- <-. exists items. auto.
Qed.
Theorem second_admissible : Admissible_b p pb e rv u Ub.
Proof.
  intros h items' E. destruct (same_unit h items' E) as (items & G & L & R).
  pose proof (T4 p e u h items G) as (sk & D & AU & H & M & T). exists sk. split; [exact D|]. split; [exact AU|]. split; [exact H|].
  split.
  - rewrite <- M. apply list_ext. intro i. rewrite !nth_error_map. destruct (nth_error items i) as [x|] eqn:X.
    + destruct (R i x X) as (d' & -> & _). reflexivity.
    + apply nth_error_None in X. rewrite <- L in X. apply nth_error_None in X. rewrite X. reflexivity.
  - intros i y s Y S. destruct (back_item _ _ _ _ _ G E Y) as (x & X & P & K & DD).
    destruct (T i x s X S) as (TQ & TT & TX). split; [|split].
    + intros q Z. apply TQ. exact (proj1 (quote_only _ _ _ _ DD) Z).
    + intros tr Z. destruct (item_dec x) as [q|ta|w] eqn:DX; cbn [Dec] in DD; [congruence| |congruence].
      specialize (TT ta eq_refl). destruct s as [|id qr|]; try (cbn [AdmT_a] in TT; contradiction).
      destruct DD as (q & I & [(w & _ & W)|(st & v & ST & V1 & V2 & V3 & W)]); [congruence|].
      rewrite Z in W. injection W as ->. apply (pass_adm h items items' i id qr ta st v G E TT). exists q.
      split; [exact I|]. split; [exact ST|]. apply EndOK_min; assumption.
    + intros id tag body Z. rewrite (TX id tag body Z) in DD. exact DD.
Qed.
End Pass.

(* AT1-AT7 are a full prefix of TS1-TS8b. *)
Lemma full_prefix p e pay I i id qr j q b tp r src vT vD ta :
  AT1 I i j qr q -> AT2 p pay id b tp -> AT3 e tp r -> AT4 p e q tp r -> AT5 p r ta -> AT6 p e q src ta ->
  AT7 e q r vT vD -> Prefix (TS p e pay I i id qr) 10 (TSegments j q b tp r (tr_segs ta)).
Proof.
  intros A1 (A2 & B2 & C2) A3 ((A4 & B4) & C4) A5 (A6 & B6 & C6 & D6) (A7 & _ & B7 & _).
  assert (ST : forall k w w', k < 10 -> Prefix (TS p e pay I i id qr) k w -> Pass (TS p e pay I i id qr) k w w' ->
    Prefix (TS p e pay I i id qr) (S k) w') by (intros; eapply prefix_step; eauto).
  apply (ST 9 (TSegments j q b tp r (tr_segs ta))); [lia| |split; [exact B7|reflexivity]].
  apply (ST 8 (TSegments j q b tp r (tr_segs ta))); [lia| |split; [exact A7|reflexivity]].
  apply (ST 7 (TSegments j q b tp r (tr_segs ta))); [lia| |].
  2:{ split; [|reflexivity]. split; [exact A6|]. exists src. split; [exact (conj B6 C6)|exact D6]. }
  apply (ST 6 (TRecord j q b tp r)); [lia| |exists (tr_segs ta); split; [exact A5|reflexivity]].
  apply (ST 5 (TRecord j q b tp r)); [lia| |split; [exact B4|reflexivity]].
  apply (ST 4 (TRecord j q b tp r)); [lia| |split; [exact (conj A4 C4)|reflexivity]].
  apply (ST 3 (TPayload j q b tp)); [lia| |exists r; split; [exact A3|reflexivity]].
  apply (ST 2 (TBytes j q b)); [lia| |exists tp; split; [exact C2|reflexivity]].
  apply (ST 1 (TBasis j q)); [lia| |split; [exact A2|exists b; split; [exact B2|reflexivity]]].
  apply (ST 0 Start); [lia|reflexivity|exists j, q; split; [exact A1|reflexivity]].
Qed.

Section Pass2.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit) (Ub : UnitB).
Hypothesis S2 : Second pb (env_policy e) rv (env_t e) (gate_a p e u) Ub.
Lemma second_ok sk : G_ok p e u sk -> exists h items items', gate_a p e u = UnitOk h items /\ Ub = UnitOkB h items' /\
  h = mkHeader (sk_uid sk) (gp_kid p (env_m e)) (policy_id (env_policy e)) (env_c e) (env_t e) /\
  map (fun x => (ib_pid x, ib_kind x)) items' = map (fun s => (pid s, kind s)) (sk_items sk) /\
  forall i s, nth_error (sk_items sk) i = Some s -> exists x y, nth_error items i = Some x /\ nth_error items' i = Some y /\
    Dec pb (env_policy e) rv (env_t e) items (item_dec x) (ib_dec y) /\
    ItemObservation (ItemChain p e (pay u) items i s) (item_dec x).
Proof.
  intros OK. destruct (T4r p e u) as (_ & T). destruct (T sk OK) as (h & items & G & H & M & O).
  pose proof S2 as Z2. rewrite G in Z2. destruct Z2 as (l & E & L & R).
  exists h, items, l. split; [exact G|]. split; [exact E|]. split; [exact H|]. split.
  - destruct (second_admissible p pb e rv u Ub S2 h l E) as (sk' & D' & _ & _ & M' & _).
    assert (sk' = sk) by (destruct OK; congruence). subst sk'. exact M'.
  - intros i s S. destruct (O i s S) as (x & X & OB). destruct (R i x X) as (d' & Y & DD).
    exists x, (mkItemB (item_pid x) (item_kind x) d'). auto.
Qed.
Lemma AT1b_basis h items items' : gate_a p e u = UnitOk h items -> Ub = UnitOkB h items' ->
  forall i j qr q, AT1b items' i j qr q <-> AT1 items i j qr q.
Proof. exact (basis_same p pb e rv u Ub S2 h items items'). Qed.

Theorem second_complete : Complete p pb e rv u Ub.
Proof.
  intros sk OK. destruct (second_ok sk OK) as (h & items & items' & G & E & H & M & R).
  pose proof (second_admissible p pb e rv u Ub S2 h items' E) as (sk' & D' & _ & _ & _ & AD).
  assert (sk' = sk) by (destruct OK; congruence). subst sk'.
  destruct OK as (D & AU). destruct (T4c p e u sk D AU) as (h1 & l1 & G1 & _ & _ & CQ & CT).
  assert (l1 = items) by congruence. subst l1.
  exists h, items'. split; [exact E|]. split.
  - intros i id ev off len pr S. destruct (R i _ S) as (x & y & X & Y & DD & _). exists y. split; [exact Y|].
    intro q. split; [exact (proj1 (AD i y _ Y S) q)|]. intro Q. destruct (CQ i _ _ _ _ _ S) as (x' & X' & Z).
    assert (x' = x) by congruence. subst x'. rewrite (Z q Q) in DD. exact DD.
  - intros i id qr S. destruct (R i _ S) as (x & y & X & Y & DD & _). exists y. split; [exact Y|].
    intro tr. split; [exact (proj1 (proj2 (AD i y _ Y S)) tr)|]. intro AT.
    destruct (CT i _ _ S) as (x' & X' & Z). assert (x' = x) by congruence. subst x'.
    cbn [AdmT_b] in AT. destruct AT as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & (T0 & TS & TV)).
    apply (AT1b_basis _ _ _ G E) in A1.
    pose (ta := mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) (trb_segs tr) Unreviewed (rec_id r)
      (rec_prov r) (rec_mver r) (rec_gl r) (Nat.min (Nat.min vT vD) (q_vu q))).
    assert (AA : AdmT_a p e (pay u) items i (ST id qr) ta).
    { exists j, q, b, tp, r, src, vT, vD. repeat (split; [assumption|]). reflexivity. }
    rewrite (Z ta AA) in DD. cbn [Dec] in DD. destruct DD as (q' & I & DD).
    pose proof (one_quote p e u h items i j qr q q' G A1 I). subst q'.
    change (cc_of q ta) with (canonT q r (trb_segs tr)) in DD. cbv zeta in DD.
    destruct DD as [(w & W & _)|(st & v & W & V1 & V2 & V3 & ->)].
    + pose proof (Status_one (rv_claim pb) (rv_sig_ok pb) (env_policy e) rv (canonT q r (trb_segs tr)) (env_t e)) as ONE.
      destruct pb as [cl so]; cbn [rv_claim rv_sig_ok] in ONE. discriminate (ONE _ _ W TS).
    + pose proof (Status_one (rv_claim pb) (rv_sig_ok pb) (env_policy e) rv (canonT q r (trb_segs tr)) (env_t e)) as ONE.
      destruct pb as [cl so]; cbn [rv_claim rv_sig_ok] in ONE. pose proof (ONE _ _ W TS) as Q. injection Q as ->.
      pose proof (MinOK_unique _ _ _ _ _ (EndOK_min _ _ _ _ _ _ _ V1 V2 V3) TV) as ->.
      cbn. destruct tr as [f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13]. cbn in T0 |- *. congruence.
Qed.

Theorem second_reasons : Reasons p pb e rv u Ub.
Proof.
  split.
  - intro why. destruct (T4r p e u) as (T & _). split.
    + intro W. pose proof S2 as Z2. destruct (gate_a p e u) as [h items|w] eqn:G; cbn [Second] in Z2.
      * destruct Z2 as (l & E & _). congruence.
      * exists w. split; [congruence|]. apply T. reflexivity.
    + intros (w & -> & F). apply T in F. pose proof S2 as Z2. rewrite F in Z2. exact Z2.
  - intros sk OK. destruct (second_ok sk OK) as (h & items & items' & G & E & H & M & R).
    exists h, items'. split; [exact E|]. split; [exact H|]. split; [exact M|].
    intros i s S. destruct (R i s S) as (x & y & X & Y & DD & OB). exists y. split; [exact Y|].
    assert (CH : forall qr j q, AT1 (quotes_of items') i j qr q <-> AT1 items i j qr q).
    { intros qr j q. rewrite quotes_basis. exact (AT1b_basis _ _ _ G E i j qr q). }
    intros [w|w]; cbn [First_b].
    + rewrite (reason_only pb e rv w x y items DD). rewrite (OB w).
      destruct s as [id ev off len pr|id qr|id tag body]; cbn [ItemChain]; try reflexivity.
      symmetry. apply first_agree. exact (CH qr).
    + pose proof (T4 p e u h items G) as (sk' & D' & AU & _ & _ & AD).
      assert (sk' = sk) by (destruct OK; congruence). subst sk'. destruct (AD i x s X S) as (_ & AT & _).
      destruct s as [id ev off len pr|id qr|id tag body].
      * split; [|contradiction]. intro W. destruct (item_dec x) as [q|ta|w'] eqn:DX; cbn [Dec] in DD; try congruence.
        contradiction (AT ta eq_refl).
      * cbv zeta. change (row_count (TS p e (pay u) (quotes_of items') i id qr)) with 10. split.
        -- intro W. destruct (item_dec x) as [q|ta|w'] eqn:DX; cbn [Dec] in DD; try congruence.
           specialize (AT ta eq_refl). destruct AT as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
           destruct DD as (q' & I & DD). assert (Q : tr_qref ta = qr) by (unfold AT8 in A8; rewrite A8; reflexivity).
           rewrite Q in I. pose proof (one_quote p e u h items i j qr q q' G A1 I). subst q'.
           exists (TSegments j q b tp r (tr_segs ta)). split.
           ++ apply (prefix_agree _ _ _ _ _ _ _ _ (CH qr)). eapply full_prefix; eassumption.
           ++ cbn [TS9b]. rewrite <- (cc_of_the_record _ _ _ _ _ _ _ A8).
              destruct DD as [(w' & W' & Z)|(st & v & _ & _ & _ & _ & Z)]; congruence.
        -- intros (z & P & T). apply (prefix_agree _ _ _ _ _ _ _ _ (CH qr)) in P.
           assert (SUC : Success (TS p e (pay u) items i id qr)) by (exists z; exact P).
           pose proof (proj1 (T4r_item_success p e u sk h items i _ x OK G S X) SUC) as NW.
           destruct (item_dec x) as [q|ta|w'] eqn:DX; cbn [Dec] in DD.
           ++ destruct (AD i x _ X S) as (Q & _). contradiction (Q q DX).
           ++ specialize (AT ta eq_refl). destruct AT as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
              destruct DD as (q' & I & DD). assert (Q : tr_qref ta = qr) by (unfold AT8 in A8; rewrite A8; reflexivity).
              rewrite Q in I. pose proof (one_quote p e u h items i j qr q q' G A1 I). subst q'.
              pose proof (full_prefix p e (pay u) items i id qr j q b tp r src vT vD ta A1 A2 A3 A4 A5 A6 A7) as P'.
              assert (DT : Determinate (TS p e (pay u) items i id qr)).
              { apply TS_rows; [exact (proj1 (proj1 AU))|]. pose proof (T4 p e u) as T4'. rewrite G in T4'.
                exact (admissible_items_nodup _ _ _ _ _ T4'). }
              pose proof (prefix_unique _ DT 10 _ _ P P'). subst z. cbn [TS9b] in T.
              rewrite <- (cc_of_the_record _ _ _ _ _ _ _ A8) in T.
              pose proof (Status_one (rv_claim pb) (rv_sig_ok pb) (env_policy e) rv (cc_of q ta) (env_t e)) as ONE.
              destruct pb as [cl so]; cbn [rv_claim rv_sig_ok] in ONE.
              destruct DD as [(w' & W' & Z)|(st & v & W' & _)]; pose proof (ONE _ _ W' T) as EQ; [|discriminate EQ].
              injection EQ as ->. exact Z.
           ++ contradiction (NW w' eq_refl).
      * split; [|contradiction]. intro W. destruct (item_dec x) as [q|ta|w'] eqn:DX; cbn [Dec] in DD; try congruence.
        contradiction (AT ta eq_refl).
Qed.
Theorem second_meets : Meets p pb e rv u Ub.
Proof. exact (conj (second_admissible p pb e rv u Ub S2) (conj second_complete second_reasons)). Qed.
(* DET in full for the second pass: a unit meets the three conditions iff it is the unit of the pass. *)
Theorem second_is_the_only_one U : Meets p pb e rv u U <-> U = Ub.
Proof. split; [intro M; exact (Meets_one _ _ _ _ _ _ _ M second_meets)|intros ->; exact second_meets]. Qed.

(* ---------- The consequences of T4_b and CONS ---------- *)
Lemma released i tr cc : ReleasesB Ub i tr cc -> exists h items items' x j q ta v, gate_a p e u = UnitOk h items /\ Ub = UnitOkB h items' /\
  nth_error items i = Some x /\ item_dec x = DT ta /\ nth_error items j = Some (mkItem (tr_qref ta) KQ (DQ q)) /\
  cc = cc_of q ta /\ tr = with_status ta (trb_st tr) v /\ Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\
  EndOK pb (env_policy e) rv cc (env_t e) (tr_vu ta) v.
Proof.
  intros (h & items' & y & j & q & E & Y & T & J & ->). destruct (same_unit p pb e rv u Ub S2 h items' E) as (items & G & L & R).
  destruct (back_item p pb e rv u Ub S2 h items items' i y G E Y) as (x & X & _ & _ & DD).
  destruct (item_dec x) as [q0|ta|w] eqn:DX; cbn [Dec] in DD; try congruence.
  destruct DD as (q' & I & [(w & _ & Z)|(st & v & ST & V1 & V2 & V3 & Z)]); [congruence|].
  rewrite T in Z. injection Z as ->. cbn [trb_qref trb_st] in *.
  assert (J' : AT1 items (S j) j (tr_qref ta) q).
  { apply (AT1b_basis h items items' G E). split; [lia|exact J]. }
  pose proof (one_quote p e u h items _ _ _ _ _ G J' I). subst q'.
  exists h, items, items', x, j, q, ta, v. repeat (split; [first [assumption|reflexivity|exact (proj2 J')]|]).
  apply EndOK_min; assumption.
Qed.
Theorem second_unopposed : Unopposed pb e rv Ub.
Proof.
  intros i tr cc R. destruct (released i tr cc R) as (h & items & items' & x & j & q & ta & v & _ & _ & _ & _ & _ & _ & _ & S & _).
  destruct (trb_st tr) as [|V]; cbn [Status] in S; destruct S as (g & H & N & _); exists g; (split; [exact H|]);
    intros rp X; apply N; exists rp; exact X.
Qed.
Theorem second_attested : Attested pb e rv Ub.
Proof.
  intros i tr cc V R T. destruct (released i tr cc R) as (h & items & items' & x & j & q & ta & v & _ & _ & _ & _ & _ & _ & _ & S & _).
  rewrite T in S. pose proof S as S'. cbn [Status] in S'. destruct S' as (g & H & N & NE & (SS & _)). exists g. split; [exact H|].
  pose proof (Held_same (rv_claim pb) (rv_sig_ok pb) (env_policy e) rv cc (env_t e) g V) as HS.
  destruct pb as [cl so]; cbn [rv_claim rv_sig_ok] in HS. apply HS; [exact H|intros rp X; apply N; exists rp; exact X|exact SS|exact S].
Qed.
(* The second sentence: a report on another CC is not behind V unless claim collides on this pair. *)
Theorem second_no_other i tr cc V cc' g w rp : ReleasesB Ub i tr cc -> trb_st tr = Reviewed V ->
  Has (env_policy e) rv g -> Stands pb (env_policy e) cc (env_t e) g w rp -> rc_claim (rep_core rp) = rv_claim pb cc' ->
  (rv_claim pb cc = rv_claim pb cc' -> cc = cc') -> cc' = cc.
Proof. intros _ _ _ ((_ & L) & _) C N. symmetry. apply N. congruence. Qed.

Theorem second_CONS_3 : KeepsUnreviewed (gate_a p e u) Ub.
Proof.
  intros h items' i y tr E Y T U. destruct (same_unit p pb e rv u Ub S2 h items' E) as (items & G & L & R).
  exists items. split; [exact G|]. destruct (back_item p pb e rv u Ub S2 h items items' i y G E Y) as (x & X & P & K & DD).
  unfold on_items. rewrite nth_error_map, X. cbn [option_map]. f_equal.
  destruct (item_dec x) as [q0|ta|w] eqn:DX; cbn [Dec] in DD; try congruence.
  destruct DD as (q' & I & [(w & _ & Z)|(st & v & S & V1 & V2 & V3 & Z)]); [congruence|].
  rewrite T in Z. injection Z as ->. cbn in U. subst st.
  assert (v = tr_vu ta).
  { destruct V1 as [V1|(g & rp & H & V & _)]; [exact V1|]. exfalso. cbn [Status] in S. destruct S as (g' & (H' & _) & _ & N).
    destruct H as (H & _). assert (g = g') by congruence. subst g'. apply N. exists rp. exact V. }
  subst v. destruct y as [a b d], x as [a' b' d2]. cbn in *. subst. cbn [iota_dec]. unfold with_status, iota_st. destruct (tr_st ta). reflexivity.
Qed.
Theorem second_CONS_4 : OnlyTranslations (gate_a p e u) Ub.
Proof.
  split.
  - intro why. pose proof S2 as Z2. destruct (gate_a p e u) as [h items|w]; cbn [Second] in Z2.
    + destruct Z2 as (l & E & _). split; [congruence|]. intros (w & _ & Z). discriminate Z.
    + split; [intro Z; exists w; split; congruence|]. intros (w' & -> & Z). congruence.
  - intros h items' E. destruct (same_unit p pb e rv u Ub S2 h items' E) as (items & G & L & R).
    exists items. split; [exact G|]. split; [congruence|]. intros i y Y.
    destruct (back_item p pb e rv u Ub S2 h items items' i y G E Y) as (x & X & P & K & DD). exists x.
    split; [exact X|]. split; [exact P|]. split; [exact K|].
    split; [intro q; exact (quote_only pb e rv q x y items DD)|]. split; [intro w; exact (reason_only pb e rv w x y items DD)|].
    destruct (item_dec x) as [q0|ta|w] eqn:DX; cbn [Dec] in DD.
    + split; intros z Z; rewrite DD in Z; discriminate Z.
    + destruct DD as (q' & I & [(w & _ & Z)|(st & v & S & V1 & V2 & V3 & Z)]).
      * split; intros z Z'; [rewrite Z in Z'; discriminate Z'|]. exists ta. reflexivity.
      * split; intros z Z'; [|rewrite Z in Z'; discriminate Z']. rewrite Z in Z'. injection Z' as <-. exists ta. auto.
    + split; intros z Z; rewrite DD in Z; discriminate Z.
Qed.
Theorem second_CONS_1 g : rv = Some g -> reg_ppid g = policy_id (env_policy e) -> NoReports pb g (gate_a p e u) -> Ub = iota (gate_a p e u).
Proof.
  intros RV PP N. pose proof S2 as Z2. destruct (gate_a p e u) as [h items|w] eqn:G; cbn [Second] in Z2; [|exact Z2].
  destruct Z2 as (l & E & L & R). rewrite E. cbn [iota]. f_equal. apply list_ext. intro i. unfold on_items. rewrite nth_error_map.
  destruct (nth_error items i) as [x|] eqn:X.
  2:{ apply nth_error_None in X. rewrite <- L in X. apply nth_error_None in X. exact X. }
  destruct (R i x X) as (d' & -> & DD). cbn [option_map]. do 2 f_equal.
  destruct (item_dec x) as [q0|ta|w] eqn:DX; cbn [Dec] in DD; try exact DD.
  destruct DD as (q & I & DD). cbv zeta in DD. apply In_nth_error in I. destruct I as (j & J).
  assert (REL : Releases (UnitOk h items) i ta (cc_of q ta)).
  { exists h, items, x, j, q. auto. }
  assert (NL : forall g0 w0 rp, Has (env_policy e) rv g0 -> ~ Listed g0 (rv_claim pb (cc_of q ta)) w0 rp).
  { intros g0 w0 rp (H & _) (I & C). assert (g0 = g) by congruence. subst g0. exact (N i ta _ w0 rp REL I C). }
  destruct DD as [(w & W & _)|(st & v & S & V1 & V2 & V3 & ->)].
  - exfalso. destruct w; cbn [Status] in W; [apply W; exists g; exact (conj RV PP)|].
    destruct W as (g0 & H & rp & (w0 & O & _) & _). exact (NL g0 w0 rp H O).
  - assert (NV : forall g0 rp, Has (env_policy e) rv g0 -> ~ ValidAcc pb (env_policy e) (cc_of q ta) (env_t e) g0 rp).
    { intros g0 rp H ((w0 & O & _) & _). exact (NL g0 w0 rp H O). }
    assert (v = tr_vu ta) as -> by (destruct V1 as [V1|(g0 & rp & H & V & _)]; [exact V1|contradiction (NV g0 rp H V)]).
    destruct st as [|V]; [cbn [iota_dec]; destruct ta as [a1 a2 a3 a4 a5 a6 a7 [] a9 a10 a11 a12 a13]; reflexivity|].
    exfalso. cbn [Status] in S. destruct S as (g0 & H & _ & NE & (_ & M)). destruct V as [|z V]; [exact (NE eq_refl)|].
    destruct (proj1 (M z) (or_introl eq_refl)) as (rp & V' & _). exact (NV g0 rp H V').
Qed.
End Pass2.

(* ================= 5. Observations ================= *)
Lemma filter_map {A B} (f : A -> B) (P : B -> bool) l : filter P (map f l) = map f (filter (fun x => P (f x)) l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (P (f x)); cbn; rewrite IH; reflexivity. Qed.
Definition iota_item (i : Item) : ItemB := mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i)).
Lemma iota_items h items : iota (UnitOk h items) = UnitOkB h (map iota_item items).
Proof. reflexivity. Qed.
Theorem hiQ_iota U : hiQ_b (iota U) = iota_hi (hiQ U).
Proof.
  destruct U as [h items|w]; [|reflexivity]. cbn [iota hiQ_b hiQ iota_hi]. f_equal. unfold on_items. rewrite !map_map.
  apply map_ext. intros [a [|qr|g] d]; reflexivity.
Qed.
Lemma blk_iota i : blk_b (iota_item i) = iota_blk (blk i).
Proof. destruct i as [a b [q|[a1 a2 a3 a4 a5 a6 a7 [] a9 a10 a11 a12 a13]|w]]; reflexivity. Qed.
Lemma blk_t_iota td i : blk_t_b td (iota_item i) = iota_blk (blk_t td i).
Proof.
  unfold blk_t_b, blk_t. rewrite blk_iota. destruct (blk i) as [b|b|a b w|a b] eqn:E; cbn [iota_blk]; try reflexivity.
  - destruct (qb_vu b <=? td); reflexivity.
  - destruct (tb_vu b <=? td); reflexivity.
Qed.
Lemma view_with_iota f f' U : (forall i, f' (iota_item i) = iota_blk (f i)) ->
  view_with_b f' (iota U) = iota_view (view_with f U).
Proof.
  intro E. destruct U as [h items|w]; [|reflexivity]. rewrite iota_items. unfold iota_view. cbn [view_with_b view_with fst snd].
  f_equal. rewrite filter_map, !map_map. apply map_ext. intro i. cbn [head tail]. rewrite E. f_equal.
  rewrite filter_map, !map_map. apply map_ext. exact E.
Qed.
Theorem view_iota U : view_b (iota U) = iota_view (view U).
Proof. apply view_with_iota. exact blk_iota. Qed.
Theorem view_t_iota U td : view_t_b (iota U) td = iota_view (view_t U td).
Proof. apply view_with_iota. exact (blk_t_iota td). Qed.
Lemma flat_iota V : flat_b (iota_view V) = map iota_blk (flat V).
Proof. unfold flat_b, flat, iota_view. cbn [snd]. rewrite concat_map, !map_map. reflexivity. Qed.
Lemma shape_iota V : shape_b (iota_view V) = shape V.
Proof.
  unfold shape_b, shape, iota_view. cbn [snd]. rewrite map_map. apply map_ext. intro g. cbn [fst snd]. rewrite map_map.
  f_equal; [|apply map_ext; intro b]; try destruct (head g); try destruct b; reflexivity.
Qed.
(* CONS (2) for the second pass; T7_b follows from T7. *)
Theorem second_CONS_2 p pb e rv u Ub : Second pb (env_policy e) rv (env_t e) (gate_a p e u) Ub ->
  hiQ_b Ub = hiQ_b (iota (gate_a p e u)).
Proof.
  intro S2. destruct (gate_a p e u) as [h items|w] eqn:G; cbn [Second] in S2; [|rewrite S2; reflexivity].
  destruct S2 as (l & -> & L & R). cbn [iota hiQ_b]. f_equal. apply list_ext. intro i. unfold on_items.
  rewrite !nth_error_map. destruct (nth_error items i) as [x|] eqn:X.
  2:{ apply nth_error_None in X. rewrite <- L in X. apply nth_error_None in X. rewrite X. reflexivity. }
  destruct (R i x X) as (d' & -> & D). cbn [option_map]. f_equal.
  destruct (T4 p e u h items G) as (sk & _ & _ & _ & M & T).
  destruct (aligned_index _ _ _ _ M X) as (s & S & _ & K). destruct (T i x s X S) as (_ & TT & _).
  destruct (item_kind x) as [|qr|g]; [| reflexivity|]; cbn [hi_item_b]; do 2 f_equal;
    (destruct (item_dec x) as [q|ta|w]; cbn [Dec] in D; [exact D| |exact D]);
    specialize (TT ta eq_refl); destruct s; try discriminate K; contradiction.
Qed.

(* ================= 6. STAB_b, T1′_b, T5_b ================= *)
(* TIME: the decision is the same until the first end. *)
Lemma status_later pb pi rv cc t t' s : t <= t' -> (forall b, Ends pb pi rv cc t b -> t' < b) ->
  Status pb pi rv cc t s -> Status pb pi rv cc t' s.
Proof.
  intros L N. assert (V : forall g rp, Has pi rv g -> (ValidAcc pb pi cc t g rp <-> ValidAcc pb pi cc t' g rp)).
  { intros g rp H. unfold ValidAcc. split; intros (A & B); (split; [exact A|]); [|lia].
    apply N. exists g, rp. split; [exact H|]. split; [exact (conj A B)|reflexivity]. }
  destruct s as [[|]|[|W]]; cbn [Status]; intro S; try exact S; destruct S as (g & H & O & S); exists g;
    (split; [exact H|]); (split; [exact O|]).
  - intros (rp & X). apply S. exists rp. apply (V g rp H). exact X.
  - destruct S as (NE & (SS & M)). split; [exact NE|]. split; [exact SS|]. intro x. rewrite M. unfold VSet.
    split; intros (rp & X & E); exists rp; (split; [apply (V g rp H); exact X|exact E]).
Qed.
Lemma ends_later pb pi rv cc t t' b : t <= t' -> (forall b, Ends pb pi rv cc t b -> t' < b) ->
  (Ends pb pi rv cc t' b <-> Ends pb pi rv cc t b).
Proof.
  intros L N. split; intros (g & rp & H & (A & B) & E).
  - exists g, rp. split; [exact H|]. split; [split; [exact A|lia]|exact E].
  - exists g, rp. split; [exact H|]. split; [|exact E]. split; [exact A|]. apply N. exists g, rp. split; [exact H|].
    split; [exact (conj A B)|reflexivity].
Qed.
Section Later.
Variables (p : GateParams) (pb : ReviewParams) (rv : option Registry) (g : Env -> RawUnit -> UnitB).
Hypothesis G2 : forall e u, Second pb (env_policy e) rv (env_t e) (gate_a p e u) (g e u).
Theorem second_stable e u : Stable g e u.
Proof.
  intros h items' i y vu E Y V t' T.
  destruct (same_unit p pb e rv u _ (G2 e u) h items' E) as (items & G & L & R).
  destruct (back_item p pb e rv u _ (G2 e u) h items items' i y G E Y) as (x & X & P & K & DD).
  destruct e as [M Pi H O c t]. cbn [env_t env_policy with_time env_m env_h env_o env_c] in *.
  (* the end of the element of gate_a is not before vu *)
  assert (VA : exists va, vu <= va /\ ((exists q, item_dec x = DQ q /\ va = q_vu q) \/ (exists ta, item_dec x = DT ta /\ va = tr_vu ta))).
  { destruct (item_dec x) as [q|ta|w] eqn:DX; cbn [Dec] in DD.
    - exists (q_vu q). split; [|left; exists q; auto]. destruct V as [(q' & V & ->)|(tr & V & _)]; [|congruence].
      assert (q' = q) by congruence. subst q'. lia.
    - exists (tr_vu ta). split; [|right; exists ta; auto]. destruct DD as (q & _ & [(w & _ & Z)|(st & v & _ & _ & LE & _ & Z)]).
      + destruct V as [(q' & V & _)|(tr & V & _)]; congruence.
      + destruct V as [(q' & V & _)|(tr & V & ->)]; [congruence|]. rewrite Z in V. injection V as <-. exact LE.
    - destruct V as [(q' & V & _)|(tr & V & _)]; congruence. }
  destruct VA as (va & LE & VA).
  destruct (STAB_a p M Pi H O c t u h items i x va G X VA t' (conj (proj1 T) (Nat.lt_le_trans _ _ _ (proj2 T) LE)))
    as (h1 & l1 & G1 & H1 & N1).
  pose proof (G2 (mkEnv M Pi H O c t') u) as S1. cbn [env_t env_policy] in S1. rewrite G1 in S1. cbn [Second] in S1.
  destruct S1 as (l1' & E1 & L1 & R1). exists h1, l1'. split; [exact E1|]. split; [exact H1|].
  rewrite X in N1. destruct (R1 i x N1) as (d1 & Y1 & D1). rewrite Y1, Y. f_equal.
  enough (d1 = ib_dec y) as -> by (destruct y; cbn in *; congruence).
  destruct (item_dec x) as [q|ta|w] eqn:DX; cbn [Dec] in DD, D1; [congruence| |congruence].
  destruct DD as (q & I & DD). destruct D1 as (q1 & I1 & D1). cbv zeta in DD, D1.
  destruct DD as [(w & _ & Z)|(st & v & S & V1 & V2 & V3 & Z)].
  { exfalso. destruct V as [(q' & V & _)|(tr & V & _)]; congruence. }
  assert (vu = v) as ->.
  { destruct V as [(q' & V & _)|(tr & V & ->)]; [congruence|]. rewrite Z in V. injection V as <-. reflexivity. }
  (* the basis is the same element at t' *)
  assert (QQ : q1 = q).
  { pose proof (T4 p (mkEnv M Pi H O c t) u h items G) as (sk & D & AU & _ & AL & AD).
    destruct (aligned_index _ _ _ _ AL X) as (s & S0 & _). destruct (AD i x s X S0) as (_ & AT & _). specialize (AT ta DX).
    destruct s as [|id qr|]; try (cbn [AdmT_a] in AT; contradiction).
    destruct AT as (j & q0 & b & tp & r & src & vT & vD & (J & NJ) & _ & _ & _ & _ & _ & _ & A8).
    assert (Q : tr_qref ta = qr) by (unfold AT8 in A8; rewrite A8; reflexivity). rewrite Q in I, I1.
    pose proof (one_quote p _ u h items i j qr q0 q G (conj J NJ) I). subst q0.
    assert (QV : tr_vu ta <= q_vu q) by (unfold AT8 in A8; rewrite A8; apply Nat.le_min_r).
    destruct (STAB_a p M Pi H O c t u h items j _ (q_vu q) G NJ (or_introl (ex_intro _ q (conj eq_refl eq_refl))) t'
      ltac:(lia)) as (h2 & l2 & G3 & _ & N2).
    rewrite G1 in G3. injection G3 as <- <-. rewrite NJ in N2.
    exact (one_quote p _ u h1 l1 (Datatypes.S j) j qr q q1 G1 (conj (Nat.lt_succ_diag_r j) N2) I1). }
  subst q1.
  assert (NE : forall b, Ends pb Pi rv (cc_of q ta) t b -> t' < b) by (intros b B; pose proof (V3 b B); lia).
  pose proof (status_later _ _ _ _ _ _ _ (proj1 T) NE S) as S'.
  pose proof (Status_one (rv_claim pb) (rv_sig_ok pb) Pi rv (cc_of q ta) t') as ONE.
  assert (W1 : forall b, Ends pb Pi rv (cc_of q ta) t' b <-> Ends pb Pi rv (cc_of q ta) t b)
    by (intro b; apply ends_later; [exact (proj1 T)|exact NE]).
  assert (MN : forall a, (a = tr_vu ta \/ Ends pb Pi rv (cc_of q ta) t' a) -> a <= tr_vu ta ->
    (forall b, Ends pb Pi rv (cc_of q ta) t' b -> a <= b) -> a = v).
  { intros a A1 A2 A3. assert (a <= v) by (destruct V1 as [->|V1]; [exact A2|apply A3, W1, V1]).
    assert (v <= a) by (destruct A1 as [->|A1]; [exact V2|apply V3, W1, A1]). lia. }
  destruct pb as [cl so]; cbn [rv_claim rv_sig_ok] in ONE.
  destruct D1 as [(w & W & _)|(st1 & v1 & W & A1 & A2 & A3 & ->)]; [discriminate (ONE _ _ W S')|].
  pose proof (ONE _ _ W S') as Q. injection Q as ->. rewrite (MN v1 A1 A2 A3). symmetry. exact Z.
Qed.

(* T1′_b (a)-(g), T5_b (b)-(e) for every such unit. *)
Theorem second_T1 e u h items' i id k q : g e u = UnitOkB h items' -> nth_error items' i = Some (mkItemB id k (DQb q)) ->
  T1_of g p e u h items' i id k q.
Proof.
  intros E Y. destruct (same_unit p pb e rv u _ (G2 e u) h items' E) as (items & G & _).
  destruct (back_item p pb e rv u _ (G2 e u) h items items' i _ G E Y) as (x & X & P & K & DD). cbn in P, K.
  pose proof (proj1 (quote_only pb e rv q x (mkItemB id k (DQb q)) items DD) eq_refl) as DX.
  destruct x as [a b d]. cbn in P, K, DX. subst a b d.
  destruct (T1'_full p e u h items i id k q G X) as (KQ' & sk & ev & off & len & pr & D & S & x & I & A & B & C0 & Dd & Ee & F & FI & Gg).
  split; [exact KQ'|]. exists sk, ev, off, len, pr. split; [exact D|]. split; [exact S|]. exists x.
  repeat (split; [assumption|]). split; [|split; [|exact Gg]].
  - intros t' T. destruct (FI t' T) as (Z1 & Z2 & _). exact (conj Z1 Z2).
  - exact (second_stable e u h items' i _ (q_vu q) E Y (or_introl (ex_intro _ q (conj eq_refl eq_refl)))).
Qed.
Theorem second_T5_b e u h items' : g e u = UnitOkB h items' -> T5b_b g p e u h items'.
Proof. intros E i id k d Y (q & ->). exists q. split; [reflexivity|]. exact (second_T1 e u h items' i id k q E Y). Qed.
Theorem second_T5_cde e u h items' : g e u = UnitOkB h items' -> T5b_cde p pb e rv u items'.
Proof.
  intros E i id k tr Y. destruct (second_admissible p pb e rv u _ (G2 e u) h items' E) as (sk & D & AU & _ & M & AD).
  destruct (aligned_b _ _ _ _ M Y) as (s & S & P & K). destruct (AD i _ s Y S) as (_ & AT & _). specialize (AT tr eq_refl).
  destruct s as [|id' qr|]; try (cbn [AdmT_b] in AT; contradiction). cbn in P, K. subst id'.
  destruct AT as (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  assert (QR : trb_qref tr = qr) by (destruct A8 as (A8 & _); rewrite A8; reflexivity).
  destruct (same_unit p pb e rv u _ (G2 e u) h items' E) as (items & G & _).
  pose proof (proj1 (basis_same p pb e rv u _ (G2 e u) h items items' G E i j qr q) A1) as A1'.
  destruct A1' as (J & NJ).
  destruct (T1' p e u h items j qr KQ q G NJ) as (_ & sk' & ev & off & len & pr & _ & _ & x & I & Ta & _ & _ & Td & Te & Tf & _).
  exists j, q. split; [|split].
  - unfold T5b_c. rewrite QR. split; [symmetry; exact K|]. destruct A1 as (_ & N1). split; [exact J|]. split; [exact N1|].
    pose proof (cc_of_the_record_b _ _ _ _ _ _ _ _ _ _ A8) as CC'. rewrite CC'.
    destruct A8 as (A8 & ST & VU). split; [rewrite A8; reflexivity|]. split; [exact ST|]. split; [|intros (q' & Z); discriminate Z].
    destruct VU as (V1 & _ & V2). destruct A7 as (_ & LT & _ & LD). destruct AU as (_ & _ & (_ & FR) & _).
    pose proof (MinOK_future _ _ _ _ LT FR) as W1. pose proof (MinOK_future _ _ _ _ LD FR) as W2. cbn in W1, W2.
    destruct Tf as (_ & W3). split; [|lia]. destruct V2 as [->|(_ & V2)]; [lia|exact V2].
  - pose (ta := mkTrans id qr (q_rev q) (q_aoff q) (q_len q) (rec_tlang r) (trb_segs tr) Unreviewed
      (rec_id r) (rec_prov r) (rec_mver r) (rec_gl r) (Nat.min (Nat.min vT vD) (q_vu q))).
    pose proof (T5_d_of_AT p e sk' h ev off len x q src id qr r vT vD ta I Ta Td Te A6 eq_refl) as Z.
    subst ta.
    unfold T5_d in *. cbn [tr_segs tr_len as_a] in *. destruct A8 as (A8 & _). rewrite A8. cbn [trb_segs trb_len]. exact Z.
  - destruct A2 as (C2 & I2 & T2). destruct A3 as (C3 & I3 & R3). destruct A7 as (_ & LT & _ & LD).
    exists b, tp, r. repeat (split; [assumption|]). rewrite QR. pose proof A8 as A8'. destruct A8' as (Z & _).
    split; [rewrite Z; cbn; symmetry; exact R3|]. split; [exact A5|]. split; [rewrite Z; reflexivity|].
    exists sk, vT, vD. auto.
Qed.
End Later.

(* T5_b (f): the clauses on the embedded unit are those of T5 (f). *)
Lemma pid_iota b : pid_of_b (iota_blk b) = T5View.block_pid b.
Proof. destruct b; reflexivity. Qed.
Lemma in_iota (items : list Item) i' : In i' (map iota_item items) -> exists i, In i items /\ i' = iota_item i.
Proof. intro I. apply in_map_iff in I. destruct I as (i & <- & I). exists i. auto. Qed.
Lemma dec_iota_q i q : ib_dec (iota_item i) = DQb q <-> item_dec i = DQ q.
Proof. destruct i as [a b [q'|ta|w]]; cbn; split; congruence. Qed.
Theorem T5_f_iota h items : T5View.T5_f h items -> T5b_f h (map iota_item items).
Proof.
  unfold T5View.T5_f, T5b_f. cbv zeta. rewrite <- iota_items, view_iota. set (V := view (UnitOk h items)).
  intros (F & (P0 & A0 & Q0) & F1 & (B1 & B2 & B3) & F3 & F4 & F5 & F6).
  split; [exact F|]. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - split; [|split].
    + rewrite flat_iota, map_map. rewrite (map_ext _ (fun i => iota_blk (blk i)) blk_iota).
      rewrite <- (map_map blk iota_blk). apply Permutation_map. exact P0.
    + intros i' I. unfold blk_b. split; [|split]; [intros q E|intros tr E|intros w E]; rewrite E; auto.
    + intros i' I. apply in_iota in I. destruct I as (i & I & ->). destruct (Q0 i I) as (k & K & U). exists k.
      rewrite flat_iota, nth_error_map, K, blk_iota. split; [reflexivity|]. intros k' b B PB. rewrite nth_error_map in B.
      destruct (nth_error (flat V) k') as [b0|] eqn:B0; [|discriminate B]. injection B as <-. rewrite pid_iota in PB.
      exact (U k' b0 B0 PB).
  - unfold T5b_f1. rewrite flat_iota, !map_map. rewrite (map_ext _ _ pid_iota). exact F1.
  - split; [|split].
    + intros g tb I E. unfold iota_view in I. cbn [snd] in I. apply in_map_iff in I. destruct I as (g0 & <- & I).
      cbn [fst] in E. destruct (head g0) as [| b | |] eqn:HD; try discriminate E. exact (B1 g0 b I HD).
    + intros tb I. rewrite flat_iota in I. apply in_map_iff in I. destruct I as (b & E & I).
      destruct b as [|b| |]; try discriminate E. injection E as ->. destruct (B2 tb I) as (g & I1 & I2).
      exists (iota_blk (head g), map iota_blk (tail g)). split.
      * unfold iota_view. cbn [snd]. apply in_map_iff. exists g. auto.
      * cbn [snd]. apply in_map_iff. exists (TB tb). auto.
    + intros g tb I J. unfold iota_view in I. cbn [snd] in I. apply in_map_iff in I. destruct I as (g0 & <- & I).
      cbn [fst snd] in *. apply in_map_iff in J. destruct J as (b & E & J). destruct b as [|b| |]; try discriminate E.
      injection E as ->. destruct (B3 g0 tb I J) as (i & q & X1 & X2 & X3 & X4 & X5 & X6).
      exists (iota_item i), q. split; [apply in_map; exact X1|]. split; [exact X2|]. split; [exact X3|].
      split; [apply dec_iota_q; exact X4|]. rewrite blk_iota, <- X5. split; [reflexivity|]. rewrite X6. reflexivity.
  - intros b I. split.
    + intros qb ->. rewrite flat_iota in I. apply in_map_iff in I. destruct I as (b & E & I).
      destruct b as [b| | |]; try discriminate E. injection E as ->. exact (proj1 (F3 _ I) qb eq_refl).
    + intros tb ->. rewrite flat_iota in I. apply in_map_iff in I. destruct I as (b & E & I).
      destruct b as [|b| |]; try discriminate E. injection E as ->. split; [exact (proj1 (proj2 (F3 _ I) tb eq_refl))|].
      pose proof (Permutation_in _ P0 I) as J. apply in_map_iff in J. destruct J as (i & E & J).
      exists (iota_item i). destruct i as [a k [q|ta|w]]; try discriminate E. cbn in E. injection E as E.
      exists (with_status ta (iota_st (tr_st ta)) (tr_vu ta)). split; [apply (in_map iota_item) in J; exact J|]. split; [reflexivity|].
      cbn [with_status trb_st]. subst tb. split; [destruct ta as [? ? ? ? ? ? ? [] ? ? ? ? ?]; reflexivity|]. split.
      * split; [intros _; destruct (tr_st ta); reflexivity|intros _; destruct ta as [? ? ? ? ? ? ? [] ? ? ? ? ?]; reflexivity].
      * intro l. split; [|intros (S & Z & _); destruct (tr_st ta); discriminate Z].
        intro Z. destruct ta as [? ? ? ? ? ? ? [] ? ? ? ? ?]; discriminate Z.
  - intros qb I. rewrite flat_iota in I. apply in_map_iff in I. destruct I as (b & E & I).
    destruct b as [b| | |]; try discriminate E. injection E as ->. destruct (F4 qb I) as (i & q & X1 & X2 & X3 & X4).
    exists (iota_item i), q. split; [apply in_map; exact X1|]. split; [apply dec_iota_q; exact X2|].
    rewrite blk_iota, X3. auto.
  - unfold T5b_f5, iota_view. cbn [snd]. transitivity (map iota_blk (map head (snd V))).
    + rewrite !map_map. reflexivity.
    + rewrite F5. rewrite filter_map, !map_map. symmetry. apply map_ext. exact blk_iota.
  - intro td. rewrite view_t_iota. set (W := view_t (UnitOk h items) td). destruct (F6 td) as (Y1 & Y2 & Y3 & Y4). fold W in Y1, Y2, Y3.
    split; [exact Y1|]. split; [rewrite !shape_iota; apply shape_iff_T5View; exact Y2|]. split.
    + intros i' I. apply in_iota in I. destruct I as (i & I & ->). destruct (Y3 i I) as (k & K1 & K2 & K3 & K4 & K5). exists k.
      rewrite !flat_iota, !nth_error_map, K1, blk_iota. split; [reflexivity|]. split; [|split].
      * intros k' b B PB. rewrite nth_error_map in B. destruct (nth_error (flat W) k') as [b0|] eqn:B0; [|discriminate B].
        injection B as <-. rewrite pid_iota in PB. exact (K2 k' b0 B0 PB).
      * intros w E. destruct i as [a k0 [q|ta|w0]]; try discriminate E. rewrite (K3 w0 eq_refl). reflexivity.
      * intros v [(q & E & ->)|(tr & E & ->)]; destruct i as [a k0 [q0|ta|w0]]; try discriminate E; cbn in E; injection E as <-.
        -- destruct (K4 q0 eq_refl) as (Z1 & Z2). split; intro Z; [rewrite (Z1 Z)|rewrite (Z2 Z)]; reflexivity.
        -- destruct (K5 ta eq_refl) as (Z1 & Z2). split; intro Z; [rewrite (Z1 Z)|rewrite (Z2 Z)]; reflexivity.
    + intros j' tr J E. apply in_iota in J. destruct J as (j & J & ->). destruct j as [a k0 [q0|ta|w0]]; try discriminate E.
      cbn in E. injection E as <-. destruct (Y4 _ ta J eq_refl) as (i & q & X1 & X2 & X3 & X4).
      exists (iota_item i), q. split; [apply in_map; exact X1|]. split; [exact X2|]. split; [apply dec_iota_q; exact X3|exact X4].
Qed.

(* ================= 7. The label ================= *)
(* (f3) for any translation, and the label names every protocol of V once, in the order of V. *)
Theorem label_clause tr : (tb_label (TB_of_b tr) = MachineUnreviewed <-> trb_st tr = Unreviewed_b) /\
  forall l, tb_label (TB_of_b tr) = ReviewedBy l <->
    exists V, trb_st tr = Reviewed V /\ l = compress (fun x y => id_nat x =? id_nat y) (map fst V).
Proof.
  assert (E : forall l : list ProtoId, compress (fun x y => if id_eq_dec x y then true else false) l =
    compress (fun x y => id_nat x =? id_nat y) l).
  { induction l as [|x l IH]; [reflexivity|]. cbn [compress]. destruct l as [|y l]; [reflexivity|]. rewrite IH.
    destruct (id_eq_dec x y) as [->|N]; [rewrite Nat.eqb_refl; reflexivity|].
    destruct (id_nat x =? id_nat y) eqn:Q; [|reflexivity]. apply id_eqb in Q. contradiction. }
  unfold TB_of_b. cbn [tb_label]. destruct (trb_st tr) as [|V]; cbn [lab_b].
  - split; [split; reflexivity|]. intro l. split; [discriminate|intros (V & Z & _); discriminate Z].
  - split; [split; discriminate|]. intro l. unfold protocols. rewrite E. split.
    + intro Z. injection Z as <-. exists V. auto.
    + intros (V' & Z & ->). injection Z as ->. reflexivity.
Qed.
Lemma compress_in (l : list ProtoId) pr : In pr (compress (fun x y => if id_eq_dec x y then true else false) l) <-> In pr l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [compress]. destruct l as [|y l]; [reflexivity|].
  destruct (id_eq_dec x y) as [->|N]; [rewrite IH; cbn; tauto|]. cbn [In] in IH |- *. rewrite IH. reflexivity.
Qed.
Theorem protocols_once V : StrictlySorted PairLt V -> NoDup (protocols V) /\ forall pr, In pr (protocols V) <-> exists id, In (pr, id) V.
Proof.
  intro S. split.
  - apply (GenericRefl.adjacent_strong PairLt (proj2 PairLt_order)) in S. unfold protocols.
    induction S as [|x V A S IH]; [constructor|]. cbn [map compress]. destruct V as [|y V]; [repeat constructor; intros []|].
    cbn [map] in *. destruct (id_eq_dec (fst x) (fst y)) as [E|N]; [exact IH|]. constructor; [|exact IH].
    intro I. apply (proj1 (compress_in (fst y :: map fst V) (fst x))) in I. rewrite Forall_forall in A. inversion S as [|? ? B _]; subst. rewrite Forall_forall in B.
    destruct (A y (or_introl eq_refl)) as [L|(E & _)]; [|exact (N E)].
    destruct I as [E|I]; [exact (N (eq_sym E))|]. apply in_map_iff in I. destruct I as (z & E & I).
    destruct (B z I) as [L'|(E' & _)]; [rewrite E in L'; lia|]. apply N. congruence.
  - intro pr. unfold protocols. rewrite compress_in, in_map_iff. split.
    + intros ([a b] & <- & I). exists b. exact I.
    + intros (id & I). exists (pr, id). auto.
Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions cc_same.
Print Assumptions cc_of_the_record.
Print Assumptions cc_of_the_record_b.
Print Assumptions First_b_literal.
Print Assumptions Meets_one.
Print Assumptions second_admissible.
Print Assumptions second_complete.
Print Assumptions second_reasons.
Print Assumptions second_meets.
Print Assumptions second_is_the_only_one.
Print Assumptions second_unopposed.
Print Assumptions second_attested.
Print Assumptions second_no_other.
Print Assumptions second_CONS_3.
Print Assumptions second_CONS_4.
Print Assumptions second_CONS_1.
Print Assumptions hiQ_iota.
Print Assumptions view_iota.
Print Assumptions view_t_iota.
Print Assumptions second_CONS_2.
Print Assumptions second_stable.
Print Assumptions second_T1.
Print Assumptions second_T5_b.
Print Assumptions second_T5_cde.
Print Assumptions T5_f_iota.
Print Assumptions label_clause.
Print Assumptions protocols_once.
