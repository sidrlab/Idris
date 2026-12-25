(* W9. The exact reason and the only output of gate_b: T4r_b and DET of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), for every registry and every
   parameter. The rows TS1-TS8b are those of T4r (DECISION §54). *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types InputSpec AdmissibleA AdmissibleAUnique GateA
  GateASound FirstFailureSpec FirstFailurePrefix FirstFailureRows FirstFailureTStart FirstFailure
  ReviewSpec AdmissibleB StatementsB ReviewAlg ReviewRefl GateB TheoremsForce GateBSound.
Import ListNotations.

(* ---------- The chain of ST as one table ---------- *)
(* AT1 on quotes_of is AT1 on the unit of gate_b itself. *)
Lemma at1_of_the_quotes items i j qr q : AT1 (quotes_of items) i j qr q <-> AT1b items i j qr q.
Proof.
  unfold AT1, AT1b, quotes_of. rewrite nth_error_map. apply and_iff_compat_l.
  destruct (nth_error items j) as [[a k d]|]; cbn; [|split; discriminate].
  destruct d; split; intro H; inversion H; reflexivity.
Qed.
(* The eleven rows written out: ten rows of E0a, then TS9b with both of its columns, with the reasons
   of Reason_b. No theorem below reads this table, it only shows what First_b says. *)
Record RowB := mkRowB { rb_pass : PrefixData -> Prop; rb_fail : ReasonB -> Prop }.
Fixpoint PrefixB (C : nat -> PrefixData -> RowB) (n k : nat) (w : PrefixData) : Prop := match k with
  | 0 => w = Start | S j => j < n /\ exists v, PrefixB C n j v /\ rb_pass (C j v) w end.
Definition FirstB C n why := exists k, k < n /\ exists w, PrefixB C n k w /\ rb_fail (C k w) why.
Section Table.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (payload : Payload)
  (items : list ItemB) (i : nat) (id qr : PropId).
Let C := TS p e payload (quotes_of items) i id qr.
Definition TSB (k : nat) (w : PrefixData) : RowB :=
  if k <? 10 then mkRowB (row_pass (row_at C k w))
    (fun why => exists a, why = Known_a a /\ row_fail (row_at C k w) a)
  else mkRowB (fun w' => w' = w /\ exists st, TS9b pb e rv w (Admitted_as st))
    (fun why => exists o, why = By_review o /\ TS9b pb e rv w (Withheld o)).
Lemma prefix_same k w : k <= 10 -> (PrefixB TSB 11 k w <-> Prefix C k w).
Proof.
  revert w. induction k as [|k IH]; intros w L; [reflexivity|].
  cbn [PrefixB Prefix]. unfold Pass, TSB.
  apply Nat.ltb_lt in L as T. rewrite T. cbn [rb_pass]. change (row_count C) with 10.
  split; intros [_ [v [P Q]]]; (split; [lia|]); exists v;
    (split; [apply IH; [lia|exact P]|exact Q]).
Qed.
Lemma first_b_is_the_table why :
  FirstB TSB 11 why <-> First_b p pb e rv payload items i (ST id qr) why.
Proof.
  unfold FirstB, First_b, ItemChain, First. fold C. change (row_count C) with 10. split.
  - intros (k & K & w & P & F). unfold TSB in F. destruct (k <? 10) eqn:T; cbn [rb_fail] in F.
    + apply Nat.ltb_lt in T. destruct F as (a & -> & F). exists k. split; [exact T|]. exists w.
      split; [apply prefix_same; [lia|exact P]|exact F].
    + apply Nat.ltb_ge in T. assert (k = 10) as -> by lia. destruct F as (o & -> & F).
      exists w. split; [apply prefix_same; [lia|exact P]|exact F].
  - destruct why as [a|o].
    + intros (k & K & w & P & F). exists k. split; [lia|]. exists w.
      split; [apply prefix_same; [lia|exact P]|].
      unfold TSB. apply Nat.ltb_lt in K. rewrite K. cbn [rb_fail]. now exists a.
    + intros (w & P & F). exists 10. split; [lia|]. exists w.
      split; [apply prefix_same; [lia|exact P]|].
      cbn. now exists o.
Qed.
End Table.

(* ---------- T4r_b ---------- *)
Lemma same_rows C C' : row_count C = row_count C' ->
  (forall k w w', Pass C k w w' <-> Pass C' k w w') ->
  (forall k w why, Fail C k w why <-> Fail C' k w why) ->
  (forall k w, Prefix C k w <-> Prefix C' k w) /\ forall why, First C why <-> First C' why.
Proof.
  intros N P F. assert (forall k w, Prefix C k w <-> Prefix C' k w) as E.
  { induction k as [|k IH]; intro w; [reflexivity|]. cbn [Prefix]. rewrite N.
    split; intros (L & v & A & B); (split; [exact L|]); exists v;
      (split; [now apply IH|now apply P]). }
  split; [exact E|]. intro why. unfold First. rewrite N.
  split; intros (k & L & w & A & B); exists k; (split; [exact L|]); exists w;
    (split; [now apply E|now apply F]).
Qed.
Lemma at1_same p pi rv t items i j qr q :
  AT1 (quotes_of (on_items (dec_b p pi rv t items) items)) i j qr q <-> AT1 items i j qr q.
Proof.
  unfold AT1, quotes_of. rewrite nth_error_map, on_items_nth.
  destruct (nth_error items j) as [[id k d]|]; [|reflexivity].
  cbn [option_map ib_pid ib_kind ib_dec item_pid item_kind item_dec].
  destruct d as [q'|tr|w]; cbn [dec_b]; [reflexivity| |].
  - split; intros [_ E]; exfalso; destruct (basis_in items (tr_qref tr)); try discriminate E;
      now destruct (st_b _ _ _ _ _).
  - split; intros [_ E]; discriminate E.
Qed.
Lemma TS_same p e payload items items' i id qr :
  (forall j q, AT1 items' i j qr q <-> AT1 items i j qr q) ->
  let C := TS p e payload items i id qr in let C' := TS p e payload items' i id qr in
  (forall k w, Prefix C' k w <-> Prefix C k w) /\ forall why, First C' why <-> First C why.
Proof.
  intros A C C'. apply same_rows; [reflexivity| |].
  - intros [|k] w w'; [|reflexivity]. destruct w; try reflexivity.
    change ((exists j q, AT1 items' i j qr q /\ w' = TBasis j q) <->
            (exists j q, AT1 items i j qr q /\ w' = TBasis j q)).
    split; intros (j & q & B & E); exists j, q; (split; [now apply A|exact E]).
  - intros [|k] w why; [|reflexivity]. destruct w; try reflexivity.
    change ((~ (exists j q, AT1 items' i j qr q) /\ why = missing_basis) <->
            (~ (exists j q, AT1 items i j qr q) /\ why = missing_basis)).
    split; intros [N E]; (split; [|exact E]); intros (j & q & B); apply N; exists j, q;
      now apply A.
Qed.
(* An admissible translation of E0a passes the ten rows, and the last data give its CC. *)
Lemma full_prefix p e payload items i id qr tr : AdmT_a p e payload items i (ST id qr) tr ->
  exists j q b tp r, Prefix (TS p e payload items i id qr) 10 (TSegments j q b tp r (tr_segs tr)) /\
    nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\ canonT q r (tr_segs tr) = cc_of q tr.
Proof.
  intros (j & q & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  exists j, q, b, tp, r. split; [|split; [rewrite A8; exact (proj2 A1)|]].
  2: exact (claim_of_the_unit _ _ _ _ _ _ _ A8).
  assert (Prefix (TS p e payload items i id qr) 6 (TRecord j q b tp r)) as P by now apply TS5_prefix.
  destruct A6 as (Pa & Is & Es & Sg). destruct A7 as (PT & _ & PD & _).
  set (C := TS p e payload items i id qr) in *. set (w := TSegments j q b tp r (tr_segs tr)).
  assert (Prefix C 7 w) as P7.
  { apply (prefix_step C 6 (TRecord j q b tp r)); [cbn; lia|exact P|]. now exists (tr_segs tr). }
  assert (Prefix C 8 w) as P8.
  { apply (prefix_step C 7 w); [cbn; lia|exact P7|]. split; [|reflexivity].
    split; [exact Pa|]. exists src. split; [now split|exact Sg]. }
  assert (Prefix C 9 w) as P9.
  { apply (prefix_step C 8 w); [cbn; lia|exact P8|]. now split. }
  apply (prefix_step C 9 w); [cbn; lia|exact P9|]. now split.
Qed.

(* The two kinds of reasons at a place of the unit. *)
Section Place.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit).
Variables (h : Header) (items : list Item) (i : nat) (x : Item).
Hypothesis out : gate_a p e u = UnitOk h items.
Hypothesis at_i : nth_error items i = Some x.
Let dec := dec_b pb (env_policy e) rv (env_t e) items (item_dec x).
Lemma reason_of_a w : dec = DWb (Known_a w) <-> item_dec x = DW w.
Proof.
  subst dec. destruct (item_dec x) as [q|tr|w'] eqn:D; cbn [dec_b].
  - split; discriminate.
  - destruct (trans_basis p e u h items i x tr out at_i D) as (_ & j & q & _ & B & _). rewrite B.
    split; [|discriminate]. now destruct (st_b _ _ _ _ _).
  - split; intro E; injection E as ->; reflexivity.
Qed.
Lemma reason_of_review w : dec = DWb (By_review w) <-> exists tr j q, item_dec x = DT tr /\
  nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\
  Status pb (env_policy e) rv (cc_of q tr) (env_t e) (Withheld w).
Proof.
  subst dec. pose proof (T4 p e u) as T. rewrite out in T.
  pose proof (admissible_items_nodup p e u h items T) as ND. split.
  - destruct (item_dec x) as [q|tr|w'] eqn:D; cbn [dec_b]; [discriminate| |discriminate].
    destruct (trans_basis p e u h items i x tr out at_i D) as (_ & j & q & J & B & _). rewrite B.
    pose proof (st_b_status pb (env_policy e) rv (cc_of q tr) (env_t e)) as S.
    destruct (st_b _ _ _ _ _) as [w'|st]; [|discriminate]. intro E. injection E as <-.
    now exists tr, j, q.
  - intros (tr & j & q & D & J & S). rewrite D. cbn [dec_b].
    rewrite (basis_found items j _ q ND J). apply status_ref in S. now rewrite <- S.
Qed.
End Place.

Theorem T4r_b p pb e rv u : Reasons p pb e rv u (gate_b p pb e rv u).
Proof.
  destruct (T4r p e u) as [Un It]. split.
  - intro why. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; cbn [review]; split.
    + discriminate.
    + intros (w & _ & F). apply Un in F. discriminate F.
    + intro E. injection E as <-. exists w. split; [reflexivity|]. now apply Un.
    + intros (w' & -> & F). apply Un in F. now injection F as ->.
  - intros sk OK. destruct (It sk OK) as (h & items & G & H & AL & Obs).
    exists h, (on_items (dec_b pb (env_policy e) rv (env_t e) items) items).
    split; [unfold gate_b; now rewrite G|]. split; [exact H|]. split; [now rewrite on_items_heads|].
    intros i s S. destruct (Obs i s S) as (x & N & O). eexists. rewrite on_items_nth, N.
    split; [reflexivity|]. cbn [ib_dec].
    pose proof (T4 p e u) as T. rewrite G in T.
    pose proof (admissible_items_nodup p e u h items T) as ND.
    destruct (T h items eq_refl) as (sk' & D' & _ & _ & _ & Each).
    rewrite (proj1 OK) in D'. injection D' as <-. destruct (Each i x s N S) as (Qx & Tx & _).
    intros [w|w]; cbn [First_b].
    + rewrite (reason_of_a p pb e rv u h items i x G N w), (O w).
      destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
      symmetry. apply TS_same. intros j q. apply at1_same.
    + rewrite (reason_of_review p pb e rv u h items i x G N w).
      destruct s as [id ev off len pr|id qr|id g b];
        try (split; [intros (tr & _ & _ & D & _); exact (Tx tr D)|easy]).
      pose proof (TS_same p e (pay u) items _ i id qr
        (fun j q => at1_same pb (env_policy e) rv (env_t e) items i j qr q)) as [Px _].
      split.
      * intros (tr & j & q & D & J & St).
        destruct (full_prefix _ _ _ _ _ _ _ _ (Tx tr D)) as (j' & q' & b & tp & r & P & J' & C).
        eexists. split; [apply Px, P|]. cbn [TS9b]. rewrite C.
        pose proof (basis_found items j _ q ND J) as B.
        rewrite (basis_found items j' _ q' ND J') in B. injection B as ->. exact St.
      * intros (w' & P & F). apply Px in P.
        destruct (item_dec x) as [q|tr|why] eqn:D.
        -- destruct (Qx q eq_refl).
        -- destruct (full_prefix _ _ _ _ _ _ _ _ (Tx tr eq_refl))
             as (j & q & b & tp & r & P' & J & C).
           assert (w' = TSegments j q b tp r (tr_segs tr)) as ->.
           { refine (prefix_unique _ _ 10 _ _ P P'). apply TS_rows; [|exact ND].
             exact (proj1 (proj1 (proj2 OK))). }
           cbn [TS9b] in F. rewrite C in F. now exists tr, j, q.
        -- exfalso. apply (proj1 (T4r_item_success p e u sk h items i _ x OK G S N)) with why;
             [now exists w'|exact D].
Qed.

(* ---------- DET ---------- *)
Section Output.
Variables (p : GateParams) (pb : ReviewParams) (e : Env) (rv : option Registry) (u : RawUnit).

Lemma same_dec d d' : (forall q, d = DQb q <-> d' = DQb q) ->
  (forall t, d = DTb t <-> d' = DTb t) ->
  (forall w, d = DWb w <-> d' = DWb w) -> d = d'.
Proof.
  intros Q T W. destruct d as [q|t|w]; symmetry; [now apply Q|now apply T|now apply W].
Qed.
Lemma adm_earlier l l' i s tr : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  AdmT_b p pb e rv (pay u) l i s tr -> AdmT_b p pb e rv (pay u) l' i s tr.
Proof.
  intros E. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  intros (j & q & b & tp & r & src & vT & vD & [J N] & Rest).
  exists j, q, b, tp, r, src, vT, vD. split; [|exact Rest]. split; [exact J|]. now rewrite <- E.
Qed.
Lemma quotes_earlier l l' i : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  forall qr j q, AT1 (quotes_of l') i j qr q <-> AT1 (quotes_of l) i j qr q.
Proof.
  intros E qr j q. unfold AT1, quotes_of. rewrite !nth_error_map.
  split; intros [J N]; (split; [exact J|]); [now rewrite (E j J)|now rewrite <- (E j J)].
Qed.
Lemma reason_earlier l l' i s w : (forall j, j < i -> nth_error l j = nth_error l' j) ->
  (First_b p pb e rv (pay u) l i s w <-> First_b p pb e rv (pay u) l' i s w).
Proof.
  intro E. destruct w as [w|w]; cbn [First_b].
  - destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
    symmetry. apply (TS_same p e (pay u) (quotes_of l) (quotes_of l') i id qr).
    intros j q. now apply quotes_earlier.
  - destruct s as [id ev off len pr|id qr|id g b]; [reflexivity| |reflexivity].
    destruct (TS_same p e (pay u) (quotes_of l) (quotes_of l') i id qr) as [P _];
      [intros j q; now apply quotes_earlier|].
    split; intros (x & X & F); exists x; (split; [now apply P|exact F]).
Qed.

Theorem one_output U U' : Meets p pb e rv u U -> Meets p pb e rv u U' -> U = U'.
Proof.
  intros (Ad & Co & Re) (Ad' & Co' & Re').
  destruct U as [h l|w].
  2: { destruct (proj1 (proj1 Re w) eq_refl) as (w0 & E & F). symmetry.
       apply (proj1 Re'). now exists w0. }
  destruct U' as [h' l'|w'].
  2: { destruct (proj1 (proj1 Re' w') eq_refl) as (w0 & E & F). apply (proj1 Re). now exists w0. }
  destruct (Ad h l eq_refl) as (sk & D & AU & Eh & AL & Each).
  destruct (Ad' h' l' eq_refl) as (sk' & D' & _ & Eh' & AL' & Each').
  rewrite D in D'. injection D' as <-.
  assert (G_ok p e u sk) as OK by now split.
  destruct (Co sk OK) as (h1 & l1 & E1 & CQ & CT). injection E1 as <- <-.
  destruct (Co' sk OK) as (h2 & l2 & E2 & CQ' & CT'). injection E2 as <- <-.
  destruct (proj2 Re sk OK) as (h3 & l3 & E3 & _ & _ & W). injection E3 as <- <-.
  destruct (proj2 Re' sk OK) as (h4 & l4 & E4 & _ & _ & W'). injection E4 as <- <-.
  f_equal; [now rewrite Eh, Eh'|]. apply nth_error_ext. intro i.
  induction i as [i IH] using lt_wf_ind.
  pose proof (f_equal (fun x => nth_error x i) AL) as A.
  pose proof (f_equal (fun x => nth_error x i) AL') as A'. cbn beta in A, A'.
  rewrite !nth_error_map in A, A'.
  destruct (nth_error (sk_items sk) i) as [s|] eqn:S; cbn [option_map] in A, A'.
  2: { destruct (nth_error l i); [discriminate|].
    destruct (nth_error l' i); [discriminate|reflexivity]. }
  destruct (nth_error l i) as [x|] eqn:X; [|discriminate].
  destruct (nth_error l' i) as [x'|] eqn:X'; [|discriminate].
  injection A as Ap Ak. injection A' as Ap' Ak'. f_equal.
  enough (ib_dec x = ib_dec x') as Ed.
  { destruct x as [x1 x2 x3], x' as [y1 y2 y3]. cbn [ib_pid ib_kind ib_dec] in *. congruence. }
  destruct (W i s S) as (y & Y & Wy). rewrite X in Y. injection Y as <-.
  destruct (W' i s S) as (y' & Y' & Wy'). rewrite X' in Y'. injection Y' as <-.
  destruct (Each i x s X S) as (Eq & Et & Ex). destruct (Each' i x' s X' S) as (Eq' & Et' & Ex').
  apply same_dec.
  - destruct s as [id ev off len pr|id qr|id g b].
    + destruct (CQ _ _ _ _ _ _ S) as (z & Z & Q). rewrite X in Z. injection Z as <-.
      destruct (CQ' _ _ _ _ _ _ S) as (z' & Z' & Q'). rewrite X' in Z'. injection Z' as <-.
      intro q. now rewrite Q, Q'.
    + intro q. split; intro H; [now apply Eq in H|now apply Eq' in H].
    + intro q. split; intro H; [now apply Eq in H|now apply Eq' in H].
  - destruct s as [id ev off len pr|id qr|id g b].
    + intro t. split; intro H; [now apply Et in H|now apply Et' in H].
    + destruct (CT _ _ _ S) as (z & Z & T). rewrite X in Z. injection Z as <-.
      destruct (CT' _ _ _ S) as (z' & Z' & T'). rewrite X' in Z'. injection Z' as <-.
      intro t. rewrite T, T'. split; apply adm_earlier; intros j J;
        [now apply IH|symmetry; now apply IH].
    + intro t. split; intro H; [now apply Et in H|now apply Et' in H].
  - intro w. rewrite Wy, Wy'. apply reason_earlier. intros j J. now apply IH.
Qed.
Theorem DET U : Meets p pb e rv u U <-> U = gate_b p pb e rv u.
Proof.
  assert (Meets p pb e rv u (gate_b p pb e rv u)) as B
    by (split; [apply T4_b|split; [apply T4c_b|apply T4r_b]]).
  split; [intro A; exact (one_output U _ A B)|]. now intros ->.
Qed.
End Output.
