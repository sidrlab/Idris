(* gate_b as a pass over the output of the accepted gate_a: it is admissible, complete and stable up
   to the end of the translation, and it keeps every quote. For every registry and every parameter.
   Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg PolicyRefl W2Types InputSpec
  GenericSpec GenericAlg GenericRefl OrderInstances ManifestAlg ManifestRefl PepSpec AdmissibleA
  AdmissibleAUnique GateA GateASound GateAComplete StabA TheoremsT7 ViewSpec HiQSpec
  E0bReview E0bGate CheckForce CheckAuthority CheckStatus.
Import ListNotations.

(* ---------- The computation ---------- *)
Definition ends (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t : Time) :=
  match rv with
  | Some g => if id_eqb (reg_ppid g) (policy_id pi) then
      map (fun rp => rc_exp (rep_core rp)) (accs p pi g (rv_claim p cc) (cc_tlang cc)) else []
  | None => [] end.
Definition basis_in (items : list Item) (qr : PropId) : option QuoteOut :=
  find_basis qr (map (fun i => (item_pid i, item_dec i)) items).
Definition review_dec (p : ReviewParams) (pi : Policy) (rv : option Registry) (t : Time)
    (items : list Item) (d : Decision) : DecisionB := match d with
  | DQ q => DQb q
  | DW w => DWb (Known_a w)
  | DT tr => match basis_in items (tr_qref tr) with
    | None => DWb (Known_a missing_basis)
    | Some q => match st_b p pi rv (cc_of q tr) t with
      | Withheld w => DWb (By_review w)
      | Admitted_as st => DTb (with_status tr st
          (future_min t (tr_vu tr) (ends p pi rv (cc_of q tr) t))) end end end.
Definition review p pi rv t (U : Unit) : UnitB := match U with
  | UnitW w => UnitWB (Known_a w)
  | UnitOk h items => UnitOkB h (on_items (review_dec p pi rv t items) items) end.
Definition gate_b (p : GateParams) (rp : ReviewParams) (e : Env) (rv : option Registry)
    (u : RawUnit) : UnitB := review rp (env_policy e) rv (env_t e) (gate_a p e u).

(* ---------- The end ---------- *)
Lemma ends_ref p pi rv cc t b : t < b -> (In b (ends p pi rv cc t) <->
  exists g rp, Has pi rv g /\ ValidAcc p pi cc t g rp /\ b = rc_exp (rep_core rp)).
Proof.
  intro L. unfold ends. destruct rv as [g|].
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
Lemma end_ok p pi rv cc t cap : EndOK p pi rv cc t cap (future_min t cap (ends p pi rv cc t)).
Proof.
  unfold EndOK. eapply minok_future; [|apply future_min_sound]. intros b L. now apply ends_ref.
Qed.
Lemma end_unique p pi rv cc t cap v w :
  EndOK p pi rv cc t cap v -> EndOK p pi rv cc t cap w -> v = w.
Proof. apply MinOK_unique. Qed.
(* CALC for the end: end_b computes the least of cap and of the ends of the Accepts in force. *)
Definition end_b (p : ReviewParams) (pi : Policy) (rv : option Registry) (cc : CC) (t cap : Time) : Time :=
  future_min t cap (ends p pi rv cc t).
Theorem end_is_computed p pi rv cc t cap v : EndOK p pi rv cc t cap v <-> v = end_b p pi rv cc t cap.
Proof. split; [intro H; exact (end_unique _ _ _ _ _ _ _ _ H (end_ok _ _ _ _ _ _))|intros ->; apply end_ok]. Qed.
(* A translation without a review keeps its end. *)
Lemma end_unreviewed p pi rv cc t cap v : Status p pi rv cc t (Admitted_as Unreviewed_b) ->
  EndOK p pi rv cc t cap v -> v = cap.
Proof.
  intros [g [H [_ N]]] [_ [_ [E|[[g' [rp [H' [A _]]]] _]]]]; [exact E|]. exfalso. apply N.
  rewrite (has_one _ _ _ _ H H'). now exists rp.
Qed.

(* ---------- Positions of the two units ---------- *)
Lemma on_items_nth f items i : nth_error (on_items f items) i =
  option_map (fun x => mkItemB (item_pid x) (item_kind x) (f (item_dec x))) (nth_error items i).
Proof. apply nth_error_map. Qed.
Lemma on_items_pids f items : map ib_pid (on_items f items) = map item_pid items.
Proof. unfold on_items. rewrite map_map. reflexivity. Qed.
Lemma on_items_heads f items : map (fun x => (ib_pid x, ib_kind x)) (on_items f items) =
  map (fun x => (item_pid x, item_kind x)) items.
Proof. unfold on_items. rewrite map_map. reflexivity. Qed.
Lemma review_ok p pi rv t U h itemsb : review p pi rv t U = UnitOkB h itemsb ->
  exists items, U = UnitOk h items /\ itemsb = on_items (review_dec p pi rv t items) items.
Proof. destruct U as [h' items|w]; [|easy]. intro E. injection E as <- <-. now exists items. Qed.
Lemma basis_found items j qr q : NoDup (map item_pid items) ->
  nth_error items j = Some (mkItem qr KQ (DQ q)) -> basis_in items qr = Some q.
Proof.
  intros ND N. unfold basis_in, find_basis.
  assert (forall l, NoDup (map item_pid l) -> In (mkItem qr KQ (DQ q)) l ->
    find (fun x => id_eqb (fst x) qr) (map (fun i => (item_pid i, item_dec i)) l) =
    Some (qr, DQ q)) as F.
  { induction l as [|x l IH]; [easy|]. intros D [->|I]; cbn [map find fst item_pid item_dec].
    - now rewrite (proj2 (id_eqb_spec _ qr qr) eq_refl).
    - inversion D as [|? ? X D']; subst. destruct (id_eqb (item_pid x) qr) eqn:E.
      + apply id_eqb_spec in E. exfalso. apply X. rewrite E.
        exact (in_map item_pid l _ I).
      + now apply IH. }
  now rewrite (F items ND (nth_error_In _ _ N)).
Qed.

(* ---------- One translation, before and after ---------- *)
Lemma dq_back p pi rv t items d q : review_dec p pi rv t items d = DQb q -> d = DQ q.
Proof.
  destruct d as [q'|tr|w]; cbn [review_dec]; [intro E; now injection E as ->| |easy].
  destruct (basis_in items (tr_qref tr)); [|easy]. now destruct (st_b _ _ _ _ _).
Qed.
(* AT1–AT8 of the translation of gate_a give AT1–AT8b with the status and the end of its claim. *)
Lemma raise p rp e rv pay items i s tr q st :
  NoDup (map item_pid items) -> AdmT_a p e pay items i s tr ->
  basis_in items (tr_qref tr) = Some q ->
  Status rp (env_policy e) rv (cc_of q tr) (env_t e) (Admitted_as st) ->
  AdmT_b p rp e rv pay (on_items (review_dec rp (env_policy e) rv (env_t e) items) items) i s
    (with_status tr st (future_min (env_t e) (tr_vu tr)
      (ends rp (env_policy e) rv (cc_of q tr) (env_t e)))).
Proof.
  intros ND A B S. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  destruct A as (j & q' & b & tp & r & src & vT & vD & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
  assert (q' = q) as ->.
  { destruct A1 as [_ N]. apply (basis_found items j qr q' ND) in N.
    rewrite A8 in B. cbn [tr_qref] in B. congruence. }
  assert (canonT q r (tr_segs tr) = cc_of q tr) as C by exact (claim_of_the_unit _ _ _ _ _ _ _ A8).
  exists j, q, b, tp, r, src, vT, vD.
  split; [split; [exact (proj1 A1)|rewrite on_items_nth, (proj2 A1); reflexivity]|].
  split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. unfold AT8b.
  cbn [trb_segs trb_st trb_vu with_status]. rewrite C.
  split; [rewrite A8; reflexivity|]. split; [exact S|].
  replace (Nat.min (Nat.min vT vD) (q_vu q)) with (tr_vu tr) by (now rewrite A8). apply end_ok.
Qed.
(* The same back: every translation that AdmT_b admits comes from one that AdmT_a admits. *)
Definition lowered (tr : TransOutB) (v : Time) : TransOut :=
  mkTrans (trb_pid tr) (trb_qref tr) (trb_rev tr) (trb_aoff tr) (trb_len tr) (trb_tlang tr)
    (trb_segs tr) Unreviewed (trb_rid tr) (trb_prov tr) (trb_mver tr) (trb_gl tr) v.
Lemma lower p rp e rv pay items i s tr :
  AdmT_b p rp e rv pay (on_items (review_dec rp (env_policy e) rv (env_t e) items) items) i s tr ->
  exists v q, AdmT_a p e pay items i s (lowered tr v) /\ trb_vu tr <= v /\
    (exists j, nth_error items j = Some (mkItem (trb_qref tr) KQ (DQ q))) /\
    Status rp (env_policy e) rv (cc_of q (lowered tr v)) (env_t e) (Admitted_as (trb_st tr)) /\
    EndOK rp (env_policy e) rv (cc_of q (lowered tr v)) (env_t e) v (trb_vu tr).
Proof.
  destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  intros (j & q & b & tp & r & src & vT & vD & [J N] & A2 & A3 & A4 & A5 & A6 & A7 & F & S & V).
  rewrite on_items_nth in N. destruct (nth_error items j) as [[pid k d]|] eqn:X; [|easy].
  injection N as -> -> D. apply dq_back in D. subst d.
  exists (Nat.min (Nat.min vT vD) (q_vu q)), q.
  assert (canonT q r (trb_segs tr) =
    cc_of q (lowered tr (Nat.min (Nat.min vT vD) (q_vu q)))) as C.
  { unfold cc_of, lowered. cbn [tr_rev tr_aoff tr_len tr_tlang tr_segs tr_prov tr_mver tr_gl].
    rewrite F. reflexivity. }
  rewrite C in S, V. split; [|split; [exact (proj1 V)|split; [|now split]]].
  - exists j, q, b, tp, r, src, vT, vD. split; [now split|]. split; [exact A2|].
    split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. unfold AT8, lowered. rewrite F. reflexivity.
  - exists j. rewrite F. exact X.
Qed.

(* ---------- T4_b: the output is admissible ---------- *)
Theorem gate_b_is_admissible p rp e rv u : Admissible_b p rp e rv u (gate_b p rp e rv u).
Proof.
  intros h itemsb O. apply review_ok in O. destruct O as [items [G ->]].
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (admissible_items_nodup p e u h items T) as ND.
  destruct (T h items eq_refl) as (sk & D & AU & H & AL & Each).
  exists sk. split; [exact D|]. split; [exact AU|]. split; [exact H|].
  split; [now rewrite on_items_heads|]. intros i x s N N'.
  rewrite on_items_nth in N. destruct (nth_error items i) as [it|] eqn:I; [|easy].
  injection N as <-. cbn [ib_dec]. destruct (Each i it s I N') as (Q & Tr & X).
  split; [intros q E; apply Q; exact (dq_back _ _ _ _ _ _ _ E)|]. split.
  - intros tr E. destruct (item_dec it) as [q|tr'|w] eqn:Dt; cbn [review_dec] in E; [easy| |easy].
    destruct (basis_in items (tr_qref tr')) as [q|] eqn:B; [|easy].
    destruct (st_b rp (env_policy e) rv (cc_of q tr') (env_t e)) as [w|st] eqn:S; [easy|].
    injection E as <-. apply raise; [exact ND|now apply Tr|exact B|].
    rewrite <- S. apply st_b_status.
  - intros id g b E. now rewrite (X id g b E).
Qed.

(* ---------- At most one translation is admissible ---------- *)
Theorem AdmT_b_is_functional p rp e rv pay itemsb i s tr1 tr2 : NoDup (map ib_pid itemsb) ->
  AdmT_b p rp e rv pay itemsb i s tr1 -> AdmT_b p rp e rv pay itemsb i s tr2 -> tr1 = tr2.
Proof.
  intros ND A B. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  destruct A as (j & q & b & tp & r & src & vT & vD & [_ A1] & A2 & A3 & A4 & A5 & A6 & A7 & F & S & V).
  destruct B as (j' & q' & b' & tp' & r' & src' & vT' & vD' &
    [_ B1] & B2 & B3 & B4 & B5 & B6 & B7 & F' & S' & V').
  assert (mkItemB qr KQ (DQb q) = mkItemB qr KQ (DQb q')) as E.
  { apply (nodup_map_unique _ _ ib_pid itemsb); [exact ND|exact (nth_error_In _ _ A1)|
      exact (nth_error_In _ _ B1)|reflexivity]. }
  injection E as <-. destruct (AT2_unique p pay id b b' tp tp' A2 B2) as [<- <-].
  assert (r = r') as <- by (eapply AT3_unique; eauto).
  assert (trb_segs tr1 = trb_segs tr2) as G
    by (unfold AT5 in A5, B5; cbn [as_a tr_segs] in A5, B5; congruence).
  destruct A7 as (_ & LT & _ & LD). destruct B7 as (_ & LT' & _ & LD').
  assert (vT = vT') as <- by (unfold LeaseOK in LT, LT'; eapply MinOK_unique; eauto).
  assert (vD = vD') as <- by (unfold LeaseOK in LD, LD'; eapply MinOK_unique; eauto).
  rewrite <- G in S', V'.
  assert (trb_st tr1 = trb_st tr2) as Es.
  { pose proof (status_unique _ _ _ _ _ _ _ S S') as X. now injection X. }
  pose proof (end_unique _ _ _ _ _ _ _ _ V V') as Ev. rewrite F, F', G, Es, Ev. reflexivity.
Qed.

(* ---------- T4c_b: an admissible translation is released ---------- *)
Theorem gate_b_is_complete p rp e rv u sk : gp_dec_sk p (sb u) = Some sk ->
  AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
  exists h itemsb, gate_b p rp e rv u = UnitOkB h itemsb /\
    (forall i id ev off len pr, nth_error (sk_items sk) i = Some (SQ id ev off len pr) ->
      exists x, nth_error itemsb i = Some x /\ forall q, ib_dec x = DQb q <->
        AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) (SQ id ev off len pr) q) /\
    (forall i id qr, nth_error (sk_items sk) i = Some (ST id qr) ->
      exists x, nth_error itemsb i = Some x /\ forall tr, ib_dec x = DTb tr <->
        AdmT_b p rp e rv (pay u) itemsb i (ST id qr) tr).
Proof.
  intros D AU. destruct (T4c p e u sk D AU) as (h & items & G & _).
  pose proof (gate_b_is_admissible p rp e rv u) as Ad.
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (admissible_items_nodup p e u h items T) as ND.
  unfold gate_b, review in *. rewrite G in *.
  exists h, (on_items (review_dec rp (env_policy e) rv (env_t e) items) items).
  split; [reflexivity|]. split.
  - intros i id ev off len pr N.
    destruct (T4c_Q_iff p e u sk h items i id ev off len pr D AU G N) as (x & X & Q).
    eexists. rewrite on_items_nth, X. split; [reflexivity|]. cbn [ib_dec]. intro q.
    rewrite <- Q. split; [apply dq_back|]. now intros ->.
  - intros i id qr N.
    destruct (T4c_T_iff p e u sk h items i id qr D AU G N) as (x & X & Q).
    eexists. rewrite on_items_nth, X. split; [reflexivity|]. cbn [ib_dec]. intro tr. split.
    + intro E. destruct (Ad h _ eq_refl) as (sk' & D' & _ & _ & _ & Each).
      rewrite D in D'. injection D' as <-.
      eapply (proj1 (proj2 (Each i _ _ (eq_trans (on_items_nth _ _ _) (f_equal _ X)) N))).
      exact E.
    + intro A. destruct (lower _ _ _ _ _ _ _ _ _ A) as (v & q & Aa & _ & [j J] & S & V).
      apply Q in Aa. rewrite Aa. cbn [review_dec].
      change (tr_qref (lowered tr v)) with (trb_qref tr).
      rewrite (basis_found items j _ q ND J).
      apply status_ref in S. rewrite <- S. change (tr_vu (lowered tr v)) with v.
      rewrite <- (end_unique _ _ _ _ _ _ _ _ V (end_ok _ _ _ _ _ _)). now destruct tr.
Qed.

Print Assumptions end_is_computed.
Print Assumptions gate_b_is_admissible.
Print Assumptions AdmT_b_is_functional.
Print Assumptions gate_b_is_complete.
