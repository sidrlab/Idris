(* W9. gate_b against Admissible_b: T4_b with its two consequences, UNIQ and T4c_b of
   research/evidence-agent/E0B.md at the tag e0b-frozen (DECISION §63), for every registry and every
   parameter. gate_b is read as the second pass over the output of the accepted gate_a. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types PolicyTypes PolicySpec PolicyRefl W2Types InputSpec ManifestAlg
  ManifestRefl AdmissibleA AdmissibleAUnique GateA GateASound GateAComplete ReviewSpec AdmissibleB
  StatementsB ReviewAlg ReviewRefl GateB TheoremsForce TheoremsStatus.
Import ListNotations.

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
  exists items, U = UnitOk h items /\ itemsb = on_items (dec_b p pi rv t items) items.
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

(* ---------- The basis of a translation ---------- *)
(* A translation of gate_a stands at a KT, and the unit has its quote. *)
Lemma trans_basis p e u h items i x tr : gate_a p e u = UnitOk h items ->
  nth_error items i = Some x -> item_dec x = DT tr ->
  item_kind x = KT (tr_qref tr) /\ exists j q,
    nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\
    basis_in items (tr_qref tr) = Some q /\ tr_vu tr <= q_vu q.
Proof.
  intros G N D. pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (admissible_items_nodup p e u h items T) as ND.
  destruct (T h items eq_refl) as (sk & _ & _ & _ & AL & Each).
  apply (f_equal (fun l => nth_error l i)) in AL. rewrite !nth_error_map, N in AL.
  destruct (nth_error (sk_items sk) i) as [s|] eqn:S; [|easy]. injection AL as _ K.
  destruct (Each i x s N S) as (_ & A & _). specialize (A tr D).
  destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  destruct A as (j & q & b & tp & r & src & vT & vD & [_ J] & _ & _ & _ & _ & _ & _ & A8).
  assert (tr_qref tr = qr) as -> by (now rewrite A8). split; [exact K|]. exists j, q.
  split; [exact J|]. split; [exact (basis_found items j qr q ND J)|].
  rewrite A8. apply Nat.le_min_r.
Qed.

Lemma dq_back p pi rv t items d q : dec_b p pi rv t items d = DQb q -> d = DQ q.
Proof.
  destruct d as [q'|tr|w]; cbn [dec_b]; [intro E; now injection E as ->| |easy].
  destruct (basis_in items (tr_qref tr)); [|easy]. now destruct (st_b _ _ _ _ _).
Qed.
(* A quote and a translation of gate_b against the same place of the unit of gate_a. *)
Lemma quote_of_a p pb e rv u h itemsb i id k q : gate_b p pb e rv u = UnitOkB h itemsb ->
  nth_error itemsb i = Some (mkItemB id k (DQb q)) -> exists items,
  gate_a p e u = UnitOk h items /\ nth_error items i = Some (mkItem id k (DQ q)).
Proof.
  intros G N. apply review_ok in G. destruct G as [items [G ->]]. exists items. split; [exact G|].
  rewrite on_items_nth in N. destruct (nth_error items i) as [[id' k' d]|]; [|easy].
  injection N as -> -> D. now apply dq_back in D as ->.
Qed.
Lemma trans_of_a p pb e rv u h itemsb i id k tr : gate_b p pb e rv u = UnitOkB h itemsb ->
  nth_error itemsb i = Some (mkItemB id k (DTb tr)) -> exists items ta j q,
  gate_a p e u = UnitOk h items /\ nth_error items i = Some (mkItem id k (DT ta)) /\
  tr = with_status ta (trb_st tr) (trb_vu tr) /\ k = KT (tr_qref ta) /\
  nth_error items j = Some (mkItem (tr_qref ta) KQ (DQ q)) /\
  nth_error itemsb j = Some (mkItemB (tr_qref ta) KQ (DQb q)) /\
  Status pb (env_policy e) rv (cc_of q ta) (env_t e) (Admitted_as (trb_st tr)) /\
  EndOK pb (env_policy e) rv (cc_of q ta) (env_t e) (tr_vu ta) (trb_vu tr).
Proof.
  intros G N. apply review_ok in G. destruct G as [items [G ->]].
  rewrite on_items_nth in N. destruct (nth_error items i) as [[id' k' d]|] eqn:I; [|easy].
  injection N as -> -> D. cbn [item_dec] in D.
  destruct d as [q|ta|w]; [discriminate| |discriminate].
  destruct (trans_basis p e u h items i _ ta G I eq_refl) as (K & j & q & J & B & _).
  cbn [dec_b] in D. rewrite B in D.
  destruct (st_b pb (env_policy e) rv (cc_of q ta) (env_t e)) as [w|st] eqn:S; [discriminate|].
  injection D as <-. exists items, ta, j, q. cbn [with_status trb_st trb_vu].
  split; [exact G|]. split; [exact I|]. split; [reflexivity|]. split; [exact K|].
  split; [exact J|]. split; [now rewrite on_items_nth, J|].
  split; [rewrite <- S; apply st_b_status|apply end_ok].
Qed.

(* Every translation of gate_b has one CC: its basis is in the unit, and only once. *)
Lemma release_has_one_cc p pb e rv u h items i x tr : gate_b p pb e rv u = UnitOkB h items ->
  nth_error items i = Some x -> ib_dec x = DTb tr ->
  exists cc, ReleasesB (gate_b p pb e rv u) i tr cc /\
    forall cc', ReleasesB (gate_b p pb e rv u) i tr cc' -> cc' = cc.
Proof.
  intros G N D. destruct x as [id k d]. cbn [ib_dec] in D. subst d.
  destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N)
    as (la & ta & j & q & Ga & _ & Et & _ & Ja & J & _ & _).
  assert (trb_qref tr = tr_qref ta) as Q by (now rewrite Et).
  exists (cc_b q tr). split.
  - exists h, items, (mkItemB id k (DTb tr)), j, q. rewrite Q.
    split; [exact G|]. split; [exact N|]. split; [reflexivity|]. split; [exact J|reflexivity].
  - intros cc' (h' & items' & x' & j' & q' & G' & _ & _ & J' & ->).
    rewrite G in G'. injection G' as <- <-. rewrite Q in J'.
    destruct (quote_of_a _ _ _ _ _ _ _ _ _ _ _ G J') as (lb & Gb & Jb).
    rewrite Ga in Gb. injection Gb as <-. pose proof (T4 p e u) as T. rewrite Ga in T.
    pose proof (admissible_items_nodup p e u h la T) as ND.
    pose proof (basis_found la j _ q ND Ja) as B. rewrite (basis_found la j' _ q' ND Jb) in B.
    now injection B as ->.
Qed.
(* The status of a released translation is the one of its CC. *)
Lemma release_has_the_status p pb e rv u i tr cc : ReleasesB (gate_b p pb e rv u) i tr cc ->
  Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)).
Proof.
  intro R. pose proof R as (h & items & x & j & q & G & N & D & _ & _).
  destruct (release_has_one_cc p pb e rv u h items i x tr G N D) as (c & _ & One).
  destruct x as [id k d]. cbn [ib_dec] in D. subst d.
  destruct (trans_of_a _ _ _ _ _ _ _ _ _ _ _ G N)
    as (la & ta & j' & q' & _ & _ & Et & _ & _ & J & S & _).
  assert (cc = cc_of q' ta) as ->; [|exact S].
  rewrite (One cc R). symmetry. apply One. exists h, items, (mkItemB id k (DTb tr)), j', q'.
  split; [exact G|]. split; [exact N|]. split; [reflexivity|]. rewrite Et.
  split; [exact J|reflexivity].
Qed.

(* ---------- AdmT_a and AdmT_b of one translation ---------- *)
(* AT8b fixes the CC of its status: it is the one read from the unit. *)
Lemma admitted_cc pb rv e id qr q r vT vD tr : AT8b pb rv e id qr q r vT vD tr ->
  canonT q r (trb_segs tr) = cc_b q tr.
Proof. intros [E _]. rewrite E. reflexivity. Qed.
Lemma translation_only_at_ST p pb e rv pay items i s tr : AdmT_b p pb e rv pay items i s tr ->
  exists id qr, s = ST id qr.
Proof. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy]. now exists id, qr. Qed.
(* AT1–AT8 of the translation of gate_a give AT1–AT8b with the status and the end of its CC. *)
Lemma admissible_with_reviews p pb e rv pay items i s tr q st :
  NoDup (map item_pid items) -> AdmT_a p e pay items i s tr ->
  basis_in items (tr_qref tr) = Some q ->
  Status pb (env_policy e) rv (cc_of q tr) (env_t e) (Admitted_as st) ->
  AdmT_b p pb e rv pay (on_items (dec_b pb (env_policy e) rv (env_t e) items) items) i s
    (with_status tr st (end_b pb (env_policy e) rv (cc_of q tr) (env_t e) (tr_vu tr))).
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
Lemma admissible_without_reviews p pb e rv pay items i s tr :
  AdmT_b p pb e rv pay (on_items (dec_b pb (env_policy e) rv (env_t e) items) items) i s tr ->
  exists v q, AdmT_a p e pay items i s (lowered tr v) /\ trb_vu tr <= v /\
    (exists j, nth_error items j = Some (mkItem (trb_qref tr) KQ (DQ q))) /\
    Status pb (env_policy e) rv (cc_of q (lowered tr v)) (env_t e) (Admitted_as (trb_st tr)) /\
    EndOK pb (env_policy e) rv (cc_of q (lowered tr v)) (env_t e) v (trb_vu tr).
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

(* ---------- T4_b ---------- *)
Theorem T4_b p pb e rv u : Admissible_b p pb e rv u (gate_b p pb e rv u).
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
  - intros tr E. destruct (item_dec it) as [q|tr'|w] eqn:Dt; cbn [dec_b] in E; [easy| |easy].
    destruct (basis_in items (tr_qref tr')) as [q|] eqn:B; [|easy].
    destruct (st_b pb (env_policy e) rv (cc_of q tr') (env_t e)) as [w|st] eqn:S; [easy|].
    injection E as <-. apply admissible_with_reviews; [exact ND|now apply Tr|exact B|].
    rewrite <- S. apply st_b_status.
  - intros id g b E. now rewrite (X id g b E).
Qed.

(* The first consequence: no objection against a released translation is in force. *)
Theorem T4_b_unopposed p pb e rv u : Unopposed pb e rv (gate_b p pb e rv u).
Proof.
  intros i tr cc R. pose proof (release_has_the_status p pb e rv u i tr cc R) as S.
  destruct (trb_st tr); destruct S as [g [Hg [No _]]]; exists g; (split; [exact Hg|]);
    intros rp Ng; apply No; now exists rp.
Qed.
(* The second consequence: behind each pair of V stands an Accept of HELD, and no report on another
   CC is such an Accept unless the claims of these two CC collide. *)
Theorem T4_b_attested p pb e rv u : Attested pb e rv (gate_b p pb e rv u).
Proof.
  intros i tr cc V R E. pose proof (release_has_the_status p pb e rv u i tr cc R) as S.
  rewrite E in S. exact (reviewed_is_held _ _ _ _ _ _ S).
Qed.
Theorem T4_b_other_translation p pb e rv u i tr cc V :
  ReleasesB (gate_b p pb e rv u) i tr cc -> trb_st tr = Reviewed V ->
  exists g, Has (env_policy e) rv g /\ Held pb (env_policy e) cc (env_t e) g V /\
    forall w rp cc', rc_claim (rep_core rp) = rv_claim pb cc' -> cc' <> cc ->
      (rv_claim pb cc = rv_claim pb cc' -> cc = cc') ->
      ~ Stands pb (env_policy e) cc (env_t e) g w rp.
Proof.
  intros R E. destruct (T4_b_attested p pb e rv u i tr cc V R E) as (g & Hg & Hd).
  exists g. split; [exact Hg|]. split; [exact Hd|].
  intros w rp cc' Cl D N ((_ & L) & _). apply D. symmetry. apply N. congruence.
Qed.

(* ---------- UNIQ ---------- *)
Theorem UNIQ p pb e rv pay itemsb i s tr1 tr2 : NoDup (map ib_pid itemsb) ->
  AdmT_b p pb e rv pay itemsb i s tr1 -> AdmT_b p pb e rv pay itemsb i s tr2 -> tr1 = tr2.
Proof.
  intros ND A B. destruct s as [id ev off len pr|id qr|id g b]; [easy| |easy].
  destruct A as (j & q & b & tp & r & src & vT & vD &
    [_ A1] & A2 & A3 & A4 & A5 & A6 & A7 & F & S & V).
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

(* ---------- T4c_b ---------- *)
Theorem T4c_b p pb e rv u : Complete p pb e rv u (gate_b p pb e rv u).
Proof.
  intros sk [D AU]. destruct (T4c p e u sk D AU) as (h & items & G & _).
  pose proof (T4_b p pb e rv u) as Ad.
  pose proof (T4 p e u) as T. rewrite G in T.
  pose proof (admissible_items_nodup p e u h items T) as ND.
  unfold gate_b, review in *. rewrite G in *.
  exists h, (on_items (dec_b pb (env_policy e) rv (env_t e) items) items).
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
    + intro A. destruct (admissible_without_reviews _ _ _ _ _ _ _ _ _ A)
        as (v & q & Aa & _ & [j J] & S & V).
      apply Q in Aa. rewrite Aa. cbn [dec_b].
      change (tr_qref (lowered tr v)) with (trb_qref tr).
      rewrite (basis_found items j _ q ND J).
      apply status_ref in S. rewrite <- S. change (tr_vu (lowered tr v)) with v.
      rewrite <- (end_unique _ _ _ _ _ _ _ _ V (end_ok _ _ _ _ _ _)). now destruct tr.
Qed.
