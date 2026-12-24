(* What the reviews change in the output of gate_a and what time and the choice of rows do to it,
   for every registry and every parameter. Not a result of W9. *)
From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types PolicyTypes PolicySpec PolicyAlg W2Types InputSpec GenericSpec
  GenericAlg ManifestAlg ManifestRefl AdmissibleA AdmissibleAUnique GateA GateASound StabA
  TheoremsT7 ViewSpec HiQSpec E0bReview E0bGate CheckForce CheckAuthority CheckStatus CheckGate.
Import ListNotations.

(* ---------- CONS: position by position ---------- *)
(* The quote under a translation of gate_a, and that a translation stands only at a KT. *)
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

Definition Reviewed_from (rp : ReviewParams) (e : Env) (rv : option Registry) (items : list Item)
    (d : Decision) (d' : DecisionB) : Prop := match d with
  | DT tr => exists j q, nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) /\
      let S := Status rp (env_policy e) rv (cc_of q tr) (env_t e) in
      ((exists w, d' = DWb (By_review w) /\ S (Withheld w)) \/
       (exists st v, d' = DTb (with_status tr st v) /\ S (Admitted_as st) /\ v <= tr_vu tr /\
          EndOK rp (env_policy e) rv (cc_of q tr) (env_t e) (tr_vu tr) v /\
          (st = Unreviewed_b -> v = tr_vu tr)))
  | _ => d' = iota_dec d end.
Theorem reviews_change_only_translations p rp e rv u :
  (forall w, gate_a p e u = UnitW w -> gate_b p rp e rv u = UnitWB (Known_a w)) /\
  (forall h items, gate_a p e u = UnitOk h items -> exists itemsb,
     gate_b p rp e rv u = UnitOkB h itemsb /\ length itemsb = length items /\
     forall i x, nth_error items i = Some x -> exists y, nth_error itemsb i = Some y /\
       ib_pid y = item_pid x /\ ib_kind y = item_kind x /\
       Reviewed_from rp e rv items (item_dec x) (ib_dec y)).
Proof.
  unfold gate_b. split; [now intros w ->|]. intros h items G. rewrite G. eexists.
  split; [reflexivity|]. split; [apply length_map|]. intros i x N. eexists.
  rewrite on_items_nth, N. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  cbn [ib_dec]. destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  destruct (trans_basis p e u h items i x tr G N D) as (_ & j & q & J & B & _).
  exists j, q. split; [exact J|]. cbn [review_dec]. rewrite B.
  pose proof (st_b_status rp (env_policy e) rv (cc_of q tr) (env_t e)) as S.
  destruct (st_b rp (env_policy e) rv (cc_of q tr) (env_t e)) as [w|st]; [left|right].
  - now exists w.
  - pose proof (end_ok rp (env_policy e) rv (cc_of q tr) (env_t e) (tr_vu tr)) as E.
    exists st. eexists. split; [reflexivity|]. split; [exact S|]. split; [exact (proj1 E)|].
    split; [exact E|]. intros ->. exact (end_unreviewed _ _ _ _ _ _ _ S E).
Qed.
(* A registry to this policy without reports changes nothing. *)
Theorem no_reports_change_nothing p rp e g u : reg_ppid g = policy_id (env_policy e) ->
  (forall w r, ~ In (RowR w r) (reg_rows g)) -> gate_b p rp e (Some g) u = iota (gate_a p e u).
Proof.
  intros P N. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review iota]. f_equal. unfold on_items. apply map_ext_in. intros x I. f_equal.
  destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  apply In_nth_error in I. destruct I as [i I].
  destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & _ & B & _).
  cbn [review_dec]. rewrite B.
  assert (forall r, ~ ValidAcc rp (env_policy e) (cc_of q tr) (env_t e) g r) as Va
    by (intros r [[w [[J _] _]] _]; exact (N w r J)).
  assert (Has (env_policy e) (Some g) g) as Hg by now split.
  assert (Status rp (env_policy e) (Some g) (cc_of q tr) (env_t e) (Admitted_as Unreviewed_b)) as S.
  { exists g. split; [exact Hg|]. split; [|intros [r A]; exact (Va r A)].
    intros [r [[w [[J _] _]] _]]. exact (N w r J). }
  pose proof (end_unreviewed _ _ _ _ _ (tr_vu tr) _ S (end_ok _ _ _ _ _ _)) as E.
  apply status_ref in S. rewrite <- S, E. now destruct tr as [? ? ? ? ? ? ? [] ? ? ? ? ?].
Qed.

(* ---------- hiQ: the quotes do not depend on the reviews ---------- *)
Definition iota_hi_item (i : HiItem) : HiItemB :=
  mkHiItemB (hi_pid i) (hi_kind i) (option_map iota_dec (hi_dec i)).
Definition iota_hi (x : HiUnit) : HiUnitB := match x with
  | HW w => HWb (Known_a w) | HOk h l => HOkb h (map iota_hi_item l) end.
Theorem hiQ_of_iota U : hiQ_b (iota U) = iota_hi (hiQ U).
Proof.
  destruct U as [h items|w]; [|reflexivity]. cbn [iota hiQ_b hiQ iota_hi]. f_equal.
  unfold on_items. rewrite !map_map. apply map_ext. now intros [id [|qr|g] d].
Qed.
Theorem reviews_keep_hiQ p rp e rv u : hiQ_b (gate_b p rp e rv u) = iota_hi (hiQ (gate_a p e u)).
Proof.
  unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review hiQ_b hiQ iota_hi]. f_equal. unfold on_items. rewrite !map_map. apply map_ext_in.
  intros x I. apply In_nth_error in I. destruct I as [i I].
  pose proof (trans_basis p e u h items i x) as T.
  destruct x as [id [|qr|g] d]; cbn [hi_item_b hi_item iota_hi_item item_kind] in *;
    [|reflexivity|]; destruct d as [q|tr|w]; try reflexivity;
    destruct (T tr G I eq_refl) as [K _]; discriminate K.
Qed.
Theorem T7_with_reviews p rp1 rp2 M Pi c t H1 H2 O1 O2 rv1 rv2 u1 u2 :
  gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2) ->
  hiQ_b (gate_b p rp1 (mkEnv M Pi H1 O1 c t) rv1 u1) =
  hiQ_b (gate_b p rp2 (mkEnv M Pi H2 O2 c t) rv2 u2).
Proof. intro D. rewrite !reviews_keep_hiQ. f_equal. now apply T7. Qed.

(* ---------- view of a unit of E0a ---------- *)
Definition iota_blk (b : Block) : BlockB := match b with
  | QB b => QBb b | TB b => TBb b | WB i k w => WBb i k (Known_a w) | XB i k => XBb i k end.
Definition iota_view (v : View) : ViewB :=
  (fst v, map (fun g => (iota_blk (head g), map iota_blk (tail g))) (snd v)).
Lemma view_with_iota (f : Item -> Block) (f' : ItemB -> BlockB) items h :
  (forall x, In x items -> f' (mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))) =
     iota_blk (f x)) ->
  view_with_b f' (UnitOkB h (on_items iota_dec items)) = iota_view (view_with f (UnitOk h items)).
Proof.
  intro F. unfold view_with_b, view_with, iota_view, on_items. cbn [fst snd]. f_equal.
  assert (forall (g : ItemB -> bool) (g' : Item -> bool) l,
    (forall x, g (mkItemB (item_pid x) (item_kind x) (iota_dec (item_dec x))) = g' x) ->
    filter g (map (fun i => mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i))) l) =
    map (fun i => mkItemB (item_pid i) (item_kind i) (iota_dec (item_dec i))) (filter g' l)) as Fi.
  { intros g g' l E. induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. rewrite E, IH.
    now destruct (g' x). }
  rewrite (Fi is_head_b is_head) by (now intros [id [|qr|g] d]). rewrite !map_map.
  apply map_ext_in. intros x I. apply filter_In in I. destruct I as [I _]. cbn [head tail ib_pid].
  f_equal; [now apply F|]. rewrite (Fi _ (refers_to (item_pid x))) by reflexivity. rewrite !map_map.
  apply map_ext_in. intros y J. apply filter_In in J. now apply F.
Qed.
Theorem view_of_iota U : view_b (iota U) = iota_view (view U).
Proof.
  destruct U as [h items|w]; [|reflexivity]. apply view_with_iota. intros x _.
  unfold blk_b, blk. cbn [ib_dec ib_pid ib_kind].
  destruct (item_dec x) as [q|[? ? ? ? ? ? ? [] ? ? ? ? ?]|w]; reflexivity.
Qed.
Theorem view_t_of_iota U td : view_t_b (iota U) td = iota_view (view_t U td).
Proof.
  destruct U as [h items|w]; [|reflexivity]. apply view_with_iota. intros x _.
  unfold blk_t_b, blk_t, blk_b, blk. cbn [ib_dec ib_pid ib_kind].
  destruct (item_dec x) as [q|[? ? ? ? ? ? ? [] ? ? ? ? v]|w]; [|
    |reflexivity]; cbn [iota_dec with_status tr_vu tb_vu TB_of_b TB_of trb_vu].
  - now destruct (qb_vu (QB_of q) <=? td).
  - now destruct (v <=? td).
Qed.

(* ---------- STAB_b ---------- *)
Lemma end_later p pi rv cc t t' cap v : t <= t' < v ->
  EndOK p pi rv cc t cap v -> EndOK p pi rv cc t' cap v.
Proof.
  intros T [C [L M]]. split; [exact C|]. split.
  - intros b [g [rp [H [[A X] ->]]]] B. apply L; [|lia]. exists g, rp. split; [exact H|].
    split; [split; [exact A|lia]|reflexivity].
  - destruct M as [M|[[g [rp [H [[A _] E]]]] _]]; [now left|right]. split; [|lia].
    exists g, rp. split; [exact H|]. split; [split; [exact A|lia]|exact E].
Qed.
Theorem gate_b_is_stable p rp M Pi H O c t rv u h itemsb i y vu :
  gate_b p rp (mkEnv M Pi H O c t) rv u = UnitOkB h itemsb -> nth_error itemsb i = Some y ->
  (exists q, ib_dec y = DQb q /\ vu = q_vu q) \/ (exists tr, ib_dec y = DTb tr /\ vu = trb_vu tr) ->
  forall t', t <= t' < vu -> exists h' itemsb',
    gate_b p rp (mkEnv M Pi H O c t') rv u = UnitOkB h' itemsb' /\
    h' = mkHeader (h_uid h) (h_kid h) (h_ppid h) (h_c h) t' /\
    nth_error itemsb' i = nth_error itemsb i.
Proof.
  intros G N D t' T. unfold gate_b in G. apply review_ok in G. destruct G as [items [G ->]].
  rewrite on_items_nth in N. destruct (nth_error items i) as [x|] eqn:I; [|easy].
  injection N as <-. cbn [ib_dec env_policy env_t] in D.
  unfold gate_b. cbn [env_policy env_t].
  destruct (item_dec x) as [q|tr|w] eqn:Dx; cbn [review_dec] in D.
  - destruct D as [[q' [E ->]]|[tr [E _]]]; [|easy]. injection E as <-.
    destruct (STAB_a p M Pi H O c t u h items i x (q_vu q) G I
      (or_introl (ex_intro _ q (conj Dx eq_refl))) t' T) as (h' & items' & G' & Hh & N').
    exists h'. eexists. rewrite G'. split; [reflexivity|]. split; [exact Hh|].
    rewrite !on_items_nth, N', I. cbn [option_map]. now rewrite Dx.
  - destruct (trans_basis p _ u h items i x tr G I Dx) as (_ & j & q & J & B & Vq).
    rewrite B in D. destruct (st_b rp Pi rv (cc_of q tr) t) as [w|st] eqn:S;
      [destruct D as [[? [? _]]|[? [? _]]]; easy|].
    destruct D as [[q' [E _]]|[tr' [E ->]]]; [easy|]. injection E as <-.
    cbn [trb_vu with_status] in T.
    pose proof (end_ok rp Pi rv (cc_of q tr) t (tr_vu tr)) as En.
    set (v := future_min t (tr_vu tr) (ends rp Pi rv (cc_of q tr) t)) in *.
    assert (v <= tr_vu tr) as Lv by exact (proj1 En).
    destruct (STAB_a p M Pi H O c t u h items i x (tr_vu tr) G I
      (or_intror (ex_intro _ tr (conj Dx eq_refl))) t' ltac:(lia)) as (h' & items' & G' & Hh & N').
    destruct (STAB_a p M Pi H O c t u h items j _ (q_vu q) G J
      (or_introl (ex_intro _ q (conj eq_refl eq_refl))) t' ltac:(lia)) as (h2 & items2 & G2 & _ & N2).
    rewrite G' in G2. injection G2 as <- <-. rewrite J in N2.
    exists h'. eexists. rewrite G'. split; [reflexivity|]. split; [exact Hh|].
    rewrite !on_items_nth, N', I. cbn [option_map]. rewrite Dx. cbn [review_dec].
    pose proof (T4 p (mkEnv M Pi H O c t') u) as T'. rewrite G' in T'.
    rewrite B, (basis_found items' j _ q (admissible_items_nodup _ _ _ _ _ T') N2), S.
    assert (st_b rp Pi rv (cc_of q tr) t' = Admitted_as st) as ->.
    { symmetry. apply status_ref. apply (status_holds_until_exp rp Pi rv (cc_of q tr) t t').
      - lia.
      - intros g r Hg A. apply Nat.lt_le_trans with v; [lia|]. apply (proj1 (proj2 En)).
        + now exists g, r.
        + exact (proj2 A).
      - apply status_ref. now symmetry. }
    now rewrite (end_unique _ _ _ _ _ _ _ _ (end_ok rp Pi rv (cc_of q tr) t' (tr_vu tr))
      (end_later _ _ _ _ _ _ _ _ T En)).
  - destruct D as [[? [? _]]|[? [? _]]]; easy.
Qed.

(* ---------- The rows about the claims of the unit are enough ---------- *)
Definition Concerns (g : Registry) (d : Digest) (x : Row) : Prop := match x with
  | RowR _ rp => rc_claim (rep_core rp) = d
  | RowE _ e => exists w rp, In (RowR w rp) (reg_rows g) /\ rc_claim (rep_core rp) = d /\
      ec_target (ev_core e) = repid rp end.
Definition Part (g g' : Registry) (d : Digest) : Prop :=
  reg_ppid g' = reg_ppid g /\ reg_editors g' = reg_editors g /\
  (forall x, In x (reg_rows g') -> In x (reg_rows g)) /\
  (forall x, In x (reg_rows g) -> Concerns g d x -> In x (reg_rows g')).
Section Part.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis part : Part g g' d.
Lemma part_revk k : RevK pi g' k <-> RevK pi g k.
Proof. unfold RevK. now rewrite (proj1 (proj2 part)). Qed.
Lemma part_trusted L who pr k w : Trusted pi g' L who pr k l w <-> Trusted pi g L who pr k l w.
Proof.
  unfold Trusted. split; intros [a (G & C & W & V)]; exists a; repeat split; try easy;
    intro R; now apply V, part_revk.
Qed.
Lemma part_knownE e rp : KnownE p pi g' e rp l <-> KnownE p pi g e rp l.
Proof. unfold KnownE, Right. now rewrite (proj1 (proj2 part)). Qed.
Lemma part_trustE w e rp : TrustE p pi g' w e rp l <-> TrustE p pi g w e rp l.
Proof.
  unfold TrustE, Right. rewrite (proj1 (proj2 part)).
  split; intros [S [L [R T]]]; (split; [exact S|]); exists L; (split; [exact R|]);
    now apply part_trusted.
Qed.
Lemma part_listed w rp : Listed g' d w rp <-> Listed g d w rp.
Proof.
  destruct part as (_ & _ & Sub & Sup). unfold Listed. split; intros [I D]; (split; [|exact D]).
  - now apply Sub.
  - now apply Sup.
Qed.
Lemma part_named w w' e rp : Listed g d w rp -> (Named g' w' e rp <-> Named g w' e rp).
Proof.
  intros [I D]. destruct part as (_ & _ & Sub & Sup). unfold Named.
  split; intros [J Q]; (split; [|exact Q]).
  - now apply Sub.
  - apply Sup; [exact J|]. now exists w, rp.
Qed.
Lemma part_objection w rp : Objection p pi g' d l w rp <-> Objection p pi g d l w rp.
Proof. unfold Objection. now rewrite part_listed. Qed.
Lemma part_accept rp : AccOn p pi g' d l rp <-> AccOn p pi g d l rp.
Proof.
  unfold AccOn. split; intros [w (I & V & T & K & O)]; exists w.
  - apply part_listed in I. split; [exact I|]. split; [exact V|].
    split; [destruct T as [S T]; split; [exact S|now apply part_trusted]|]. split.
    + intros [w' [e [N H]]]. apply K. exists w', e. split; [now apply (part_named w)|].
      now apply part_knownE.
    + intros [w' [r [H R]]]. apply O. exists w', r. split; [now apply part_objection|exact R].
  - split; [now apply part_listed|]. split; [exact V|].
    split; [destruct T as [S T]; split; [exact S|now apply part_trusted]|]. split.
    + intros [w' [e [N H]]]. apply K. exists w', e. split; [now apply (part_named w) in N|].
      now apply part_knownE.
    + intros [w' [r [H R]]]. apply O. exists w', r. split; [now apply part_objection|exact R].
Qed.
Lemma part_objects rp : NegOn p pi g' d l rp <-> NegOn p pi g d l rp.
Proof.
  assert (forall w, Listed g d w rp -> (Answered p pi g' d l rp <-> Answered p pi g d l rp)) as An.
  { intros w I. unfold Answered. split; intros [w' [e (N & T & C)]]; exists w', e;
      (split; [now apply (part_named w)|]); (split; [now apply part_trustE|]);
      (destruct C as [C|[a [C A]]]; [now left|right]); exists a; (split; [exact C|]);
      now apply part_accept. }
  unfold NegOn. split; intros [[w O] N].
  - apply part_objection in O. split; [now exists w|]. intro H. apply N.
    apply (An w); [exact (proj1 O)|exact H].
  - split; [exists w; now apply part_objection|]. intro H. apply N.
    apply (An w); [exact (proj1 O)|exact H].
Qed.
End Part.
Lemma part_status p pi g g' cc t s : Part g g' (rv_claim p cc) ->
  (Status p pi (Some g') cc t s <-> Status p pi (Some g) cc t s).
Proof.
  intro P. pose proof (part_accept p pi g g' _ (cc_tlang cc) P) as A.
  pose proof (part_objects p pi g g' _ (cc_tlang cc) P) as N. destruct P as (Pp & _).
  destruct (id_eq_dec (reg_ppid g) (policy_id pi)) as [E|E].
  - split; apply same_status; try easy; try congruence; intro rp; unfold Neg, ValidAcc;
      try rewrite N; try rewrite A; reflexivity.
  - assert (forall x, Has pi (Some g') x -> False) as X'
      by (intros x [F Q]; injection F as <-; congruence).
    assert (forall x, Has pi (Some g) x -> False) as X
      by (intros x [F Q]; injection F as <-; congruence).
    destruct s as [[]|[|V]]; simpl; split; intro S; try (intros [x F]; eauto; fail);
      destruct S as [x [F _]]; exfalso; eauto.
Qed.
Lemma part_ends p pi g g' cc t : Part g g' (rv_claim p cc) -> forall cap v,
  EndOK p pi (Some g') cc t cap v <-> EndOK p pi (Some g) cc t cap v.
Proof.
  intros P cap v. pose proof (part_accept p pi g g' _ (cc_tlang cc) P) as A.
  destruct P as (Pp & _). apply PolicyRefl.MinOK_ext. intro b.
  split; intros [x [rp [[E Q] [[F X] B]]]]; injection E as <-.
  - exists g, rp. split; [split; [reflexivity|congruence]|]. split; [|exact B].
    split; [now apply A|exact X].
  - exists g', rp. split; [split; [reflexivity|congruence]|]. split; [|exact B].
    split; [now apply A|exact X].
Qed.
Theorem rows_about_the_unit_are_enough p rp e g g' u :
  (forall h items j q i x tr, gate_a p e u = UnitOk h items ->
     nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) ->
     nth_error items i = Some x -> item_dec x = DT tr -> Part g g' (rv_claim rp (cc_of q tr))) ->
  gate_b p rp e (Some g') u = gate_b p rp e (Some g) u.
Proof.
  intro P. unfold gate_b. destruct (gate_a p e u) as [h items|w] eqn:G; [|reflexivity].
  cbn [review]. f_equal. unfold on_items. apply map_ext_in. intros x I. f_equal.
  destruct (item_dec x) as [q|tr|w] eqn:D; [reflexivity| |reflexivity].
  apply In_nth_error in I. destruct I as [i I].
  destruct (trans_basis p e u h items i x tr G I D) as (_ & j & q & J & B & _).
  specialize (P h items j q i x tr eq_refl J I D). cbn [review_dec]. rewrite B.
  assert (st_b rp (env_policy e) (Some g') (cc_of q tr) (env_t e) =
    st_b rp (env_policy e) (Some g) (cc_of q tr) (env_t e)) as ->.
  { apply status_ref. apply (part_status _ _ _ _ _ _ _ P). apply st_b_status. }
  destruct (st_b rp (env_policy e) (Some g) (cc_of q tr) (env_t e)); [reflexivity|].
  do 2 f_equal. apply (end_unique rp (env_policy e) (Some g) (cc_of q tr) (env_t e) (tr_vu tr));
    [apply (part_ends _ _ _ _ _ _ P)|]; apply end_ok.
Qed.

(* ---------- The label ---------- *)
Definition same_proto (x y : ProtoId) : bool := if id_eq_dec x y then true else false.
Lemma compress_protocols V : StrictlySorted PairLt V ->
  let l := compress same_proto (map fst V) in
  StrictlySorted (fun x y : ProtoId => id_nat x < id_nat y) l /\
  (forall pr, In pr l <-> In pr (map fst V)) /\
  forall x r, map fst V = x :: r -> exists r', l = x :: r'.
Proof.
  induction V as [|a [|b V] IH]; intros S l; subst l.
  - split; [exact I|]. split; [reflexivity|discriminate].
  - split; [exact I|]. split; [reflexivity|]. intros x r E. now exists r.
  - destruct S as [Lt S]. destruct (IH S) as (So & In' & Hd).
    destruct (Hd (fst b) (map fst V) eq_refl) as [r' R].
    change (map fst (a :: b :: V)) with (fst a :: map fst (b :: V)).
    change (compress same_proto (fst a :: map fst (b :: V))) with
      (if same_proto (fst a) (fst b) then compress same_proto (map fst (b :: V))
       else fst a :: compress same_proto (map fst (b :: V))).
    assert (same_proto (fst a) (fst b) = true <-> fst a = fst b) as Q
      by (unfold same_proto; now destruct (id_eq_dec (fst a) (fst b))).
    destruct (same_proto (fst a) (fst b)).
    + split; [exact So|]. split.
      * intro pr. rewrite In'. cbn [map In]. rewrite (proj1 Q eq_refl). tauto.
      * intros x r H. injection H as <- _. exists r'. rewrite (proj1 Q eq_refl). exact R.
    + split; [|split].
      * rewrite R in So |- *. split; [|exact So]. destruct Lt as [Lt|[Lt _]]; [exact Lt|].
        now apply Q in Lt.
      * intro pr. cbn [In]. now rewrite In'.
      * intros x r H. injection H as <- _. eexists. reflexivity.
Qed.
Theorem label_names_the_protocols p pi rv cc t V :
  Status p pi rv cc t (Admitted_as (Reviewed V)) -> exists l, lab_b (Reviewed V) = ReviewedBy l /\
    l <> [] /\ CanonSet (fun x y : ProtoId => id_nat x < id_nat y) l (fun pr => exists id, In (pr, id) V).
Proof.
  intros [g [_ [_ [N [S _]]]]]. destruct (compress_protocols V S) as (So & In' & Hd).
  eexists. split; [reflexivity|]. split; [|split; [exact So|]].
  - destruct V as [|a V]; [easy|]. destruct (Hd (fst a) (map fst V) eq_refl) as [r E].
    intro F. change (compress same_proto (map fst (a :: V)) = []) in F. now rewrite F in E.
  - intro pr. transitivity (In pr (map fst V)); [exact (In' pr)|]. rewrite in_map_iff.
    split; [intros [[pr' id] [<- I]]; now exists id|]. intros [id I]. now exists (pr, id).
Qed.

Print Assumptions reviews_change_only_translations.
Print Assumptions no_reports_change_nothing.
Print Assumptions hiQ_of_iota.
Print Assumptions reviews_keep_hiQ.
Print Assumptions T7_with_reviews.
Print Assumptions view_of_iota.
Print Assumptions view_t_of_iota.
Print Assumptions gate_b_is_stable.
Print Assumptions part_status.
Print Assumptions rows_about_the_unit_are_enough.
Print Assumptions label_names_the_protocols.
