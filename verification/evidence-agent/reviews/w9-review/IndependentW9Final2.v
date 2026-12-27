(* Independent W9 final review of 2c57a9399f7efe31c5942fab6e10fe96d2df7224, the repeated one. Not a W9 module.
   Part 1: LOC. TheoremsForce.objection_is_local is still weaker than the text of E0B.md (W9-R-04): it asks for the
   same negative reports of the author of every report new, also of one that is not an Accept.
   Part 2: ROT with "signed" read literally (W9-R-05).
   Part 3: statements that IndependentW9Final.v leaves to reading, against the theorems of the candidate. *)
From Stdlib Require Import String List Arith Lia Bool.
From Idris Require Import Types TextSpec PolicyTypes PolicySpec W2Types InputSpec CodecSpec NonVacuitySpec NonVacuityA
  AdmissibleA GateA ReviewSpec AdmissibleB CodecSpecB RegistrySpec StatementsB T5AdmissibleB ReviewAlg ReviewRefl GateB
  RegistryAlg RegistryRefl TheoremsForce TheoremsStatus GateBSound TheoremsB TheoremsEncB TheoremsRegistry NonVacuityB
  ExamplesB OmissionsB PremisesB.
From Idris Require ExamplesS8.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module S := ExamplesS8.

(* ================= 1. LOC ================= *)
Section Loc.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis same_editors : reg_editors g' = reg_editors g.
Definition Stands_in (a : Report) : Prop :=
  exists w, In (RowR w a) (reg_rows g) \/ In (RowR w a) (reg_rows g').
Definition Replaces (rp a : Report) : Prop := Stands_in a /\
  exists w e, Named g w e rp /\ ec_act (ev_core e) = Supersede (repid a).

(* The two sentences of the text as one definition. An Accept: the rows about it, the negative reports of its
   author on d. An objection: the rows about it and all that fixes the force of the reports new. *)
Inductive Fixes : Report -> Report -> Prop :=
| itself rp : Fixes rp rp
| through rp a b : rc_verdict (rep_core rp) <> Accept -> Replaces rp a -> Fixes a b -> Fixes rp b.
Definition SameForce (rp : Report) : Prop := forall a, Fixes rp a ->
  SameOn g g' a /\ (rc_verdict (rep_core a) = Accept -> SameBy g g' d (rc_reviewer (rep_core a))).

(* Only a report new that is an Accept has to keep the negative reports of its author. *)
Theorem LOC_objection_accepts_only rp : SameOn g g' rp ->
  (forall a, Replaces rp a -> rc_verdict (rep_core a) = Accept ->
     SameOn g g' a /\ SameBy g g' d (rc_reviewer (rep_core a))) ->
  (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros O X.
  assert (forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    (AccOn p pi g' d l a <-> AccOn p pi g d l a)) as Same.
  { intros w e a N C. split; intro A.
    - pose proof A as (w' & (I & _) & (V & _) & _).
      destruct (X a) as [S1 S2]; [split; [exists w'; now right|now exists w, e]|exact V|].
      now apply (accept_is_local p pi g g' d l same_editors a S1 S2).
    - pose proof A as (w' & (I & _) & (V & _) & _).
      destruct (X a) as [S1 S2]; [split; [exists w'; now left|now exists w, e]|exact V|].
      now apply (accept_is_local p pi g g' d l same_editors a S1 S2). }
  assert (Answered p pi g' d l rp <-> Answered p pi g d l rp) as St.
  { split; intros (w & e & N & T & C); exists w, e.
    - assert (Named g w e rp) as M by now apply (named_same g g' w e rp O).
      split; [exact M|]. split; [now apply (trustE_same p pi g g' l same_editors)|].
      destruct C as [C|(a & C & A)]; [now left|right; exists a; split; [exact C|now apply (Same w e a M C)]].
    - split; [now apply (named_same g g' w e rp O)|]. split; [now apply (trustE_same p pi g g' l same_editors)|].
      destruct C as [C|(a & C & A)]; [now left|right; exists a; split; [exact C|now apply (Same w e a N C)]]. }
  unfold NegOn. rewrite St. split; intros [[w Ob] N]; (split; [exists w|exact N]);
    now apply (objection_same p pi g g' d l w rp O).
Qed.

(* LOC of the text, for an Accept and for an objection. *)
Theorem LOC_literal rp : SameForce rp ->
  (rc_verdict (rep_core rp) = Accept -> (AccOn p pi g' d l rp <-> AccOn p pi g d l rp)) /\
  (rc_verdict (rep_core rp) <> Accept -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp)).
Proof.
  intro F. destruct (F rp (itself rp)) as [O B]. split; intro V.
  - exact (accept_is_local p pi g g' d l same_editors rp O (B V)).
  - apply LOC_objection_accepts_only; [exact O|]. intros a R W.
    destruct (F a (through rp a a V R (itself a))) as [O' B']. exact (conj O' (B' W)).
Qed.

(* The premise of TheoremsForce.objection_is_local at 2c57a93, and its theorem as a consequence. IndependentW9Loc2.v
   passes this premise to that theorem. *)
Definition Candidate2Premise (rp : Report) : Prop := SameOn g g' rp /\
  forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    (exists w', In (RowR w' a) (reg_rows g) \/ In (RowR w' a) (reg_rows g')) ->
    SameOn g g' a /\ SameBy g g' d (rc_reviewer (rep_core a)).
Theorem the_text_gives_the_candidate rp : Candidate2Premise rp -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intros [O X]. apply LOC_objection_accepts_only; [exact O|]. intros a (St & w & e & N & C) _. exact (X w e a N C St).
Qed.
End Loc.

(* ---------- A pair of revisions that S8 publishes ---------- *)
(* A rejects, C contests, the editor replaces the Reject of A by the Contested of C. Then C signs one more negative
   report on the same translation. It is not about the Reject of A and not about the Contested of C. *)
Definition con_3 : Report := S.rep 58 2 3 50 Contested 2 40.
Definition more_3 : Report := S.rep 58 2 3 50 Reject 6 40.
Definition swap : Event := S.act 5 S.rej_1 (Supersede (repid con_3)).
Definition pi_l : Policy := S.pol 1 S.three_reviewers.
Definition g_l : Registry := S.reg 1 [S.full 5] [RowR 3 S.rej_1; RowR 4 con_3; RowE 5 swap].
Definition g_l' : Registry := with_row g_l (RowR 7 more_3).
Definition d_l : Digest := mkId 58.  Definition l_l : Lang := mkId 2.

Theorem the_pair_is_published : Published scheme0 sum_hash 1 S.rv_s pi_l g_l /\
  Step scheme0 sum_hash 1 S.rv_s pi_l g_l pi_l g_l' /\ Published scheme0 sum_hash 1 S.rv_s pi_l g_l'.
Proof.
  assert (Published scheme0 sum_hash 1 S.rv_s pi_l g_l) as P.
  { exists pi_l, (S.reg 1 [S.full 5] []). split; [reflexivity|]. split; [apply one_ownerb_ref; vm_compute; reflexivity|].
    split; [reflexivity|].
    apply one_more with pi_l (S.reg 1 [S.full 5] [RowR 3 S.rej_1; RowR 4 con_3]);
      [apply one_more with pi_l (S.reg 1 [S.full 5] [RowR 3 S.rej_1]);
        [apply one_more with pi_l (S.reg 1 [S.full 5] []); [apply the_same|]|]|].
    - apply (row_step pi_l (S.reg 1 [S.full 5] []) (RowR 3 S.rej_1)); vm_compute; reflexivity.
    - apply (row_step pi_l (S.reg 1 [S.full 5] [RowR 3 S.rej_1]) (RowR 4 con_3)); vm_compute; reflexivity.
    - apply (row_step pi_l (S.reg 1 [S.full 5] [RowR 3 S.rej_1; RowR 4 con_3]) (RowE 5 swap)); vm_compute; reflexivity. }
  assert (Joins scheme0 sum_hash 1 S.rv_s pi_l g_l (RowR 7 more_3)) as J by (apply joinsb_ref; vm_compute; reflexivity).
  split; [exact P|]. split; [now apply a_row|now apply published_row].
Qed.

(* The new row is about neither report, so the text says that the force of the Reject of A stays. *)
Lemma same_on_both a : In a [S.rej_1; con_3] -> SameOn g_l g_l' a.
Proof.
  intro I. split.
  - intro w. unfold g_l', with_row. cbn [reg_rows]. rewrite in_app_iff. split; [|tauto].
    intros [H|[H|[]]]; [exact H|]. exfalso. injection H as _ H.
    apply (f_equal (fun r => (rc_iss (rep_core r)))) in H. destruct I as [<-|[<-|[]]]; discriminate H.
  - intros w e _. unfold g_l', with_row. cbn [reg_rows]. rewrite in_app_iff. split; [|tauto].
    intros [H|[H|[]]]; [exact H|discriminate H].
Qed.
Lemma replaced_by_C a : Replaces g_l g_l' S.rej_1 a -> a = con_3.
Proof.
  intros ((w & I) & w' & e & (N & _) & C).
  assert (repid a = repid con_3) as R.
  { cbn [reg_rows g_l S.reg In] in N. destruct N as [N|[N|[N|[]]]]; try discriminate N.
    injection N as _ <-. injection C as C. now symmetry. }
  assert (In (RowR w a) (reg_rows g_l')) as K by (destruct I as [I|I]; [apply in_app_iff; now left|exact I]).
  unfold g_l', with_row in K. cbn [reg_rows g_l S.reg app In] in K.
  destruct K as [K|[K|[K|[K|[]]]]]; try discriminate K; injection K as _ <-; [|reflexivity|]; vm_compute in R; discriminate R.
Qed.
Theorem text_premise_holds : SameForce g_l g_l' d_l S.rej_1.
Proof.
  assert (forall x, Fixes g_l g_l' con_3 x -> x = con_3) as Last.
  { intros x F. inversion F as [|? a b _ R _]; subst; [reflexivity|exfalso].
    destruct R as (_ & w & e & (N & T) & _). cbn [reg_rows g_l S.reg In] in N.
    destruct N as [N|[N|[N|[]]]]; try discriminate N. injection N as _ <-. vm_compute in T. discriminate T. }
  intros a F. inversion F as [|? b c _ R F']; subst.
  - split; [apply same_on_both; now left|discriminate].
  - apply replaced_by_C in R. subst b. apply Last in F'. subst a.
    split; [apply same_on_both; right; now left|discriminate].
Qed.
Theorem candidate_premise_fails_here : ~ Candidate2Premise g_l g_l' d_l S.rej_1.
Proof.
  intros [_ X]. destruct (X 5 swap con_3) as [_ B].
  - split; [do 2 right; now left|reflexivity].
  - reflexivity.
  - exists 4. left. right. now left.
  - assert (In (RowR 7 more_3) (reg_rows g_l)) as K.
    { apply (B 7 more_3); [reflexivity|discriminate|reflexivity|]. apply in_app_iff. right. now left. }
    cbn [reg_rows g_l S.reg In] in K. destruct K as [K|[K|[K|[]]]]; discriminate K.
Qed.
(* The text decides the pair under any policy. The theorem of the candidate cannot be applied to it. *)
Corollary text_decides_it pi : NegOn S.rv_s pi g_l' d_l l_l S.rej_1 <-> NegOn S.rv_s pi g_l d_l l_l S.rej_1.
Proof. apply (LOC_literal S.rv_s pi g_l g_l' d_l l_l eq_refl S.rej_1 text_premise_holds). discriminate. Qed.
Example both_in_force : NegOn S.rv_s pi_l g_l d_l l_l S.rej_1 /\ NegOn S.rv_s pi_l g_l' d_l l_l S.rej_1 /\
  NegOn S.rv_s pi_l g_l d_l l_l con_3 /\ NegOn S.rv_s pi_l g_l' d_l l_l con_3.
Proof. repeat split; apply negs_ref; vm_compute; tauto.
Qed.

(* ================= 2. ROT ================= *)
(* The row x is signed by the key that it names. *)
Definition signed_row (p : ReviewParams) (x : RegRow) : Prop := match x with
  | RowR _ rp => rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) = true
  | RowE _ e => rv_sig_ok p (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) = true end.
Section Rot.
Variables (p : ReviewParams) (pi pi' : Policy) (g g' : Registry).
Hypothesis same_rows : reg_rows g' = reg_rows g.
Hypothesis auth_step : S7 (reg_rows g) (auth pi) (auth pi').
Hypothesis edit_step : S7 (reg_rows g) (reg_editors g) (reg_editors g').
Hypothesis no_revocation : forall x, In x (reg_rows g) -> signed_row p x ->
  RevK pi' g' (row_key x) -> RevK pi g (row_key x).
Hypothesis new_keys : forall b x, In b (skipn (length (auth pi)) (auth pi') ++
    skipn (length (reg_editors g)) (reg_editors g')) ->
  In x (reg_rows g) -> signed_row p x -> auth_key b <> row_key x.

(* Every previous entry of a list stays, an entry of the new list with the key of a signed row is a previous one. *)
Lemma previous L L' x b : S7 (reg_rows g) L L' ->
  incl (skipn (length L) L') (skipn (length (auth pi)) (auth pi') ++ skipn (length (reg_editors g)) (reg_editors g')) ->
  In x (reg_rows g) -> signed_row p x -> In b L' -> auth_key b = row_key x ->
  exists a, In a L /\ Kept (reg_rows g) a b.
Proof.
  intros (L1 & L2 & -> & Ex & _) S I G J K. pose proof Ex as [F _]. rewrite (new_entries _ _ _ _ Ex) in S.
  apply in_app_or in J. destruct J as [J|J]; [|exfalso; exact (new_keys b x (S b J) I G K)].
  clear - F J. induction F as [|a c L L1 Q _ IH]; [easy|]. destruct J as [->|J]; [exists a; split; [now left|exact Q]|].
  destruct (IH J) as (a' & I & Q'). exists a'. split; [now right|exact Q'].
Qed.
Lemma known_before L L' x who pr l : S7 (reg_rows g) L L' ->
  incl (skipn (length L) L') (skipn (length (auth pi)) (auth pi') ++ skipn (length (reg_editors g)) (reg_editors g')) ->
  In x (reg_rows g) -> signed_row p x -> Known L' who pr (row_key x) l -> Known L who pr (row_key x) l.
Proof.
  intros S7L S I G (b & J & C). apply in_grants in J. destruct J as [J H].
  destruct (previous L L' x b S7L S I G J (proj2 (proj2 H))) as (a & Ia & Q). exists a.
  destruct Q as [Q0 [Q1 _]]. split; [|now rewrite <- Q1]. apply in_grants. split; [exact Ia|].
  destruct Q0 as (E1 & E2 & E3), H as (H1 & H2 & H3). repeat split; congruence.
Qed.

Theorem ROT_literal d l : (forall rp, AccOn p pi' g' d l rp <-> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi' g' d l rp <-> NegOn p pi g d l rp).
Proof.
  destruct (authority_never_opens p pi pi' g g' same_rows auth_step edit_step d l) as [Acc Neg].
  destruct (trust_until_revoked p pi pi' g g' auth_step edit_step l) as [TR TE].
  assert (forall w e rp, In (RowE w e) (reg_rows g) -> KnownE p pi' g' e rp l -> KnownE p pi g e rp l) as Kn.
  { intros w e rp I [S [L [R K]]]. split; [exact S|]. destruct R as [[-> A]| ->].
    - exists (auth pi). split; [now left|].
      exact (known_before _ _ (RowE w e) _ _ l auth_step (incl_appl _ (incl_refl _)) I S K).
    - exists (reg_editors g). split; [now right|].
      exact (known_before _ _ (RowE w e) _ _ l edit_step (incl_appr _ (incl_refl _)) I S K). }
  assert (forall w rp, Objection p pi' g' d l w rp -> Objection p pi g d l w rp) as Ob.
  { intros w rp [[I D] [V [S K]]]. rewrite same_rows in I. split; [now split|]. split; [exact V|]. split; [exact S|].
    exact (known_before _ _ (RowR w rp) _ _ l auth_step (incl_appl _ (incl_refl _)) I S K). }
  assert (forall rp, AccOn p pi g d l rp -> AccOn p pi' g' d l rp) as Acc'.
  { intros rp [w [[I D] [V [T [N O]]]]]. exists w.
    split; [split; [now rewrite same_rows|exact D]|]. split; [exact V|]. split; [|split].
    - apply TR; [exact I|]. split; [exact T|]. intro R. pose proof T as [S [a [_ [_ [_ U]]]]].
      exact (U (no_revocation (RowR w rp) I S R)).
    - intros [w' [e [[J E] K]]]. rewrite same_rows in J. apply N. exists w', e. split; [now split|]. now apply (Kn w').
    - intros [w' [o (J & C & W & V' & [S (b & B & R1 & R2)] & H)]]. rewrite same_rows in J. apply O. exists w', o.
      do 4 (split; [assumption|]). split; [split; [exact S|]|exact H].
      destruct (previous _ _ (RowR w' o) b auth_step (incl_appl _ (incl_refl _)) J S B R2) as (a & Ia & [[Q1 [_ Q3]] _]).
      exists a. split; [exact Ia|]. split; congruence. }
  split; [intro rp; split; [apply Acc|apply Acc']|]. intro rp. split; [|apply Neg].
  intros [[w O] N]. split; [exists w; now apply Ob|]. intros [w' [e [[J E] [T C]]]]. apply N. exists w', e.
  split; [split; [now rewrite same_rows|exact E]|]. split.
  - apply TE; [exact J|]. split; [exact T|]. intro R. pose proof T as [S [L [_ [a [_ [_ [_ U]]]]]]].
    exact (U (no_revocation (RowE w' e) J S R)).
  - destruct C as [C|[rp' [C A]]]; [now left|right]. exists rp'. split; [exact C|now apply Acc'].
Qed.
End Rot.
(* A row with a broken signature names the key of the new reviewer A. No row is signed by this key, the text decides
   the pair, the premise of rotation_changes_nothing fails on it. S8 does not admit such a row. *)
Example ROT_unsigned : let pi := policy [B] in let pi' := policy [B; window 3 100 A] in
  let g := reg2 [unsigned rejA] in
  S7 (reg_rows g) (auth pi) (auth pi') /\ S7 (reg_rows g) (reg_editors g) (reg_editors g) /\
  (forall x, In x (reg_rows g) -> ~ signed_row rv0 x) /\
  ~ (forall b x, In b (skipn (length (auth pi)) (auth pi') ++ skipn (length (reg_editors g)) (reg_editors g)) ->
       In x (reg_rows g) -> auth_key b <> row_key x) /\
  forall rp, NegOn rv0 pi' g d0 l0 rp <-> NegOn rv0 pi g d0 l0 rp.
Proof.
  cbv zeta. do 2 (split; [apply s7b_ref; reflexivity|]).
  assert (forall x, In x (reg_rows (reg2 [unsigned rejA])) -> ~ signed_row rv0 x) as U by (intros x [<-|[]]; discriminate).
  split; [exact U|]. split.
  - intro H. apply (H (window 3 100 A) (unsigned rejA)); [now left|now left|reflexivity].
  - apply (ROT_literal rv0 (policy [B]) (policy [B; window 3 100 A]) (reg2 [unsigned rejA]) (reg2 [unsigned rejA]) eq_refl);
      [apply s7b_ref; reflexivity|apply s7b_ref; reflexivity|..].
    + intros x I S. now destruct (U x I).
    + intros b x _ I S. now destruct (U x I).
Qed.

(* ================= 3. Statements that the first final review has only read ================= *)
Section Read.
Variables (p : GateParams) (claim : CC -> Digest) (sig_ok : KeyId -> Body -> Bytes -> bool).
Let pb := mkReviewParams claim sig_ok.

(* UNIQ, with the premise on the pids of the items and with every other argument the same. *)
Theorem UNIQ_text M Pi H O_ c t rv payl items i s tr1 tr2 : let e := mkEnv M Pi H O_ c t in
  NoDup (map ib_pid items) -> AdmT_b p pb e rv payl items i s tr1 -> AdmT_b p pb e rv payl items i s tr2 -> tr1 = tr2.
Proof. exact (UNIQ p pb (mkEnv M Pi H O_ c t) rv payl items i s tr1 tr2). Qed.

(* AT8b written out: the status is that of canonT, the end is the least of vT, vD, q.vu and Ends. *)
Theorem AT8b_text e rv id qr q r vT vD tr : AT8b pb rv e id qr q r vT vD tr <->
  let cc := mkCC (q_rev q) (q_aoff q) (q_len q) (q_txt q) (rec_tlang r) (trb_segs tr) (rec_prov r) (rec_mver r) (rec_gl r) in
  let S x := x = vT \/ x = vD \/ x = q_vu q \/ exists g rp, rv = Some g /\ reg_ppid g = policy_id (env_policy e) /\
    AccOn pb (env_policy e) g (claim cc) (rec_tlang r) rp /\ env_t e < rc_exp (rep_core rp) /\ x = rc_exp (rep_core rp) in
  (trb_pid tr = id /\ trb_qref tr = qr /\ trb_rev tr = q_rev q /\ trb_aoff tr = q_aoff q /\ trb_len tr = q_len q /\
   trb_tlang tr = rec_tlang r /\ trb_rid tr = rec_id r /\ trb_prov tr = rec_prov r /\ trb_mver tr = rec_mver r /\ trb_gl tr = rec_gl r) /\
  Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\
  S (trb_vu tr) /\ forall x, S x -> trb_vu tr <= x.
Proof.
  cbv zeta. unfold AT8b, canonT. rewrite EndOK_is_min.
  set (cc := mkCC _ _ _ _ _ _ _ _ _). split.
  - intros (T & St & [V|V] & Le & Least).
    + split; [rewrite T; cbn; tauto|]. split; [exact St|]. split.
      * destruct (Nat.min_dec (Nat.min vT vD) (q_vu q)) as [Q|Q]; rewrite Q in V; [|tauto].
        destruct (Nat.min_dec vT vD) as [Q'|Q']; rewrite Q' in V; tauto.
      * intros x [->|[->|[->|(g & rp & R & P & A & L & ->)]]]; [lia|lia|lia|].
        apply Least. exists g, rp. split; [split; [exact R|exact P]|]. split; [split; [exact A|exact L]|reflexivity].
    + split; [rewrite T; cbn; tauto|]. split; [exact St|]. split.
      * destruct V as (g & rp & (R & P) & (A & L) & E). right. right. right. exists g, rp. tauto.
      * intros x [->|[->|[->|(g & rp & R & P & A & L & ->)]]]; [lia|lia|lia|].
        apply Least. exists g, rp. split; [split; [exact R|exact P]|]. split; [split; [exact A|exact L]|reflexivity].
  - intros ((E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10) & St & V & Least). split; [|split; [exact St|split; [|split]]].
    + destruct tr; cbn in *; subst; reflexivity.
    + destruct V as [V|[V|[V|(g & rp & R & P & A & L & E)]]].
      * left. pose proof (Least vD ltac:(tauto)). pose proof (Least (q_vu q) ltac:(tauto)). lia.
      * left. pose proof (Least vT ltac:(tauto)). pose proof (Least (q_vu q) ltac:(tauto)). lia.
      * left. pose proof (Least vT ltac:(tauto)). pose proof (Least vD ltac:(tauto)). lia.
      * right. exists g, rp. split; [split; [exact R|exact P]|]. split; [split; [exact A|exact L]|exact E].
    + pose proof (Least vT ltac:(tauto)). pose proof (Least vD ltac:(tauto)). pose proof (Least (q_vu q) ltac:(tauto)). lia.
    + intros b (g & rp & (R & P) & (A & L) & ->). apply Least. right. right. right. exists g, rp. tauto.
Qed.

(* The second sentence of the second consequence, for a CC that differs in at least one of the nine fields. *)
Theorem T4_b_other_field e rv u h items i j id k tr q V : gate_b p pb e rv u = UnitOkB h items ->
  nth_error items i = Some (mkItemB id k (DTb tr)) -> nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) ->
  trb_st tr = Reviewed V -> let cc := AdmissibleB.cc_b q tr in
  exists g, rv = Some g /\ reg_ppid g = policy_id (env_policy e) /\ forall cc' w rp,
    (cc_rev cc' <> cc_rev cc \/ cc_aoff cc' <> cc_aoff cc \/ cc_len cc' <> cc_len cc \/ cc_src cc' <> cc_src cc \/
     cc_tlang cc' <> cc_tlang cc \/ cc_segs cc' <> cc_segs cc \/ cc_prov cc' <> cc_prov cc \/ cc_mver cc' <> cc_mver cc \/
     cc_gl cc' <> cc_gl cc) ->
    rc_claim (rep_core rp) = claim cc' -> (claim cc = claim cc' -> cc = cc') -> ~ Stands pb (env_policy e) cc (env_t e) g w rp.
Proof.
  intros U I J R cc. destruct (T4_b_other_translation p pb e rv u i tr cc V) as (g & (G & P) & _ & N).
  - exists h, items, (mkItemB id k (DTb tr)), j, q. tauto.
  - exact R.
  - exists g. split; [exact G|]. split; [exact P|]. intros cc' w rp D C Inj. apply (N w rp cc' C); [|exact Inj].
    intro E. rewrite E in D. tauto.
Qed.

(* T5_b (c) and the end of (b): the bounds of the end, the status of ccOf. *)
Theorem T5_b_c_text e rv u h items i id k tr : gate_b p pb e rv u = UnitOkB h items ->
  nth_error items i = Some (mkItemB id k (DTb tr)) -> exists j q, j < i /\ k = KT (trb_qref tr) /\
    nth_error items j = Some (mkItemB (trb_qref tr) KQ (DQb q)) /\
    trb_rev tr = q_rev q /\ trb_aoff tr = q_aoff q /\ trb_len tr = q_len q /\
    Status pb (env_policy e) rv (AdmissibleB.cc_b q tr) (env_t e) (Admitted_as (trb_st tr)) /\
    env_t e < trb_vu tr /\ trb_vu tr <= q_vu q /\ forall q', DTb tr <> DQb q'.
Proof.
  intros U I. destruct (T5_b_holds p pb e rv u h items U) as (_ & C & _).
  destruct (C i id k tr I) as (j & q & (K & L & J & F & S & (B1 & B2) & _) & _).
  exists j, q. injection F as F1 F2 F3. repeat (split; [assumption|]). discriminate.
Qed.

(* Lemma 13.4.1 and T1′_b (f) on the interval. *)
Theorem T1_b_f_text e rv u h items i id k q : gate_b p pb e rv u = UnitOkB h items ->
  nth_error items i = Some (mkItemB id k (DQb q)) -> env_t e < q_vu q /\
  forall t', env_t e <= t' < q_vu q -> Fresh (env_policy e) t' /\
    exists h' items', gate_b p pb (with_time e t') rv u = UnitOkB h' items' /\ nth_error items' i = nth_error items i.
Proof.
  intros U I. destruct (T1'_b p pb e rv u h items i id k q U I) as (_ & sk & ev & off & len & pr & _ & _ & x & _ & T).
  destruct T as (_ & _ & _ & _ & _ & (_ & L) & F & S & _). split; [exact L|]. intros t' B.
  split; [exact (proj1 (F t' B))|]. destruct (S t' B) as (h' & items' & G & _ & N). now exists h', items'.
Qed.

(* ENC_b: the premises are those of ENC and Enc(Rv), nothing about claim. *)
Theorem ENC_b_text e rv u : let s := gp_scheme p in
  ((EncParams p -> Enc (fManifest s) (env_m e) -> Enc (fPolicy s) (env_policy e) -> Enc (fList (fPolicy s)) (env_h e) ->
    Enc (fList (fRecord s)) (env_o e) -> Enc (fContext s) (env_c e) -> Enc u64 (env_t e) -> Enc fRawUnit u ->
    Enc (fUnit s) (gate_a p e u)) = R_ENC p e u (gate_a p e u)) /\
  (EncParams p -> Enc (fManifest s) (env_m e) -> Enc (fPolicy s) (env_policy e) -> Enc (fList (fPolicy s)) (env_h e) ->
    Enc (fList (fRecord s)) (env_o e) -> Enc (fContext s) (env_c e) -> Enc u64 (env_t e) -> Enc fRawUnit u ->
    match rv with Some g => Enc (fRegistry s) g | None => True end -> Enc (fUnitB s) (gate_b p pb e rv u)).
Proof.
  split; [reflexivity|]. intros A1 A2 A3 A4 A5 A6 A7 A8 A9.
  apply (ENC_b p pb e rv u); try assumption. now destruct rv.
Qed.
End Read.

(* The order of V is the lexicographic order of A1-r5 §1.4. *)
Theorem PairLt_text x y : PairLt x y <-> id_nat (fst x) < id_nat (fst y) \/
  (id_nat (fst x) = id_nat (fst y) /\ id_nat (snd x) < id_nat (snd y)).
Proof.
  unfold PairLt. destruct x as [[x1] [x2]], y as [[y1] [y2]]. cbn. split; intros [H|[H L]]; try tauto; right.
  - injection H as ->. tauto.
  - subst. tauto.
Qed.
(* SIGN: verify is what sig_ok checks after it has read the field as two strings of Bytes. *)
Theorem SIGN_text s Hash n verify pb pk sign : (forall b, length (Hash b) = hash_bytes s) ->
  (forall k b x, rv_sig_ok pb k b x = true <-> exists pk' sg, bounded (length pk') /\ bounded (length sg) /\
     x = enc fBytes pk' ++ enc fBytes sg /\ key_id s Hash n pk' = k /\ verify pk' (body_obj s n b) sg = true) ->
  (forall m, verify pk m (sign m) = true) -> bounded (length pk) ->
  (forall m, bounded (length (enc fBytes pk ++ enc fBytes (sign m)))) ->
  (forall c, Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk -> exists rp, rep_core rp = c /\ SignedR s Hash n pb rp) /\
  (forall c, Enc (fEventCore s) c -> ec_key c = key_id s Hash n pk -> exists e, ev_core e = c /\ SignedE s pb e) /\
  (id_nat (rv_claim pb cc0) < 2 ^ (8 * hash_bytes s) -> exists a, SignedAccept s Hash n pb cc0 1 a).
Proof. intros H S O P L. exact (SIGN_holds s Hash n verify pb pk sign H S O P L). Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions LOC_objection_accepts_only.
Print Assumptions LOC_literal.
Print Assumptions the_text_gives_the_candidate.
Print Assumptions the_pair_is_published.
Print Assumptions same_on_both.
Print Assumptions replaced_by_C.
Print Assumptions text_premise_holds.
Print Assumptions candidate_premise_fails_here.
Print Assumptions text_decides_it.
Print Assumptions both_in_force.
Print Assumptions previous.
Print Assumptions known_before.
Print Assumptions ROT_literal.
Print Assumptions ROT_unsigned.
Print Assumptions UNIQ_text.
Print Assumptions AT8b_text.
Print Assumptions T4_b_other_field.
Print Assumptions T5_b_c_text.
Print Assumptions T1_b_f_text.
Print Assumptions ENC_b_text.
Print Assumptions PairLt_text.
Print Assumptions SIGN_text.
