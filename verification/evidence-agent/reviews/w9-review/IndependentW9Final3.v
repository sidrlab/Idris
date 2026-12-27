(* Independent W9 final review of 4c8a6486b09469292091f9c8295fb46976b1324a, the third one. Not a W9 module.
   Part 1: LOC and ROT, whose premises have changed since 2c57a93. The rows that fix the force of a report are written
   as sets of rows, as in the text. The premises of the candidate are exactly the agreement on these sets.
   Part 2: the two tables of E0B.md on the force, cell by cell.
   Part 3: statements of E0B.md that stand in the text outside of the named theorems or were only read before.
   Part 4: SIGN (W9-R-07). The candidate bounds the length of the signature of every message, the text the length of
   the field sig. With sig as the text defines it, for the cores of rows only, SIGN is proved here.
   Parts 1-3 are derived from the theorems of the candidate, part 4 from its definitions. *)
From Stdlib Require Import String List Arith Lia Bool.
From Idris Require Import CodecTypesRefl TheoremsEnc NonVacuitySpec NonVacuityA Types TextSpec PolicyTypes PolicySpec
  W2Types GenericSpec GenericRefl InputSpec ManifestSpec CodecSpec CodecAlg CodecRefl TheoremsCodec AdmissibleA GateA
  ViewSpec ReviewSpec AdmissibleB ViewSpecB CodecSpecB RegistrySpec StatementsB T5AdmissibleB
  OrderInstances ReviewAlg ReviewRefl GateB RegistryAlg RegistryRefl TheoremsForce TheoremsStatus GateBSound
  FirstFailureB TheoremsCons TheoremsB TheoremsEncB TheoremsRegistry NonVacuityB ExamplesB OmissionsB PremisesB.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* ================= 1. LOC ================= *)
Section Loc.
Variables (p : ReviewParams) (pi : Policy) (g g' : Registry) (d : Digest) (l : Lang).
Hypothesis same_editors : reg_editors g' = reg_editors g.

(* The rows about a report: its own rows and the events that name it. *)
Definition row_about (rp : Report) (x : RegRow) : Prop := match x with
  | RowR _ r => r = rp | RowE _ e => ec_target (ev_core e) = repid rp end.
(* The negative reports of one author with claim = d. *)
Definition refusal_by (who : ReviewerId) (x : RegRow) : Prop := match x with
  | RowR _ r => rc_claim (rep_core r) = d /\ rc_verdict (rep_core r) <> Accept /\ rc_reviewer (rep_core r) = who
  | RowE _ _ => False end.
(* The first sentence: what fixes the force of an Accept. *)
Definition fixes_accept (a : Report) (x : RegRow) : Prop :=
  row_about a x \/ refusal_by (rc_reviewer (rep_core a)) x.
(* An event of the kind Supersede replaces the report that it names by the report new of a registry. *)
Definition replaced_by (rp a : Report) : Prop :=
  (exists w, In (RowR w a) (reg_rows g) \/ In (RowR w a) (reg_rows g')) /\
  exists w e, In (RowE w e) (reg_rows g) /\ ec_target (ev_core e) = repid rp /\
    ec_act (ev_core e) = Supersede (repid a).
(* The second sentence: the rows about the objection and all that fixes the force of the Accepts new. *)
Definition fixes_objection (rp : Report) (x : RegRow) : Prop := row_about rp x \/
  exists a, replaced_by rp a /\ rc_verdict (rep_core a) = Accept /\ fixes_accept a x.
Definition Agree (P : RegRow -> Prop) : Prop :=
  forall x, P x -> (In x (reg_rows g') <-> In x (reg_rows g)).

Lemma same_on_is_agree rp : SameOn g g' rp <-> Agree (row_about rp).
Proof.
  split.
  - intros [R E] [w r|w e] H; cbn in H; [subst r; apply R|now apply E].
  - intro H. split; [intro w; now apply H|intros w e T; now apply H].
Qed.
Lemma same_by_is_agree who : SameBy g g' d who <-> Agree (refusal_by who).
Proof.
  split.
  - intros H [w r|w e] K; [|destruct K]. destruct K as (C & V & W). now apply H.
  - intros H w r C V W. apply H. now repeat split.
Qed.
Lemma agree_or P Q : Agree (fun x => P x \/ Q x) <-> Agree P /\ Agree Q.
Proof. unfold Agree. split; [intro H; split; auto|intros [A B] x [H|H]; auto]. Qed.

(* The premises of the two theorems of the candidate, literally. *)
Definition AcceptPremise (rp : Report) : Prop := SameOn g g' rp /\ SameBy g g' d (rc_reviewer (rep_core rp)).
Definition ObjectionPremise (rp : Report) : Prop := SameOn g g' rp /\
  forall w e a, Named g w e rp -> ec_act (ev_core e) = Supersede (repid a) ->
    (exists w', In (RowR w' a) (reg_rows g) \/ In (RowR w' a) (reg_rows g')) ->
    rc_verdict (rep_core a) = Accept -> SameOn g g' a /\ SameBy g g' d (rc_reviewer (rep_core a)).

(* They ask for the agreement on the rows of the text, for nothing more and for nothing less. *)
Theorem accept_premise_is_the_text rp : AcceptPremise rp <-> Agree (fixes_accept rp).
Proof. unfold AcceptPremise, fixes_accept. now rewrite agree_or, same_on_is_agree, same_by_is_agree. Qed.
Theorem objection_premise_is_the_text rp : ObjectionPremise rp <-> Agree (fixes_objection rp).
Proof.
  unfold fixes_objection. rewrite agree_or, <- same_on_is_agree. split; intros [O X]; (split; [exact O|]).
  - intros x (a & (S & w & e & N & T & C) & V & F).
    exact (proj1 (accept_premise_is_the_text a) (X w e a (conj N T) C S V) x F).
  - intros w e a [N T] C S V. apply (accept_premise_is_the_text a). intros x F. apply X. exists a.
    split; [split; [exact S|now exists w, e]|]. now split.
Qed.

(* LOC of the text: a report keeps its force when the registries agree on the rows that fix it. *)
Theorem LOC_accept rp : Agree (fixes_accept rp) -> (AccOn p pi g' d l rp <-> AccOn p pi g d l rp).
Proof. intro H. apply accept_premise_is_the_text in H as [A B]. exact (accept_is_local p pi g g' d l same_editors rp A B). Qed.
Theorem LOC_objection rp : Agree (fixes_objection rp) -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp).
Proof. intro H. apply objection_premise_is_the_text in H as [A B]. exact (objection_is_local p pi g g' d l same_editors rp A B). Qed.

(* "Other rows do not change it." *)
Definition differs (x : RegRow) : Prop :=
  In x (reg_rows g') /\ ~ In x (reg_rows g) \/ In x (reg_rows g) /\ ~ In x (reg_rows g').
Lemma row_dec (x y : RegRow) : {x = y} + {x <> y}.
Proof. destruct (row_eqb x y) eqn:E; [left; now apply row_eqb_eq|right; intro H; apply row_eqb_eq in H; congruence]. Qed.
Lemma agree_unless P : (forall x, differs x -> ~ P x) -> Agree P.
Proof.
  intros H x K. destruct (in_dec row_dec x (reg_rows g)) as [I|I], (in_dec row_dec x (reg_rows g')) as [J|J];
    try tauto; exfalso; apply (H x); unfold differs; tauto.
Qed.
Theorem other_rows_change_nothing rp :
  ((forall x, differs x -> ~ fixes_accept rp x) -> (AccOn p pi g' d l rp <-> AccOn p pi g d l rp)) /\
  ((forall x, differs x -> ~ fixes_objection rp x) -> (NegOn p pi g' d l rp <-> NegOn p pi g d l rp)).
Proof. split; intro H; [apply LOC_accept|apply LOC_objection]; now apply agree_unless. Qed.
End Loc.

(* No part of the premise on objections is idle: the row that is left out changes the force of the Reject of A. The
   Accept of B replaces it. *)
Definition base : list RegRow := [rejA; accB; supersede 5 E 1 2].
Definition rep_of (x : RegRow) : Report := match x with
  | RowR _ rp => rp | RowE _ _ => mkReport (mkId 0) (mkReportCore other l0 (mkId 0) (mkId 0) (mkId 0)
      Contested 0 0 (mkId 0)) [] end.
Example the_rows_of_the_text_matter :
  let force rows := NegOn rv0 (policy ABC) (reg2 rows) d0 l0 (rep_of rejA) in
  ~ force base /\
  (* a negative report of the author of the Accept new *)
  force (base ++ [says 6 8 B Reject]) /\
  (* an event that names the Accept new *)
  force (base ++ [withdraw 6 F 2]) /\
  (* the row of the Accept new *)
  force [rejA; supersede 5 E 1 2] /\
  (* an event that names the objection *)
  force [rejA; accB] /\
  (* and rows about other reports leave it as it is *)
  ~ force (base ++ [conC; says 6 8 C Reject; withdraw 7 F 3; says 8 9 A Accept]).
Proof. cbv zeta. do 5 (split; [first [in_negs|not_in_negs]|]).
  intro H. apply negs_ref in H. vm_compute in H. intuition discriminate.
Qed.

(* The case of W9-R-04 for the candidate, with one more row: after the replacement of the Reject of A by the
   Contested of C one more Reject of C and an event on it. Neither fixes the force of the Reject of A. *)
Example the_case_of_R04 : let g := reg2 [rejA; conC; supersede 5 E 1 3] in
  let g' := reg2 [rejA; conC; supersede 5 E 1 3; says 6 7 C Reject; withdraw 7 F 7] in
  (forall x, differs g g' x -> ~ fixes_objection g g' d0 (rep_of rejA) x) /\
  forall pi l, NegOn rv0 pi g' d0 l (rep_of rejA) <-> NegOn rv0 pi g d0 l (rep_of rejA).
Proof.
  intros g g'. assert (forall x, differs g g' x -> ~ fixes_objection g g' d0 (rep_of rejA) x) as H.
  { intros x D. assert (x = says 6 7 C Reject \/ x = withdraw 7 F 7) as X.
    { destruct D as [[I N]|[I N]]; [|exfalso; apply N; unfold g, g' in *; cbn [reg_rows reg2 In] in *; tauto].
      unfold g, g' in *; cbn [reg_rows reg2 In] in *. intuition. }
    intros [F|(a & ((w' & S) & w & e & I & T & C) & V & _)].
    - destruct X as [-> | ->]; cbn in F; discriminate F.
    - assert (repid a = mkId 3) as Ra.
      { unfold g in I. cbn [reg_rows reg2 In] in I. destruct I as [I|[I|[I|[]]]]; try discriminate I.
        injection I as <- <-. injection C as C. now symmetry. }
      unfold g, g' in S. cbn [reg_rows reg2 In] in S.
      intuition; match goal with Q : _ = RowR w' a |- _ =>
        first [discriminate Q|injection Q as <- <-; first [discriminate Ra|discriminate V]] end. }
  split; [exact H|]. intros pi l. exact (proj2 (other_rows_change_nothing rv0 pi g g' d0 l eq_refl _) H).
Qed.

(* ================= ROT ================= *)
(* The text: S7 for both lists, the previous entries keep their revocations, a new entry is not revoked, and its key
   has signed no row. The three readings of "no new revocations" - no entry of the lists gets one, no key gets one, no
   key of a signed row gets one - all meet the premise of the candidate. *)
Section Rot.
Variables (p : ReviewParams) (pi pi' : Policy) (g g' : Registry).
Hypothesis same_rows : reg_rows g' = reg_rows g.
Variables (A1 A2 E1 E2 : list AuthEntry).
Hypothesis auth_is : auth pi' = A1 ++ A2.
Hypothesis edit_is : reg_editors g' = E1 ++ E2.
Hypothesis auth_7 : Extends (reg_rows g) (auth pi) A1 A2 /\ NewTriples A1 A2.
Hypothesis edit_7 : Extends (reg_rows g) (reg_editors g) E1 E2 /\ NewTriples E1 E2.
Definition signed_by (x : RegRow) (k : KeyId) : Prop := match x with
  | RowR _ rp => rc_key (rep_core rp) = k /\ rv_sig_ok p k (BodyR (rep_core rp)) (rep_sig rp) = true
  | RowE _ e => ec_key (ev_core e) = k /\ rv_sig_ok p k (BodyE (ev_core e)) (ev_sig e) = true end.
Hypothesis no_row_is_signed : forall b x, In b (A2 ++ E2) -> In x (reg_rows g) -> ~ signed_by x (auth_key b).
Definition by_entries : Prop := Forall2 (fun a b => auth_revoked b = auth_revoked a) (auth pi ++ reg_editors g) (A1 ++ E1).
Definition by_keys : Prop := forall k, RevK pi' g' k -> RevK pi g k.
Definition by_signed_keys : Prop := forall x k, In x (reg_rows g) -> signed_by x k -> RevK pi' g' k -> RevK pi g k.
Lemma signed_row x : SignedRow p x <-> signed_by x (row_key x).
Proof. destruct x; cbn; tauto. Qed.
Lemma forall2_in {X Y} (P : X -> Y -> Prop) l1 l2 b : Forall2 P l1 l2 -> In b l2 -> exists a, In a l1 /\ P a b.
Proof.
  induction 1 as [|x y l1 l2 H _ IH]; [easy|]. intros [->|I]; [exists x; split; [now left|exact H]|].
  destruct (IH I) as (a & J & Q). exists a. split; [now right|exact Q].
Qed.
Lemma forall2_and {X Y} (P Q : X -> Y -> Prop) l1 l2 : Forall2 P l1 l2 -> Forall2 Q l1 l2 ->
  Forall2 (fun x y => P x y /\ Q x y) l1 l2.
Proof. induction 1; intro K; inversion K; subst; constructor; auto. Qed.
Lemma readings : (by_entries -> by_signed_keys) /\ (by_keys -> by_signed_keys).
Proof.
  split; [|intros H x k _ _; apply H]. intros H x k I S (b & J & K & R).
  rewrite auth_is, edit_is, !in_app_iff in J.
  assert (In b (A2 ++ E2) \/ In b (A1 ++ E1)) as [N|O] by (rewrite !in_app_iff; tauto).
  - exfalso. apply (no_row_is_signed b x N I). now rewrite K.
  - pose proof (forall2_and _ _ _ _ (Forall2_app (proj1 (proj1 auth_7)) (proj1 (proj1 edit_7))) H) as F.
    destruct (forall2_in _ _ _ b F O) as (a & Ia & (Q & _) & V). exists a. split; [exact Ia|].
    cbn beta in V. split; [destruct Q as (_ & _ & Q); congruence|now rewrite <- V].
Qed.
Theorem ROT_in_every_reading d l : by_entries \/ by_keys \/ by_signed_keys ->
  (forall rp, AccOn p pi' g' d l rp <-> AccOn p pi g d l rp) /\
  (forall rp, NegOn p pi' g' d l rp <-> NegOn p pi g d l rp).
Proof.
  intro R. assert (by_signed_keys) as V by (destruct R as [R|[R|R]]; [exact (proj1 readings R)|exact (proj2 readings R)|exact R]).
  apply (rotation_changes_nothing p pi pi' g g' same_rows).
  - exists A1, A2. tauto.
  - exists E1, E2. tauto.
  - intros x I S. apply (V x _ I). now apply signed_row.
  - rewrite auth_is, edit_is, (new_entries _ _ _ _ (proj1 auth_7)), (new_entries _ _ _ _ (proj1 edit_7)).
    intros b x B I S K. apply (no_row_is_signed b x B I). rewrite K. now apply signed_row.
Qed.
End Rot.

(* ================= 2. The tables on the force ================= *)
(* "Действие события": the event e, admitted at w, names an Accept or an objection. *)
Section Events.
Variables (p : ReviewParams) (pi : Policy) (g : Registry) (d : Digest) (l : Lang).
(* Any event of a known author ends an Accept, whatever it does. *)
Theorem an_event_ends_an_accept w e a : Named g w e a -> KnownE p pi g e a l -> ~ AccOn p pi g d l a.
Proof. intros N K (w' & _ & _ & _ & X & _). apply X. now exists w, e. Qed.
Theorem a_withdrawal_ends_an_objection w e rp : Named g w e rp -> TrustE p pi g w e rp l ->
  ec_act (ev_core e) = Withdraw -> ~ NegOn p pi g d l rp.
Proof. intros N T A [_ X]. apply X. exists w, e. tauto. Qed.
(* A replacement holds as long as an Accept with the address new is in force. *)
Theorem a_replacement_holds_with_its_accept w0 w e rp new : Objection p pi g d l w0 rp ->
  Named g w e rp -> TrustE p pi g w e rp l -> ec_act (ev_core e) = Supersede new ->
  (forall w' e', Named g w' e' rp -> w' = w /\ e' = e) ->
  (NegOn p pi g d l rp <-> ~ exists a, repid a = new /\ AccOn p pi g d l a).
Proof.
  intros O N T A One. split.
  - intros [_ X] (a & R & F). apply X. exists w, e. split; [exact N|]. split; [exact T|]. right. exists a.
    split; [congruence|exact F].
  - intro X. split; [now exists w0|]. intros (w' & e' & N' & _ & C). destruct (One _ _ N') as [-> ->].
    destruct C as [C|(a & C & F)]; [congruence|]. apply X. exists a. split; [congruence|exact F].
Qed.
(* On any other report it changes nothing: not an Accept, an Accept of another translation or of another language. *)
Theorem a_replacement_by_another_report_changes_nothing w0 rp : Objection p pi g d l w0 rp ->
  (forall w e, Named g w e rp -> exists new, ec_act (ev_core e) = Supersede new /\ forall a, repid a = new ->
     rc_verdict (rep_core a) <> Accept \/ rc_claim (rep_core a) <> d \/ rc_tlang (rep_core a) <> l) ->
  NegOn p pi g d l rp.
Proof.
  intros O X. split; [now exists w0|]. intros (w & e & N & _ & C). destruct (X w e N) as (new & A & Y).
  destruct C as [C|(a & C & (w' & (_ & D) & (V & L) & _))]; [congruence|].
  destruct (Y a) as [Q|[Q|Q]]; [congruence|contradiction..].
Qed.
End Events.

(* The states of the entry of the author. Open is what an opening row needs of the author, Close is what a closing
   one needs, for the triple (who, pr, k) of the list L. *)
Section Authors.
Variables (pi : Policy) (g : Registry) (L : list AuthEntry) (who : ReviewerId) (pr : ProtoId) (k : KeyId).
Variables (l : Lang) (w : Time).
Local Abbreviation Open := (Trusted pi g L who pr k l w).
Local Abbreviation Close := (Known L who pr k l).
Local Abbreviation found := (grants L who pr k).
Theorem one_entry_in_its_window a : found = [a] -> m (auth_tl a) l -> auth_from a <= w < auth_until a ->
  ~ RevK pi g k -> Open /\ Close.
Proof. intros F M W R. split; exists a; [tauto|]. rewrite F. split; [now left|exact M]. Qed.
Theorem a_revoked_key a : In a found -> m (auth_tl a) l -> RevK pi g k -> ~ Open /\ Close.
Proof. intros F M R. split; [|now exists a]. intros (b & _ & _ & _ & X). contradiction. Qed.
Theorem two_entries_with_one_triple a b rest c : found = a :: b :: rest -> In c found -> m (auth_tl c) l ->
  ~ Open /\ Close.
Proof. intros F I M. split; [|now exists c]. intros (x & X & _). congruence. Qed.
Theorem a_row_outside_of_the_window a : found = [a] -> m (auth_tl a) l -> ~ (auth_from a <= w < auth_until a) ->
  ~ Open /\ Close.
Proof.
  intros F M W. split.
  - intros (b & X & _ & Y & _). rewrite F in X. injection X as <-. contradiction.
  - exists a. rewrite F. split; [now left|exact M].
Qed.
Theorem no_entry_covers_the_language : (forall a, In a found -> ~ m (auth_tl a) l) -> ~ Open /\ ~ Close.
Proof.
  intro H. split; intros (a & F & M).
  - apply (H a); [rewrite F; now left|apply M].
  - exact (H a F M).
Qed.
Corollary no_entry : found = [] -> ~ Open /\ ~ Close.
Proof. intro F. apply no_entry_covers_the_language. rewrite F. easy. Qed.
End Authors.
(* The signature is needed by both kinds, for a report and for an event. *)
Theorem a_wrong_signature_does_nothing p pi g l :
  (forall w rp, rv_sig_ok p (rc_key (rep_core rp)) (BodyR (rep_core rp)) (rep_sig rp) <> true ->
     ~ KnownR p pi rp l /\ ~ TrustR p pi g w rp l /\ ~ Authentic p pi rp) /\
  (forall w e rp, rv_sig_ok p (ec_key (ev_core e)) (BodyE (ev_core e)) (ev_sig e) <> true ->
     ~ KnownE p pi g e rp l /\ ~ TrustE p pi g w e rp l).
Proof. split; intros; repeat split; intros [S _]; contradiction. Qed.
(* To disown an Accept a signature by any key of the author is enough. Later rows do not bring the Accept back. *)
Theorem disowned_for_good p pi g g' w rp : incl (reg_rows g) (reg_rows g') ->
  Disowned p pi g w rp -> Disowned p pi g' w rp.
Proof. intros I (w' & o & J & H). exists w', o. split; [now apply I|exact H]. Qed.

(* ================= 3. Statements outside of the named theorems ================= *)
(* "|V| ≤ |Γ.rows|", the row of the correspondence with A1-r5 on §15. *)
Theorem V_is_not_longer_than_the_rows p pi g cc t V :
  Status p pi (Some g) cc t (Admitted_as (Reviewed V)) -> length V <= length (reg_rows g).
Proof.
  intros (h & [E _] & _ & _ & S & I). injection E as <-.
  set (f := fun x => match x with RowR _ r => (rc_proto (rep_core r), repid r) | RowE _ _ => (mkId 0, mkId 0) end).
  rewrite <- (length_map f (reg_rows g)). apply NoDup_incl_length.
  - exact (pairs_nodup V S).
  - intros x J. apply I in J as (r & ((w & (K & _) & _) & _) & ->). apply in_map_iff. exists (RowR w r). now split.
Qed.

Section Output.
Variables (p : GateParams) (pb : ReviewParams).
(* The first consequence of T4_b with the state of the author written out: for a released translation every negative
   report with its claim, signed by a key that some entry of its author covers for its language, has an answer by a
   trusted event. The entry may have ended, be revoked or stand twice. *)
Theorem every_known_objection_is_answered e rv u i tr cc : ReleasesB (gate_b p pb e rv u) i tr cc ->
  exists g, rv = Some g /\ reg_ppid g = policy_id (env_policy e) /\ forall w rp a, In (RowR w rp) (reg_rows g) ->
    let c := rep_core rp in rc_claim c = rv_claim pb cc -> rc_verdict c <> Accept ->
    rv_sig_ok pb (rc_key c) (BodyR c) (rep_sig rp) = true ->
    In a (auth (env_policy e)) -> auth_reviewer a = rc_reviewer c -> auth_proto a = rc_proto c -> auth_key a = rc_key c ->
    m (auth_tl a) (cc_tlang cc) ->
    exists w' x, In (RowE w' x) (reg_rows g) /\ ec_target (ev_core x) = repid rp /\
      TrustE pb (env_policy e) g w' x rp (cc_tlang cc) /\
      (ec_act (ev_core x) = Withdraw \/ exists b, ec_act (ev_core x) = Supersede (repid b) /\
         AccOn pb (env_policy e) g (rv_claim pb cc) (cc_tlang cc) b).
Proof.
  intro R. destruct (T4_b_unopposed p pb e rv u i tr cc R) as (g & [G P] & N). exists g. split; [exact G|]. split; [exact P|].
  intros w rp a I c D V S J A1 A2 A3 M.
  destruct (every_objection_is_answered pb (env_policy e) g _ _ N w rp) as (w' & x & (K & T) & Tr & An).
  - split; [now split|]. split; [exact V|]. split; [exact S|]. exists a. split; [|exact M]. apply in_grants. now repeat split.
  - exists w', x. tauto.
Qed.

(* "При Unreviewed vu прежний. При Reviewed он не позже ближайшего exp среди отчётов из V": the end is the least of the
   end of gate_a and of the ends of the Accepts behind V, and behind V stands at least one. *)
Theorem the_end_of_a_translation e rv u i tr cc : ReleasesB (gate_b p pb e rv u) i tr cc ->
  exists ta, Releases (gate_a p e u) i ta cc /\ tr = with_status ta (trb_st tr) (trb_vu tr) /\
    match trb_st tr with
    | Unreviewed_b => trb_vu tr = tr_vu ta
    | Reviewed V => exists g, rv = Some g /\
        let behind rp := AccOn pb (env_policy e) g (rv_claim pb cc) (cc_tlang cc) rp /\ env_t e < rc_exp (rep_core rp) in
        (forall rp, behind rp -> In (rc_proto (rep_core rp), repid rp) V /\ trb_vu tr <= rc_exp (rep_core rp)) /\
        (forall pr id, In (pr, id) V -> exists rp, behind rp /\ pr = rc_proto (rep_core rp) /\ id = repid rp) /\
        trb_vu tr <= tr_vu ta /\
        (trb_vu tr = tr_vu ta \/ exists rp, behind rp /\ trb_vu tr = rc_exp (rep_core rp))
    end.
Proof.
  intros (h & items & x & j & q & U & I & D & J & C). destruct x as [id k dx]. cbn in D. subst dx.
  destruct (trans_of_a p pb e rv u h items i id k tr U I) as (ia & ta & ja & qa & Ga & Ia & T & K & Ja & Jb & St & En).
  assert (trb_qref tr = tr_qref ta) as Q by (rewrite T; reflexivity).
  assert (cc = cc_of qa ta) as Cc.
  { assert (NoDup (map ib_pid items)) as ND.
    { destruct (T4_b p pb e rv u h items U) as (sk & _ & Ad & _ & Al & _).
      assert (map ib_pid items = map pid (sk_items sk)) as ->.
      { apply (f_equal (map fst)) in Al. rewrite !map_map in Al. exact Al. }
      destruct Ad as (_ & _ & _ & _ & W). apply W. }
    assert (j = ja) as ->.
    { rewrite Q in J. apply (proj1 (NoDup_nth_error (map ib_pid items)) ND).
      - apply nth_error_Some. rewrite nth_error_map, J. discriminate.
      - rewrite !nth_error_map, J, Jb. reflexivity. }
    rewrite Jb in J. injection J as _ <-. rewrite C, T. reflexivity. }
  exists ta. split.
  - exists h, ia, (mkItem id k (DT ta)), ja, qa. tauto.
  - split; [exact T|]. rewrite <- Cc in St, En. destruct (trb_st tr) as [|V] eqn:S.
    + exact (end_unreviewed _ _ _ _ _ _ _ St En).
    + destruct St as (g & Hg & _ & _ & _ & In_). apply EndOK_is_min in En as (Least & Le & Ends_).
      exists g. split; [exact (proj1 Hg)|]. cbv zeta. split; [|split; [|split; [exact Le|]]].
      * intros rp B. split; [apply In_; exists rp; now split|]. apply Ends_. exists g, rp. exact (conj Hg (conj B eq_refl)).
      * intros pr i0 M. apply In_ in M as (rp & B & E). injection E as -> ->. now exists rp.
      * destruct Least as [L|(g2 & rp & H2 & B & L)]; [now left|right].
        assert (g2 = g) as -> by (destruct Hg, H2; congruence). now exists rp.
Qed.

(* T1′_b (h) and (h′) as they stand in A1-r5 §13.1, for two units of gate_b with their own claim, sig_ok and Rv. *)
Theorem T1_b_h_text claim1 sig1 claim2 sig2 e1 e2 rv1 rv2 u1 u2 h1 h2 l1 l2 i1 i2 x1 x2 q1 q2 :
  gate_b p (mkReviewParams claim1 sig1) e1 rv1 u1 = UnitOkB h1 l1 -> nth_error l1 i1 = Some x1 -> ib_dec x1 = DQb q1 ->
  gate_b p (mkReviewParams claim2 sig2) e2 rv2 u2 = UnitOkB h2 l2 -> nth_error l2 i2 = Some x2 -> ib_dec x2 = DQb q2 ->
  q_rev q1 = q_rev q2 -> q_aoff q1 = q_aoff q2 -> q_len q1 = q_len q2 ->
  (env_m e1 = env_m e2 -> q_txt q1 = q_txt q2) /\
  (env_m e1 = env_m e2 -> env_policy e1 = env_policy e2 -> env_t e1 = env_t e2 -> forall f ps1 as1 ps2 as2,
     q_page q1 = Verified f ps1 as1 -> q_page q2 = Verified f ps2 as2 -> ps1 = ps2) /\
  (forall mu, entries mu = entries (env_m e1) ++ entries (env_m e2) -> K4 mu -> q_txt q1 = q_txt q2).
Proof.
  intros U1 I1 D1 U2 I2 D2 E1 E2 E3. destruct x1 as [a1 k1 d1], x2 as [a2 k2 d2]. cbn in D1, D2. subst d1 d2.
  destruct (T1'_b_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U1 I1 U2 I2 E1 E2 E3) as [H H'].
  split; [intro M; exact (proj1 (H M))|]. split; [intros M P T; exact (proj2 (H M) P T)|exact H'].
Qed.
End Output.

(* PART for a whole unit with its condition written out: the part has every report on a translation of the unit and every
   event that names such a report. The units are equal, also in the ends. *)
Theorem PART_for_a_unit_text p pb e g g' u : reg_ppid g' = reg_ppid g -> reg_editors g' = reg_editors g ->
  incl (reg_rows g') (reg_rows g) ->
  (forall h items i j z tr q, gate_a p e u = UnitOk h items -> nth_error items i = Some z -> item_dec z = DT tr ->
     nth_error items j = Some (mkItem (tr_qref tr) KQ (DQ q)) -> let d := rv_claim pb (cc_of q tr) in
     (forall w rp, In (RowR w rp) (reg_rows g) -> rc_claim (rep_core rp) = d -> In (RowR w rp) (reg_rows g')) /\
     (forall w y w0 rp, In (RowE w y) (reg_rows g) -> In (RowR w0 rp) (reg_rows g) -> rc_claim (rep_core rp) = d ->
        ec_target (ev_core y) = repid rp -> In (RowE w y) (reg_rows g'))) ->
  gate_b p pb e (Some g') u = gate_b p pb e (Some g) u.
Proof.
  intros P Ed S K. apply rows_about_the_unit_are_enough. intros i tr cc (h & items & z & j & q & G & I & D & J & ->).
  destruct (K h items i j z tr q G I D J) as [KR KE].
  split; [exact P|]. split; [exact Ed|]. split; [exact S|]. intros [w r|w y] X C; cbn in C; [now apply KR|].
  destruct C as (w0 & rp & Y & Q & T). exact (KE w y w0 rp X Y Q T).
Qed.

(* ================= 4. SIGN ================= *)
(* E0B.md: "Длины pk и sig меньше 2^64", where sig is the field of a row, enc(pk) ‖ enc(sg), and sg is a signature over
   the object of a core. NonVacuityB.SIGN_holds asks this of the signature of every message. Here it is asked only of
   the fields sig of encodable cores with this key, and the conclusion is the same. *)
Local Opaque Nat.pow.
Section Sign.
Variables (s : Scheme) (Hash : Bytes -> Bytes) (n : nat) (verify : Bytes -> Bytes -> Bytes -> bool).
Variables (pb : ReviewParams) (pk : Bytes) (sign : Bytes -> Bytes).
Definition key_of (b : Body) : KeyId := match b with BodyR c => rc_key c | BodyE c => ec_key c end.
Definition sig_field (b : Body) : Bytes := enc fBytes pk ++ enc fBytes (sign (body_obj s n b)).
Definition the_fields_fit : Prop := forall b, EncBody s b -> key_of b = key_id s Hash n pk ->
  bounded (length (sig_field b)).
Definition SignConclusion : Prop :=
  (forall c, Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk ->
    exists rp, rep_core rp = c /\ SignedR s Hash n pb rp) /\
  (forall c, Enc (fEventCore s) c -> ec_key c = key_id s Hash n pk ->
    exists e, ev_core e = c /\ SignedE s pb e) /\
  (id_nat (rv_claim pb cc0) < 2 ^ (8 * hash_bytes s) -> NV_SIG_b s Hash n pb).
Theorem SIGN_by_the_fields : HashOk s Hash -> SigOk s Hash n verify pb ->
  (forall m, verify pk m (sign m) = true) -> bounded (length pk) -> the_fields_fit -> SignConclusion.
Proof.
  intros H S V B F.
  assert (forall b, EncBody s b -> key_of b = key_id s Hash n pk -> rv_sig_ok pb (key_of b) b (sig_field b) = true) as Ok.
  { intros b E K. rewrite K. apply S. exists pk, (sign (body_obj s n b)). split; [exact B|]. split; [|now repeat split].
    apply Nat.le_lt_trans with (2 := F b E K). unfold sig_field. cbn [enc fBytes]. rewrite !length_app, !be_length. lia. }
  assert (forall c, Enc (fReportCore s) c -> rc_key c = key_id s Hash n pk ->
    exists rp, rep_core rp = c /\ SignedR s Hash n pb rp) as R.
  { intros c E K. exists (mkReport (report_id s Hash n c) c (sig_field (BodyR c))). split; [reflexivity|].
    split; [split; [now apply digest_fits|split; [exact E|now apply F]]|]. split; [reflexivity|]. exact (Ok (BodyR c) E K). }
  split; [exact R|]. split.
  - intros c E K. exists (mkEvent c (sig_field (BodyE c))). split; [reflexivity|].
    split; [split; [exact E|now apply F]|]. exact (Ok (BodyE c) E K).
  - intro C. destruct (R (mkReportCore (rv_claim pb cc0) (cc_tlang cc0) (mkId 0) (mkId 0) (key_id s Hash n pk) Accept
      1 2 (mkId 0))) as (a & E & Sa).
    + split; [exact C|]. split; [exact (small_u64 2 ltac:(lia))|]. split; [exact (small_u64 0 ltac:(lia))|].
      split; [apply zero_fits|]. split; [now apply digest_fits|]. split; [exact I|].
      split; [exact (small_u64 1 ltac:(lia))|]. split; [exact (small_u64 2 ltac:(lia))|apply zero_fits].
    + reflexivity.
    + exists a. split; [exact Sa|]. unfold Accepts. rewrite E. cbn. split; [reflexivity|].
      split; [now split|]. split; [apply le_n|apply le_n].
Qed.
Lemma every_message_covers_the_fields : (forall m, bounded (length (sig_bytes pk (sign m)))) -> the_fields_fit.
Proof. intros H b _ _. apply H. Qed.
End Sign.

Lemma length_of_fBytes v : length (enc fBytes v) = 8 + length v.
Proof. cbn [enc fBytes]. now rewrite length_app, be_length. Qed.
Lemma core_length s b : length (match b with BodyR c => enc (fReportCore s) c | BodyE c => enc (fEventCore s) c end)
  <= 4 * hash_bytes s + 34.
Proof.
  destruct b as [c|c]; unfold fReportCore, fEventCore, fRow, on, follow, field; cbn [enc tuple kinds fPair fst snd].
  - unfold did, sid, on, u64, dig. cbn [enc]. rewrite !length_app, !be_length.
    destruct (rc_verdict c); cbn; lia.
  - unfold did, sid, on, u64, dig. cbn [enc]. rewrite !length_app, !be_length.
    destruct (ec_act c); unfold fAction, fSum, con0, on; cbn [enc length]; cbn; rewrite ?be_length; lia.
Qed.

Lemma body_length s n b : length (body_obj s n b) <= 4 * hash_bytes s + 72.
Proof.
  pose proof (core_length s b) as C. destruct b as [c|c]; unfold body_obj, objB, fObj; cbn [enc].
  - change (enc (labelB_fmt s LReport) c) with (enc (fReportCore s) c). change (enc u64 n) with (be 8 n).
    rewrite !length_app, be_length. change (length (enc fBytes (ascii_bytes (labelB_ds LReport)))) with 24.
    unfold LabelTyB in *. lia.
  - change (enc (labelB_fmt s LEvent) c) with (enc (fEventCore s) c). change (enc u64 n) with (be 8 n).
    rewrite !length_app, be_length. change (length (enc fBytes (ascii_bytes (labelB_ds LEvent)))) with 30.
    unfold LabelTyB in *. lia.
Qed.
Lemma below_128 x : x <= 128 -> bounded x.
Proof.
  intro H. apply (le_u64 _ _ H). unfold bounded, bounded_width. change 128 with (2 ^ 7).
  apply Nat.pow_lt_mono_r; lia.
Qed.
(* The witness of NV_sat_b, the case that the task names for SIGN: verify₀(pk,m,sg) holds when sg = m, so the owner of a
   key signs every message by the message itself. The fields sig of all rows are short, SIGN_by_the_fields gives the
   conclusion. No sign meets the two premises of SIGN_holds here, so that theorem has nothing to say. *)
Definition own (m : Bytes) : Bytes := m.
Theorem the_witness_of_the_text k : let pk := [byte k] in let pb := rv_w sum_hash in
  HashOk scheme0 sum_hash /\ SigOk scheme0 sum_hash 1 same_object pb /\ (forall m, same_object pk m (own m) = true) /\
  bounded (length pk) /\ the_fields_fit scheme0 sum_hash 1 pk own /\
  ~ (exists sign, (forall m, same_object pk m (sign m) = true) /\ forall m, bounded (length (sig_bytes pk (sign m)))) /\
  SignConclusion scheme0 sum_hash 1 pb pk /\ NV_SIG_b scheme0 sum_hash 1 pb.
Proof.
  intros pk pb.
  assert (HashOk scheme0 sum_hash) as H by now intro b.
  assert (SigOk scheme0 sum_hash 1 same_object pb) as S by apply sig_ok_of_reads_the_field.
  assert (forall m, same_object pk m (own m) = true) as V by (intro m; now apply beqb_eq).
  assert (bounded (length pk)) as B by (apply (small_u64 1); lia).
  assert (the_fields_fit scheme0 sum_hash 1 pk own) as F.
  { intros b _ _. apply below_128. unfold sig_field, own. rewrite length_app, !length_of_fBytes.
    pose proof (body_length scheme0 1 b) as L. change (hash_bytes scheme0) with 1 in L. cbn [length pk]. lia. }
  assert (SignConclusion scheme0 sum_hash 1 pb pk) as C by exact (SIGN_by_the_fields _ _ _ _ _ _ _ H S V B F).
  do 5 (split; [assumption|]). split; [|split; [exact C|]].
  - intros (sign & V' & N).
    assert (exists m : Bytes, length m = 2 ^ 64) as (m & L) by (exists (repeat (byte 0) (2 ^ 64)); apply repeat_length).
    specialize (V' m). specialize (N m). apply beqb_eq in V'. rewrite <- V' in N. unfold sig_bytes in N.
    rewrite length_app, !length_of_fBytes, L in N. unfold bounded, bounded_width in N. lia.
  - apply C. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(* ---------- Assumptions ---------- *)
Print Assumptions same_on_is_agree.
Print Assumptions same_by_is_agree.
Print Assumptions agree_or.
Print Assumptions accept_premise_is_the_text.
Print Assumptions objection_premise_is_the_text.
Print Assumptions LOC_accept.
Print Assumptions LOC_objection.
Print Assumptions row_dec.
Print Assumptions agree_unless.
Print Assumptions other_rows_change_nothing.
Print Assumptions the_rows_of_the_text_matter.
Print Assumptions the_case_of_R04.
Print Assumptions signed_row.
Print Assumptions forall2_in.
Print Assumptions forall2_and.
Print Assumptions readings.
Print Assumptions ROT_in_every_reading.
Print Assumptions an_event_ends_an_accept.
Print Assumptions a_withdrawal_ends_an_objection.
Print Assumptions a_replacement_holds_with_its_accept.
Print Assumptions a_replacement_by_another_report_changes_nothing.
Print Assumptions one_entry_in_its_window.
Print Assumptions a_revoked_key.
Print Assumptions two_entries_with_one_triple.
Print Assumptions a_row_outside_of_the_window.
Print Assumptions no_entry_covers_the_language.
Print Assumptions no_entry.
Print Assumptions a_wrong_signature_does_nothing.
Print Assumptions disowned_for_good.
Print Assumptions V_is_not_longer_than_the_rows.
Print Assumptions every_known_objection_is_answered.
Print Assumptions the_end_of_a_translation.
Print Assumptions T1_b_h_text.
Print Assumptions PART_for_a_unit_text.
Print Assumptions SIGN_by_the_fields.
Print Assumptions every_message_covers_the_fields.
Print Assumptions length_of_fBytes.
Print Assumptions core_length.
Print Assumptions body_length.
Print Assumptions below_128.
Print Assumptions the_witness_of_the_text.
