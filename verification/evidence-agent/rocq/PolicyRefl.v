From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec ManifestAlg ManifestRefl PolicyTypes PolicySpec PolicyAlg.

Lemma false_ref : forall (b : bool) (P : Prop),
  (b = true <-> P) -> (b = false <-> ~ P).
Proof. intros [] P H; simpl in *; intuition congruence. Qed.
Lemma mb_ref : forall p v, mb p v = true <-> m p v.
Proof.
  intros [|l] v; simpl; [tauto|].
  apply exists_eq_ref. exact Nat.eqb_eq.
Qed.
Lemma mob_ref : forall p x, mob p x = true <-> mo p x.
Proof.
  intros [|l] [v|]; simpl; try (intuition discriminate).
  apply exists_eq_ref. exact Nat.eqb_eq.
Qed.
Lemma op_eqb_ref : forall x y, op_eqb x y = true <-> x = y.
Proof. intros [] []; simpl; intuition discriminate. Qed.
Lemma matchesb_ref : forall r q, matchesb r q = true <-> matches r q.
Proof.
  intros. unfold matchesb, matches.
  rewrite !andb_true_iff, !mb_ref, op_eqb_ref, mob_ref. tauto.
Qed.
Lemma activeb_ref : forall r t, activeb r t = true <-> active r t.
Proof. intros. unfold activeb, active. rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. tauto. Qed.
Lemma revokedb_ref : forall tag (xs : list (Id tag * Time)) x t,
  revokedb xs x t = true <-> revoked_at xs x t.
Proof.
  intros tag xs x t. unfold revokedb, revoked_at.
  rewrite existsb_exists. split.
  - intros [[k theta] [Hin H]]. simpl in H.
    apply andb_true_iff in H. destruct H as [E T].
    apply id_eqb_spec in E. apply Nat.leb_le in T. subst k.
    exists theta. auto.
  - intros [theta [Hin T]]. exists (x,theta). split; [exact Hin|].
    simpl. apply andb_true_iff. split; [apply id_eqb_spec; reflexivity|now apply Nat.leb_le].
Qed.
Lemma revBb_ref : forall p b t, revBb p b t = true <-> RevB p b t.
Proof. intros; apply revokedb_ref. Qed.
Lemma revOb_ref : forall p o t, revOb p o t = true <-> RevO p o t.
Proof. intros; apply revokedb_ref. Qed.
Lemma revEb_ref : forall p e t, revEb p e t = true <-> RevE p e t.
Proof. intros; apply revokedb_ref. Qed.
Lemma revAb_ref : forall p a t, revAb p a t = true <-> RevA p a t.
Proof. intros; apply revokedb_ref. Qed.
Lemma allowb_ref : forall r, allowb r = true <-> eff r = AllowRule.
Proof. intro r; unfold allowb; destruct (eff r); intuition discriminate. Qed.
Lemma deny_effect_ref : forall r, negb (allowb r) = true <-> eff r = DenyRule.
Proof. intro r; unfold allowb; destruct (eff r); intuition discriminate. Qed.
Lemma deny_matchb_ref : forall r q, deny_matchb r q = true <->
  eff r = DenyRule /\ matches r q /\ active r (rq_t q).
Proof.
  intros; unfold deny_matchb.
  rewrite !andb_true_iff, deny_effect_ref, matchesb_ref, activeb_ref. tauto.
Qed.
Lemma allow_matchb_ref : forall r q, allow_matchb r q = true <->
  eff r = AllowRule /\ matches r q /\ active r (rq_t q).
Proof.
  intros; unfold allow_matchb.
  rewrite !andb_true_iff, allowb_ref, matchesb_ref, activeb_ref. tauto.
Qed.
Lemma live_allowb_ref : forall p r q, live_allowb p r q = true <->
  eff r = AllowRule /\ matches r q /\ active r (rq_t q) /\ ~ RevB p (rule_basis r) (rq_t q).
Proof.
  intros; unfold live_allowb. rewrite andb_true_iff, allow_matchb_ref, negb_true_iff.
  rewrite (false_ref _ _ (revBb_ref p (rule_basis r) (rq_t q))). tauto.
Qed.
Lemma revoked_allowb_ref : forall p r q, revoked_allowb p r q = true <->
  eff r = AllowRule /\ matches r q /\ active r (rq_t q) /\ RevB p (rule_basis r) (rq_t q).
Proof. intros; unfold revoked_allowb. rewrite andb_true_iff, allow_matchb_ref, revBb_ref. tauto. Qed.
Lemma exists_live_deny_ref : forall p q,
  existsb (fun r => deny_matchb r q) (rules p) = true <-> exists r, LiveDeny p r q.
Proof.
  intros. rewrite existsb_exists. unfold LiveDeny.
  split; intros [r [Hin H]]; exists r; split; [exact Hin|now apply deny_matchb_ref|exact Hin|now apply deny_matchb_ref].
Qed.
Lemma exists_live_allow_ref : forall p q,
  existsb (fun r => live_allowb p r q) (rules p) = true <-> exists r, LiveAllow p r q.
Proof.
  intros. rewrite existsb_exists. unfold LiveAllow.
  split; intros [r [Hin H]]; exists r; split; [exact Hin|now apply live_allowb_ref|exact Hin|now apply live_allowb_ref].
Qed.
Lemma exists_revoked_allow_ref : forall p q,
  existsb (fun r => revoked_allowb p r q) (rules p) = true <-> exists r, RevokedAllow p r q.
Proof.
  intros. rewrite existsb_exists. unfold RevokedAllow.
  split; intros [r [Hin H]]; exists r; split; [exact Hin|now apply revoked_allowb_ref|exact Hin|now apply revoked_allowb_ref].
Qed.
Theorem L5_1 : forall p q, eval p q = Allow <-> Permitted p q.
Proof.
  intros p q.
  assert (E : eval p q = Allow <->
    revOb p (rq_obj q) (rq_t q) = false /\
    existsb (fun r => deny_matchb r q) (rules p) = false /\
    existsb (fun r => live_allowb p r q) (rules p) = true).
  { unfold eval. destruct (revOb p (rq_obj q) (rq_t q));
      destruct (existsb (fun r => deny_matchb r q) (rules p));
      destruct (existsb (fun r => live_allowb p r q) (rules p));
      destruct (existsb (fun r => revoked_allowb p r q) (rules p));
      simpl; intuition discriminate. }
  rewrite E, (false_ref _ _ (revOb_ref p (rq_obj q) (rq_t q))),
    (false_ref _ _ (exists_live_deny_ref p q)), exists_live_allow_ref.
  unfold Permitted. tauto.
Qed.
Theorem L5_6 : forall p t, fresh p t = true <-> Fresh p t.
Proof. intros; unfold fresh, Fresh. rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. tauto. Qed.

(* Enumerating a finite set may repeat a time; only membership is used. *)
Lemma times_for_ref : forall tag (x : Id tag) xs b,
  In b (times_for x xs) <-> In (x,b) xs.
Proof.
  intros tag x xs b. unfold times_for. rewrite in_map_iff.
  split.
  - intros [[k t] [E H]]. simpl in E. subst t.
    apply filter_In in H. destruct H as [Hin Hk]. simpl in Hk.
    apply id_eqb_spec in Hk. now subst k.
  - intro H. exists (x,b). split; [reflexivity|].
    apply filter_In. split; [exact H|]. simpl. apply id_eqb_spec. reflexivity.
Qed.
Lemma rule_times_ref : forall p q r b,
  In b (rule_times p q r) <->
  matches r q /\ (b = rule_from r \/ b = rule_until r \/ In (rule_basis r,b) (rvb p)).
Proof.
  intros. unfold rule_times. destruct (matchesb r q) eqn:E.
  - apply matchesb_ref in E. cbn [In]. rewrite times_for_ref. intuition congruence.
  - assert (N : ~ matches r q) by (apply (false_ref _ _ (matchesb_ref r q)); exact E).
    simpl. tauto.
Qed.
Lemma chg_times_ref : forall p q b, In b (chg_times p q) <-> Chg p q b.
Proof.
  intros p q b. unfold chg_times, Chg.
  rewrite in_app_iff, in_flat_map, times_for_ref.
  split.
  - intros [[r [Hr H]]|H]; [|now right; right].
    apply rule_times_ref in H. destruct H as [Hm [Hf|[Hu|Hb]]].
    + left. exists r. auto.
    + left. exists r. auto.
    + right; left. exists (rule_basis r). split; [exact Hb|].
      exists r. auto.
  - intros [[r [Hr [Hm Htime]]]|[[k [Hk [r [Hr [Hm Hb]]]]]|Hobj]].
    + left. exists r. split; [exact Hr|]. apply rule_times_ref. tauto.
    + left. exists r. split; [exact Hr|]. apply rule_times_ref.
      split; [exact Hm|]. right; right. now rewrite Hb.
    + now right.
Qed.
Lemma chgk_times_ref : forall p ev as_ids P b,
  (forall x, In x as_ids <-> P x) ->
  (In b (chgk_times p ev as_ids) <-> ChgK p ev P b).
Proof.
  intros p ev as_ids P b H. unfold chgk_times, ChgK.
  rewrite in_app_iff, in_flat_map, times_for_ref.
  split.
  - intros [E|[a [Ha Ht]]]; [now left|].
    right. exists a. split; [now apply times_for_ref|now apply H].
  - intros [E|[a [Ht Ha]]]; [now left|].
    right. exists a. split; [now apply H|now apply times_for_ref].
Qed.

Lemma MinOK_unique : forall t cap P v w,
  MinOK t cap P v -> MinOK t cap P w -> v = w.
Proof.
  intros t cap P v w [Hv [Hvl Hvm]] [Hw [Hwl Hwm]].
  assert (E1 : v <= w).
  { destruct Hwm as [->|[Hmem Htime]]; auto. }
  assert (E2 : w <= v).
  { destruct Hvm as [->|[Hmem Htime]]; auto. }
  lia.
Qed.
Lemma MinOK_ext : forall t cap (P Q : Time -> Prop) v,
  (forall b, P b <-> Q b) ->
  (MinOK t cap P v <-> MinOK t cap Q v).
Proof. unfold MinOK. firstorder. Qed.
Lemma future_min_sound : forall t cap xs,
  MinOK t cap (fun b => In b xs) (future_min t cap xs).
Proof.
  intros t cap xs. induction xs as [|x xs IH].
  - unfold MinOK. simpl. intuition.
  - unfold MinOK in *. cbn [future_min].
    destruct IH as [Hcap [Hlower Hmem]].
    destruct (t <? x) eqn:E.
    + apply Nat.ltb_lt in E. split; [lia|]. split.
      * intros b [Hb|Hin] Ht.
        -- subst b. lia.
        -- specialize (Hlower b Hin Ht). lia.
      * destruct (le_dec x (future_min t cap xs)) as [Hle|Hgt].
        -- rewrite Nat.min_l by lia. right. split; [now left|exact E].
        -- rewrite Nat.min_r by lia.
           destruct Hmem as [Hc|[Hin Ht]]; [now left|right; split; [now right|exact Ht]].
    + apply Nat.ltb_ge in E. split; [exact Hcap|]. split.
      * intros b [Hb|Hin] Ht; [lia|now apply Hlower].
      * destruct Hmem as [Hc|[Hin Ht]]; [now left|right; split; [now right|exact Ht]].
Qed.
Lemma lease_sound : forall p q, LeaseOK p q (lease p q).
Proof.
  intros. unfold LeaseOK, lease.
  eapply (proj1 (MinOK_ext _ _ _ _ _ (chg_times_ref p q))).
  apply future_min_sound.
Qed.
Theorem L5_3 : forall p q v, LeaseOK p q v <-> v = lease p q.
Proof.
  intros. split.
  - intro H. eapply MinOK_unique; [exact H|apply lease_sound].
  - intros ->. apply lease_sound.
Qed.
Theorem L5_7 : forall p q ev as_ids (P : AnchorId -> Prop) v,
  (forall x, In x as_ids <-> P x) ->
  (LeaseQOK p q ev P v <-> v = leaseQ p q ev as_ids).
Proof.
  intros p q ev as_ids P v H.
  assert (S : MinOK (rq_t q) (lease p q) (ChgK p ev P) (leaseQ p q ev as_ids)).
  { unfold leaseQ. eapply (proj1 (MinOK_ext _ _ _ _ _ (fun b => chgk_times_ref p ev as_ids P b H))).
    apply future_min_sound. }
  unfold LeaseQOK. split.
  - intros [v0 [Hv0 Hv]]. apply L5_3 in Hv0. subst v0.
    eapply MinOK_unique; eassumption.
  - intros ->. exists (lease p q). split; [apply lease_sound|exact S].
Qed.

(* Keep symbolic widths opaque during reflection; unary 2^64 must not normalize. *)
Local Opaque bounded_width bounded bounded_digest.
Lemma bounded_listb_ref : forall (A : Type) (f : A -> bool) (P : A -> Prop) xs,
  (forall x, f x = true <-> P x) ->
  (bounded_listb f xs = true <-> bounded_list P xs).
Proof.
  intros. unfold bounded_listb, bounded_list.
  rewrite andb_true_iff, num_b_ref, Forall_forall.
  rewrite (allb_ref A f P xs H). tauto.
Qed.
Lemma bounded_patb_ref : forall p, bounded_patb p = true <-> bounded_pat p.
Proof.
  intros [|l]; simpl; [tauto|].
  apply bounded_listb_ref. exact num_b_ref.
Qed.
Lemma bounded_ruleb_ref : forall r, bounded_ruleb r = true <-> bounded_rule r.
Proof.
  intros; unfold bounded_ruleb, bounded_rule.
  rewrite !andb_true_iff, !num_b_ref, !bounded_patb_ref. tauto.
Qed.
Lemma bounded_authb_ref : forall s a, bounded_authb s a = true <-> bounded_auth s a.
Proof.
  intros; unfold bounded_authb, bounded_auth.
  rewrite !andb_true_iff, !num_b_ref, !dig_b_ref, bounded_patb_ref.
  destruct (auth_revoked a); cbn [opt_b]; rewrite ?num_b_ref; tauto.
Qed.
Lemma bounded_revlistb_ref : forall tag (f : nat -> bool) P (xs : list (Id tag * Time)),
  (forall n, f n = true <-> P n) ->
  (bounded_revlistb f xs = true <-> bounded_revlist P xs).
Proof.
  intros. unfold bounded_revlistb, bounded_revlist.
  apply bounded_listb_ref. intro kt. rewrite andb_true_iff, H, num_b_ref. tauto.
Qed.
Lemma bounded_policyb_ref : forall s p, bounded_policyb s p = true <-> bounded_policy s p.
Proof.
  intros; unfold bounded_policyb, bounded_policy.
  rewrite !andb_true_iff, !num_b_ref, !dig_b_ref.
  rewrite (bounded_listb_ref Rule bounded_ruleb bounded_rule (rules p) bounded_ruleb_ref).
  rewrite (bounded_revlistb_ref BasisTag num_b bounded (rvb p) num_b_ref).
  rewrite (bounded_revlistb_ref RevTag (dig_b s) (bounded_digest s) (rvo p) (dig_b_ref s)).
  rewrite (bounded_revlistb_ref EvTag (dig_b s) (bounded_digest s) (rve p) (dig_b_ref s)).
  rewrite (bounded_revlistb_ref AnchorTag (dig_b s) (bounded_digest s) (rva p) (dig_b_ref s)).
  rewrite (bounded_listb_ref AuthEntry (bounded_authb s) (bounded_auth s) (auth p) (bounded_authb_ref s)).
  tauto.
Qed.
Theorem L5_4 : forall s p, wf_policy s p = true <-> WF_Policy s p.
Proof.
  intros. unfold wf_policy, WF_Policy.
  rewrite !andb_true_iff, Nat.leb_le, bounded_policyb_ref, num_b_ref.
  rewrite (nodupb_ref RuleId (@id_eqb RuleTag) (map rid (rules p)) (id_eqb_spec RuleTag)).
  rewrite (allb_ref Rule (fun r => rule_from r <? rule_until r)
    (fun r => rule_from r < rule_until r) (rules p)).
  - tauto.
  - intro r; apply Nat.ltb_lt.
Qed.
