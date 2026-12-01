From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec ManifestAlg ManifestRefl PolicyTypes PolicySpec PolicyAlg.

Lemma false_ref : forall (b : bool) (P : Prop),
  (b = true <-> P) -> (b = false <-> ~ P).
Proof. intros [] P H; simpl in *; intuition congruence. Qed.
Lemma mb_ref : forall tag (p : Pat (Id tag)) v, mb p v = true <-> m p v.
Proof.
  intros tag [|l] v; simpl; [tauto|].
  apply exists_eq_ref. exact (id_eqb_spec tag).
Qed.
Lemma mob_ref : forall p x, mob p x = true <-> mo p x.
Proof.
  intros [|l] [v|]; simpl; try (intuition discriminate).
  apply exists_eq_ref. exact (id_eqb_spec ProvTag).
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
Lemma bounded_patb_ref : forall tag (f : nat -> bool) P (p : Pat (Id tag)),
  (forall n, f n = true <-> P n) ->
  (bounded_patb f p = true <-> bounded_pat P p).
Proof.
  intros tag f P [|l] H; simpl; [tauto|].
  apply bounded_listb_ref. intro x. apply H.
Qed.
Lemma scalar_pat_ref : forall tag (p : Pat (Id tag)),
  bounded_patb num_b p = true <-> bounded_pat bounded p.
Proof. intros. apply bounded_patb_ref. exact num_b_ref. Qed.
Lemma digest_pat_ref : forall s tag (p : Pat (Id tag)),
  bounded_patb (dig_b s) p = true <-> bounded_pat (bounded_digest s) p.
Proof. intros. apply bounded_patb_ref. exact (dig_b_ref s). Qed.
Lemma bounded_ruleb_ref : forall s r, bounded_ruleb s r = true <-> bounded_rule s r.
Proof.
  intros; unfold bounded_ruleb, bounded_rule.
  rewrite !andb_true_iff, !num_b_ref, !scalar_pat_ref, digest_pat_ref. tauto.
Qed.
Lemma bounded_authb_ref : forall s a, bounded_authb s a = true <-> bounded_auth s a.
Proof.
  intros; unfold bounded_authb, bounded_auth.
  rewrite !andb_true_iff, !num_b_ref, !dig_b_ref, scalar_pat_ref.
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
  rewrite (bounded_listb_ref Rule (bounded_ruleb s) (bounded_rule s) (rules p) (bounded_ruleb_ref s)).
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

(* L5.2: change-time completeness, not just stability of permission. *)
Lemma bool_eq_of_iff : forall a b : bool, (a = true <-> b = true) -> a = b.
Proof. intros [] []; simpl; intuition congruence. Qed.
Lemma existsb_ext_local : forall (A : Type) (f g : A -> bool) xs,
  (forall x, In x xs -> f x = g x) -> existsb f xs = existsb g xs.
Proof.
  intros A f g xs. induction xs as [|x xs IH]; intro H; simpl; [reflexivity|].
  rewrite (H x) by (left; reflexivity).
  rewrite IH; [reflexivity|]. intros y Hy. apply H. now right.
Qed.
Lemma revoked_at_stable : forall (A : Type) (xs : list (A * Time)) x t u,
  (forall b, In (x,b) xs -> (b <= t <-> b <= u)) ->
  (revoked_at xs x t <-> revoked_at xs x u).
Proof.
  intros A xs x t u H. unfold revoked_at.
  split; intros [b [Hin Hb]]; exists b; split; [exact Hin| |exact Hin|].
  - apply (proj1 (H b Hin)); exact Hb.
  - apply (proj2 (H b Hin)); exact Hb.
Qed.
Lemma no_change_before_lease : forall p q t u,
  t <= u -> u < lease p (at_time q t) ->
  forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u).
Proof.
  intros p q t u Htu Hu b Hb.
  pose proof (lease_sound p (at_time q t)) as [_ [Hlower _]].
  cbn [at_time rq_t] in Hlower.
  split; [lia|]. intro Hbu.
  destruct (le_dec b t) as [Hbt|Hbt]; [exact Hbt|].
  assert (Htb : t < b) by lia.
  specialize (Hlower b Hb Htb). lia.
Qed.
Lemma rule_active_stable : forall p q t u r,
  (forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u)) ->
  In r (rules p) -> matches r (at_time q t) ->
  (active r t <-> active r u).
Proof.
  intros p q t u r N Hr Hm.
  assert (Hf : Chg p (at_time q t) (rule_from r)).
  { left. exists r. split; [exact Hr|]. split; [exact Hm|now left]. }
  assert (He : Chg p (at_time q t) (rule_until r)).
  { left. exists r. split; [exact Hr|]. split; [exact Hm|now right]. }
  pose proof (N _ Hf) as F. pose proof (N _ He) as E.
  unfold active. lia.
Qed.
Lemma rule_basis_stable : forall p q t u r,
  (forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u)) ->
  In r (rules p) -> matches r (at_time q t) ->
  (RevB p (rule_basis r) t <-> RevB p (rule_basis r) u).
Proof.
  intros p q t u r N Hr Hm. unfold RevB. apply revoked_at_stable.
  intros b Hb. apply N. right; left. exists (rule_basis r).
  split; [exact Hb|]. exists r. split; [exact Hr|]. split; [exact Hm|reflexivity].
Qed.
Lemma object_revocation_stable : forall p q t u,
  (forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u)) ->
  (RevO p (rq_obj q) t <-> RevO p (rq_obj q) u).
Proof.
  intros p q t u N. unfold RevO. apply revoked_at_stable.
  intros b Hb. apply N. right; right. exact Hb.
Qed.
Lemma rule_flags_stable : forall p q t u r,
  (forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u)) ->
  In r (rules p) ->
  deny_matchb r (at_time q u) = deny_matchb r (at_time q t) /\
  live_allowb p r (at_time q u) = live_allowb p r (at_time q t) /\
  revoked_allowb p r (at_time q u) = revoked_allowb p r (at_time q t).
Proof.
  intros p q t u r N Hr.
  destruct (matchesb r (at_time q t)) eqn:E.
  - apply matchesb_ref in E.
    assert (Eu : matches r (at_time q u)) by exact E.
    pose proof (rule_active_stable p q t u r N Hr E) as A.
    pose proof (rule_basis_stable p q t u r N Hr E) as B.
    split; [|split]; apply bool_eq_of_iff.
    + rewrite !deny_matchb_ref. cbn [at_time rq_t]. tauto.
    + rewrite !live_allowb_ref. cbn [at_time rq_t]. tauto.
    + rewrite !revoked_allowb_ref. cbn [at_time rq_t]. tauto.
  - assert (Et : ~ matches r (at_time q t))
      by (apply (false_ref _ _ (matchesb_ref r (at_time q t))); exact E).
    assert (Eu : ~ matches r (at_time q u)) by exact Et.
    split; [|split]; apply bool_eq_of_iff.
    + rewrite !deny_matchb_ref. tauto.
    + rewrite !live_allowb_ref. tauto.
    + rewrite !revoked_allowb_ref. tauto.
Qed.
Lemma eval_stable : forall p q t u,
  (forall b, Chg p (at_time q t) b -> (b <= t <-> b <= u)) ->
  eval p (at_time q u) = eval p (at_time q t).
Proof.
  intros p q t u N.
  assert (O : revOb p (rq_obj q) u = revOb p (rq_obj q) t).
  { apply bool_eq_of_iff. rewrite !revOb_ref. symmetry.
    apply (object_revocation_stable p q t u N). }
  assert (D : existsb (fun r => deny_matchb r (at_time q u)) (rules p) =
              existsb (fun r => deny_matchb r (at_time q t)) (rules p)).
  { apply existsb_ext_local. intros r Hr.
    exact (proj1 (rule_flags_stable p q t u r N Hr)). }
  assert (A : existsb (fun r => live_allowb p r (at_time q u)) (rules p) =
              existsb (fun r => live_allowb p r (at_time q t)) (rules p)).
  { apply existsb_ext_local. intros r Hr.
    exact (proj1 (proj2 (rule_flags_stable p q t u r N Hr))). }
  assert (R : existsb (fun r => revoked_allowb p r (at_time q u)) (rules p) =
              existsb (fun r => revoked_allowb p r (at_time q t)) (rules p)).
  { apply existsb_ext_local. intros r Hr.
    exact (proj2 (proj2 (rule_flags_stable p q t u r N Hr))). }
  unfold eval. cbn [at_time rq_obj rq_t]. rewrite O.
  rewrite D, A, R. reflexivity.
Qed.
Theorem L5_2 : forall p q t u,
  Fresh p t -> t <= u -> u < lease p (at_time q t) ->
  Fresh p u /\ eval p (at_time q u) = eval p (at_time q t) /\
  lease p (at_time q u) = lease p (at_time q t).
Proof.
  intros p q t u HF Htu Hu.
  pose proof (no_change_before_lease p q t u Htu Hu) as N.
  pose proof (lease_sound p (at_time q t)) as [Hcap [Hlower Hmem]].
  cbn [at_time rq_t] in Hlower, Hmem.
  split.
  - unfold Fresh in *. lia.
  - split; [now apply eval_stable|].
    symmetry. apply L5_3. unfold LeaseOK, MinOK. cbn [at_time rq_t].
    split; [exact Hcap|]. split.
    + intros b Hb Hbu. apply Hlower; [exact Hb|lia].
    + destruct Hmem as [E|[Hm Ht]].
      * now left.
      * right. split; [exact Hm|lia].
Qed.

(* Full reflection, strictly stronger than the original Allow-only L5.1. *)
Theorem eval_result_ref : forall p q d, eval p q = d <-> EvalResult p q d.
Proof.
  intros p q d. unfold eval, EvalResult.
  destruct d as [|[|]|];
    unfold Permitted;
    rewrite <- ?revOb_ref, <- ?exists_live_deny_ref,
      <- ?exists_live_allow_ref, <- ?exists_revoked_allow_ref;
    destruct (revOb p (rq_obj q) (rq_t q));
    destruct (existsb (fun r => deny_matchb r q) (rules p));
    destruct (existsb (fun r => live_allowb p r q) (rules p));
    destruct (existsb (fun r => revoked_allowb p r q) (rules p));
    simpl; intuition discriminate.
Qed.
Corollary eval_allow_ref : forall p q, eval p q = Allow <-> EvalResult p q Allow.
Proof. intros; apply eval_result_ref. Qed.
Corollary eval_rule_denied_ref : forall p q, eval p q = Deny RuleDenied <-> EvalResult p q (Deny RuleDenied).
Proof. intros; apply eval_result_ref. Qed.
Corollary eval_revoked_ref : forall p q, eval p q = Deny Revoked <-> EvalResult p q (Deny Revoked).
Proof. intros; apply eval_result_ref. Qed.
Corollary eval_unknown_ref : forall p q, eval p q = Unknown <-> EvalResult p q Unknown.
Proof. intros; apply eval_result_ref. Qed.
