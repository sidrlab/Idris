(* W11. The area Enc of CodecSpec against the accepted conditions on widths of
   A1-r5 §§2–7 and Def. 15.2: bounded_policy, WF_c, K8 and the widths of WF_unit.
   Enc asks for more than they do in three places: valid of every text, the
   order of the sets M.E and M.A, and no known tag at SX. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec GenericSpec ManifestSpec
  PolicySpec InputSpec CodecSpec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* Enc of a record or a sum, down to the areas of its fields. *)
Ltac open_enc := cbn [Enc fRow on kinds tuple follow field fPair fst snd fSet fList
  fOption fPat fSum con0 fNoArgs sid did dig u64 fText fBytes fBool fEffect fOp
  fAnchorStatus fTSt fReason].
Lemma forall_same {A} (P Q : A -> Prop) : (forall x, P x <-> Q x) ->
  forall l, Forall P l <-> Forall Q l.
Proof. intros H l. rewrite !Forall_forall. split; intros K x I; apply H; auto. Qed.
Lemma forall_both {A} (P Q : A -> Prop) l :
  Forall (fun x => P x /\ Q x) l <-> Forall P l /\ Forall Q l.
Proof. split; [apply Forall_and_inv|intros [H K]; now apply Forall_and]. Qed.

(* ---------- Texts ---------- *)
Lemma length_utf8len x : length x <= utf8len x.
Proof.
  induction x as [|c x IH]; cbn [length utf8len]; [lia|].
  assert (1 <= u8 c)
    by (unfold u8; destruct (c <? 128), (c <? 2048), (c <? 65536); lia).
  lia.
Qed.
(* 0x110000 < 2^64, compared in N. *)
Lemma scalars_bounded : 1114112 < 2 ^ 64.
Proof.
  assert (E : N.of_nat (2 ^ 64) = (2 ^ 64)%N) by (rewrite Nat2N.inj_pow; reflexivity).
  assert (H : (N.of_nat 1114112 < 2 ^ 64)%N) by (vm_compute; reflexivity).
  rewrite <- E in H. lia.
Qed.
(* bounded_text also bounds the count of the scalars and every scalar. Both
   follow from valid and the length in bytes. *)
Theorem area_text : forall x, Enc fText x <-> bounded_text x /\ valid x.
Proof.
  intro x. open_enc. unfold bounded_text. split; [|tauto].
  intros [V B]. split; [|exact V].
  split; [exact (Nat.le_lt_trans _ _ _ (length_utf8len x) B)|split; [exact B|]].
  revert V. apply Forall_impl. intros c [H _]. exact (Nat.lt_trans _ _ _ H scalars_bounded).
Qed.

Section Scheme.
Variable s : Scheme.

(* ---------- Policy ---------- *)
Lemma area_rule r : Enc (fRule s) r <-> bounded_rule s r.
Proof.
  unfold fRule, bounded_rule, bounded_pat, bounded_list. open_enc.
  destruct (rule_subj r), (rule_obj r), (rule_ter r), (rule_pur r), (rule_prv r);
    open_enc; tauto.
Qed.
Lemma area_auth a : Enc (fAuthEntry s) a <-> bounded_auth s a.
Proof.
  unfold fAuthEntry, bounded_auth, bounded_pat, bounded_list. open_enc.
  destruct (auth_tl a), (auth_revoked a); open_enc; tauto.
Qed.
Theorem area_policy : forall pi, Enc (fPolicy s) pi <-> bounded_policy s pi.
Proof.
  intro pi. unfold fPolicy, policy_rest, bounded_policy, bounded_revlist, bounded_list.
  open_enc. rewrite (forall_same _ _ area_rule), (forall_same _ _ area_auth). tauto.
Qed.

(* ---------- Request context ---------- *)
Theorem area_context : forall c, Enc (fContext s) c <-> WF_c s c.
Proof.
  intro c. unfold fContext, WF_c. open_enc. destruct (c_sel c); open_enc; tauto.
Qed.

(* ---------- Manifest ---------- *)
Definition texts_valid (e : Entry) : Prop := valid (txt e) /\ valid (cl e) /\ valid (cr e).
Lemma area_entry e : Enc (fEntry s) e <-> bounded_entry s e /\ texts_valid e.
Proof.
  assert (H : Enc (fEntry s) e <->
    bounded_digest s (id_nat (eid e)) /\ bounded_digest s (id_nat (erev e)) /\
    Enc (fOption u64) (rlen e) /\ bounded_digest s (id_nat (eobj e)) /\ bounded (base e) /\
    Enc fText (txt e) /\ Enc fText (cl e) /\ Enc fText (cr e) /\
    (bounded (length (att e)) /\ Forall bounded (att e)) /\
    bounded_digest s (id_nat (orig e))) by reflexivity.
  rewrite H, !area_text. unfold bounded_entry, option_bounded, texts_valid.
  destruct (rlen e); open_enc; tauto.
Qed.
Lemma area_anchor a : Enc (fAnchor s) a <-> bounded_anchor s a /\ valid (label a).
Proof.
  assert (H : Enc (fAnchor s) a <->
    bounded_digest s (id_nat (aid a)) /\ bounded_digest s (id_nat (arev a)) /\
    bounded (aoff a) /\ bounded (alen a) /\ bounded_digest s (id_nat (fac a)) /\
    bounded (id_nat (page a)) /\ Enc fText (label a) /\ Enc fAnchorStatus (ast a) /\
    bounded (method (basis a)) /\ Enc (fOption sid) (reviewer (basis a)) /\
    bounded_digest s (id_nat (prov (basis a)))) by reflexivity.
  rewrite H, !area_text. unfold bounded_anchor.
  destruct (reviewer (basis a)); open_enc; tauto.
Qed.
Theorem area_manifest : forall m, Enc (fManifest s) m <->
  K8 s m /\
  (Forall texts_valid (entries m) /\ Forall (fun a => valid (label a)) (anchors m)) /\
  StrictlySorted (by_enc (fEntry s)) (entries m) /\
  StrictlySorted (by_enc (fAnchor s)) (anchors m).
Proof.
  intro m.
  assert (H : Enc (fManifest s) m <-> bounded (schema m) /\
    ((bounded (length (entries m)) /\ Forall (Enc (fEntry s)) (entries m)) /\
      StrictlySorted (by_enc (fEntry s)) (entries m)) /\
    ((bounded (length (anchors m)) /\ Forall (Enc (fAnchor s)) (anchors m)) /\
      StrictlySorted (by_enc (fAnchor s)) (anchors m))) by reflexivity.
  rewrite H, (forall_same _ _ area_entry), (forall_same _ _ area_anchor), !forall_both.
  unfold K8. tauto.
Qed.

(* ---------- Skeleton ---------- *)
Definition tag_kept (i : SItem) : Prop :=
  match i with SX _ g _ => ~ In g KnownTags | _ => True end.
Lemma area_item i : Enc (fSItem s) i <-> bounded_item s i /\ tag_kept i.
Proof.
  destruct i as [p ev off len [pr|]|p qr|p g b]; unfold bounded_item, tag_kept;
    cbn [Enc fSItem pid]; unfold fSQBody, fSTBody, fPageRequest; open_enc; tauto.
Qed.
(* The first part is the third condition of WF_unit. *)
Theorem area_sk : forall k, Enc (fSk s) k <->
  (bounded (id_nat (sk_uid k)) /\ bounded (length (sk_items k)) /\
    Forall (bounded_item s) (sk_items k)) /\
  Forall tag_kept (sk_items k).
Proof.
  intro k. unfold fSk. open_enc. rewrite (forall_same _ _ area_item), forall_both. tauto.
Qed.
End Scheme.
