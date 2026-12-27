(* W11. The labels, obj and digest of CodecSpec: C4, the reader of obj(m,·),
   the bytes of a digest and the address field in front of the other fields. *)
From Stdlib Require Import String Ascii List Arith Bool Lia.
From Idris Require Import Types PolicyTypes W2Types TextSpec CodecSpec
  CodecAlg CodecTypesAlg CodecRefl CodecTypesRefl TheoremsCodec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

(* ---------- Labels ---------- *)
Lemma ascii_bytes_inj x y : ascii_bytes x = ascii_bytes y -> x = y.
Proof.
  intro H. rewrite <- (string_of_list_ascii_of_string x),
    <- (string_of_list_ascii_of_string y). f_equal. unfold ascii_bytes in H.
  revert H. generalize (list_ascii_of_string y).
  induction (list_ascii_of_string x) as [|a l IH]; intros [|b m] H; try discriminate;
    [reflexivity|].
  cbn [map] in H. injection H as H Hl. f_equal; [|now apply IH].
  apply (f_equal byte_nat) in H. rewrite !byte_small in H by apply nat_ascii_bounded.
  now rewrite <- (ascii_nat_embedding a), <- (ascii_nat_embedding b), H.
Qed.
Definition all_labels : list Label :=
  [LEntry; LAnchor; LManifest; LPolicy; LPepRecord; LSkeleton; LTPayload; LQuote;
   LTranslation; LUnit; LInputO; LInputH; LInputRv; LPepSource].
Definition label_strings : list string := map label_ds all_labels ++ reserved_labels.
Lemma all_labels_all m : In m all_labels.
Proof. destruct m; cbn; tauto. Qed.
(* The 14 labels with a type and the 7 reserved ones. *)
Theorem labels_distinct : length label_strings = 21 /\ NoDup label_strings.
Proof. split; [reflexivity|]. repeat constructor; cbn; intuition discriminate. Qed.
Lemma labels_short : Forall (fun ds => Enc fBytes (ascii_bytes ds)) label_strings.
Proof.
  assert (H : Forall (fun ds => length (ascii_bytes ds) <= 32) label_strings)
    by (repeat constructor; apply Nat.leb_le; reflexivity).
  revert H. apply Forall_impl. intros ds H. exact (small_u64 _ H).
Qed.
Lemma label_ds_inj m m' : label_ds m = label_ds m' -> m = m'.
Proof. destruct m, m'; intro H; first [reflexivity|discriminate H]. Qed.
Lemma label_in m : In (label_ds m) label_strings.
Proof. apply in_or_app. left. apply in_map, all_labels_all. Qed.
Lemma label_short m : Enc fBytes (ascii_bytes (label_ds m)).
Proof. exact (proj1 (Forall_forall _ _) labels_short _ (label_in m)). Qed.
Lemma reserved_other ds m : In ds reserved_labels ->
  ds <> label_ds m /\ Enc fBytes (ascii_bytes ds).
Proof.
  intro H. split.
  - intros ->. revert H. destruct m; cbn; intuition discriminate.
  - apply (proj1 (Forall_forall _ _) labels_short), in_or_app. now right.
Qed.

(* ---------- C4 ---------- *)
Theorem C4_any_holds : C4_any.
Proof.
  intros L ds T F n DI DL CF m m' v v' K K' E. cbn [enc fObj] in E.
  destruct (laws_c3 _ _ (laws_bytes True) _ _ _ _ (DL m) (DL m') E) as [D R].
  apply ascii_bytes_inj, DI in D. subst m'. apply app_inv_head in R.
  rewrite <- (app_nil_r (enc (F m) v)), <- (app_nil_r (enc (F m) v')) in R.
  now destruct (CF m _ _ _ _ K K' R) as [-> _].
Qed.
(* No condition on ℓ or on n: the same number stands in both objects. *)
Theorem C4_holds : forall s n, C4 s n.
Proof.
  intros s n. apply C4_any_holds; [exact label_ds_inj|exact label_short|].
  intro m. exact (C3_holds s (RUnder m)).
Qed.

(* ---------- The reader of obj ---------- *)
Lemma laws_lit P {A} (h : Bytes) (F : Format A) p : Laws P F p ->
  Laws P (mkFormat (fun v => h ++ enc F v) (Enc F)) (pLit h p).
Proof.
  intros [H1 H2]. split.
  - intros HP v r K. unfold pLit. cbn [enc]. rewrite <- app_assoc, take_app. cbn [bind].
    rewrite (proj2 (beqb_eq h h) eq_refl). exact (H1 HP v r K).
  - intros b v r E. unfold pLit in E.
    destruct (take (length h) b) as [[x t]|] eqn:T; [|discriminate]. cbn [bind] in E.
    destruct (beqb x h) eqn:X; [|discriminate]. apply beqb_eq in X. subst x.
    apply take_inv in T as [_ ->]. apply H2 in E as [K ->]. cbn [enc Enc].
    split; [exact K|]. now rewrite <- app_assoc.
Qed.
Lemma laws_obj s n m : Laws True (fObj n (label_ds m) (label_fmt s m)) (pObj s n m).
Proof.
  destruct (laws_lit True (enc fBytes (ascii_bytes (label_ds m)) ++ enc u64 n) _ _
    (laws_label s True m)) as [H1 H2]. split.
  - intros _ v r K. specialize (H1 I v r K). cbn [enc fObj] in *.
    rewrite <- !app_assoc in *. exact H1.
  - intros b v r E. apply H2 in E as [K ->]. split; [exact K|]. cbn [enc fObj].
    now rewrite <- !app_assoc.
Qed.
(* Another label and another number are refused by any reader with C2. *)
Lemma other_refused s n m d : C2 (fObj n (label_ds m) (label_fmt s m)) d ->
  (forall n' ds A (G : Format A) v, ds <> label_ds m -> Enc fBytes (ascii_bytes ds) ->
     d (enc (fObj n' ds G) v) = None) /\
  (forall n' A (G : Format A) v, n' <> n -> NumberOk n -> NumberOk n' ->
     d (enc (fObj n' (label_ds m) G) v) = None).
Proof.
  intro H. split.
  - intros n' ds A G v D L. apply (refused _ d _ H). intros w _ E. cbn [enc fObj] in E.
    destruct (laws_c3 _ _ (laws_bytes True) _ _ _ _ (label_short m) L E) as [X _].
    apply D. symmetry. now apply ascii_bytes_inj.
  - intros n' A G v D N N'. apply (refused _ d _ H). intros w _ E. cbn [enc fObj] in E.
    apply app_inv_head in E.
    destruct (laws_c3 _ _ (laws_u64 True) _ _ _ _ N N' E) as [X _]. now apply D.
Qed.
Theorem Obj_holds : forall s n, Obj_codec s n (fun m => dec (pObj s n m)).
Proof.
  intros s n m. destruct (laws_obj s n m) as [H1 H2]. pose proof (dec_c2 _ _ H2) as K.
  split; [exact (dec_c1 _ _ (H1 I))|split; [exact K|exact (other_refused s n m _ K)]].
Qed.
(* The refusals for the objects of any scheme with the same labels, and for the
   reserved labels with a value of any type. *)
Theorem other_objects : forall s n m, let d := dec (pObj s n m) in
  (forall s' n' m' v, m' <> m -> d (obj s' n' m' v) = None) /\
  (forall s' n' m' v, n' <> n -> NumberOk n -> NumberOk n' -> d (obj s' n' m' v) = None) /\
  (forall ds n' A (G : Format A) v, In ds reserved_labels -> d (enc (fObj n' ds G) v) = None).
Proof.
  intros s n m d. destruct (Obj_holds s n m) as (_ & _ & R1 & R2).
  assert (R : forall s' n' m' v, m' <> m -> d (obj s' n' m' v) = None).
  { intros s' n' m' v D. apply R1; [|apply label_short]. intro E. now apply D, label_ds_inj. }
  split; [exact R|split].
  - intros s' n' m' v D N N'. destruct (string_dec (label_ds m') (label_ds m)) as [E|E].
    + apply label_ds_inj in E. subst m'. now apply R2.
    + apply R. now intros ->.
  - intros ds n' A G v K. destruct (reserved_other ds m K) as [D L]. now apply R1.
Qed.

(* ---------- digest ---------- *)
Theorem Digest_holds : forall s n, Digest_codec s n.
Proof.
  intros s n Hash H m v. unfold digest, dig. cbn [Enc enc].
  pose proof (H (obj s n m v)) as L. split.
  - unfold bounded_digest, bounded_width. rewrite <- pow256, <- L. apply be_value_bound.
  - rewrite <- L at 1. apply be_be_value.
Qed.

(* ---------- The address in front: enc(x) = BE_ℓ(f) ‖ enc(x∖f) ---------- *)
Theorem address_first : forall s,
  (forall e, enc (fEntry s) e =
     enc (dig s) (id_nat (eid e)) ++ enc (label_fmt s LEntry) (tuple (entry_rest s) e)) /\
  (forall a, enc (fAnchor s) a =
     enc (dig s) (id_nat (aid a)) ++ enc (label_fmt s LAnchor) (tuple (anchor_rest s) a)) /\
  (forall p, enc (fPolicy s) p =
     enc (dig s) (id_nat (policy_id p)) ++ enc (label_fmt s LPolicy) (tuple (policy_rest s) p)) /\
  (forall r, enc (fRecord s) r =
     enc (dig s) (id_nat (rec_id r)) ++ enc (label_fmt s LPepRecord) (tuple (record_rest s) r)).
Proof. now repeat split. Qed.
