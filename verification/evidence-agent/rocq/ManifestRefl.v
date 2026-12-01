From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg ManifestSpec.
Lemma nodup_map_unique : forall (A B : Type) (f : A -> B) l x y,
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l; induction l as [|a l IH]; intros x y H Hx Hy Heq.
  - contradiction.
  - simpl in Hx, Hy, H. inversion H as [|? ? Hnot Hnd]; subst.
    destruct Hx as [<-|Hx], Hy as [<-|Hy]; auto.
    + exfalso. apply Hnot. rewrite Heq. now apply in_map.
    + exfalso. apply Hnot. rewrite <- Heq. now apply in_map.
    + eapply IH; eauto.
Qed.
Theorem L3_1 : forall s g m e f, WF_K s g m ->
  In e (entries m) -> In f (entries m) -> eid e = eid f -> e = f.
Proof.
  intros s g m e f H. destruct H as [[H _] _].
  now apply (nodup_map_unique Entry EvId eid (entries m) e f H).
Qed.
Lemma win_length : forall e, length (win e) =
  length (cl e) + length (txt e) + length (cr e).
Proof. intro e. unfold win. rewrite !app_length. lia. Qed.
Lemma win_cl : forall e i, i < length (cl e) ->
  nth_error (win e) i = nth_error (cl e) i.
Proof. intros. unfold win. now rewrite nth_error_app1. Qed.
Lemma win_txt : forall e i, i < length (txt e) ->
  nth_error (win e) (length (cl e) + i) = nth_error (txt e) i.
Proof.
  intros e i H. unfold win. rewrite nth_error_app2 by lia.
  replace (length (cl e) + i - length (cl e)) with i by lia.
  now rewrite nth_error_app1.
Qed.
Lemma win_cr : forall e i, i < length (cr e) ->
  nth_error (win e) (length (cl e) + length (txt e) + i) = nth_error (cr e) i.
Proof.
  intros e i H. unfold win. rewrite nth_error_app2 by lia.
  rewrite nth_error_app2 by lia.
  f_equal. lia.
Qed.
Lemma at_txt : forall e i, length (cl e) <= base e -> i < length (txt e) ->
  at_pos e (base e + i) = nth_error (txt e) i.
Proof.
  intros e i Hcl Hi. unfold at_pos, lo, hi.
  assert (H1 : (base e - length (cl e) <=? base e + i) = true)
    by (apply Nat.leb_le; lia).
  assert (H2 : (base e + i <? base e + length (txt e) + length (cr e)) = true)
    by (apply Nat.ltb_lt; lia).
  rewrite H1, H2. simpl.
  replace (base e + i - (base e - length (cl e))) with (length (cl e) + i) by lia.
  now apply win_txt.
Qed.
Theorem L3_4 : forall e, length (cl e) <= base e ->
  (length (win e) = length (cl e) + length (txt e) + length (cr e) /\
   hi e - lo e = length (win e)) /\
  ((forall i, i < length (cl e) -> nth_error (win e) i = nth_error (cl e) i) /\
   (forall i, i < length (txt e) -> nth_error (win e) (length (cl e) + i) = nth_error (txt e) i) /\
   (forall i, i < length (cr e) -> nth_error (win e) (length (cl e) + length (txt e) + i) = nth_error (cr e) i)) /\
  (forall i, i < length (txt e) -> at_pos e (base e + i) = nth_error (txt e) i) /\
  (sot e <-> lo e = 0).
Proof.
  intros e H. repeat split.
  - apply win_length.
  - unfold hi, lo. rewrite win_length. lia.
  - apply win_cl.
  - apply win_txt.
  - apply win_cr.
  - now apply at_txt.
  - unfold sot, lo in *. lia.
  - unfold sot, lo in *. lia.
Qed.

Definition interval_subset (s n b l : nat) : Prop :=
  forall p, s <= p < s+n -> b <= p < b+l.
(* Includes the vacuous empty interval (n=0); no extra bound is assumed. *)
Theorem L3_2 : forall s g m e f start n,
  WF_K s g m -> In e (entries m) -> In f (entries m) -> erev e = erev f ->
  interval_subset start n (base e) (length (txt e)) ->
  interval_subset start n (base f) (length (txt f)) ->
  slice (txt e) (start-base e) n = slice (txt f) (start-base f) n.
Proof.
  intros s g m e f start n Hwf He Hf Hrev Hsube Hsubf.
  destruct n as [|n].
  { reflexivity. }
  assert (Hse : base e <= start).
  { specialize (Hsube start). lia. }
  assert (Hsf : base f <= start).
  { specialize (Hsubf start). lia. }
  assert (Hle : start-base e + S n <= length (txt e)).
  { specialize (Hsube (start+n)). lia. }
  assert (Hlf : start-base f + S n <= length (txt f)).
  { specialize (Hsubf (start+n)). lia. }
  pose proof Hwf as H3.
  destruct H3 as [_ [_ [H3 [H4 _]]]].
  destruct (H3 e He) as [Hcle _].
  destruct (H3 f Hf) as [Hclf _].
  destruct (H4 e f He Hf Hrev) as [_ [_ Hcoh]].
  destruct (L2_2 (txt e) (start-base e) (S n) Hle) as [Hlene _].
  destruct (L2_2 (txt f) (start-base f) (S n) Hlf) as [Hlenf _].
  apply list_index_ext; [lia|].
  intros i Hi. rewrite Hlene in Hi.
  rewrite !slice_index by assumption.
  set (ie := start-base e+i).
  set (jf := start-base f+i).
  assert (Hei : ie < length (txt e)) by (unfold ie; lia).
  assert (Hfj : jf < length (txt f)) by (unfold jf; lia).
  assert (Ep : base e + ie = start+i) by (unfold ie; lia).
  assert (Fp : base f + jf = start+i) by (unfold jf; lia).
  pose proof (at_txt e ie Hcle Hei) as E.
  pose proof (at_txt f jf Hclf Hfj) as F.
  rewrite Ep in E. rewrite Fp in F.
  destruct (nth_error (txt e) ie) as [x|] eqn:Ex.
  2: { apply nth_error_None in Ex. lia. }
  destruct (nth_error (txt f) jf) as [y|] eqn:Ey.
  2: { apply nth_error_None in Ey. lia. }
  f_equal. eapply Hcoh; eauto.
Qed.
