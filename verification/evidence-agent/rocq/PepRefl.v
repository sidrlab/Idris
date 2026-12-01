From Stdlib Require Import List Arith Bool.
From Idris Require Import Types W2Types PolicyTypes PolicySpec PolicyAlg PolicyRefl
  ManifestAlg ManifestRefl InputAlg InputRefl PepSpec PepAlg.
Import ListNotations.

Theorem L8_1_bind : forall r c q t, rec_bindb r c q t = true <-> RecBind r c q t.
Proof.
  intros. unfold rec_bindb, RecBind.
  rewrite !andb_true_iff, op_eqb_ref, !id_eqb_spec, !Nat.eqb_eq, Nat.leb_le.
  split.
  - intros (E & S & T & P & O & F & N & H). subst. repeat split; congruence.
  - intros (E & S & T & P & O & F & H). injection F as F N. tauto.
Qed.

Theorem L8_1_match : forall r c q t tp,
  rec_matchb r c q t tp = true <-> RecBind r c q t /\ rec_tlang r = tp_tlang tp.
Proof. intros. unfold rec_matchb. now rewrite andb_true_iff, L8_1_bind, id_eqb_spec. Qed.

Lemma historical_policy_check : forall sigma r pi,
  (wf_policy sigma pi && (fresh pi (rec_top r) &&
    match eval pi (historical_req r) with Allow => true | _ => false end)) = true <->
  WF_Policy sigma pi /\ Fresh pi (rec_top r) /\ Permitted pi (historical_req r).
Proof.
  intros. rewrite !andb_true_iff, L5_4, L5_6, <- L5_1.
  destruct (eval pi (historical_req r)); simpl; intuition discriminate.
Qed.

Theorem L8_1_pol : forall sigma hist r, rec_polb sigma hist r = true <-> RecPol sigma hist r.
Proof.
  intros sigma hist r. unfold rec_polb, RecPol.
  remember (select_key policy_id (rec_ppid r) hist) as ps eqn:E.
  split.
  - destruct ps as [|pi [|other ps]]; try discriminate.
    intros H. apply historical_policy_check in H. symmetry in E. apply select_key_single in E.
    exists pi. tauto.
  - intros (pi & C & I & P & W & F & A).
    assert (H : select_key policy_id (rec_ppid r) hist = [pi])
      by (apply select_key_single; auto).
    rewrite H in E. subst ps. now apply historical_policy_check.
Qed.
