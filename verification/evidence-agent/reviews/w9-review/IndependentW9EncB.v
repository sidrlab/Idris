(* Independent W9 definitions review at 19cf40af8a5068e99b129312e231d2513cbd839e. Not a W9 module.
   ENC_b in the words of R_ENC_b for every unit of the second pass (IndependentW9Unit.v), and a small
   published pair on which the definitions of S7, S8, force and status give Reviewed. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes PolicySpec W2Types TextSpec GenericSpec GenericRefl CodecSpec CodecRefl TheoremsCodec
  TheoremsEncT NonVacuitySpec AdmissibleA GateA ReviewSpec AdmissibleB CodecSpecB RegistrySpec StatementsB.
From Idris Require Import IndependentW9 IndependentW9Unit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

Lemma sorted_nodup V : StrictlySorted PairLt V -> NoDup V.
Proof.
  destruct PairLt_order as (I & T). intro S. apply (adjacent_strong PairLt T) in S.
  induction S as [|x V A S IH]; [constructor|]. constructor; [|exact IH].
  intro J. rewrite Forall_forall in A. exact (I x (A x J)).
Qed.
Definition row_pair (x : RegRow) : ProtoId * ReportId := match x with
  | RowR _ rp => (rc_proto (rep_core rp), repid rp) | RowE _ _ => (mkId 0, mkId 0) end.
Theorem second_ENC p pb e rv u Ub : Second pb (env_policy e) rv (env_t e) (gate_a p e u) Ub -> R_ENC_b p e rv u Ub.
Proof.
  intros S2. unfold R_ENC_b. cbv zeta. set (s := gp_scheme p). intros K1 K2 K3 K4 K5 K6 K7 K8 KR.
  pose proof (ENC_holds p e u K1 K2 K3 K4 K5 K6 K7 K8) as EA. fold s in EA.
  destruct (gate_a p e u) as [h items|w]; cbn [Second] in S2; [|subst Ub; exact I].
  destruct S2 as (l & -> & L & R).
  change (Enc (fHeader s) h /\ bounded (length items) /\ Forall (Enc (fItem s)) items) in EA.
  change (Enc (fHeader s) h /\ bounded (length l) /\ Forall (Enc (fItemB s)) l).
  destruct EA as (EH & EL & EI). split; [exact EH|]. split; [rewrite L; exact EL|].
  apply Forall_forall. intros y I. apply In_nth_error in I. destruct I as (i & Y).
  destruct (nth_error items i) as [x|] eqn:X.
  2:{ apply nth_error_None in X. assert (i < length l) by (apply nth_error_Some; congruence). lia. }
  destruct (R i x X) as (d' & Y' & D). rewrite Y in Y'. injection Y' as ->.
  rewrite Forall_forall in EI. destruct (EI x (nth_error_In _ _ X)) as (P1 & P2 & P3). split; [exact P1|]. split; [exact P2|].
  change (Enc (fDecision s) (item_dec x)) in P3. change (Enc (fDecisionB s) d'). destruct (item_dec x) as [q|ta|w]; cbn [Dec] in D; [subst d'; exact P3| |subst d'; exact Logic.I].
  destruct D as (q & _ & [(w & _ & ->)|(st & v & S & V1 & _ & _ & ->)]); [exact Logic.I|].
  assert (RP : forall g rp, Has (env_policy e) rv g -> ValidAcc pb (env_policy e) (cc_of q ta) (env_t e) g rp ->
    Enc (fReport s) rp /\ bounded (length (reg_rows g)) /\ In (row_pair (RowR 0 rp)) (map row_pair (reg_rows g))).
  { intros g rp (H & _) ((w & (IN & _) & _) & _). subst rv. destruct KR as (_ & _ & RL & RF).
    rewrite Forall_forall in RF. split; [exact (proj2 (RF _ IN))|]. split; [exact RL|]. exact (in_map row_pair _ _ IN). }
  change (Enc (fTransOut s) ta) in P3. match goal with |- Enc _ (DTb ?x) => change (Enc (fTransOutB s) x) end.
  destruct P3 as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  repeat (split; [first [exact T1|exact T2|exact T3|exact T4|exact T5|exact T6|exact T7]|]).
  split; [|repeat (split; [first [exact T9|exact T10|exact T11|exact T12]|])].
  - destruct st as [|V]; [exact Logic.I|]. destruct S as (g & H & _ & NE & (SS & M)). split; [split|exact SS].
    + destruct V as [|z V0] eqn:EV; [contradiction NE; reflexivity|]. rewrite <- EV in *.
      destruct (proj1 (M z) ltac:(rewrite EV; left; reflexivity)) as (rp & VA & _). destruct (RP g rp H VA) as (_ & B & _).
      apply (Nat.le_lt_trans _ (length (map row_pair (reg_rows g)))); [|rewrite length_map; exact B].
      apply NoDup_incl_length; [exact (sorted_nodup V SS)|]. intros z' I. apply M in I. destruct I as (rp' & VA' & ->).
      exact (proj2 (proj2 (RP g rp' H VA'))).
    + apply Forall_forall. intros z I. apply M in I. destruct I as (rp & VA & ->). destruct (RP g rp H VA) as ((A1 & (_ & _ & _ & A2 & _) & _) & _).
      exact (conj A2 A1).
  - destruct V1 as [->|(g & rp & H & VA & ->)]; [exact T13|]. destruct (RP g rp H VA) as ((_ & (_ & _ & _ & _ & _ & _ & _ & A & _) & _) & _). exact A.
Qed.

(* ================= A published pair that gives Reviewed ================= *)
Section Example.
Variables (Hash : Bytes -> Bytes) (cc : CC).
Let s := mkScheme 1.
Let p := mkReviewParams (fun _ => mkId 7) (fun _ _ _ => true).
Definition who (r k until : nat) : AuthEntry := mkAuthEntry (mkId r) (mkId k) (mkId 5) Any 0 until None.
Variable Pi0 : Policy.
Let Pi := reissue Pi0 (mkId 1) [who 1 11 100; who 2 12 100].
Definition core (v : Verdict) r k iss := mkReportCore (mkId 7) (cc_tlang cc) (mkId r) (mkId 5) (mkId k) v iss 50 (mkId 0).
Definition rep c := mkReport (report_id s Hash 1 c) c [].
Let a := rep (core Accept 1 11 3).
Let r := rep (core Reject 2 12 4).
Let G0 := mkRegistry (mkId 1) [who 3 13 100] [].
Let G1 := with_row G0 (RowR 4 r).
Let G2 := with_row G1 (RowR 5 a).
Lemma owned0 rows : Owned Pi (mkRegistry (mkId 1) [who 3 13 100] rows).
Proof. intros x y X Y. cbn in X, Y. destruct X as [<-|[<-|[<-|[]]]], Y as [<-|[<-|[<-|[]]]]; cbn; congruence. Qed.
Lemma trusted w k r0 v iss g : (r0 = 1 /\ k = 11) \/ (r0 = 2 /\ k = 12) -> w < 100 -> reg_editors g = [who 3 13 100] ->
  TrustR p Pi g w (rep (core v r0 k iss)) (cc_tlang cc).
Proof.
  intros C W E. split; [reflexivity|]. exists (who r0 k 100).
  assert (N : ~ RevK Pi g (mkId k)).
  { intros (x & X & _ & V). rewrite E in X. cbn in X. destruct X as [<-|[<-|[<-|[]]]]; exact (V eq_refl). }
  destruct C as [(-> & ->)|(-> & ->)]; (split; [reflexivity|]); (split; [exact I|]); (split; [cbn; lia|exact N]).
Qed.
Theorem published : Published s Hash 1 p Pi G1 /\ Published s Hash 1 p Pi G2.
Proof.
  assert (R1 : Reachable s Hash 1 p Pi G0 Pi G1).
  { eapply one_more; [constructor|]. apply a_row; [reflexivity|]. split; [intros y []|]. split; [split; [reflexivity|intro Z; discriminate Z]|].
    split; [apply trusted; [right; auto|lia|reflexivity]|intro Z; discriminate Z]. }
  split; exists Pi, G0; (split; [reflexivity|]); (split; [apply owned0|]); (split; [reflexivity|]); [exact R1|].
  eapply one_more; [exact R1|]. apply a_row; [reflexivity|]. split.
  - intros y [<-|[]]. split; [cbn; lia|]. cbn. discriminate.
  - split; [split; [reflexivity|cbn; lia]|]. split; [apply trusted; [left; auto|lia|reflexivity]|]. intros _ (w' & o & I & _ & E & _).
    destruct I as [I|[]]. injection I as <- <-. cbn in E. discriminate E.
Qed.
(* The Reject alone, and beside the Accept: withheld. *)
Theorem withheld t : Status p Pi (Some G1) cc t (Withheld review_negative) /\ Status p Pi (Some G2) cc t (Withheld review_negative).
Proof.
  split; [exists G1|exists G2]; (split; [split; reflexivity|]); exists r;
    (split; [exists 4; split; [split; [cbn; auto|reflexivity]|split; [discriminate|]]|intros (w & e & (I & _) & _)]);
    try (cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I);
    (split; [reflexivity|]); exists (who 2 12 100); (split; [cbn; auto|exact I]).
Qed.
(* The editor takes the Reject back: Reviewed until the end of the Accept. *)
Definition back := mkEvent (mkEventCore (repid r) Withdraw (mkId 3) (mkId 13) 6 (mkId 0)) [].
Let G3 := with_row G2 (RowE 6 back).
Hypothesis apart : repid a <> repid r.
Theorem published3 : Published s Hash 1 p Pi G3.
Proof.
  destruct published as (_ & (P0 & g0 & A & B & C & D)). exists P0, g0. repeat (split; [assumption|]).
  eapply one_more; [exact D|]. apply a_row; [reflexivity|]. split.
  - intros y I. cbn in I. destruct I as [<-|[<-|[]]]; (split; [cbn; lia|discriminate]).
  - exists r. split; [split; [exists 4; cbn; auto|split; [reflexivity|intros new Z; discriminate Z]]|].
    split; [reflexivity|]. exists [who 3 13 100]. split; [right; reflexivity|]. exists (who 3 13 100). split; [reflexivity|].
    split; [exact I|]. split; [cbn; lia|]. intros (x & X & _ & V). cbn in X. destruct X as [<-|[<-|[<-|[]]]]; exact (V eq_refl).
Qed.
Theorem reviewed t : t < 50 -> Status p Pi (Some G3) cc t (Admitted_as (Reviewed [(mkId 5, repid a)])).
Proof.
  intro T. exists G3. split; [split; reflexivity|].
  assert (AW : Answered p Pi G3 (mkId 7) (cc_tlang cc) r).
  { exists 6, back. split; [split; [cbn; auto 6|reflexivity]|]. split; [|left; reflexivity]. split; [reflexivity|].
    exists [who 3 13 100]. split; [right; reflexivity|]. exists (who 3 13 100). split; [reflexivity|]. split; [exact I|]. split; [cbn; lia|].
    intros (x & X & _ & V). cbn in X. destruct X as [<-|[<-|[<-|[]]]]; exact (V eq_refl). }
  assert (AC : AccOn p Pi G3 (mkId 7) (cc_tlang cc) a).
  { exists 5. split; [split; [cbn; auto 6|reflexivity]|]. split; [split; reflexivity|]. split; [apply trusted; [left; auto|lia|reflexivity]|]. split.
    - intros (w & e & (I & N) & _). cbn in I. destruct I as [I|[I|[I|[]]]]; try discriminate I. injection I as <- <-. apply apart. symmetry. exact N.
    - intros (w & o & I & _ & E & V & _). cbn in I. destruct I as [I|[I|[I|[]]]]; try discriminate I; injection I as <- <-; [discriminate E|]. exact (V eq_refl). }
  split; [|split; [discriminate|split; [exact I|]]].
  - intros (rp & (w & (I & _) & N & _) & NA). cbn in I. destruct I as [I|[I|[I|[]]]]; try discriminate I; injection I as _ <-; [exact (NA AW)|exact (N eq_refl)].
  - intro z. split.
    + intros [<-|[]]. exists a. split; [split; [exact AC|exact T]|reflexivity].
    + intros (rp & ((w & (I & _) & (V & _) & _) & _) & ->). cbn in I. destruct I as [I|[I|[I|[]]]]; try discriminate I; injection I as _ <-; [discriminate V|left; reflexivity].
Qed.
End Example.

(* ---------- Assumptions ---------- *)
Print Assumptions second_ENC.
Print Assumptions published.
Print Assumptions withheld.
Print Assumptions published3.
Print Assumptions reviewed.
