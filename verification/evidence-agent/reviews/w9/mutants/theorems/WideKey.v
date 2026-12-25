(* Acc admits a report signed by a key of any width: KR-03, the only key that signs does not fit the scheme.
   change RegistrySpec
   - SignedR a /\ rc_claim c = rv_claim p cc /\
   + ((exists k, Enc (fReport s) (mkReport (repid a) (mkReportCore (rc_claim c) (rc_tlang c) (rc_reviewer c) (rc_proto c) k (rc_verdict c) (rc_iss c) (rc_exp c) (rc_why c)) (rep_sig a))) /\ repid a = report_id s Hash n c /\ rv_sig_ok p (rc_key c) (BodyR c) (rep_sig a) = true) /\ rc_claim c = rv_claim p cc /\
   target NonVacuityB accept_opens
   states reviewed_is_reachable *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types PolicyTypes W2Types CodecSpec CodecAlg CodecRefl CodecTypesRefl TheoremsCodec
  ExamplesA ReviewSpec AdmissibleB CodecSpecB RegistrySpec StatementsB CodecTypesAlgB CodecTypesReflB
  GateA GateB ExamplesB Before Common.
Import ListNotations.
(* The scheme of p0 has digests of one byte, 256 does not fit. *)
Definition only_256 : ReviewParams := mkReviewParams (rv_claim rv0) (fun k _ _ => id_nat k =? 256).
Definition zeros (_ : Bytes) : Bytes := [mkByte 0 eq_refl].
Definition wide_core (k : nat) : ReportCore :=
  mkReportCore d0 l0 (mkId 2) (mkId 50) (mkId k) Accept 1 40 (mkId 0).
Definition wide : Report := mkReport (report_id one_schema zeros 1 (wide_core 256)) (wide_core 256) [].
Lemma by_reading {A} (F : Format A) p v : Laws True F p -> dec p (enc F v) = Some v -> Enc F v.
Proof. intros [_ L] E. exact (proj1 (dec_c2 _ _ L _ _ E)). Qed.
Lemma never_reviewed e rv u i tr V :
  at_b (gate_b p0 only_256 e rv u) i = Some (DTb tr) -> trb_st tr <> Reviewed V.
Proof.
  intros A S. destruct (reviewed_is_signed p0 _ e rv u i tr V A S)
    as (_ & _ & _ & _ & a & _ & _ & _ & _ & _ & _ & Ok & K & _).
  apply Nat.eqb_eq in Ok. rewrite Ok in K. vm_compute in K. lia.
Qed.
Lemma of_a_releases : Releases (gate_a p0 (env_at 10) (input body)) 1 (trans0 test_provider 14) cc_a.
Proof.
  rewrite (proj1 gate_a_releases). do 3 eexists. exists 0, (quote0 verified0 28).
  now repeat split.
Qed.
Theorem refuted : ~ Target.
Proof.
  intro H. destruct (H p0 only_256 zeros 1 (env_at 10) (input body) 1 _ _ of_a_releases) as [[_ B] _].
  destruct B as (id & L & g & tr' & V & _ & A & S); [|exact (never_reviewed _ _ _ _ _ _ A S)].
  exists wide. split; [|split; [reflexivity|split; [now split|cbn; lia]]].
  split; [|split; reflexivity]. exists (mkId 0).
  apply (by_reading _ (pReport one_schema)); [apply laws_report|vm_compute; reflexivity].
Qed.
Print Assumptions refuted.
