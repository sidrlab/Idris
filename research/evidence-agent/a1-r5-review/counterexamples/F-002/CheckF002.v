(* F-002. Pointwise tests of the conclusions of T4 and optional T4c. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg ManifestRefl
  PolicyAlg GateA AdmissibleA AdmissibleAUnique GateASound ExamplesA ViewSpec.
Import ListNotations.

(* Admissible_a already aligns every output position with the skeleton. *)
Definition Positive (p : GateParams) (e : Env) (u : RawUnit) (out : Unit) :=
  forall sk, gp_dec_sk p (sb u) = Some sk ->
    AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk ->
    exists h items, out = UnitOk h items /\
      forall i item s, nth_error items i = Some item ->
        nth_error (sk_items sk) i = Some s ->
        (forall q, AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q ->
                   item_dec item = DQ q) /\
        (forall tr, AdmT_a p e (pay u) items i s tr -> item_dec item = DT tr).

Definition raw := mkRawUnit [] [].
Definition hdr := mkHeader (mkId 7) (mkId 5) (mkId 2) ctx 10.
Definition broken := snapshot [left_anchor; left_anchor].
Definition duplicate := new_policy [cite; cite].
Definition ge := env broken duplicate [] [].

Example G2_G3 :
  wf_K one_schema all_boundaries broken = false /\
  wf_policy one_schema duplicate = false /\
  gate_a p0 ge raw = UnitW invalid_snapshot /\
  view (UnitW invalid_snapshot) <> view (UnitW invalid_policy).
Proof. vm_compute. repeat split; discriminate. Qed.

Example unit_codes : forall w,
  Admissible_a p0 ge raw (UnitW w) /\ Positive p0 ge raw (UnitW w).
Proof.
  intro w. split.
  - intros h items E. discriminate.
  - intros sk _ [K _]. apply L3_5 in K.
    change (wf_K one_schema all_boundaries broken = true) in K.
    rewrite (proj1 G2_G3) in K. discriminate.
Qed.

Definition empty_span := SQ qid (eid entry) 0 0 None.
Definition qs := mkSk (mkId 7) [empty_span].
Definition qp := params all_boundaries qs provider_parse.
Definition qe := env manifest (new_policy []) [] [].
Definition qout w := UnitOk hdr [mkItem qid KQ (DW w)].

Example QS2_QS5 :
  eval (new_policy []) (citation_req ctx test_rev 10) = Unknown /\
  gate_a qp qe raw = qout bad_span /\
  view (qout bad_span) <> view (qout permission_unknown).
Proof. vm_compute. repeat split; discriminate. Qed.

Example quote_codes : forall w,
  Admissible_a qp qe raw (qout w) /\ Positive qp qe raw (qout w).
Proof.
  intro w. split.
  - intros h items E. injection E as <- <-. exists qs.
    split; [reflexivity|]. split; [apply preflight_sound; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    intros [|i] item s HI HS; [|destruct i; discriminate].
    injection HI as <-. injection HS as <-. repeat split; intros; discriminate.
  - intros sk D _. change (Some qs = Some sk) in D. injection D as <-.
    eexists; eexists; split; [reflexivity|].
    intros [|i] item s HI HS; [|destruct i; discriminate].
    injection HS as <-. split.
    + intros q [src [_ [[L _] _]]]. inversion L.
    + intros tr H. contradiction.
Qed.

Definition te := env manifest current [] [].
Definition tout w x := UnitOk hdr
  [mkItem qid KQ ok_quote; mkItem tid (KT qid) (DW w); mkItem xid (KX 99) (DW x)].
Definition denied w := tout w unsupported_type.

Example TS2 :
  gate_a p0 te raw = denied W2Types.missing_payload /\
  view (denied W2Types.missing_payload) <> view (denied malformed_payload).
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

Example translation_codes : forall w,
  Admissible_a p0 te raw (denied w) /\ Positive p0 te raw (denied w).
Proof.
  assert (Q : AdmQ p0 manifest current ctx 10 (quote_item page_request)
                   (quote0 verified0 28)).
  { eapply admitQ_sound.
    - exact (proj1 (proj1 (preflight_sound p0 manifest current ctx 10 skeleton eq_refl))).
    - reflexivity. }
  intro w. split.
  - intros h items E. injection E as <- <-. exists skeleton.
    split; [reflexivity|]. split; [apply preflight_sound; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    intros [|[|[|i]]] item s HI HS; [..|destruct i; discriminate];
      injection HI as <-; injection HS as <-.
    + split; [intros q H; injection H as <-; exact Q|].
      split; intros; discriminate.
    + repeat split; intros; discriminate.
    + repeat split; intros; try discriminate; reflexivity.
  - intros sk D _. change (Some skeleton = Some sk) in D. injection D as <-.
    eexists; eexists; split; [reflexivity|].
    intros [|[|[|i]]] item s HI HS; [..|destruct i; discriminate];
      injection HI as <-; injection HS as <-.
    + split.
      * intros q H. rewrite (L11_2_Q _ _ _ _ _ _ _ _ H Q). reflexivity.
      * intros tr H. contradiction.
    + split; [intros q H; contradiction|].
      intros tr (j & q & b & tp & r & src & vT & vD & _ & [N _] & _).
      discriminate N.
    + split; intros x H; contradiction.
Qed.

Example sx_fixed : forall w x, Admissible_a p0 te raw (tout w x) -> x = unsupported_type.
Proof.
  intros w x A.
  destruct (A hdr _ eq_refl) as (sk & D & _ & _ & _ & AT).
  change (Some skeleton = Some sk) in D. injection D as <-.
  specialize (AT 2 (mkItem xid (KX 99) (DW x)) unknown_item eq_refl eq_refl).
  pose proof (proj2 (proj2 AT) xid 99 [byte1] eq_refl) as X.
  injection X as E. exact E.
Qed.

Print Assumptions G2_G3.
Print Assumptions unit_codes.
Print Assumptions QS2_QS5.
Print Assumptions quote_codes.
Print Assumptions TS2.
Print Assumptions translation_codes.
Print Assumptions sx_fixed.
