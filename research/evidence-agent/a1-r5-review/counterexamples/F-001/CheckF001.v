(* F-001. Synthetic W7 inputs. Only the proposed output changes. *)
From Stdlib Require Import List Lia.
From Idris Require Import Types PolicyTypes W2Types PolicyRefl GateA
  AdmissibleA GateASound HiQSpec ViewSpec NonVacuitySpec NonVacuityA ExamplesW7.
Import ListNotations.

Definition pair_input := unit_T b1 b0.
Definition pair_items dq dt :=
  [mkItem (mkId 1) KQ dq; mkItem (mkId 2) (KT (mkId 1)) dt].
Definition st := ST (mkId 2) (mkId 1).

Example pair_ready :
  gp_dec_sk P0 (sb pair_input) = Some sk1 /\
  AdmUnit P0 M1 Pi_w c_w t_w sk1.
Proof. split; [reflexivity|apply preflight_sound; vm_compute; reflexivity]. Qed.

(* AT1 reads position 0 only. Use the same eight witnesses even at DW. *)
Example translation_witness : forall d,
  AdmT_a P0 (env_i b0) (pay pair_input) (pair_items (DQ q_i) d) 1 st trans_w.
Proof.
  intro d. exists 0, q_i, b0, tp0, (r_w b0), e1, 100, 100.
  split; [split; [constructor|reflexivity]|].
  split; [split; [reflexivity|split; [left|]; reflexivity]|].
  split; [split; [reflexivity|split; [left|]; reflexivity]|].
  pose proof (proj1 (proj1 (proj2 pair_ready))) as unique_ids.
  assert (finish : finishT P0 (env_i b0) (mkId 2) (mkId 1) q_i tp0 (r_w b0)
                   = DT trans_w) by (vm_compute; reflexivity).
  destruct (finishT_sound P0 (env_i b0) _ _ _ _ _ _ unique_ids finish)
    as (src & vt & vd & bind & parsed & segments & rights & _).
  destruct (proj1 (proj2 segments)) as [E|[]]. subst src.
  destruct rights as (pt & _ & pd & _).
  split; [exact bind|]. split; [exact parsed|]. split; [exact segments|].
  split; [|reflexivity].
  split; [exact pt|]. split; [apply L5_3; vm_compute; reflexivity|].
  split; [exact pd|apply L5_3; vm_compute; reflexivity].
Qed.

(* Control: AT1 fails if only the basis disappears and the DT is kept. *)
Example lost_basis : forall why,
  ~ Admissible_a P0 (env_i b0) pair_input
      (UnitOk hdr_w (pair_items (DW why) (DT trans_w))).
Proof.
  intros why A.
  destruct (A _ _ eq_refl) as (sk & dec & _ & _ & _ & checks).
  change (Some sk1 = Some sk) in dec. injection dec as <-.
  destruct (checks 1 (mkItem (mkId 2) (KT (mkId 1)) (DT trans_w))
                   st eq_refl eq_refl) as (_ & T & _).
  destruct (T trans_w eq_refl) as (j & q & b & tp & r & src & vt & vd & [earlier J] & _).
  assert (j = 0) by lia. subst j. discriminate J.
Qed.

Definition single_input := unit_Q b3.
Definition sq := SQ (mkId 1) (mkId 3) 0 1 None.
Definition single_out d := UnitOk hdr_w [mkItem (mkId 1) KQ d].

Example quote_witness :
  gp_dec_sk P0 (sb single_input) = Some sk3 /\
  AdmUnit P0 M3 Pi_w c_w t_w sk3 /\
  AdmQ P0 M3 Pi_w c_w t_w sq q_iii.
Proof.
  destruct (T4 P0 env_iii single_input _ _ witness_iii_P0) as (sk & dec & ready & _ & _ & checks).
  change (Some sk3 = Some sk) in dec. injection dec as <-.
  split; [reflexivity|]. split; [exact ready|].
  exact (proj1 (checks 0 (mkItem (mkId 1) KQ (DQ q_iii)) sq eq_refl eq_refl)
               q_iii eq_refl).
Qed.

Example quote_omitted : forall why,
  Admissible_a P0 env_iii single_input (single_out (DW why)) /\
  hiQ (single_out (DW why)) <> hiQ (gate_a P0 env_iii single_input) /\
  view (single_out (DW why)) <> view (gate_a P0 env_iii single_input).
Proof.
  intro why. unfold single_input. rewrite witness_iii_P0.
  split; [|split; discriminate].
  intros h items E. injection E as <- <-. exists sk3.
  split; [reflexivity|]. split; [exact (proj1 (proj2 quote_witness))|].
  split; [reflexivity|]. split; [reflexivity|].
  intros [|i] it s I S.
  - injection I as <-. injection S as <-.
    split; [intros q F; discriminate|].
    split; [intros tr F; discriminate|intros id tag bytes F; discriminate].
  - destruct i; discriminate I.
Qed.

Example unit_omitted : forall why,
  Admissible_a P0 (env_i b0) pair_input (UnitW why) /\
  hiQ (UnitW why) <> hiQ (gate_a P0 (env_i b0) pair_input) /\
  view (UnitW why) <> view (gate_a P0 (env_i b0) pair_input).
Proof.
  intro why. unfold pair_input. rewrite witness_i_P0.
  split; [intros h items E; discriminate|split; discriminate].
Qed.

Print Assumptions pair_ready.
Print Assumptions translation_witness.
Print Assumptions lost_basis.
Print Assumptions quote_witness.
Print Assumptions quote_omitted.
Print Assumptions unit_omitted.
