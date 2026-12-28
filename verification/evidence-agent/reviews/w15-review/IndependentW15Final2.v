(* SPDX-License-Identifier: MPL-2.0 *)
(* Independent review of W15, mode "final", part 2: the examples of the contract without the
   virtual machine. ExamplesContractGateA.v computes the model on all 38 inputs, so the scenario
   does not give it to `rocq check`. Here the same equation is a corollary of U1: only the
   premises are computed, on the values of Rust, and the model is never run. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From Idris Require Import Types PolicyTypes W2Types.
From Idris Require TextSpec ManifestAlg GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr ReprAdmitQ GoalsAdmitQ ReprGateA GoalsGateA UnitProofs.
Require ExamplesAdmitQ admit_q_examples.
Require Import ExamplesGateA.

(* The premise texts_fit of U1 for the manifest built from an input, decided. *)
Definition short (x : Text) : bool := ManifestAlg.num_b (TextSpec.utf8len x).
Definition texts_short (i : input) : bool :=
  match built i with
  | Ok (m, _, _, _, _) =>
      forallb (fun e => short (txt e) && (short (cl e) && short (cr e))) (entries (absM m)) &&
      forallb (fun a => short (label a)) (anchors (absM m))
  | Fail_ _ => false
  end.

(* U1 on an input whose values of Rust have the image that was asked for. *)
Lemma the_answer_by_U1 i : image i = Ok (asked i) -> texts_short i = true ->
  translated i = Ok (gate i).
Proof.
  destruct i as [[[[[name g] m0] pi0] t0] sk0].
  unfold image, texts_short, translated, asked, gate.
  destruct (built _) as [[[[[m pi] c] t] sk]|]; [|discriminate].
  cbn [bind]. generalize (admit_q_examples.c None) as c0. intros c0 E Short.
  injection E as M Pi C T Sk.
  destruct (U1_holds _ ExamplesAdmitQ.model_graphemes g (params g sk0) 4%u64 kid m pi c t sk)
    as (r & Model & R).
  { split; [apply ExamplesAdmitQ.model_graphemes_agree|]. split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|]. split; [|reflexivity].
    apply texts_fit_computed. exact Short. }
  unfold ask. rewrite R by apply le_n. cbn [bind]. f_equal.
  rewrite (Model [] [] (mkRawUnit [] [])) by (symmetry; exact Sk).
  unfold env. rewrite M, Pi, C, T. reflexivity.
Qed.

Example the_texts_of_the_contract_are_short : forallb texts_short inputs = true.
Proof. vm_compute. reflexivity. Qed.

(* The statement of ExamplesContractGateA.v, word for word. *)
Theorem the_answers_are_those_of_the_gate_by_U1 : answers = map (fun i => Ok (gate i)) inputs.
Proof.
  apply map_ext_in. intros i I. apply the_answer_by_U1.
  - revert i I. apply map_ext_in_iff. exact the_values_built_are_those_of_the_contract.
  - revert i I. apply forallb_forall. exact the_texts_of_the_contract_are_short.
Qed.

Print Assumptions the_answers_are_those_of_the_gate_by_U1.
