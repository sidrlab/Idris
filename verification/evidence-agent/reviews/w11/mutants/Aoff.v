(* aoff greater by 2^64 in the copy GateShift of GateA: W7(i) with the decoders of
   the codec. All premises of §15 hold, the output is not in Enc. *)
From Stdlib Require Import List Arith Lia.
From Idris Require Import Types W2Types TextSpec CodecSpec NonVacuitySpec NonVacuityA
  TheoremsEnc ExamplesW11 ExamplesEnc.
From Idris Require GateShift.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque Nat.pow.
Lemma run : forall n, exists h q r, GateShift.gate_a n (codec_p 0) (env_w 1) (unit_w sk1) =
  UnitOk h (mkItem (mkId 1) KQ (DQ q) :: r) /\ q_aoff q = n + 0.
Proof. intro n. do 3 eexists. split; [vm_compute; reflexivity|reflexivity]. Qed.
Theorem premises : Premises (codec_p 0) (env_w 1) (unit_w sk1).
Proof. split; [apply codec_params; lia|apply env_inputs; inside]. Qed.
Theorem refuted : ~ (forall p e u, R_ENC p e u (GateShift.gate_a (2 ^ 64) p e u)).
Proof.
  intro H. specialize (H (codec_p 0) (env_w 1) (unit_w sk1)). rewrite premises_enc in H.
  specialize (H premises). destruct (run (2 ^ 64)) as (h & q & r & E & A). rewrite E in H.
  destruct H as (_ & _ & F). apply Forall_inv in F as (_ & _ & K).
  destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & K & _). change (bounded (q_aoff q)) in K.
  rewrite A in K. unfold bounded, bounded_width in K. lia.
Qed.
Print Assumptions refuted.
