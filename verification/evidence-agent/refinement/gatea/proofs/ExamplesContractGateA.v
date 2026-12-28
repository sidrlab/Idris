(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: on every example of the contract the translation answers what GateA.gate_a answers. In a
   module of its own, because `rocq check` has no virtual machine: the model computes in unary
   numbers, and there each example takes it many seconds. The kernel of `rocq c` checks the
   equation with the virtual machine; reviews/w15/reproduce.sh leaves only this module out of
   `rocq check`. *)
From Stdlib Require Import List.
From Idris Require Import W2Types.
Require Import Primitives.
Import Primitives.
Require Import ExamplesGateA.

(* About a second for a manifest: vm_cast_no_check leaves the computation to Qed, where it is
   done once. *)
Example the_answers_are_those_of_the_gate : answers = map (fun i => Ok (gate i)) inputs.
Proof. vm_cast_no_check (@eq_refl (list (result Unit)) answers). Qed.
