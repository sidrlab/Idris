(* SPDX-License-Identifier: MPL-2.0 *)
(* The examples of docs/specs/evidence-core-examples.md, pep_answer: eval and
   lease of the accepted model, PolicyAlg. Synthetic data. No theorem is stated
   here. Run by generate.sh. *)
From Stdlib Require Import List Arith Bool String DecimalString.
From Idris Require Import Types PolicyTypes W2Types PolicyAlg.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(* Fresh in [10, 110). Revision 11 has a Deny, 12 is revoked, 13 is revoked
   after the end of Fresh, the ground of the rule of 14 is revoked, 15 has no
   rule. The rule of index is in force in [60, 100). *)
Definition pi : Policy := mkPolicy (mkId 1) 10 100
  [ mkRule (mkId 1) AllowRule Any (OneOf [mkId 10; mkId 11; mkId 12; mkId 13]) Any Any
      storage Any (mkId 1) 0 1000;
    mkRule (mkId 2) DenyRule Any (OneOf [mkId 11]) Any Any storage Any (mkId 1) 0 1000;
    mkRule (mkId 3) AllowRule Any (OneOf [mkId 14]) Any Any storage Any (mkId 2) 0 1000;
    mkRule (mkId 4) AllowRule Any (OneOf [mkId 10]) Any Any index Any (mkId 1) 60 100 ]
  [(mkId 2, 40)] [(mkId 12, 45); (mkId 13, 130)] [] [] [].

Definition num (n : nat) : string := NilEmpty.string_of_uint (Nat.to_uint n).
Definition outcome (d : PolicyDecision) : string :=
  match d with
  | Allow => "allow" | Deny RuleDenied => "deny_rule" | Deny Revoked => "deny_revoked"
  | Unknown => "unknown"
  end.
Definition case (t : nat) (op : Op) (name : string) (obj : nat) : string :=
  let q := mkReq (mkId 1) (mkId obj) op (mkId 0) (mkId 0) None t in
  "t=" ++ num t ++ " op=" ++ name ++ " obj=" ++ num obj ++ " : " ++ outcome (eval pi q) ++
  " lease=" ++ num (lease pi q) ++ (if fresh pi t then " fresh" else " not_fresh").

Definition cases : list string :=
  [ case 50 storage "storage" 10;
    case 50 storage "storage" 11;
    case 50 storage "storage" 12;
    case 50 storage "storage" 14;
    case 50 storage "storage" 15;
    case 30 storage "storage" 14;
    case 40 storage "storage" 12;
    case 50 index "index" 10;
    case 60 index "index" 10;
    case 5 storage "storage" 10;
    case 109 storage "storage" 13;
    case 110 storage "storage" 13;
    case 129 storage "storage" 13;
    case 130 storage "storage" 13 ].

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in concat (String (Ascii.ascii_of_nat 10) "")
  ((if wf_policy (mkScheme 32) pi then "WF accepts" else "unexpected") :: cases).
