(* SPDX-License-Identifier: MPL-2.0 *)
(* The translated gate_a computed on cases of crates/evidence-core/tests/gate_a; the expected
   values are those of the tests. *)
Require Import Primitives. Import Primitives.
From Stdlib Require Import List ZArith. Import ListNotations.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

Notation "'U' n" := (eval_result_refl (mk_scalar U64 n) eq_refl) (at level 9, n at level 9).
Definition zero : u8 := exist _ 0 eq_refl.
Definition byte (n : Z) : u8 := match mk_scalar U8 n with Ok x => x | Fail_ _ => zero end.
Definition bytes (n : Z) : list u8 := repeat zero 30 ++ [byte (n / 256); byte (n mod 256)].
Lemma bytes_len n : (Z.of_nat (length (bytes n)) =? to_Z (32 %usize)) = true. Proof. reflexivity. Qed.
Definition D (n : Z) : idris_core_Digest_t := exist _ (bytes n) (bytes_len n).
Notation "'V' l" := (exist _ l eq_refl) (at level 9, l at level 9).
Definition ch (n : Z) (H : char_in_S n = true) : char := exist _ n H.
Notation "'C' n" := (ch n eq_refl) (at level 9, n at level 9).


(* An entry of revision 10 without a left context. *)
Definition entry (id : Z) (base : u64) (rlen : option u64) (txt cr : alloc_vec_Vec char) (att : alloc_vec_Vec u64) : manifest_Entry_t := {|
  manifest_Entry_id := D id; manifest_Entry_rev := D 10; manifest_Entry_rlen := rlen; manifest_Entry_obj := D 20;
  manifest_Entry_base := base; manifest_Entry_txt := txt; manifest_Entry_cl := V [];
  manifest_Entry_cr := cr; manifest_Entry_att := att; manifest_Entry_orig := D 30 |}.
Definition abcd : alloc_vec_Vec char := V [C 65; C 66; C 67; C 68].
Definition one := entry 1 (U 100) None abcd (V []) (V []).
Definition anchor (n : Z) (off len : u64) : manifest_Anchor_t := {|
  manifest_Anchor_aid := D n; manifest_Anchor_rev := D 10; manifest_Anchor_off := off; manifest_Anchor_len := len;
  manifest_Anchor_fac := D 40; manifest_Anchor_page := U 7; manifest_Anchor_label := V [];
  manifest_Anchor_st := Manifest_AnchorStatus_Verified;
  manifest_Anchor_basis := {| manifest_AnchorBasis_method := U 1; manifest_AnchorBasis_reviewer := None; manifest_AnchorBasis_prov := D 30 |} |}.
Definition M (l : alloc_vec_Vec manifest_Entry_t) (a : alloc_vec_Vec manifest_Anchor_t) : manifest_Manifest_t :=
  {| manifest_Manifest_schema := U 1; manifest_Manifest_entries := l; manifest_Manifest_anchors := a |}.
Definition allow (n from until : u64) : policy_Rule_t := {|
  policy_Rule_rid := n; policy_Rule_eff := Policy_Effect_Allow; policy_Rule_subj := Policy_Pat_Any; policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_Any; policy_Rule_pur := Policy_Pat_Any; policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any; policy_Rule_basis := U 1; policy_Rule_from := from; policy_Rule_until := until |}.
Definition policy (iss delta : u64) (l : alloc_vec_Vec policy_Rule_t) : policy_Policy_t := {|
  policy_Policy_pid := D 3; policy_Policy_iss := iss; policy_Policy_delta := delta; policy_Policy_rules := l;
  policy_Policy_rvb := V []; policy_Policy_rvo := V []; policy_Policy_rve := V []; policy_Policy_rva := V []; policy_Policy_auth := V [] |}.
Definition P := policy (U 0) (U 1000) (V [allow (U 1) (U 0) (U 900)]).
Definition ctx : admit_RequestContext_t := {| admit_RequestContext_subj := U 4; admit_RequestContext_ter := U 5; admit_RequestContext_pur := U 6; admit_RequestContext_loc := U 7; admit_RequestContext_sel := None |}.
Definition quote (pid : u64) (ev : Z) := Gate_SkeletonItem_Quote {| admit_QuoteItem_pid := pid; admit_QuoteItem_ev := D ev;
  admit_QuoteItem_off := U 0; admit_QuoteItem_len := U 4; admit_QuoteItem_preq := None |}.
Definition unknown (pid : u64) := Gate_SkeletonItem_Unknown pid (U 9) (V []).
(* The boundaries are answered by the length of the window and the place in it. *)
Definition oracle : boundary_Graphemes_t (Z -> Z -> option bool) :=
  {| boundary_Graphemes_t_boundary := fun f w _ _ j => Ok (f (to_Z (slice_len w)) (to_Z j)) |}.
Definition yes (_ _ : Z) := Some true.

Definition item (i : gate_ReleaseItem_t) :=
  match i with
  | Gate_ReleaseItem_Quote pid (Core_result_Result_Ok q) =>
      (to_Z pid, inl (map char_to_Z (alloc_vec_Vec_to_list q.(admit_QuoteOut_txt)), to_Z q.(admit_QuoteOut_aoff), to_Z q.(admit_QuoteOut_vu)))
  | Gate_ReleaseItem_Quote pid (Core_result_Result_Err w) => (to_Z pid, inr (inl w))
  | Gate_ReleaseItem_Unknown pid tag => (to_Z pid, inr (inr (to_Z tag)))
  end.
Definition run (g : Z -> Z -> option bool) (n_max : u64) (m : manifest_Manifest_t) (p : policy_Policy_t) (t : u64)
  (l : option (alloc_vec_Vec gate_SkeletonItem_t)) :=
  match gate_gate_a oracle 60 g n_max (D 2) m p ctx t
    (option_map (fun l => {| gate_Skeleton_uid := U 9; gate_Skeleton_items := l |}) l) with
  | Fail_ e => inl (inl e)
  | Ok (Gate_ReleaseUnit_Withheld w) => inl (inr w)
  | Ok (Gate_ReleaseUnit_Released h l) =>
      inr (to_Z h.(gate_UnitHeader_uid), to_Z h.(gate_UnitHeader_at), map item (alloc_vec_Vec_to_list l))
  end.
(* The answer of G2 alone: no items, the policy P. *)
Definition snapshot (g : Z -> Z -> option bool) (l : alloc_vec_Vec manifest_Entry_t) (a : alloc_vec_Vec manifest_Anchor_t) :=
  match run g (U 0) (M l a) P (U 50) (Some (V [])) with
  | inr _ => Some true
  | inl (inr Gate_UnitRefusal_InvalidSnapshot) => Some false
  | _ => None
  end.
Definition only : option (alloc_vec_Vec gate_SkeletonItem_t) := Some (V [quote (U 8) 1]).

Example released : run yes (U 3) (M (V [one]) (V [])) P (U 50) (Some (V [quote (U 8) 1; unknown (U 2); quote (U 5) 9])) =
  inr (9, 50, [(8, inl ([65; 66; 67; 68], 100, 900)); (2, inr (inr 9)); (5, inr (inl Admit_QuoteRefusal_MissingEntry))]).
Proof. vm_compute. reflexivity. Qed.
Example g1 : run yes (U 3) (M (V [one; one]) (V [])) P (U 50) None = inl (inr Gate_UnitRefusal_MalformedUnit). Proof. vm_compute. reflexivity. Qed.
Example g3 : run yes (U 3) (M (V [one]) (V [])) (policy (U 0) (U 100) (V [allow (U 1) (U 0) (U 90); allow (U 1) (U 0) (U 80)])) (U 100) only =
  inl (inr Gate_UnitRefusal_InvalidPolicy). Proof. vm_compute. reflexivity. Qed.
Example g3_end : run yes (U 3) (M (V [one]) (V [])) (policy (U 1) (U 18446744073709551615) (V [])) (U 50) only =
  inl (inr Gate_UnitRefusal_InvalidPolicy). Proof. vm_compute. reflexivity. Qed.
Example g4 : run yes (U 0) (M (V [one]) (V [])) P (U 1000) only = inl (inr Gate_UnitRefusal_StalePolicy). Proof. vm_compute. reflexivity. Qed.
Example g6_long : run yes (U 1) (M (V [one]) (V [])) P (U 50) (Some (V [unknown (U 1); unknown (U 2)])) =
  inl (inr Gate_UnitRefusal_InvalidUnit). Proof. vm_compute. reflexivity. Qed.
Example g6_twice : run yes (U 3) (M (V [one]) (V [])) P (U 50) (Some (V [unknown (U 1); quote (U 2) 1; unknown (U 1)])) =
  inl (inr Gate_UnitRefusal_InvalidUnit). Proof. vm_compute. reflexivity. Qed.

Definition none (_ _ : Z) : option bool := None.
Example k1 : snapshot yes (V [one; one]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
Example k3_last : snapshot yes (V [entry 1 (U 18446744073709551610) (Some (U 18446744073709551615)) abcd (V [C 69]) (V [U 18446744073709551614])]) (V []) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example k3_beyond : snapshot yes (V [entry 1 (U 18446744073709551611) None abcd (V [C 69]) (V [])]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
(* Two windows that end at 2^64 - 1: the loop over the shared positions ends there. *)
Definition tail (x : char) := entry 2 (U 18446744073709551614) None (V [x]) (V []) (V []).
Definition top := entry 1 (U 18446744073709551611) None abcd (V []) (V []).
Example k4_last : snapshot yes (V [top; tail (C 68)]) (V []) = Some true. Proof. vm_compute. reflexivity. Qed.
Example k4_scalar : snapshot yes (V [top; tail (C 69)]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
Example k7c_end : snapshot (fun n j => Some (negb ((n =? 1) && (j =? 1)))) (V [top; tail (C 68)]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
Example k5_length : snapshot none (V [one; entry 2 (U 100) (Some (U 104)) abcd (V []) (V [])]) (V [anchor 1 (U 100) (U 5)]) = Some false. Proof. vm_compute. reflexivity. Qed.
Example k5_holds : snapshot none (V [one; entry 2 (U 100) (Some (U 104)) abcd (V []) (V [])]) (V [anchor 1 (U 100) (U 4)]) = Some true. Proof. vm_compute. reflexivity. Qed.
Example k7a : snapshot none (V [entry 1 (U 100) None abcd (V [C 69]) (V [U 105])]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
Example k7b : snapshot (fun n j => if (n =? 1) && (j =? 0) then Some false else None)
  (V [entry 1 (U 100) None abcd (V []) (V [U 102]); entry 2 (U 102) None (V [C 67]) (V []) (V [])]) (V []) = Some false. Proof. vm_compute. reflexivity. Qed.
Print Assumptions gate_gate_a.
