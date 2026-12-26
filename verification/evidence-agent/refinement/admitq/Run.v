(* SPDX-License-Identifier: MPL-2.0 *)
(* The translated admit_q computed on cases of crates/evidence-core/tests/admit_q; the expected values are those of the tests. *)
Require Import Primitives. Import Primitives.
From Stdlib Require Import List ZArith. Import ListNotations.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_FunsExternal IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Funs.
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

Definition entry (base : u64) : manifest_Entry_t := {|
  manifest_Entry_id := D 1; manifest_Entry_rev := D 10; manifest_Entry_rlen := None; manifest_Entry_obj := D 20;
  manifest_Entry_base := base; manifest_Entry_txt := V [C 65; C 66; C 67; C 68];
  manifest_Entry_cl := V [C 60]; manifest_Entry_cr := V [C 62]; manifest_Entry_att := V []; manifest_Entry_orig := D 30 |}.
Definition anchor (n : Z) (off len page : u64) : manifest_Anchor_t := {|
  manifest_Anchor_aid := D n; manifest_Anchor_rev := D 10; manifest_Anchor_off := off; manifest_Anchor_len := len;
  manifest_Anchor_fac := D 40; manifest_Anchor_page := page; manifest_Anchor_label := V [];
  manifest_Anchor_st := Manifest_AnchorStatus_Verified;
  manifest_Anchor_basis := {| manifest_AnchorBasis_method := U 1; manifest_AnchorBasis_reviewer := None; manifest_AnchorBasis_prov := D 30 |} |}.
Definition allow (until : u64) : policy_Rule_t := {|
  policy_Rule_rid := U 1; policy_Rule_eff := Policy_Effect_Allow; policy_Rule_subj := Policy_Pat_Any; policy_Rule_obj := Policy_Pat_Any;
  policy_Rule_ter := Policy_Pat_Any; policy_Rule_pur := Policy_Pat_Any; policy_Rule_op := Idris_core_Op_Citation;
  policy_Rule_prv := Policy_Pat_Any; policy_Rule_basis := U 1; policy_Rule_from := U 0; policy_Rule_until := until |}.
Definition policy (iss delta until : u64) : policy_Policy_t := {|
  policy_Policy_pid := D 3; policy_Policy_iss := iss; policy_Policy_delta := delta; policy_Policy_rules := V [allow until];
  policy_Policy_rvb := V []; policy_Policy_rvo := V []; policy_Policy_rve := V []; policy_Policy_rva := V []; policy_Policy_auth := V [] |}.
Definition four := [anchor 4 (U 100) (U 1) (U 1); anchor 256 (U 101) (U 1) (U 1); anchor 3 (U 102) (U 1) (U 2); anchor 1 (U 103) (U 1) (U 1)].
Definition M (base : u64) : manifest_Manifest_t := {| manifest_Manifest_schema := U 1; manifest_Manifest_entries := V [entry base]; manifest_Manifest_anchors := V four |}.
Definition ctx : admit_RequestContext_t := {| admit_RequestContext_subj := U 4; admit_RequestContext_ter := U 5; admit_RequestContext_pur := U 6; admit_RequestContext_loc := U 7; admit_RequestContext_sel := Some (D 10) |}.
(* `no` is the window position without a boundary. *)
Definition oracle : boundary_Graphemes_t Z := {| boundary_Graphemes_t_boundary := fun no _ _ _ j => Ok (Some (negb (to_Z j =? no))) |}.
Definition run (no : Z) (base : u64) (p : policy_Policy_t) (ev : Z) (off len : u64) (preq : option admit_PageRequest_t) :=
  match admit_admit_q oracle 50 no (D 2) (M base) p ctx (U 50) {| admit_QuoteItem_pid := U 8; admit_QuoteItem_ev := D ev; admit_QuoteItem_off := off; admit_QuoteItem_len := len; admit_QuoteItem_preq := preq |} with
  | Fail_ e => inl (inl e)
  | Ok (Core_result_Result_Err w) => inl (inr w)
  | Ok (Core_result_Result_Ok q) => inr (map char_to_Z (alloc_vec_Vec_to_list q.(admit_QuoteOut_txt)), to_Z q.(admit_QuoteOut_aoff), to_Z q.(admit_QuoteOut_vu),
      match q.(admit_QuoteOut_page) with
      | Admit_PageState_Verified _ ps us => Some (map to_Z (alloc_vec_Vec_to_list ps), map (fun d => map to_Z (skipn 30 (array_to_list d))) (alloc_vec_Vec_to_list us))
      | _ => None end)
  end.
Definition ask := Some {| admit_PageRequest_fac := D 40; admit_PageRequest_fallback := false |}.
Definition P := policy (U 0) (U 1000) (U 900).
Example page : run 9 (U 100) P 1 (U 0) (U 4) ask = inr ([65; 66; 67; 68], 100, 900, Some ([1; 2; 1], [[0; 1]; [0; 3]; [0; 4]; [1; 0]])). Proof. vm_compute. reflexivity. Qed.
Example part : run 9 (U 100) P 1 (U 1) (U 2) None = inr ([66; 67], 101, 900, None). Proof. vm_compute. reflexivity. Qed.
Example missing : run 9 (U 100) P 9 (U 0) (U 4) ask = inl (inr Admit_QuoteRefusal_MissingEntry). Proof. vm_compute. reflexivity. Qed.
Example cut : run 5 (U 100) P 1 (U 0) (U 4) ask = inl (inr Admit_QuoteRefusal_BadSpan). Proof. vm_compute. reflexivity. Qed.
Example far : run 9 (U 18446744073709551612) P 1 (U 0) (U 4) None = inl (inr Admit_QuoteRefusal_BadSpan). Proof. vm_compute. reflexivity. Qed.
Example last : run 9 (U 18446744073709551611) P 1 (U 0) (U 4) None = inr ([65; 66; 67; 68], 18446744073709551611, 900, None). Proof. vm_compute. reflexivity. Qed.
Example cap : run 9 (U 100) (policy (U 1) (U 18446744073709551615) (U 90)) 1 (U 0) (U 4) None = inr ([65; 66; 67; 68], 100, 90, None). Proof. vm_compute. reflexivity. Qed.
Example no_page : run 9 (U 101) P 1 (U 0) (U 4) ask = inl (inr Admit_QuoteRefusal_UnverifiedPage). Proof. vm_compute. reflexivity. Qed.
Print Assumptions admit_admit_q.
