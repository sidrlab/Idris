From Stdlib Require Import List Arith Bool Lia.
From Idris Require Import Types TextSpec TextAlg TextRefl ManifestSpec ManifestAlg ManifestRefl.
Import ListNotations.

Definition E id rev obj orig total off txt cl cr att :=
  mkEntry (mkId id) (mkId rev) total (mkId obj) off txt cl cr att (mkId orig).
Definition A id rev fac orig off len page label reviewer :=
  mkAnchor (mkId id) (mkId rev) off len (mkId fac) (mkId page) label verified
    (mkBasis 7 reviewer (mkId orig)).
Definition x := E 1 10 7 1 (Some 5) 2 [97;98] [96] [99] [].
Definition y := E 2 10 7 2 (Some 5) 3 [98;99] [97] [] [].
Definition a := A 1 10 8 9 2 3 0 [49] (Some (mkId 250)).
Definition b := A 2 10 8 9 2 3 1 [49] None.
Definition s := mkScheme 1.
Definition g : gbw_type := fun _ _ _ _ => None.
Definition M := mkManifest 1.
Definition good := M [x;y] [a].
Lemma good_bool : wf_K s g good = true.
Proof. vm_compute. reflexivity. Qed.

Example k1_both_namespaces :
  (k1b good, k1b (M [x;x] [a]), k1b (M [x;y] [a;a])) = (true,false,false).
Proof. vm_compute. reflexivity. Qed.
Example k2_all_texts :
 map (fun e => k2b (M [e] []))
 [E 1 10 7 1 None 1 [55296] [] [] [];
  E 1 10 7 1 None 1 [97] [57343] [] [];
  E 1 10 7 1 None 0 [97] [] [1114112] [];
  E 1 10 7 1 None 1 [1576] [1614] [8297] []] = [false;false;false;true].
Proof. vm_compute. reflexivity. Qed.
Example k3_context_and_length :
 map (fun e => k3b (M [e] []))
 [x; E 1 10 7 1 None 0 [97] [96] [] [];
  E 1 10 7 1 (Some 4) 2 [97;98] [96] [99] [];
  E 1 10 7 1 None 2 [97;98] [96] [99] []] = [true;false;false;true].
Proof. vm_compute. reflexivity. Qed.
Definition too_long := E 2 10 7 2 None 3 [98;99;100] [97] [] [].
Example k4_guard_object_and_known_length :
 map (fun e => k4b (M [x;e] []))
 [y; E 2 10 8 2 (Some 5) 3 [98;99] [97] [] [];
  E 2 11 8 2 (Some 5) 3 [120;99] [97] [] [];
  E 2 10 7 2 (Some 6) 3 [98;99] [97] [] []; too_long] =
 [true;false;true;false;false] /\ k4b (M [too_long;x] []) = false.
Proof. split; vm_compute; reflexivity. Qed.
Example k4_conflict_only_in_context :
 k4b (M [E 1 10 7 1 None 0 [97] [] [98] [];
         E 2 10 7 2 None 1 [120] [] [] []] []) = false.
Proof. vm_compute. reflexivity. Qed.
Example k5_existential_and_universal :
 map (fun z => k5b (M [E 2 10 7 2 None 2 [97] [] [] [];x] [z]))
 [a; A 1 10 8 9 2 0 0 [49] None; A 1 11 8 9 2 1 0 [49] None;
  A 1 10 8 9 2 4 0 [49] None] = [true;false;false;false].
Proof. vm_compute. reflexivity. Qed.
Example k6_page_conflict_passes : wf_K s g (M [x;y] [a;b]) = true.
Proof. vm_compute. reflexivity. Qed.

Definition l att := E 1 10 7 1 (Some 2) 0 [97] [] [] att.
Definition r att := E 2 10 7 2 (Some 2) 1 [98] [] [] att.
Definition end_false : gbw_type := fun w bs be j =>
 match w with [97] => if bs && negb be && (j =? 1) then Some false else None | _ => None end.
Definition end_dispute : gbw_type := fun w bs be j =>
 match w with [98] => if negb bs && be && (j =? 0) then Some true else None
 | _ => end_false w bs be j end.
Example k7a_fragment_not_window :
 (k7a (M [E 1 10 7 1 (Some 5) 2 [97;98] [96] [99] [2;4]] []),
  k7a (M [E 1 10 7 1 (Some 5) 2 [97;98] [96] [99] [1;5]] [])) = (true,false).
Proof. vm_compute. reflexivity. Qed.
Example k7b_other_window_inclusive_end :
 (k7a (M [l [];r [1]] []), k7bpair end_false (r [1]) (r [1]),
  k7bpair end_false (r [1]) (l []), k7bpair g (r [1]) (l []),
  k7cpair end_false (l []) (r [1])) = (true,true,false,true,true).
Proof. vm_compute. reflexivity. Qed.
Example k7c_shared_endpoint_without_att :
 (k4b (M [l [];r []] []), k7bpair end_dispute (r []) (l []),
  k7cpair end_dispute (l []) (r []), wf_K s end_dispute (M [l [];r []] [])) = (true,true,false,false).
Proof. vm_compute. reflexivity. Qed.
Definition empty := E 3 10 7 3 (Some 2) 1 [] [] [] [].
Example k7c_empty_window_has_one_boundary :
 (lo empty, hi empty, k7cpair
  (fun w bs be j => match w with [] => Some true | _ => end_false w bs be j end)
  empty (l [])) = (1,1,false).
Proof. vm_compute. reflexivity. Qed.

Definition entry_d i v o p := E i v o p None 0 [] [] [] [].
Definition anchor_d i v f p := A i v f p 0 1 256 [] (Some (mkId 256)).
Example k8_entry_digests :
 map (fun e => k8b s (M [e] []))
 [entry_d 255 255 255 255; entry_d 256 255 255 255; entry_d 255 256 255 255;
  entry_d 255 255 256 255; entry_d 255 255 255 256] = [true;false;false;false;false].
Proof. vm_compute. reflexivity. Qed.
Example k8_anchor_digests_and_numeric_ids :
 map (fun z => k8b s (M [] [z]))
 [anchor_d 255 255 255 255; anchor_d 256 255 255 255; anchor_d 255 256 255 255;
  anchor_d 255 255 256 255; anchor_d 255 255 255 256] = [true;false;false;false;false].
Proof. vm_compute. reflexivity. Qed.
Example k8_scheme_width :
 (k8b s (M [entry_d 256 10 7 1] []),
  k8b (mkScheme 2) (M [entry_d 256 10 7 1] [])) = (false,true).
Proof. vm_compute. reflexivity. Qed.
Example label_validity_outside_wf :
 wf_K s g (M [x] [A 1 10 8 9 2 3 0 [55296] None]) = true.
Proof. vm_compute. reflexivity. Qed.
Example u64_sum_endpoint : forall n off len, n = off + len -> off + len = 2 ^ 64 -> num_b n = false.
Proof.
 intros n off len E H. destruct (num_b n) eqn:B; [|reflexivity].
 apply num_b_ref in B. unfold bounded, bounded_width in B.
 rewrite E, H in B. exact (False_rect _ (Nat.lt_irrefl _ B)).
Qed.

Example l31_witness : forall e, In e (entries good) -> eid e = mkId 1 -> e = x.
Proof.
 intros e He Hid. apply (L3_1 s g good e x).
 - exact (proj1 (L3_5 s g good) good_bool).
 - exact He.
 - left. reflexivity.
 - exact Hid.
Qed.
Example l32_nonempty : slice (txt x) 1 1 = slice (txt y) 0 1.
Proof.
 apply (L3_2 s g good x y 3 1).
 - exact (proj1 (L3_5 s g good) good_bool).
 - left. reflexivity.
 - right. left. reflexivity.
 - reflexivity.
 - unfold interval_subset, x, E. cbn. lia.
 - unfold interval_subset, y, E. cbn. lia.
Qed.
Example l32_empty_before_bases :
 slice (txt x) (0 - base x) 0 = slice (txt y) (0 - base y) 0.
Proof.
 apply (L3_2 s g good x y 0 0).
 - exact (proj1 (L3_5 s g good) good_bool).
 - left. reflexivity.
 - right. left. reflexivity.
 - reflexivity.
 - unfold interval_subset. lia.
 - unfold interval_subset. lia.
Qed.
Example l34_coordinates :
 (lo x, hi x, win x, at_pos x 0, at_pos x 1, at_pos x 2, at_pos x 4, at_pos x 5) =
 (1,5,[96;97;98;99],None,Some 96,Some 97,Some 99,None).
Proof. reflexivity. Qed.
Example sot_flags : forall e, sotb e = true <-> sot e.
Proof. intro e. apply Nat.eqb_eq. Qed.
Example eot_flags : forall e, eotb e = true <-> eot e.
Proof.
 intro e. unfold eotb, eot. destruct (rlen e); [rewrite Nat.eqb_eq |]; split; congruence.
Qed.
