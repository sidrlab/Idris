(* SPDX-License-Identifier: MPL-2.0 *)
(* W15: gate_a of gen/ computed and compared with GateA.gate_a: on the examples of the contract,
   the file gate_a_examples of crates/evidence-core/tests/model of the slice, and at the edges
   of u64. As in ExamplesAdmitQ.v of W14, the data are values of the model, the values of Rust
   are built from them by functions, and that the image of what is built is the data is computed
   too. The bound k is everywhere the one of U1, enough_gate. *)
From Stdlib Require Import ZArith List Bool PeanoNat Lia.
From Stdlib Require Import (notations) String.
Import ListNotations.
From Idris Require Import Types PolicyTypes W2Types.
From Idris Require TextSpec ManifestSpec ManifestAlg ManifestRefl PolicyAlg GateA.
Require Import Primitives.
Import Primitives.
Require Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Import IdrisEvidenceCore_Types IdrisEvidenceCore_Funs.
Require Import Repr Goals ReprAdmitQ GoalsAdmitQ Loops Values ReprGateA GoalsGateA WidthProofs.
Require ExamplesAdmitQ admit_q_examples gate_a_examples.
Import ExamplesAdmitQ(rust_u64, rust_num, rust_digest, rust_vec, rust_option, rust_manifest,
  rust_policy, rust_context, rust_item, model_graphemes, model_graphemes_agree, contract_m,
  edge_entry, edge_m, edge_pi, edge_c, far, pi_90).
Import admit_q_examples(oracle, phrase, pen, entry, anchor, m, pi).
Import gate_a_examples(sk, q, x, one, twice, with_entries, with_anchors, more, on, book_of, policy,
  allow, torn, broken).

(*** One unit, asked of the translation and of the gate *)

(* What the cases do not need, ST and a body with bytes, is a failure. *)
Definition rust_sitem (s : SItem) : result gate_SkeletonItem_t :=
  match s with
  | SQ pid ev off len preq => q <- rust_item pid ev off len preq; Ok (Gate_SkeletonItem_Quote q)
  | SX pid tag [] =>
      pid <- rust_num pid; tag <- rust_u64 tag; Ok (Gate_SkeletonItem_Unknown pid tag (vec []))
  | _ => Fail_ Failure
  end.
Definition rust_sk (s : Sk) : result gate_Skeleton_t :=
  uid <- rust_num (sk_uid s); items <- rust_vec rust_sitem (sk_items s);
  Ok {| gate_Skeleton_uid := uid; gate_Skeleton_items := items |}.

(* The name of the case, gbw, the manifest, the policy, the moment, the decoded skeleton. *)
Definition input : Type := String.string * gbw_type * Manifest * Policy * nat * option Sk.
Definition built (i : input) : result (manifest_Manifest_t * policy_Policy_t *
  admit_RequestContext_t * idris_core_Time_t * option gate_Skeleton_t) :=
  let '(_, _, m, pi, t, sk) := i in
  m <- rust_manifest m; pi <- rust_policy pi; c <- rust_context (admit_q_examples.c None);
  t <- rust_u64 t; sk <- rust_option rust_sk sk; Ok (m, pi, c, t, sk).
Definition asked (i : input) : Manifest * Policy * RequestContext * Time * option Sk :=
  let '(_, _, m, pi, t, sk) := i in (m, pi, admit_q_examples.c None, t, sk).
Definition image (i : input) : result (Manifest * Policy * RequestContext * Time * option Sk) :=
  b <- built i; let '(m, pi, c, t, sk) := b in
  Ok (absM m, absP pi, absC c, num t, option_map absSk sk).

(* The parameters of gate_a_examples.gate: N_max is 4, the digest of every manifest is 77. *)
Definition params (g : gbw_type) (sk : option Sk) : GateParams := mkGateParams (mkScheme 32) 4 g
  (fun _ => sk) (fun _ => None) (fun _ => None) (fun _ => mkId 77).
Definition kid : idris_core_Digest_t := the (rust_digest (tag := DigestTag) (mkId 77)) I.
Definition ask (g : gbw_type) m pi c t sk : result gate_ReleaseUnit_t :=
  gate_gate_a model_graphemes (enough_gate m pi sk) g 4%u64 kid m pi c t sk.
Definition translated (i : input) : result Unit :=
  let '(_, g, _, _, _, _) := i in
  b <- built i; let '(m, pi, c, t, sk) := b in u <- ask g m pi c t sk; Ok (absUnit u).
Definition gate (i : input) : Unit :=
  let '(_, g, m, pi, t, sk) := i in
  GateA.gate_a (params g sk) (mkEnv m pi [] [] (admit_q_examples.c None) t) (mkRawUnit [] []).

(*** The examples of the contract, docs/specs/evidence-core-examples.md *)

Definition four_items : input := ("four items"%string, oracle, m, pi, 50,
  sk [q 1 1 0 6 None; q 2 9 0 6 None; x 3 9; q 4 1 0 16 (Some 40)]).
Definition inputs : list input := [
  ("one quote"%string, oracle, m, pi, 50, one);
  four_items;
  ("same items, other order"%string, oracle, m, pi, 50,
    sk [q 4 1 0 16 (Some 40); x 3 9; q 2 9 0 6 None; q 1 1 0 6 None]);
  ("same quote, two pids"%string, oracle, m, pi, 50, sk [q 1 1 0 6 None; q 2 1 0 6 None]);
  ("page disputed"%string, oracle, m, pi, 50, sk [q 1 1 0 6 (Some 43); q 2 1 0 6 None]);
  ("only a refusal"%string, oracle, m, pi, 50, sk [q 1 9 0 6 None]);
  ("no items"%string, oracle, m, pi, 50, sk []);
  ("last moment"%string, oracle, m, pi, 99, one);
  ("not decoded"%string, oracle, m, pi, 50, None);
  ("K1 entry twice"%string, oracle, broken, pi, 50, one);
  ("K1 anchor twice"%string, oracle, with_anchors [anchor 51 90 17 40 7 verified], pi, 50, one);
  ("K3 left context before the start"%string, oracle,
    with_entries [more 20 None 30 0 [32] pen []], pi, 50, one);
  ("K3 beyond the revision"%string, oracle, with_entries [book_of (Some 105)], pi, 50, one);
  ("K3 up to the end of the revision"%string, oracle, with_entries [book_of (Some 106)],
    pi, 50, one);
  ("K4 other scalar"%string, oracle, with_entries [more 10 None 20 100 [] [1603] []], pi, 50, one);
  ("K4 other object"%string, oracle, with_entries [more 10 None 21 100 [] pen []], pi, 50, one);
  ("K4 other length"%string, oracle, with_entries [more 10 (Some 200) 20 100 [] pen [];
    mkEntry (mkId 8) (mkId 10) (Some 201) (mkId 20) 100 pen [] [] [] (mkId 30)], pi, 50, one);
  ("K4 window beyond a known length"%string, oracle,
    mkManifest 1 (entries m ++ [more 10 (Some 110) 20 100 [] pen []]) [], pi, 50, one);
  ("K4 the same, known length first"%string, oracle,
    mkManifest 1 (more 10 (Some 110) 20 100 [] pen [] :: entries m) [], pi, 50, one);
  ("K5 empty anchor"%string, oracle, with_anchors [on 10 57 100 0], pi, 50, one);
  ("K5 no entry of the revision"%string, oracle, with_anchors [on 21 57 100 6], pi, 50, one);
  ("K5 beyond the revision"%string, oracle,
    mkManifest 1 (entries m ++ [book_of (Some 106)]) (anchors m ++ [on 20 57 100 7]), pi, 50, one);
  ("K7 confirmed outside the text"%string, oracle,
    with_entries [more 20 None 30 100 [] pen [107]], pi, 50, one);
  ("K7 confirmed inside a cluster"%string, oracle,
    with_entries [more 20 None 30 100 [] pen [101]], pi, 50, one);
  ("K7 confirmed against another window"%string, oracle,
    with_entries [more 10 None 20 101 [] [1614] [101]], pi, 50, one);
  ("K7 windows disagree"%string, torn,
    mkManifest 1 [entry 1 10 [32] phrase [46] []; more 10 None 20 100 [] phrase []] [],
    pi, 50, one);
  ("rule number twice"%string, oracle, m, policy 0 100 [allow 1 0 90; allow 1 0 80], 50, one);
  ("rule never in force"%string, oracle, m, policy 0 100 [allow 1 0 90; allow 2 60 60], 50, one);
  ("policy of no duration"%string, oracle, m, policy 50 0 [allow 1 0 90], 50, one);
  ("policy ended"%string, oracle, m, pi, 100, one);
  ("policy not begun"%string, oracle, m, policy 51 100 [allow 1 0 90], 50, one);
  ("policy just begun"%string, oracle, m, policy 50 100 [allow 1 0 90], 50, one);
  ("pid twice"%string, oracle, m, pi, 50, twice);
  ("five items"%string, oracle, m, pi, 50, sk [x 1 9; x 2 9; x 3 9; x 4 9; x 5 9]);
  ("G1 before G2"%string, oracle, broken, pi, 50, None);
  ("G2 before G3"%string, oracle, broken, policy 0 0 [], 50, one);
  ("G3 before G4"%string, oracle, m, policy 0 100 [allow 1 60 60], 100, one);
  ("G4 before G6"%string, oracle, m, pi, 100, twice) ].
Definition answers : list (result Unit) := map translated inputs.

(* No example of the contract is left out or changed: the names and the lines are its own. *)
Example the_inputs_are_all_the_examples_of_the_contract :
  map (fun i => (let '(name, _, _, _, _, _) := i in name, gate_a_examples.unit (gate i))) inputs =
    gate_a_examples.units.
Proof.
  (* Both sides are the same calls of the model, so nothing is computed. *)
  cbv [inputs four_items map gate gate_a_examples.units gate_a_examples.gate]. reflexivity.
Qed.
Example the_values_built_are_those_of_the_contract :
  map image inputs = map (fun i => Ok (asked i)) inputs.
Proof. vm_compute. reflexivity. Qed.
(* The model computes in unary numbers, about a second for a manifest: vm_cast_no_check leaves
   the computation to Qed, where it is done once. *)
Example the_answers_are_those_of_the_gate : answers = map (fun i => Ok (gate i)) inputs.
Proof. vm_cast_no_check (@eq_refl (list (result Unit)) answers). Qed.
Example the_contract_has_every_refusal :
  forall w : gate_UnitRefusal_t, In (Ok (UnitW (absRefusal w))) answers.
Proof. intro w. vm_compute. destruct w; tauto. Qed.

(*** The premises of U1 *)

Lemma texts_fit_computed m : forallb (fun e => ManifestAlg.num_b (TextSpec.utf8len (txt e)) &&
    (ManifestAlg.num_b (TextSpec.utf8len (cl e)) && ManifestAlg.num_b (TextSpec.utf8len (cr e))))
    (entries (absM m)) &&
  forallb (fun a => ManifestAlg.num_b (TextSpec.utf8len (label a))) (anchors (absM m)) = true ->
  texts_fit m.
Proof.
  rewrite andb_true_iff, !forallb_forall. intros [E A].
  split; [intros e I; specialize (E e I)|intros a I; specialize (A a I)];
    rewrite ?andb_true_iff, !ManifestRefl.num_b_ref in *; assumption.
Qed.

(* They hold together, and with an answer that has a quote with pages, a refusal, an unknown
   item and a quote without a page: U1 and U2 are not empty. *)
Example the_premises_of_U1_hold_with_a_unit_of_every_kind_of_item :
  let four := sk [q 1 1 0 6 None; q 2 9 0 6 None; x 3 9; q 4 1 0 16 (Some 40)] in
  let p := params oracle four in
  gate_premises model_graphemes oracle p 4%u64 kid contract_m /\
  decoded p (mkRawUnit [] []) (Some (the (rust_sk {| sk_uid := mkId 500; sk_items :=
    [q 1 1 0 6 None; q 2 9 0 6 None; x 3 9; q 4 1 0 16 (Some 40)] |}) I)) /\
  match translated four_items with
  | Ok (UnitOk _ [mkItem p1 KQ (DQ q1); mkItem p2 KQ (DW missing_entry);
      mkItem p3 (KX 9) (DW unsupported_type); mkItem p4 KQ (DQ q4)]) =>
      map id_nat [p1; p2; p3; p4] = [1; 2; 3; 4] /\ q_page q1 = NoClaim /\
      q_page q4 = Verified (mkId 40) (map mkId [7; 8]) (map mkId [51; 52])
  | _ => False
  end.
Proof.
  intros four p. split; [|split; vm_compute; [reflexivity|repeat split]].
  split; [apply model_graphemes_agree|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [|reflexivity].
  apply texts_fit_computed. vm_compute. reflexivity.
Qed.

(*** The edges of u64 *)

(* A number near 2^64 is not computed in nat. But G2 of the model depends on where the windows
   lie in the revision only through the bounds: d scalars farther, the answer is the same while
   the ends of the windows fit. So the model is computed near the start of the revision. *)
Definition shift_entry (d : nat) (e : Entry) : Entry :=
  mkEntry (eid e) (erev e) (option_map (fun L => L + d) (rlen e)) (eobj e) (base e + d)
    (txt e) (cl e) (cr e) (map (fun p => p + d) (att e)) (orig e).
Definition shift_manifest (d : nat) (m : Manifest) : Manifest :=
  mkManifest (schema m) (map (shift_entry d) (entries m)) (anchors m).

Lemma leb_shift d a b : (a + d <=? b + d) = (a <=? b).
Proof. apply eq_true_iff_eq. rewrite !Nat.leb_le. lia. Qed.
Lemma ltb_shift d a b : (a + d <? b + d) = (a <? b).
Proof. apply eq_true_iff_eq. rewrite !Nat.ltb_lt. lia. Qed.
Lemma eqb_shift d a b : (a + d =? b + d) = (a =? b).
Proof. apply eq_true_iff_eq. rewrite !Nat.eqb_eq. lia. Qed.
Lemma seq_shift d a n : seq (a + d) n = map (fun p => p + d) (seq a n).
Proof.
  revert a. induction n as [|n IH]; intro a; [reflexivity|]. cbn [seq map].
  f_equal. exact (IH (S a)).
Qed.

(* The window does not begin at the start of the revision, neither before the shift nor after. *)
Definition inner (e : Entry) : Prop := length (cl e) < base e.

Lemma lo_shift d e : inner e -> ManifestSpec.lo (shift_entry d e) = ManifestSpec.lo e + d.
Proof. unfold inner, ManifestSpec.lo. cbn [shift_entry base cl]. lia. Qed.
Lemma hi_shift d e : ManifestSpec.hi (shift_entry d e) = ManifestSpec.hi e + d.
Proof. unfold ManifestSpec.hi. cbn [shift_entry base txt cr]. lia. Qed.
Lemma ask_shift g d e p : inner e ->
  ManifestSpec.ask g (shift_entry d e) (p + d) = ManifestSpec.ask g e p.
Proof.
  intro I. unfold ManifestSpec.ask. rewrite (lo_shift d e I).
  replace (p + d - (ManifestSpec.lo e + d)) with (p - ManifestSpec.lo e) by lia. f_equal.
  - unfold inner in I. unfold ManifestSpec.sotb. cbn [shift_entry base cl].
    rewrite !(proj2 (Nat.eqb_neq _ _)) by lia. reflexivity.
  - unfold ManifestSpec.eotb. rewrite hi_shift. cbn [shift_entry rlen].
    destruct (rlen e); [apply eqb_shift|reflexivity].
Qed.
Lemma at_pos_shift d e p : inner e ->
  ManifestSpec.at_pos (shift_entry d e) (p + d) = ManifestSpec.at_pos e p.
Proof.
  intro I. unfold ManifestSpec.at_pos. rewrite (lo_shift d e I), hi_shift, leb_shift, ltb_shift.
  replace (p + d - (ManifestSpec.lo e + d)) with (p - ManifestSpec.lo e) by lia. reflexivity.
Qed.
Lemma inside_shift d e p : inner e ->
  ManifestAlg.inside_closed (shift_entry d e) (p + d) = ManifestAlg.inside_closed e p.
Proof.
  intro I. unfold ManifestAlg.inside_closed. rewrite (lo_shift d e I), hi_shift, !leb_shift.
  reflexivity.
Qed.

Lemma k4pair_shift d e f : inner e -> inner f ->
  ManifestAlg.k4pair (shift_entry d e) (shift_entry d f) = ManifestAlg.k4pair e f.
Proof.
  intros E F. unfold ManifestAlg.k4pair. rewrite (lo_shift d e E), !hi_shift, seq_shift.
  replace (ManifestSpec.hi e + d - (ManifestSpec.lo e + d)) with
    (ManifestSpec.hi e - ManifestSpec.lo e) by lia.
  rewrite forallb_map. cbn [shift_entry erev eobj rlen]. destruct (ManifestAlg.id_eqb _ _);
    [|reflexivity].
  f_equal. f_equal.
  - destruct (rlen e) as [L|]; [|reflexivity]. cbn [option_map ManifestAlg.opt_b].
    rewrite leb_shift. destruct (rlen f); [|reflexivity]. cbn [option_map ManifestAlg.opt_b].
    rewrite eqb_shift. reflexivity.
  - apply forallb_ext. intro p. unfold ManifestAlg.agree_at.
    rewrite (at_pos_shift d e p E), (at_pos_shift d f p F). reflexivity.
Qed.
Lemma k7bpair_shift g d e f : inner f ->
  ManifestAlg.k7bpair g (shift_entry d e) (shift_entry d f) = ManifestAlg.k7bpair g e f.
Proof.
  intro F. unfold ManifestAlg.k7bpair. cbn [shift_entry erev att]. rewrite forallb_map.
  destruct (ManifestAlg.id_eqb _ _); [|reflexivity]. apply forallb_ext. intro p.
  rewrite (inside_shift d f p F), (ask_shift g d f p F). reflexivity.
Qed.
Lemma k7cpair_shift g d e f : inner e -> inner f ->
  ManifestAlg.k7cpair g (shift_entry d e) (shift_entry d f) = ManifestAlg.k7cpair g e f.
Proof.
  intros E F. unfold ManifestAlg.k7cpair. rewrite (lo_shift d e E), hi_shift, seq_shift.
  replace (ManifestSpec.hi e + d - (ManifestSpec.lo e + d)) with
    (ManifestSpec.hi e - ManifestSpec.lo e) by lia.
  rewrite forallb_map. cbn [shift_entry erev]. destruct (ManifestAlg.id_eqb _ _); [|reflexivity].
  apply forallb_ext. intro p.
  rewrite (inside_shift d f p F). unfold ManifestAlg.agree_answer.
  rewrite (ask_shift g d e p E), (ask_shift g d f p F). reflexivity.
Qed.

Lemma pairb_shift (r : Entry -> Entry -> bool) d l : Forall inner l ->
  (forall e f, inner e -> inner f -> r (shift_entry d e) (shift_entry d f) = r e f) ->
  ManifestAlg.pairb r (map (shift_entry d) l) = ManifestAlg.pairb r l.
Proof.
  intros I R. rewrite Forall_forall in I. apply eq_true_iff_eq. unfold ManifestAlg.pairb.
  rewrite forallb_map, !forallb_forall. split; intros H e E; specialize (H e E);
    rewrite ?forallb_map, forallb_forall in *; intros f F; specialize (H f F);
    rewrite R in * by auto; exact H.
Qed.

Lemma wf_K_shift s g d m : anchors m = [] -> Forall inner (entries m) ->
  Forall (fun e => ManifestAlg.num_b (ManifestSpec.hi e + d) = true) (entries m) ->
  ManifestAlg.k3b m = true -> ManifestAlg.k8b s m = true ->
  ManifestAlg.k8b s (shift_manifest d m) = true ->
  ManifestAlg.wf_K s g (shift_manifest d m) = ManifestAlg.wf_K s g m.
Proof.
  intros A I Ends K3 K8 K8'. unfold ManifestAlg.wf_K, ManifestAlg.k7b. rewrite K3, K8, K8'.
  assert (K3' : ManifestAlg.k3b (shift_manifest d m) = true).
  { unfold ManifestAlg.k3b in *. cbn [shift_manifest entries]. rewrite forallb_map.
    rewrite forallb_forall in *. intros e E. specialize (K3 e E).
    rewrite Forall_forall in I, Ends. specialize (I e E). specialize (Ends e E).
    rewrite hi_shift, Ends. unfold inner in I. cbn [shift_entry cl base rlen].
    rewrite (proj2 (Nat.leb_le _ _)) by lia. rewrite !andb_true_iff in K3.
    destruct (rlen e); [|reflexivity]. cbn [option_map ManifestAlg.opt_b andb].
    rewrite leb_shift. exact (proj2 (proj2 K3)). }
  rewrite K3'. unfold ManifestAlg.k1b, ManifestAlg.k2b, ManifestAlg.k4b, ManifestAlg.k5b,
    ManifestAlg.k7a. cbn [shift_manifest entries anchors]. rewrite A, map_map, !forallb_map.
  rewrite (pairb_shift _ d _ I (k4pair_shift d)),
    (pairb_shift _ d _ I (fun e f _ F => k7bpair_shift g d e f F)),
    (pairb_shift _ d _ I (k7cpair_shift g d)).
  replace (forallb (fun e => forallb _ (att (shift_entry d e))) (entries m)) with
    (forallb (fun e => forallb (fun p => (base e <=? p) && (p <=? base e + length (txt e)))
      (att e)) (entries m)); [reflexivity|].
  apply forallb_ext. intro e. cbn [shift_entry att base txt]. rewrite forallb_map.
  apply forallb_ext. intro p. rewrite leb_shift.
  replace (base e + d + length (txt e)) with (base e + length (txt e) + d) by lia.
  rewrite leb_shift. reflexivity.
Qed.

(* Two windows that end at the last position 2^64 - 1, the end of the revision: the first one
   ends its text with a confirmed boundary at 2^64 - 2 and has the scalar 69 after it, the
   second one is `last`, one scalar at the same place. *)
Definition at_the_end (last : alloc_vec_Vec char) : manifest_Manifest_t := {|
  manifest_Manifest_schema := 1%u64;
  manifest_Manifest_entries := vec [
    {| manifest_Entry_id := digest (repeat 0 31 ++ [1]);
       manifest_Entry_rev := digest (repeat 0 31 ++ [10]);
       manifest_Entry_rlen := Some 18446744073709551615%u64;
       manifest_Entry_obj := digest (repeat 0 31 ++ [20]);
       manifest_Entry_base := 18446744073709551610%u64;
       manifest_Entry_txt := text [65; 66; 67; 68];
       manifest_Entry_cl := vec [];
       manifest_Entry_cr := text [69];
       manifest_Entry_att := vec [18446744073709551614%u64];
       manifest_Entry_orig := digest (repeat 0 31 ++ [30]) |};
    {| manifest_Entry_id := digest (repeat 0 31 ++ [2]);
       manifest_Entry_rev := digest (repeat 0 31 ++ [10]);
       manifest_Entry_rlen := None;
       manifest_Entry_obj := digest (repeat 0 31 ++ [20]);
       manifest_Entry_base := 18446744073709551614%u64;
       manifest_Entry_txt := last;
       manifest_Entry_cl := vec [];
       manifest_Entry_cr := vec [];
       manifest_Entry_att := vec [];
       manifest_Entry_orig := digest (repeat 0 31 ++ [30]) |}];
  manifest_Manifest_anchors := vec [];
|}.
Definition near_the_start (last : Text) : Manifest := mkManifest 1
  [ mkEntry (mkId 1) (mkId 10) (Some 15) (mkId 20) 10 [65; 66; 67; 68] [] [69] [14] (mkId 30);
    mkEntry (mkId 2) (mkId 10) None (mkId 20) 14 last [] [] [] (mkId 30) ] [].
Definition far_away : nat := num 18446744073709551600%u64.

(* The numbers are variables here: one near 2^64 must not meet a tactic that computes in nat. *)
Lemma shift_near_the_start d a b c last : a = 15 + d -> b = 10 + d -> c = 14 + d ->
  mkManifest 1
    [ mkEntry (mkId 1) (mkId 10) (Some a) (mkId 20) b [65; 66; 67; 68] [] [69] [c] (mkId 30);
      mkEntry (mkId 2) (mkId 10) None (mkId 20) c last [] [] [] (mkId 30) ] [] =
  shift_manifest d (near_the_start last).
Proof. intros -> -> ->. reflexivity. Qed.
Lemma at_the_end_image last :
  absM (at_the_end last) = shift_manifest far_away (near_the_start (absText last)).
Proof.
  refine (eq_trans _ (shift_near_the_start far_away (num 18446744073709551615%u64)
    (num 18446744073709551610%u64) (num 18446744073709551614%u64) (absText last) _ _ _));
    [reflexivity| | |]; unfold far_away; ExamplesAdmitQ.in_Z.
Qed.

Lemma at_the_end_as_near_the_start g last : length (absText last) = 1 ->
  ManifestAlg.num_b (TextSpec.utf8len (absText last)) = true ->
  ManifestAlg.k8b (mkScheme 32) (near_the_start (absText last)) = true ->
  ManifestAlg.wf_K (mkScheme 32) g (absM (at_the_end last)) =
    ManifestAlg.wf_K (mkScheme 32) g (near_the_start (absText last)).
Proof.
  intros L Bytes K8. rewrite at_the_end_image. apply wf_K_shift; [reflexivity| | | |exact K8|].
  - repeat constructor.
  - constructor; [|constructor; [|constructor]]; apply num_b_Z; unfold ManifestSpec.hi, far_away;
      cbn [near_the_start base txt cr length]; rewrite ?L, !Nat2Z.inj_add, num_Z;
      vm_compute; discriminate.
  - unfold ManifestAlg.k3b, ManifestSpec.hi. cbn [near_the_start entries forallb txt].
    rewrite L. vm_compute. reflexivity.
  - rewrite <- at_the_end_image. apply manifest_widths; [reflexivity|].
    split; [|intros a []]. intros e [<-|[<-|[]]];
      split; [|split| |split]; apply ManifestRefl.num_b_ref; first [exact Bytes|reflexivity].
Qed.

(* A unit without items, at the moment 50 of the context of W14. *)
Definition nothing : gate_Skeleton_t := {|
  gate_Skeleton_uid := 500%u64; gate_Skeleton_items := vec [] |}.
Definition edge_answer g m pi : result gate_ReleaseUnit_t :=
  ask g m pi edge_c 50%u64 (Some nothing).
Definition edge_model g m pi : Unit := GateA.gate_a (params g (Some (absSk nothing)))
  (env m pi [] [] edge_c 50%u64) (mkRawUnit [] []).
Definition released (pi : policy_Policy_t) : gate_ReleaseUnit_t := Gate_ReleaseUnit_Released {|
  gate_UnitHeader_uid := 500%u64;
  gate_UnitHeader_kid := kid;
  gate_UnitHeader_ppid := pi.(policy_Policy_pid);
  gate_UnitHeader_c := edge_c;
  gate_UnitHeader_at := 50%u64;
|} (vec []).
Definition both_answer g m pi (u : gate_ReleaseUnit_t) : Prop :=
  edge_answer g m pi = Ok u /\ edge_model g m pi = absUnit u.

(* The answer of the model from those of G2, G3 and G4. *)
Lemma model_by_steps g m pi k w f : ManifestAlg.wf_K (mkScheme 32) g (absM m) = k ->
  PolicyAlg.wf_policy (mkScheme 32) (absP pi) = w -> PolicyAlg.fresh (absP pi) (num 50%u64) = f ->
  edge_model g m pi = absUnit
    (if k then if w then if f then released pi
     else Gate_ReleaseUnit_Withheld Gate_UnitRefusal_StalePolicy
     else Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidPolicy
     else Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot).
Proof.
  intros K W F. unfold edge_model, GateA.gate_a, GateA.preflight.
  cbn [params gp_dec_sk gp_scheme gp_gbw env env_m env_policy env_c env_t]. rewrite K, W, F.
  destruct k, w, f; reflexivity.
Qed.
Lemma model_by_G2 g m b : ManifestAlg.wf_K (mkScheme 32) g (absM m) = b ->
  edge_model g m pi_90 = absUnit
    (if b then released pi_90 else Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot).
Proof. intro K. exact (model_by_steps g m pi_90 b true true K eq_refl eq_refl). Qed.

Definition yes : gbw_type := fun _ _ _ _ => Some true.
(* Contradicts itself at the end of the window of one scalar only. *)
Definition torn_at_the_end : gbw_type := fun w _ _ j => Some (negb ((length w =? 1) && (j =? 1))).

Example windows_may_end_at_2_64_minus_1 :
  both_answer yes (at_the_end (text [69])) pi_90 (released pi_90).
Proof.
  split; [vm_compute; reflexivity|]. apply (model_by_G2 _ _ true).
  rewrite at_the_end_as_near_the_start by reflexivity. vm_compute. reflexivity.
Qed.
Example the_last_scalars_are_compared :
  both_answer yes (at_the_end (text [70])) pi_90
    (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot).
Proof.
  split; [vm_compute; reflexivity|]. apply (model_by_G2 _ _ false).
  rewrite at_the_end_as_near_the_start by reflexivity. vm_compute. reflexivity.
Qed.
Example the_boundaries_at_2_64_minus_1_are_compared :
  both_answer torn_at_the_end (at_the_end (text [69])) pi_90
    (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot).
Proof.
  split; [vm_compute; reflexivity|]. apply (model_by_G2 _ _ false).
  rewrite at_the_end_as_near_the_start by reflexivity. vm_compute. reflexivity.
Qed.

(* In the lemmas below the numbers are variables for the same reason as above. *)
Lemma edge_m_bounded base : ManifestSpec.K3 (absM (edge_m base)) ->
  ManifestAlg.num_b (num base + 4 + 0) = true.
Proof.
  intro K3. destruct (K3 (absE (edge_entry base)) (or_introl eq_refl)) as (_ & B & _).
  apply ManifestRefl.num_b_ref. exact B.
Qed.
Lemma edge_pi_valid iss delta :
  PolicyAlg.wf_policy (mkScheme 32) (absP (edge_pi iss delta 90%u64)) =
    (1 <=? num delta) && ManifestAlg.num_b (num iss + num delta).
Proof.
  unfold PolicyAlg.wf_policy. rewrite (policy_widths (mkScheme 32) _ eq_refl). reflexivity.
Qed.
Lemma edge_pi_fresh iss delta : PolicyAlg.fresh (absP (edge_pi iss delta 90%u64)) (num 50%u64) =
  (num iss <=? num 50%u64) && (num 50%u64 <? num iss + num delta).
Proof. reflexivity. Qed.

(* The manifest on which admit_q alone differs from the model, A2 of W14: G2 refuses it. *)
Example a_window_may_not_end_at_2_64 :
  both_answer yes far pi_90 (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidSnapshot).
Proof.
  split; [vm_compute; reflexivity|]. apply (model_by_G2 _ _ false).
  apply not_true_iff_false. rewrite ManifestRefl.L3_5. intros (_ & _ & K3 & _).
  apply edge_m_bounded, num_b_Z in K3. rewrite !Nat2Z.inj_add, num_Z in K3.
  vm_compute in K3. apply K3. reflexivity.
Qed.

(* iss + delta is 2^64: the policy is not valid, though 50 is before its end. *)
Example a_policy_may_not_end_at_2_64 :
  both_answer yes (edge_m 100%u64) (edge_pi 1%u64 18446744073709551615%u64 90%u64)
    (Gate_ReleaseUnit_Withheld Gate_UnitRefusal_InvalidPolicy).
Proof.
  split; [vm_compute; reflexivity|].
  apply (model_by_steps _ _ _ true false true); [vm_compute; reflexivity| |].
  - rewrite edge_pi_valid. apply andb_false_intro2, not_true_iff_false. rewrite num_b_Z.
    rewrite Nat2Z.inj_add, !num_Z. vm_compute. intro B. apply B. reflexivity.
  - rewrite edge_pi_fresh. apply andb_true_intro. split; [reflexivity|].
    apply Nat.ltb_lt. ExamplesAdmitQ.in_Z.
Qed.
Example a_policy_may_end_at_2_64_minus_1 :
  let pi := edge_pi 0%u64 18446744073709551615%u64 90%u64 in
  both_answer yes (edge_m 100%u64) pi (released pi).
Proof.
  split; [vm_compute; reflexivity|].
  apply (model_by_steps _ _ _ true true true); [vm_compute; reflexivity| |].
  - rewrite edge_pi_valid. apply andb_true_intro. split.
    + apply Nat.leb_le. ExamplesAdmitQ.in_Z.
    + apply num_b_Z. rewrite Nat2Z.inj_add, !num_Z. vm_compute. discriminate.
  - rewrite edge_pi_fresh. apply andb_true_intro. split; [reflexivity|].
    apply Nat.ltb_lt. ExamplesAdmitQ.in_Z.
Qed.
