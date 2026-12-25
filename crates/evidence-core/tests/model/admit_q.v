(* SPDX-License-Identifier: MPL-2.0 *)
(* Expected values for tests/composition.rs: GateA.admitQ of the accepted
   model on every span of a small manifest. In this environment only QS1 and
   QS2 can refuse: nothing is revoked, every position is a grapheme boundary,
   the context selects no revision, one rule allows citation, no page is
   requested. No theorem is stated here. Run by generate.sh. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types GateA.
Import ListNotations.

Definition entry (id : nat) (x : Text) : Entry :=
  mkEntry (mkId id) (mkId 1) None (mkId 1) 3 x [] [] [] (mkId 1).

(* Address 2 occurs twice; 258 = 0x0102 shares its last byte with 2. *)
Definition texts : list (nat * Text) :=
  [ (2, [233; 65; 66]);             (* é A B: 2, 1 and 1 bytes in UTF-8 *)
    (3, [1576; 1614; 1578; 1587]);  (* beh, fatha, teh, seen *)
    (2, [65; 66]);
    (258, [128512; 8364; 65536]);   (* 4, 3 and 4 bytes *)
    (4, []) ].
Definition m : Manifest :=
  mkManifest 1 (map (fun ex => entry (fst ex) (snd ex)) texts) [].

Definition pi : Policy :=
  mkPolicy (mkId 1) 0 100
    [mkRule (mkId 1) AllowRule Any Any Any Any citation Any (mkId 1) 0 100]
    [] [] [] [] [].
Definition c : RequestContext :=
  mkContext (mkId 1) (mkId 1) (mkId 1) (mkId 1) None.
Definition p : GateParams :=
  mkGateParams (mkScheme 1) 1 (fun _ _ _ _ => Some true)
    (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => mkId 1).

(* 0 and the text of the quote, 1 missing_entry, 2 bad_span, 3 anything else. *)
Definition outcome (d : Decision) : list nat :=
  match d with
  | DQ q => 0 :: q_txt q
  | DW missing_entry => [1]
  | DW bad_span => [2]
  | _ => [3]
  end.

(* 1 and 512 = 0x0200 are absent. *)
Definition cases : list (list nat) :=
  flat_map (fun ev => flat_map (fun off => map (fun len =>
    [ev; off; len] ++ outcome (admitQ p m pi c 10 (mkId 1) (mkId ev) off len None))
    (seq 0 6)) (seq 0 6)) [2; 3; 258; 4; 1; 512].

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in map (fun ex => fst ex :: snd ex) texts.
Eval vm_compute in cases.
