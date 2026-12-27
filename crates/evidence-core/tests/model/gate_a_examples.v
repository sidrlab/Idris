(* SPDX-License-Identifier: MPL-2.0 *)
(* The examples of docs/specs/evidence-core-examples.md for the whole unit: the
   answers of GateA.gate_a of the accepted model. The data are those of
   admit_q_examples.v with one fault at a time. No theorem is stated here. Run
   by generate.sh. *)
From Stdlib Require Import List Arith Bool String.
From Idris Require Import Types PolicyTypes W2Types GateA.
From Examples Require Import admit_q_examples.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition unit_reason (w : Reason) : string :=
  match w with
  | malformed_unit => "malformed_unit" | invalid_snapshot => "invalid_snapshot"
  | invalid_policy => "invalid_policy" | stale_policy => "stale_policy"
  | invalid_unit => "invalid_unit" | _ => "unexpected"
  end.
Definition item (i : Item) : string :=
  "pid=" ++ num (id_nat (item_pid i)) ++ " " ++
  match item_kind i, item_dec i with
  | KQ, d => outcome d
  | KX tag, DW unsupported_type => "tag=" ++ num tag ++ " unsupported_type"
  | _, _ => "unexpected"
  end.
Definition unit (u : Unit) : string :=
  match u with
  | UnitW w => "withheld " ++ unit_reason w
  | UnitOk h l => concat " | " (("unit uid=" ++ num (id_nat (h_uid h)) ++ " kid=" ++
      num (id_nat (h_kid h)) ++ " ppid=" ++ num (id_nat (h_ppid h)) ++ " t=" ++ num (h_t h) ++
      " sel=" ++ some (option_map id_nat (c_sel (h_c h)))) :: map item l)
  end.

(* The decoder answers `sk` on every input; N_max = 4. *)
Definition gate (g : gbw_type) (m : Manifest) (pi : Policy) (t : nat) (sk : option Sk) : string :=
  unit (gate_a
    (mkGateParams (mkScheme 32) 4 g (fun _ => sk) (fun _ => None) (fun _ => None) (fun _ => mkId 77))
    (mkEnv m pi [] [] (c None) t) (mkRawUnit [] [])).

Definition q (pid ev off len : nat) (f : option nat) : SItem :=
  SQ (mkId pid) (mkId ev) off len (option_map (fun x => mkPageRequest (mkId x) false) f).
Definition x (pid tag : nat) : SItem := SX (mkId pid) tag [].
Definition sk (l : list SItem) : option Sk := Some (mkSk (mkId 500) l).
Definition one : option Sk := sk [q 1 1 0 6 None].
Definition twice : option Sk := sk [q 1 1 0 6 None; q 1 1 0 16 None].

Definition with_entries (l : list Entry) : Manifest :=
  mkManifest 1 (entries m ++ l) (anchors m).
Definition with_anchors (l : list Anchor) : Manifest :=
  mkManifest 1 (entries m) (anchors m ++ l).
(* One more entry, of the revision 20 unless said otherwise. *)
Definition more (rev : nat) (len : option nat) (obj base : nat) (l x : Text) (confirmed : list nat) : Entry :=
  mkEntry (mkId 7) (mkId rev) len (mkId obj) base x l [] confirmed (mkId 30).
Definition on (rev id off len : nat) : Anchor :=
  mkAnchor (mkId id) (mkId rev) off len (mkId 40) (mkId 7) [] verified (mkBasis 1 None (mkId 30)).
Definition book_of (len : option nat) : Entry := more 20 len 30 100 [] pen [].

Definition policy (from ttl : nat) (l : list Rule) : Policy :=
  mkPolicy (mkId 1) from ttl l [] [] [] [] [].
Definition allow (id from until : nat) : Rule :=
  mkRule (mkId id) AllowRule Any Any Any Any citation Any (mkId 1) from until.

(* An implementation of the boundaries that contradicts itself: the answer
   depends on the length of the window. *)
Definition torn : gbw_type := fun w _ _ _ => Some (List.length w =? 18).

Definition broken : Manifest := with_entries [entry 6 13 [32] phrase [46] []].

Definition units : list (string * string) :=
  [ (* units *)
    ("one quote", gate oracle m pi 50 one);
    ("four items", gate oracle m pi 50
      (sk [q 1 1 0 6 None; q 2 9 0 6 None; x 3 9; q 4 1 0 16 (Some 40)]));
    ("same items, other order", gate oracle m pi 50
      (sk [q 4 1 0 16 (Some 40); x 3 9; q 2 9 0 6 None; q 1 1 0 6 None]));
    ("same quote, two pids", gate oracle m pi 50 (sk [q 1 1 0 6 None; q 2 1 0 6 None]));
    ("page disputed", gate oracle m pi 50 (sk [q 1 1 0 6 (Some 43); q 2 1 0 6 None]));
    ("only a refusal", gate oracle m pi 50 (sk [q 1 9 0 6 None]));
    ("no items", gate oracle m pi 50 (sk []));
    ("last moment", gate oracle m pi 99 one);
    (* G1 *)
    ("not decoded", gate oracle m pi 50 None);
    (* G2 *)
    ("K1 entry twice", gate oracle broken pi 50 one);
    ("K1 anchor twice", gate oracle (with_anchors [anchor 51 90 17 40 7 verified]) pi 50 one);
    ("K3 left context before the start", gate oracle (with_entries [more 20 None 30 0 [32] pen []]) pi 50 one);
    ("K3 beyond the revision", gate oracle (with_entries [book_of (Some 105)]) pi 50 one);
    ("K3 up to the end of the revision", gate oracle (with_entries [book_of (Some 106)]) pi 50 one);
    ("K4 other scalar", gate oracle (with_entries [more 10 None 20 100 [] [1603] []]) pi 50 one);
    ("K4 other object", gate oracle (with_entries [more 10 None 21 100 [] pen []]) pi 50 one);
    ("K4 other length", gate oracle (with_entries
      [more 10 (Some 200) 20 100 [] pen []; mkEntry (mkId 8) (mkId 10) (Some 201) (mkId 20) 100 pen [] [] [] (mkId 30)]) pi 50 one);
    ("K4 window beyond a known length", gate oracle
      (mkManifest 1 (entries m ++ [more 10 (Some 110) 20 100 [] pen []]) []) pi 50 one);
    ("K4 the same, known length first", gate oracle
      (mkManifest 1 (more 10 (Some 110) 20 100 [] pen [] :: entries m) []) pi 50 one);
    ("K5 empty anchor", gate oracle (with_anchors [on 10 57 100 0]) pi 50 one);
    ("K5 no entry of the revision", gate oracle (with_anchors [on 21 57 100 6]) pi 50 one);
    ("K5 beyond the revision", gate oracle
      (mkManifest 1 (entries m ++ [book_of (Some 106)]) (anchors m ++ [on 20 57 100 7])) pi 50 one);
    ("K7 confirmed outside the text", gate oracle (with_entries [more 20 None 30 100 [] pen [107]]) pi 50 one);
    ("K7 confirmed inside a cluster", gate oracle (with_entries [more 20 None 30 100 [] pen [101]]) pi 50 one);
    ("K7 confirmed against another window", gate oracle (with_entries [more 10 None 20 101 [] [1614] [101]]) pi 50 one);
    ("K7 windows disagree", gate torn
      (mkManifest 1 [entry 1 10 [32] phrase [46] []; more 10 None 20 100 [] phrase []] []) pi 50 one);
    (* G3 *)
    ("rule number twice", gate oracle m (policy 0 100 [allow 1 0 90; allow 1 0 80]) 50 one);
    ("rule never in force", gate oracle m (policy 0 100 [allow 1 0 90; allow 2 60 60]) 50 one);
    ("policy of no duration", gate oracle m (policy 50 0 [allow 1 0 90]) 50 one);
    (* G4 *)
    ("policy ended", gate oracle m pi 100 one);
    ("policy not begun", gate oracle m (policy 51 100 [allow 1 0 90]) 50 one);
    ("policy just begun", gate oracle m (policy 50 100 [allow 1 0 90]) 50 one);
    (* G6 *)
    ("pid twice", gate oracle m pi 50 twice);
    ("five items", gate oracle m pi 50 (sk [x 1 9; x 2 9; x 3 9; x 4 9; x 5 9]));
    (* two reasons at once *)
    ("G1 before G2", gate oracle broken pi 50 None);
    ("G2 before G3", gate oracle broken (policy 0 0 []) 50 one);
    ("G3 before G4", gate oracle m (policy 0 100 [allow 1 60 60]) 100 one);
    ("G4 before G6", gate oracle m pi 100 twice) ].

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in concat (String (Ascii.ascii_of_nat 10) "")
  (map (fun u => fst u ++ " : " ++ snd u) units).
