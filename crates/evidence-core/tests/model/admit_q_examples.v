(* SPDX-License-Identifier: MPL-2.0 *)
(* The examples of the section admitQ of docs/specs/evidence-core.md: the
   answers of GateA.admitQ of the accepted model. Synthetic data. No theorem is
   stated here. Run by generate.sh. *)
From Stdlib Require Import List Arith Bool String DecimalString.
From Idris Require Import Types PolicyTypes W2Types ManifestAlg PolicyAlg InputAlg GateA.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(* A teaching oracle, enough for this text and not the rules of UAX #29: a
   vowel mark never begins a cluster, every other scalar does; at an edge of the
   window that is not an edge of the revision the answer is None. *)
Definition mark (c : nat) : bool := (1611 <=? c) && (c <=? 1618).
Definition oracle : gbw_type := fun w sot eot j =>
  if j =? 0 then (if sot then Some true else None)
  else match nth_error w j with
  | Some x => Some (negb (mark x))
  | None => if (j =? List.length w) && eot then Some true else None
  end.

(* qaf fatha lam fatha meem dammatan, space, waw fatha kaf kasra teh fatha alef
   beh dammatan: "a pen and a book", 6 + 1 + 9 scalars. *)
Definition pen : Text := [1602; 1614; 1604; 1614; 1605; 1612].
Definition book : Text := [1608; 1614; 1603; 1616; 1578; 1614; 1575; 1576; 1612].
Definition phrase : Text := (pen ++ [32] ++ book)%list.

Definition entry (id rev : nat) (l x r : Text) (confirmed : list nat) : Entry :=
  mkEntry (mkId id) (mkId rev) None (mkId (rev + 10)) 100 x l r confirmed (mkId 30).
Definition anchor (id off len f p : nat) (s : AnchorStatus) : Anchor :=
  mkAnchor (mkId id) (mkId 10) off len (mkId f) (mkId p) [] s (mkBasis 1 None (mkId 30)).
Definition m : Manifest := mkManifest 1
  [ entry 1 10 [32] phrase [46] [];   (* with a scalar of context on each side *)
    entry 2 10 [] pen [] [106];       (* without context, the end is confirmed *)
    entry 3 10 [32] phrase [46] [];   (* revoked since 40 *)
    entry 4 11 [32] phrase [46] [];   (* a revision with a Deny *)
    entry 5 12 [32] phrase [46] [];   (* a revision revoked since 45 *)
    entry 6 13 [32] phrase [46] [] ]  (* a revision without a rule *)
  [ anchor 51 90 17 40 7 verified; anchor 52 107 93 40 8 verified;
    anchor 53 90 100 41 7 candidate;
    anchor 54 90 13 42 7 verified;
    anchor 55 90 20 43 1 verified; anchor 56 104 16 43 2 verified ].

Definition pi : Policy := mkPolicy (mkId 1) 0 100
  [ mkRule (mkId 1) AllowRule Any (OneOf [mkId 10; mkId 11; mkId 12]) Any Any citation Any
      (mkId 1) 0 90;
    mkRule (mkId 2) DenyRule Any (OneOf [mkId 11]) Any Any citation Any (mkId 2) 0 90 ]
  [] [(mkId 12, 45)] [(mkId 3, 40)] [(mkId 52, 70)] [].

Definition c (sel : option nat) : RequestContext :=
  mkContext (mkId 1) (mkId 1) (mkId 1) (mkId 1) (option_map mkId sel).
Definition p : GateParams := mkGateParams (mkScheme 32) 100 oracle
  (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => mkId 1).

Definition num (n : nat) : string := NilEmpty.string_of_uint (Nat.to_uint n).
Definition nums (l : list nat) : string := concat "," (map num l).
Definition reason (w : Reason) : string :=
  match w with
  | missing_entry => "missing_entry" | evidence_revoked => "evidence_revoked"
  | bad_span => "bad_span" | unverified_boundary => "unverified_boundary"
  | context_mismatch => "context_mismatch" | permission_denied => "permission_denied"
  | permission_unknown => "permission_unknown" | permission_revoked => "permission_revoked"
  | unverified_page => "unverified_page" | _ => "unexpected"
  end.
Definition page_state (s : PageSt) : string :=
  match s with
  | NoClaim => "no_claim"
  | TextOnly f => "text_only fac=" ++ num (id_nat f)
  | Verified f ps ids => "verified fac=" ++ num (id_nat f) ++ " pages=" ++
      nums (map id_nat ps) ++ " anchors=" ++ nums (map id_nat ids)
  end.
Definition outcome (d : Decision) : string :=
  match d with
  | DQ q => "quote aoff=" ++ num (q_aoff q) ++ " vu=" ++ num (q_vu q) ++ " " ++
      page_state (q_page q) ++ " txt=" ++ nums (q_txt q)
  | DW w => reason w
  | DT _ => "unexpected"
  end.
Definition some (o : option nat) : string := match o with Some n => num n | None => "-" end.
Definition case (t : nat) (sel : option nat) (ev off len : nat) (f : option (nat * bool)) : string :=
  "t=" ++ num t ++ " sel=" ++ some sel ++ " ev=" ++ num ev ++ " off=" ++ num off ++
  " len=" ++ num len ++ " fac=" ++ some (option_map fst f) ++
  " fb=" ++ match f with Some (_, true) => "yes" | Some (_, false) => "no" | None => "-" end ++
  " : " ++ outcome (admitQ p m pi (c sel) t (mkId 1) (mkId ev) off len
    (option_map (fun x => mkPageRequest (mkId (fst x)) (snd x)) f)).

(* The checks G2-G5 before admitQ accept all this at every moment used below. *)
Definition gate_accepts : string :=
  if wf_K (mkScheme 32) oracle m && wf_policy (mkScheme 32) pi &&
     wf_c (mkScheme 32) (c None) && wf_c (mkScheme 32) (c (Some 10)) &&
     forallb (fresh pi) [50; 70; 89; 90]
  then "G2-G5 accept" else "unexpected".

Definition cases : list string :=
  [ (* quotes *)
    case 50 None 1 0 6 None;
    case 50 None 1 0 6 (Some (40, false));
    case 50 None 1 0 16 (Some (40, false));
    case 50 None 1 0 6 (Some (41, true));
    case 50 None 2 2 4 None;
    (* each reason *)
    case 50 None 9 0 6 None;
    case 50 None 3 0 6 None;
    case 50 None 1 0 0 None;
    case 50 None 1 7 10 None;
    case 50 None 1 0 1 None;
    case 50 None 2 0 6 None;
    case 50 (Some 10) 4 0 6 None;
    case 50 None 4 0 6 None;
    case 50 None 6 0 6 None;
    case 50 None 5 0 6 None;
    case 50 None 1 0 6 (Some (41, false));
    case 50 None 1 0 6 (Some (42, false));
    case 50 None 1 0 6 (Some (43, false));
    (* two reasons at once *)
    case 50 None 3 0 0 None;
    case 50 None 2 0 1 None;
    case 50 None 1 0 1 (Some (41, false));
    (* time *)
    case 70 None 1 0 16 (Some (40, false));
    case 70 None 1 0 6 (Some (40, false));
    case 89 None 1 0 6 None;
    case 90 None 1 0 6 None ].

Set Printing Width 1000000.
Set Printing Depth 1000000.
Eval vm_compute in concat (String (Ascii.ascii_of_nat 10) "") (gate_accepts :: cases).
