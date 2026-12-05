(* Parameterized mutant copies of W8.
   W6-R-05: the copies hi_item_keeps, release_withholdO, release_payloadQ,
   release_neighbor and view_tail_by_decision of ExamplesW6 are instances of one
   parameterized definition each, as gate_lq and release_vu are in ExamplesW6.
   At the identity parameter the definition is the original (the _id lemmas);
   at the mutant parameter it is the ExamplesW6 copy (the copy lemmas). The
   same definitions also give the mutants that W8 adds to the scenario: Q
   withheld when H is not empty (W6-R-02), a TB under the wrong QB ((f2)) and
   groups in reverse order ((f5)) (W5-R-01). reviews/w8/LinkW8.v connects the
   text mutants of the scenarios to these definitions. ExamplesW6 is not
   changed. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types InputSpec GateA ViewSpec HiQSpec ExamplesW6.
Import ListNotations.

(* ---------- §12.1 hi with the image of the decision of T as a parameter ---------- *)

Definition hi_item_x (fT : Decision -> option Decision) (i : Item) : HiItem :=
  match i with
  | mkItem pid KQ d => mkHiItem pid KQ (Some d)
  | mkItem pid (KT qr) d => mkHiItem pid (KT qr) (fT d)
  | mkItem pid (KX g) d => mkHiItem pid (KX g) (Some d)
  end.
Definition hiQ_x (fT : Decision -> option Decision) (U : Unit) : HiUnit :=
  match U with UnitW w => HW w | UnitOk h items => HOk h (map (hi_item_x fT) items) end.

(* The original erases the decision of T; the mutant keeps it. *)
Definition fT_id (d : Decision) : option Decision := None.
Definition fT_keeps (d : Decision) : option Decision := Some d.

Lemma hi_item_x_id : forall i, hi_item_x fT_id i = hi_item i.
Proof. reflexivity. Qed.
Lemma hiQ_x_id : forall U, hiQ_x fT_id U = hiQ U.
Proof. reflexivity. Qed.
Lemma hi_item_x_keeps : forall i, hi_item_x fT_keeps i = hi_item_keeps i.
Proof. reflexivity. Qed.
Lemma hiQ_x_keeps : forall U, hiQ_x fT_keeps U = hiQ_keeps U.
Proof. reflexivity. Qed.

(* ---------- G8 release with the decision of a planned Q as a parameter ---------- *)

(* fQ receives the inputs of release_item and the planned decision d of Q. *)
Definition release_x (fQ : GateParams -> Env -> Payload -> QR -> Decision -> Decision)
    (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (s : PlannedItem) : Item :=
  match s with
  | PlannedQ id d => mkItem id KQ (fQ p e payload qs d)
  | PlannedT id qr => mkItem id (KT qr) (admitT p e payload qs id qr)
  | PlannedX id tag => mkItem id (KX tag) (DW unsupported_type)
  end.

Definition fQ_id (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (d : Decision) := d.
(* A1-F05: Q withheld by the content of a response in O (target T7). *)
Definition fQ_withholdO (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (d : Decision) :=
  if existsb (fun r => match rec_resp r with [] => false | _ => true end) (env_o e)
  then DW permission_denied else d.
(* The decision of Q depends on the payload (target T7). *)
Definition fQ_payloadQ (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (d : Decision) :=
  match payload with [] => d | _ => DW W2Types.malformed_payload end.
(* The decision of Q depends on another element of the unit (target L13_4_1). *)
Definition fQ_neighbor (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (d : Decision) :=
  match qs with (_, DW w) :: _ => DW w | _ => d end.
(* W6-R-02, A1R-15: Q withheld when the history H is not empty (target T7). *)
Definition fQ_withholdH (p : GateParams) (e : Env) (payload : Payload) (qs : QR) (d : Decision) :=
  match env_h e with [] => d | _ => DW permission_denied end.

Lemma release_x_id : forall p e payload qs s,
  release_x fQ_id p e payload qs s = release_item p e payload qs s.
Proof. reflexivity. Qed.
Lemma gate_x_id : forall p e u, gate_rel (release_x fQ_id) p e u = gate_a p e u.
Proof. reflexivity. Qed.
Lemma release_x_withholdO : forall p e payload qs s,
  release_x fQ_withholdO p e payload qs s = release_withholdO p e payload qs s.
Proof. reflexivity. Qed.
Lemma release_x_payloadQ : forall p e payload qs s,
  release_x fQ_payloadQ p e payload qs s = release_payloadQ p e payload qs s.
Proof. reflexivity. Qed.
Lemma release_x_neighbor : forall p e payload qs s,
  release_x fQ_neighbor p e payload qs s = release_neighbor p e payload qs s.
Proof. reflexivity. Qed.

(* ---------- §12.2 view with the tail filter and the head order as parameters ---------- *)

Definition view_with_x (tl : PropId -> Item -> bool) (ord : list Item -> list Item)
    (b : Item -> Block) (U : Unit) : View :=
  match U with
  | UnitW w => (None, [mkGroup (WB None None w) []])
  | UnitOk h items =>
      (Some h, map (fun i => mkGroup (b i) (map b (filter (tl (item_pid i)) items)))
                   (ord (filter is_head items)))
  end.

Definition ord_id (l : list Item) : list Item := l.
(* T7-view mutant of W6: the tail follows the decision of T, not the kind. *)
Definition tl_by_decision (p : PropId) (j : Item) : bool :=
  refers_to p j && match item_dec j with DT _ => true | _ => false end.
(* (f2) mutant: a T is in the group of every Q head except the one it refers to. *)
Definition tl_negated (p : PropId) (j : Item) : bool :=
  match item_kind j with
  | KT qr => if id_eq_dec qr p then false else true
  | _ => false
  end.
(* (f5) mutant: the groups in reverse order. *)
Definition ord_rev (l : list Item) : list Item := rev l.

Lemma view_with_x_id : forall b U, view_with_x refers_to ord_id b U = view_with b U.
Proof. reflexivity. Qed.
Lemma view_x_id : forall U, view_with_x refers_to ord_id blk U = view U.
Proof. reflexivity. Qed.
Lemma view_x_by_decision : forall U,
  view_with_x tl_by_decision ord_id blk U = view_tail_by_decision U.
Proof. reflexivity. Qed.
