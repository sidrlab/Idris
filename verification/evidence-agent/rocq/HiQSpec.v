(* Frozen A1-r5 §12.1: the high-integrity projection hiQ; §13.4: the shape of
   the groups of a view (T7-view; A1-r1, A1R-23). Specification layer: only the
   carriers and the §12.2 view (ViewSpec); no algorithm, reflection or gate
   modules.
   Naming. The element projection hi of §12.1 is hi_item: the name hi is the
   upper bound of an entry (ManifestSpec.hi, Def. 3.2). Its result ⟨pid, κ, Option
   Decision⟩ is the record HiItem with the fields in the §12.1 order; the result
   of hiQ is HiUnit with the constructors HW and HOk of §12.1. The pid of a
   block is pid_of: the field pid of QB, TB and XB, and the field pid : Option
   PropId of WB; the one type of both is Option PropId.
   shape is written here in the pair form of §13.4, not taken from the W5
   theorem module T5View: T5View.shape lists the pids of a group as one list
   head :: tail, and it is not part of the specification layer. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types ViewSpec.

(* §12.1, Def. 12.1. *)
Record HiItem := mkHiItem { hi_pid : PropId; hi_kind : Kind; hi_dec : option Decision }.
Inductive HiUnit := HW (why : Reason) | HOk (h : Header) (hi_items : list HiItem).

(* hi⟨pid, KQ, d⟩ keeps the full decision of Q; hi⟨pid, KT qr, d⟩ keeps the
   position and the Q basis of T and erases its decision; hi⟨pid, KX g, d⟩ keeps
   the decision. *)
Definition hi_item (i : Item) : HiItem :=
  match i with
  | mkItem pid KQ d => mkHiItem pid KQ (Some d)
  | mkItem pid (KT qr) _ => mkHiItem pid (KT qr) None
  | mkItem pid (KX g) d => mkHiItem pid (KX g) (Some d)
  end.

Definition hiQ (U : Unit) : HiUnit :=
  match U with
  | UnitW w => HW w
  | UnitOk h items => HOk h (map hi_item items)
  end.

(* §13.4, T7-view: shape(view U) := ⟨(pid of the head, map pid of the tail) | group⟩. *)
Definition pid_of (b : Block) : option PropId :=
  match b with
  | QB qb => Some (qb_pid qb)
  | TB tb => Some (tb_pid tb)
  | WB p _ _ => p
  | XB p _ => Some p
  end.

Definition shape (V : View) : list (option PropId * list (option PropId)) :=
  map (fun g => (pid_of (head g), map pid_of (tail g))) (snd V).
