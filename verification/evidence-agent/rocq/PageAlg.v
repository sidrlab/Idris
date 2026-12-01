(* A1-r5 §10.2. Enumerate positions and require agreement with the first page. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types OrderInstances GenericAlg ManifestAlg PolicyTypes PolicyAlg PageSpec.
Import ListNotations.

Definition verifiedb (a : Anchor) : bool :=
  match ast a with verified => true | _ => false end.
Definition liveb (pi : Policy) (t : Time) (rv : RevId) (f : FacId) (a : Anchor) : bool :=
  verifiedb a && (negb (revAb pi (aid a) t) &&
  (id_eqb (arev a) rv && id_eqb (fac a) f)).
Definition spanb (s n p : nat) := (s <=? p) && (p <? s + n).
Definition overlapsb (s n : nat) (a : Anchor) :=
  Nat.max (aoff a) s <? Nat.min (aoff a + alen a) (s + n).
Definition intersecting (m : Manifest) (pi : Policy) (t : Time) (rv : RevId)
  (f : FacId) (s n : nat) :=
  filter (fun a => liveb pi t rv f a && overlapsb s n a) (anchors m).
Definition used (m : Manifest) (pi : Policy) (t : Time) (rv : RevId)
  (f : FacId) (s n : nat) : list AnchorId :=
  sort_uniq (IdOrder AnchorTag) (map aid (intersecting m pi t rv f s n)).

Definition pages_at (anchors : list Anchor) (p : nat) : list PageIdx :=
  map page (filter (fun a => spanb (aoff a) (alen a) p) anchors).
Definition choose_page (anchors : list Anchor) (p : nat) : option PageIdx :=
  match pages_at anchors p with
  | [] => None
  | g :: gs => if forallb (id_eqb g) gs then Some g else None
  end.
Fixpoint choose_pages (anchors : list Anchor) (s n : nat) : option (list PageIdx) :=
  match n with
  | 0 => Some []
  | S count =>
      match choose_page anchors s, choose_pages anchors (S s) count with
      | Some g, Some gs => Some (g :: gs)
      | _, _ => None
      end
  end.
Definition cover (m : Manifest) (pi : Policy) (t : Time) (rv : RevId)
  (f : FacId) (s n : nat) : option (list PageIdx * list AnchorId) :=
  match choose_pages (intersecting m pi t rv f s n) s n with
  | Some gs => Some (compress_pages gs, used m pi t rv f s n)
  | None => None
  end.
