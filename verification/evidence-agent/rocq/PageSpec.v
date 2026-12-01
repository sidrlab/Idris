(* A1-r5 §3.5. Coverage and consistency quantify over positions. *)
From Stdlib Require Import List Arith.
From Idris Require Import Types GenericSpec OrderInstances PolicyTypes PolicySpec.

Definition InSpan (start len p : nat) := start <= p < start + len.
Definition Live (m : Manifest) (pi : Policy) (t : Time) (rv : RevId) (f : FacId)
  (a : Anchor) : Prop :=
  In a (anchors m) /\ ast a = verified /\ ~ RevA pi (aid a) t /\
  arev a = rv /\ fac a = f.

Section Range.
Context (m : Manifest) (pi : Policy) (t : Time) (rv : RevId) (f : FacId).

Definition PageAt (p : nat) (g : PageIdx) : Prop :=
  exists a, Live m pi t rv f a /\ InSpan (aoff a) (alen a) p /\ page a = g.
Definition Covered (s n : nat) : Prop :=
  forall p, InSpan s n p -> exists g, PageAt p g.
Definition PgCoh (s n : nat) : Prop :=
  forall p g h, InSpan s n p -> PageAt p g -> PageAt p h -> g = h.
Definition UsedSet (s n : nat) (x : AnchorId) : Prop :=
  exists a, Live m pi t rv f a /\ aid a = x /\
    exists p, InSpan (aoff a) (alen a) p /\ InSpan s n p.

Definition compress_pages (gs : list PageIdx) : list PageIdx :=
  compress (fun x y => Nat.eqb (id_nat x) (id_nat y)) gs.
Definition PagesRel (s n : nat) (ps : list PageIdx) : Prop :=
  exists gs, length gs = n /\
    (forall k g, nth_error gs k = Some g -> PageAt (s + k) g) /\
    ps = compress_pages gs.
End Range.
