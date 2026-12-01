(* A1-r4 §3.2–3.4. WF_K is declarative; no Alg imports. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types TextSpec.
Definition lo (e : Entry) := base e - length (cl e).
Definition hi (e : Entry) := base e + length (txt e) + length (cr e).
Definition win (e : Entry) := cl e ++ txt e ++ cr e.
Definition sot (e : Entry) : Prop := length (cl e) = base e.
Definition eot (e : Entry) : Prop := rlen e = Some (hi e).
Definition sotb (e : Entry) := length (cl e) =? base e.
Definition eotb (e : Entry) :=
  match rlen e with Some n => n =? hi e | None => false end.
Definition at_pos (e : Entry) (p : nat) : option nat :=
  if (lo e <=? p) && (p <? hi e) then nth_error (win e) (p - lo e) else None.
Definition ask (g : gbw_type) (e : Entry) (p : nat) :=
  g (win e) (sotb e) (eotb e) (p - lo e).
Definition K1 (m : Manifest) :=
  NoDup (map eid (entries m)) /\ NoDup (map aid (anchors m)).
Definition K2 (m : Manifest) :=
  forall e, In e (entries m) -> valid (txt e) /\ valid (cl e) /\ valid (cr e).
Definition K3 (m : Manifest) :=
  forall e, In e (entries m) -> length (cl e) <= base e /\ bounded (hi e) /\
  (forall L, rlen e = Some L -> hi e <= L).
Definition K4 (m : Manifest) :=
  forall e f, In e (entries m) -> In f (entries m) -> erev e = erev f ->
  eobj e = eobj f /\
  (forall L, rlen e = Some L -> hi f <= L /\
    (forall L', rlen f = Some L' -> L = L')) /\
  (forall p x y, at_pos e p = Some x -> at_pos f p = Some y -> x = y).
Definition K5 (m : Manifest) :=
  forall a, In a (anchors m) -> 1 <= alen a /\ bounded (aoff a + alen a) /\
  (exists e, In e (entries m) /\ erev e = arev a) /\
  (forall e L, In e (entries m) -> erev e = arev a -> rlen e = Some L ->
    aoff a + alen a <= L).
Definition K6 (_ : Manifest) : Prop := True.
Definition K7 (g : gbw_type) (m : Manifest) :=
  (forall e p, In e (entries m) -> In p (att e) ->
    base e <= p <= base e + length (txt e)) /\
  (forall e f p, In e (entries m) -> In f (entries m) -> erev e = erev f ->
    In p (att e) -> lo f <= p <= hi f -> ask g f p <> Some false) /\
  (forall e f p v v', In e (entries m) -> In f (entries m) -> erev e = erev f ->
    lo e <= p <= hi e -> lo f <= p <= hi f ->
    ask g e p = Some v -> ask g f p = Some v' -> v = v').
Definition option_bounded (P : nat -> Prop) (o : option nat) :=
  match o with Some n => P n | None => True end.
Definition bounded_entry (s : Scheme) (e : Entry) :=
  bounded_digest s (id_nat (eid e)) /\ bounded_digest s (id_nat (erev e)) /\
  option_bounded bounded (rlen e) /\ bounded_digest s (id_nat (eobj e)) /\
  bounded (base e) /\ bounded_text (txt e) /\ bounded_text (cl e) /\
  bounded_text (cr e) /\ bounded (length (att e)) /\ Forall bounded (att e) /\
  bounded_digest s (id_nat (orig e)).
Definition bounded_anchor (s : Scheme) (a : Anchor) :=
  bounded_digest s (id_nat (aid a)) /\ bounded_digest s (id_nat (arev a)) /\
  bounded (aoff a) /\ bounded (alen a) /\ bounded_digest s (id_nat (fac a)) /\
  bounded (id_nat (page a)) /\ bounded_text (label a) /\ bounded (method (basis a)) /\
  (match reviewer (basis a) with Some r => bounded (id_nat r) | None => True end) /\
  bounded_digest s (id_nat (prov (basis a))).
Definition K8 (s : Scheme) (m : Manifest) :=
  bounded (schema m) /\ bounded (length (entries m)) /\
  bounded (length (anchors m)) /\ Forall (bounded_entry s) (entries m) /\
  Forall (bounded_anchor s) (anchors m).
Definition WF_K (s : Scheme) (g : gbw_type) (m : Manifest) :=
  K1 m /\ K2 m /\ K3 m /\ K4 m /\ K5 m /\ K6 m /\ K7 g m /\ K8 s m.
