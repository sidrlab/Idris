(* A1-r4 §3.4: finite independent decision procedure. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types TextSpec TextAlg ManifestSpec.
Definition id_eqb {tag} (x y : Id tag) : bool := id_nat x =? id_nat y.
Fixpoint nodupb {A : Type} (eqb : A -> A -> bool) (l : list A) : bool :=
  match l with
  | nil => true
  | x :: xs => negb (existsb (eqb x) xs) && nodupb eqb xs
  end.
Definition lookup (ev : EvId) (m : Manifest) : option Entry :=
  find (fun e => id_eqb ev (eid e)) (entries m).
Definition num_b := bounded_widthb 64.
Definition dig_b (s : Scheme) := bounded_widthb (8 * hash_bytes s).
Definition text_b (x : Text) :=
  num_b (length x) && (num_b (utf8len x) && forallb num_b x).
Definition opt_b {A : Type} (f : A -> bool) (o : option A) :=
  match o with Some v => f v | None => true end.
Definition entry_b (s : Scheme) (e : Entry) :=
  dig_b s (id_nat (eid e)) &&
  (dig_b s (id_nat (erev e)) &&
  (opt_b num_b (rlen e) &&
  (dig_b s (id_nat (eobj e)) &&
  (num_b (base e) &&
  (text_b (txt e) && (text_b (cl e) && (text_b (cr e) &&
  (num_b (length (att e)) && (forallb num_b (att e) &&
   dig_b s (id_nat (orig e))))))))))).
Definition anchor_b (s : Scheme) (a : Anchor) :=
  dig_b s (id_nat (aid a)) &&
  (dig_b s (id_nat (arev a)) &&
  (num_b (aoff a) && (num_b (alen a) &&
  (dig_b s (id_nat (fac a)) && (num_b (id_nat (page a)) &&
  (text_b (label a) && (num_b (method (basis a)) &&
  (opt_b (fun r => num_b (id_nat r)) (reviewer (basis a)) &&
   dig_b s (id_nat (prov (basis a))))))))))).
Definition pairb {A : Type} (p : A -> A -> bool) (l : list A) :=
  forallb (fun x => forallb (p x) l) l.
Definition inside_closed (e : Entry) (p : nat) :=
  (lo e <=? p) && (p <=? hi e).
Definition agree_at (e f : Entry) (p : nat) :=
  match at_pos e p, at_pos f p with
  | Some x, Some y => x =? y
  | _, _ => true
  end.
Definition agree_answer (g : gbw_type) (e f : Entry) (p : nat) :=
  match ask g e p, ask g f p with
  | Some v, Some w => Bool.eqb v w
  | _, _ => true
  end.
Definition not_false (o : option bool) :=
  match o with Some false => false | _ => true end.
Definition k1b (m : Manifest) :=
  nodupb id_eqb (map eid (entries m)) && nodupb id_eqb (map aid (anchors m)).
Definition k2b (m : Manifest) :=
  forallb (fun e => validb (txt e) && (validb (cl e) && validb (cr e))) (entries m).
Definition k3b (m : Manifest) :=
  forallb (fun e => (length (cl e) <=? base e) &&
    (num_b (hi e) && opt_b (fun L => hi e <=? L) (rlen e))) (entries m).
Definition k4pair (e f : Entry) :=
  if id_eqb (erev e) (erev f) then
    id_eqb (eobj e) (eobj f) &&
    (opt_b (fun L => (hi f <=? L) && opt_b (Nat.eqb L) (rlen f)) (rlen e) &&
     forallb (agree_at e f) (seq (lo e) (hi e-lo e)))
  else true.
Definition k4b (m : Manifest) := pairb k4pair (entries m).
Definition k5b (m : Manifest) :=
  forallb (fun a =>
    (1 <=? alen a) && (num_b (aoff a + alen a) &&
    (existsb (fun e => id_eqb (erev e) (arev a)) (entries m) &&
     forallb (fun e => if id_eqb (erev e) (arev a) then
       opt_b (fun L => aoff a + alen a <=? L) (rlen e) else true) (entries m))))
    (anchors m).
Definition k6b (_ : Manifest) := true.
Definition k7a (m : Manifest) :=
  forallb (fun e => forallb (fun p =>
    (base e <=? p) && (p <=? base e + length (txt e))) (att e)) (entries m).
Definition k7bpair (g : gbw_type) (e f : Entry) :=
  if id_eqb (erev e) (erev f) then
    forallb (fun p => if inside_closed f p then not_false (ask g f p) else true) (att e)
  else true.
Definition k7cpair (g : gbw_type) (e f : Entry) :=
  if id_eqb (erev e) (erev f) then
    forallb (fun p => if inside_closed f p then agree_answer g e f p else true)
      (seq (lo e) (S (hi e-lo e)))
  else true.
Definition k7b (g : gbw_type) (m : Manifest) :=
  k7a m && (pairb (k7bpair g) (entries m) && pairb (k7cpair g) (entries m)).
Definition k8b (s : Scheme) (m : Manifest) :=
  num_b (schema m) && (num_b (length (entries m)) &&
  (num_b (length (anchors m)) &&
   (forallb (entry_b s) (entries m) && forallb (anchor_b s) (anchors m)))).
Definition wf_K (s : Scheme) (g : gbw_type) (m : Manifest) :=
  k1b m && (k2b m && (k3b m && (k4b m && (k5b m &&
  (k6b m && (k7b g m && k8b s m)))))).
