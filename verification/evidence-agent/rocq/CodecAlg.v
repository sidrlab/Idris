(* W11. Strict reading of the format of CodecSpec: numbers, strings, UTF-8 and
   the combinators. A reader takes a value from the start of a string and gives
   the remainder; what is not the encoding of a value of Enc is refused, not
   repaired. The readers of the registry types are in CodecTypesAlg. *)
From Stdlib Require Import List Arith Bool.
From Idris Require Import Types TextAlg CodecSpec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Abbreviation parser A := (Bytes -> option (A * Bytes)) (only parsing).
(* The whole string: a value with a remainder is refused. *)
Definition dec {A} (p : parser A) (b : Bytes) : option A :=
  match p b with Some (v, []) => Some v | _ => None end.

(* ---------- Sequence ---------- *)
Definition bind {A B} (x : option (A * Bytes)) (f : A -> parser B) : option (B * Bytes) :=
  match x with Some (v, r) => f v r | None => None end.
Definition pRet {A} (v : A) : parser A := fun b => Some (v, b).
Definition pOn {A B} (g : B -> A) (p : parser B) : parser A :=
  fun b => bind (p b) (fun v => pRet (g v)).
Definition pIf {A} (t : A -> bool) (p : parser A) : parser A :=
  fun b => bind (p b) (fun v r => if t v then Some (v, r) else None).
Definition pPair {A B} (p : parser A) (q : parser B) : parser (A * B) :=
  fun b => bind (p b) (fun x => pOn (pair x) q).

(* ---------- Numbers and Bytes ---------- *)
(* The first k bytes; None if the string is shorter. *)
Fixpoint take (k : nat) (b : Bytes) : option (Bytes * Bytes) :=
  match k, b with
  | 0, _ => Some ([], b)
  | S j, x :: r => match take j r with Some (h, t) => Some (x :: h, t) | None => None end
  | S _, [] => None
  end.
Definition pNat (k : nat) : parser nat := pOn be_value (take k).
Definition pBytes : parser Bytes := fun b => bind (pNat 8 b) take.

(* ---------- Comparison of strings ---------- *)
Fixpoint beqb (x y : Bytes) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => (byte_nat a =? byte_nat b) && beqb x' y'
  | _, _ => false
  end.
(* LexLt. *)
Fixpoint lexb (x y : Bytes) : bool :=
  match x, y with
  | [], _ :: _ => true
  | _, [] => false
  | a :: x', b :: y' =>
      (byte_nat a <? byte_nat b) || ((byte_nat a =? byte_nat b) && lexb x' y')
  end.
(* A fixed string, then a value. *)
Definition pLit {A} (h : Bytes) (p : parser A) : parser A := fun b =>
  bind (take (length h) b) (fun x r => if beqb x h then p r else None).

(* ---------- Lists and sets ---------- *)
Fixpoint pN {A} (p : parser A) (n : nat) : parser (list A) :=
  match n with
  | 0 => pRet []
  | S m => fun b => bind (p b) (fun x => pOn (cons x) (pN p m))
  end.
Definition pList {A} (p : parser A) : parser (list A) := fun b => bind (pNat 8 b) (pN p).
Fixpoint incr {A} (lt : A -> A -> bool) (l : list A) : bool :=
  match l with x :: (y :: _) as t => lt x y && incr lt t | _ => true end.
Definition pSet {A} (lt : A -> A -> bool) (p : parser A) : parser (list A) :=
  pIf (incr lt) (pList p).

(* ---------- Sums ---------- *)
(* The first byte is the place of the constructor in the list of readers of
   the arguments. A number past the end of the list is refused. *)
Definition pAlt {A} (alts : list (parser A)) : parser A := fun b =>
  match b with
  | [] => None
  | x :: r => match nth_error alts (byte_nat x) with Some p => p r | None => None end
  end.
(* Constructors without arguments, in the order of their numbers. *)
Definition pEnum {A} (all : list A) : parser A := pAlt (map pRet all).

(* ---------- UTF-8 ---------- *)
(* The first byte gives the width. The value counts only if it is a scalar and
   its own encoding is the string that has been read: this refuses surrogates,
   overlong forms and wrong continuation bytes. *)
Definition sc_width (a : nat) : nat :=
  if a <? 128 then 1 else if a <? 224 then 2 else if a <? 240 then 3 else 4.
Definition sc_value (h : Bytes) : nat :=
  match map byte_nat h with
  | [a] => a
  | [a; x] => (a - 192) * 64 + (x - 128)
  | [a; x; y] => (a - 224) * 4096 + (x - 128) * 64 + (y - 128)
  | [a; x; y; w] => (a - 240) * 262144 + (x - 128) * 4096 + (y - 128) * 64 + (w - 128)
  | _ => 0
  end.
Definition pScalarN (n : nat) : parser nat := fun b => bind (take n b) (fun h r =>
  if scalarb (sc_value h) && beqb (utf8_scalar (sc_value h)) h
  then Some (sc_value h, r) else None).
Definition pScalar : parser nat := fun b =>
  match b with [] => None | a :: _ => pScalarN (sc_width (byte_nat a)) b end.
(* All scalars of a string. Each takes at least one byte, so the length of the
   string is enough fuel. *)
Fixpoint scalars (fuel : nat) (b : Bytes) : option Text :=
  match b, fuel with
  | [], _ => Some []
  | _ :: _, 0 => None
  | _ :: _, S f => match pScalar b with
                   | Some (c, r) => option_map (cons c) (scalars f r)
                   | None => None
                   end
  end.
Definition pText : parser Text := fun b => bind (pBytes b) (fun h r =>
  match scalars (length h) h with Some x => Some (x, r) | None => None end).
