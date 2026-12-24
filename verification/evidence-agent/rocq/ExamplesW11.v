(* W11. The readers on concrete strings. Bytes are written as numbers, digests
   take one byte (ℓ = 1) unless the scheme is a variable. *)
From Stdlib Require Import String List Arith Bool NArith Lia.
From Idris Require Import Types W2Types TextSpec TextAlg TextRefl GenericSpec AdmissibleA
  CodecSpec CodecAlg CodecTypesAlg CodecTypesRefl TheoremsCodec TheoremsObj.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque Nat.pow.

Definition s1 : Scheme := mkScheme 1.
Definition bs (l : list nat) : Bytes := map byte l.
Definition n8 (n : nat) : list nat := repeat 0 7 ++ [n].   (* BE_8(n) for n < 256 *)
Definition read (t : Ty) (l : list nat) : option (den t) := dec (prs s1 t) (bs l).

(* ---------- Ends of a string ---------- *)
Example ends : dec pU64 (bs (n8 5)) = Some 5 /\
  dec pU64 (bs (n8 5 ++ [0])) = None /\             (* a byte after the end *)
  dec pU64 (bs (repeat 0 7)) = None /\              (* the last byte is missing *)
  pU64 (bs (n8 5 ++ [0])) = Some (5, bs [0]).       (* the remainder is given back *)
Proof. vm_compute. auto. Qed.

(* ---------- Sets ---------- *)
(* Verified with fac = 4, without pages, with the given anchors. *)
Definition page_of (us : list nat) := read RPageSt ([1; 4] ++ n8 0 ++ n8 (length us) ++ us).
Example page_sets : page_of [1; 2] = Some (Verified (mkId 4) [] [mkId 1; mkId 2]) /\
  page_of [2; 1] = None /\ page_of [1; 1] = None /\ page_of [1; 2; 1] = None.
Proof. vm_compute. auto. Qed.
Definition entry (i : nat) : Entry :=
  mkEntry (mkId i) (mkId 0) None (mkId 0) 0 [98] [] [] [] (mkId 0).
Definition anchor (i : nat) : Anchor :=
  mkAnchor (mkId i) (mkId 0) 0 1 (mkId 0) (mkId 0) [] verified (mkBasis 0 None (mkId 0)).
Definition again (es : list Entry) (ans : list Anchor) : option Manifest :=
  dec (prs s1 RManifest) (enc (fmt s1 RManifest) (mkManifest 1 es ans)).
Example manifest_sets :
  again [entry 1; entry 2] [anchor 1; anchor 2] =
    Some (mkManifest 1 [entry 1; entry 2] [anchor 1; anchor 2]) /\
  again [entry 2; entry 1] [] = None /\ again [entry 1; entry 1] [] = None /\
  again [] [anchor 2; anchor 1] = None /\ again [] [anchor 1; anchor 1] = None.
Proof. vm_compute. auto. Qed.

(* ---------- Known and other tags ---------- *)
(* An item with pid = 1; the body of SQ⟨ev = 3, off = 0, len = 1, no claim⟩. *)
Definition frame (g : nat) (body : list nat) : list nat :=
  n8 g ++ n8 1 ++ n8 (length body) ++ body.
Definition sq_body : list nat := [3] ++ n8 0 ++ n8 1 ++ [0].
Example known_tags :
  read RSItem (frame 0 sq_body) = Some (SQ (mkId 1) (mkId 3) 0 1 None) /\
  read RSItem (frame 0 (sq_body ++ [0])) = None /\
  read RSItem (frame 0 (removelast sq_body)) = None /\ read RSItem (frame 0 [7]) = None /\
  read RSItem (frame 1 (n8 1)) = Some (ST (mkId 1) (mkId 1)) /\
  read RSItem (frame 1 (n8 1 ++ [0])) = None /\ read RSItem (frame 1 []) = None.
Proof. vm_compute. auto 10. Qed.
Example other_tags : read RSItem (frame 99 [7]) = Some (SX (mkId 1) 99 (bs [7])) /\
  read RSItem (frame 2 sq_body) = Some (SX (mkId 1) 2 (bs sq_body)).
Proof. vm_compute. auto. Qed.
Example skeletons :
  read RSk (n8 1 ++ n8 2 ++ frame 0 sq_body ++ frame 99 [7]) =
    Some (mkSk (mkId 1) [SQ (mkId 1) (mkId 3) 0 1 None; SX (mkId 1) 99 (bs [7])]) /\
  read RSk (n8 1 ++ n8 2 ++ frame 0 sq_body ++ frame 0 [7]) = None.
Proof. vm_compute. auto. Qed.

(* ---------- Borders of the fields, objects, digests ---------- *)
(* The same bytes 07 in the first field or in the second one. *)
Example borders : enc fBytes (bs [7]) ++ enc fBytes [] <> enc fBytes [] ++ enc fBytes (bs [7]).
Proof. vm_compute. discriminate. Qed.
(* ⟨1, ⟨⟩⟩ has the same bytes in input-O and in input-H, the objects differ. *)
Definition read_O (b : Bytes) : option (LabelTy LInputO) := dec (pObj s1 1 LInputO) b.
Example objects : let v : LabelTy LInputO := (1, []) in let w : LabelTy LInputH := (1, []) in
  enc (label_fmt s1 LInputO) v = enc (label_fmt s1 LInputH) w /\
  read_O (obj s1 1 LInputO v) = Some v /\
  read_O (obj s1 1 LInputH w) = None /\                  (* another label *)
  read_O (obj s1 2 LInputO v) = None /\                  (* another number of the scheme *)
  read_O (enc (fObj 1 "idris:e0:request" (label_fmt s1 LInputO)) v) = None /\ (* a reserved label *)
  read_O (obj s1 1 LInputO v ++ bs [0]) = None /\ read_O (removelast (obj s1 1 LInputO v)) = None.
Proof. vm_compute. auto 10. Qed.
(* A stand-in for Hash with one byte of output: the length of the string. The
   object is 8 + 17 bytes of the label, 8 of the number and 8 + 0 of the value. *)
Definition len_hash (b : Bytes) : Bytes := [byte (length b)].
Example digests : HashOk s1 len_hash /\ digest s1 len_hash 1 LSkeleton [] = 41 /\
  enc (dig s1) 41 = len_hash (obj s1 1 LSkeleton []).
Proof. split; [now intro b|split; vm_compute; reflexivity]. Qed.

(* ---------- The premises of the refusals can be met ---------- *)
(* Widths are decided in N: 2 ^ 64 is never computed in nat. *)
Lemma w64 n : (N.of_nat n < 2 ^ 64)%N -> bounded n.
Proof.
  intro H. unfold bounded, bounded_width.
  assert (E : (2 ^ 64)%N = N.of_nat (2 ^ 64)) by (rewrite Nat2N.inj_pow; reflexivity).
  rewrite E in H. lia.
Qed.
Lemma w8 n : (n <? 256) = true -> bounded_digest s1 n.
Proof. apply Nat.ltb_lt. Qed.
Local Ltac inside := lazymatch goal with
  | |- bounded _ => apply w64; vm_compute; reflexivity
  | |- bounded_digest s1 _ => apply w8; vm_compute; reflexivity
  | |- valid _ => apply validb_spec; vm_compute; reflexivity
  | |- _ /\ _ => split; inside
  | |- True => exact I
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor; inside
  | |- _ => progress cbn -[bounded bounded_digest valid utf8len]; inside
  end.
Example swapped_entries : forall r, prs s1 RManifest
  (enc (fmt s1 RManifest) (mkManifest 1 [entry 2; entry 1] [anchor 1]) ++ r) = None.
Proof.
  intro r. apply manifest_refused; [inside..|]. intros [[H _] _]. apply lexb_spec in H.
  vm_compute in H. discriminate.
Qed.
Example repeated_anchor : forall r, prs s1 RPageSt
  (enc (fmt s1 RPageSt) (Verified (mkId 4) [] [mkId 1; mkId 1]) ++ r) = None.
Proof.
  intro r. apply page_refused; [inside..|]. intros [H _]. exact (Nat.lt_irrefl 1 H).
Qed.
(* The body 07 is damaged for both known tags and any ℓ: the bodies of SQ take
   ℓ + 17 or 2·ℓ + 18 bytes, those of ST take 8. *)
Lemma damaged_07 s g pid : g = tag_SQ \/ g = tag_ST -> Damaged s (g, (pid, bs [7])).
Proof.
  intros [->| ->]; [left|right]; (split; [reflexivity|]).
  - intros [ev [off [len pr]]] _ E. apply (f_equal (@length Byte)) in E.
    rewrite sqbody_length in E. cbn [bs map length] in E. destruct pr; lia.
  - intros qr _ E. apply (f_equal (@length Byte)) in E. rewrite stbody_length in E. discriminate.
Qed.
Example damaged_items : forall s g r, g = tag_SQ \/ g = tag_ST ->
  prs s RSItem (enc fFrame (g, (mkId 1, bs [7])) ++ r) = None /\
  prs s RSk (enc (@sid UnitTag) (mkId 1) ++
    enc (fList fFrame) [(99, (mkId 1, bs [7])); (g, (mkId 1, bs [7]))] ++ r) = None.
Proof.
  intros s g r G. assert (D := damaged_07 s g (mkId 1) G).
  assert (K : Enc fFrame (g, (mkId 1, bs [7]))) by (destruct G as [->| ->]; inside).
  split.
  - now apply damaged_item_refused.
  - apply damaged_skeleton_refused; [inside| |now right; left].
    split; [inside|]. constructor; [inside|]. now constructor.
Qed.
