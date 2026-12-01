(* A1-r4 §§2,3.2–3.4. W0 carriers only; later types are deferred. *)
From Stdlib Require Import List Arith Bool.
Inductive IdTag :=
| EvTag | AnchorTag | RevTag | ObjTag | FacTag | OriginTag
| ReviewerTag | PageTag | RuleTag | BasisTag | SubjTag | TerrTag
| PurpTag | LangTag | PropTag | UnitTag | ProvTag | ModelTag
| DigestTag | PolicyTag | RecTag | ReportTag | KeyTag | ProtoTag.
Inductive Id (tag : IdTag) : Type := mkId : nat -> Id tag.
Arguments mkId {tag} _.
Definition id_nat {tag} (x : Id tag) : nat :=
  match x with mkId n => n end.
Definition EvId := Id EvTag.
Definition AnchorId := Id AnchorTag.
Definition RevId := Id RevTag.
Definition ObjId := Id ObjTag.
Definition FacId := Id FacTag.
Definition OriginId := Id OriginTag.
Definition ReviewerId := Id ReviewerTag.
Definition PageIdx := Id PageTag.
Definition Text := list nat.
Definition Time := nat.
(* Intrinsic byte carrier: the boolean equality proof is constructive. *)
Record Byte := mkByte {
  byte_nat : nat;
  byte_bound : (byte_nat <? 256) = true
}.
Definition Bytes := list Byte.
Definition bytes_to_nats (bs : Bytes) : list nat := map byte_nat bs.
Record Entry := mkEntry {
  eid : EvId; erev : RevId; rlen : option nat; eobj : ObjId;
  base : nat; txt : Text; cl : Text; cr : Text;
  att : list nat; orig : OriginId
}.
Inductive AnchorStatus := verified | candidate | unavailable.
Record AnchorBasis := mkBasis {
  method : nat; reviewer : option ReviewerId; prov : OriginId
}.
Record Anchor := mkAnchor {
  aid : AnchorId; arev : RevId; aoff : nat; alen : nat;
  fac : FacId; page : PageIdx; label : Text;
  ast : AnchorStatus; basis : AnchorBasis
}.
Record Manifest := mkManifest {
  schema : nat; entries : list Entry; anchors : list Anchor
}.
(* Scheme constant, deliberately not fixed to the SHA-256 candidate. *)
Record Scheme := mkScheme { hash_bytes : nat }.
Definition gbw_type := Text -> bool -> bool -> nat -> option bool.
