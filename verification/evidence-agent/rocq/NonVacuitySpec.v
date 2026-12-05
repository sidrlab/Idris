(* A1-r5 §13.5: the non-vacuity hypotheses NV-GB, NV-FR, NV-DEC, NV-SIG and
   the witness set 𝒲, verbatim. Declarative layer: no Alg, Refl or GateA.
   The hypotheses are predicates on the parameters; they enter NV_a as
   premises, never as axioms. *)
From Stdlib Require Import List.
From Idris Require Import Types PolicyTypes W2Types TextSpec.
Import ListNotations.

(* [NV-GB] GB1/GB2 of UAX #29 at the edges of a nonempty valid window. *)
Definition NV_GB (p : GateParams) : Prop :=
  (forall W be, W <> [] -> valid W -> gp_gbw p W true be 0 = Some true) /\
  (forall W bs, W <> [] -> valid W -> gp_gbw p W bs true (length W) = Some true).

(* [NV-FR] The edge of a fragment without context is not decided by the
   window: gbw(⟨U+0628⟩, false, true, 0) = None; U+0628 = 1576. *)
Definition NV_FR (p : GateParams) : Prop :=
  gp_gbw p [1576] false true 0 = None.

(* [𝒲] SQ⟨pid, ev, off, len, preq⟩, ST⟨pid, qref⟩, PageRequest⟨fac, fallback⟩,
   TP⟨proc, tlang⟩, Seg⟨off, len, tgt⟩; U+0062 = 98. *)
Definition sk1 : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 None; ST (mkId 2) (mkId 1)].
Definition sk2 : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 1) 0 1 (Some (mkPageRequest (mkId 40) false));
                 ST (mkId 2) (mkId 1)].
Definition sk3 : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 3) 0 1 None].
Definition sk4 : Sk :=
  mkSk (mkId 1) [SQ (mkId 1) (mkId 4) 0 2 (Some (mkPageRequest (mkId 40) false))].
Definition tp0 : TP := mkTP (mkId 9) (mkId 2).
Definition gs0 : list Seg := [mkSeg 0 1 [98]].

(* [NV-DEC] The decoders reach the values of 𝒲. *)
Definition NV_DEC (p : GateParams) : Prop :=
  (forall x, In x [sk1; sk2; sk3; sk4] -> exists b, gp_dec_sk p b = Some x) /\
  (exists b, gp_dec_tp p b = Some tp0) /\
  (exists b, gp_parseT p b = Some gs0).

(* [NV-SIG, E0b] sig_ok and ReportCore are defined only in §14.1 (E0b, not
   frozen) and are not parameters of E0a. Owner decision 2026-12-05
   (W7_STATUS.md): NV-SIG is stated for an arbitrary core type C; in W9
   C := ReportCore. *)
Definition NV_SIG {C : Type} (sig_ok : KeyId -> C -> Bytes -> bool) : Prop :=
  exists k, forall c : C, exists s, sig_ok k c s = true.
