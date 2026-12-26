(* SPDX-License-Identifier: MPL-2.0 *)
(* The types that gen/IdrisEvidenceCore_TypesExternal_Template.v leaves open. Trusted, see
   ../LIBRARY.md. *)
Require Import Primitives.
Import Primitives.
Module IdrisEvidenceCore_TypesExternal.

(* core::slice::iter::Iter: the elements not yet returned, in order. *)
Definition core_slice_iter_Iter_t (T : Type) : Type := list T.

End IdrisEvidenceCore_TypesExternal.
