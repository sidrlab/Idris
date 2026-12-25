(* SPDX-License-Identifier: MPL-2.0 *)
(* Assumption audit of W12: every lemma, theorem and example of proofs/. Each must be closed
   under the global context. *)
Require Import ReprProofs LookupProofs ExamplesRepr ExamplesLookup.
Print Assumptions content_inj.
Print Assumptions to_Z_bounds.
Print Assumptions num_inj.
Print Assumptions char_nonneg.
Print Assumptions char_inj.
Print Assumptions map_inj.
Print Assumptions option_map_inj.
Print Assumptions be_Z_inj.
Print Assumptions be_Z_nonneg.
Print Assumptions array_length.
Print Assumptions R1_digest_holds.
Print Assumptions absDigest_inj.
Print Assumptions absText_inj.
Print Assumptions R1_entry_holds.
Print Assumptions absBasis_inj.
Print Assumptions absA_inj.
Print Assumptions R1_manifest_holds.
Print Assumptions array_eq_u8.
Print Assumptions L2_holds.
Print Assumptions L1_holds.
Print Assumptions find_first.
Print Assumptions find_absent.
Print Assumptions L3_holds.
Print Assumptions digest_big_endian.
Print Assumptions every_field_in_its_place.
Print Assumptions empty_manifest_has_no_entry.
Print Assumptions first_middle_and_last_entries_are_found.
Print Assumptions absent_address_is_none.
Print Assumptions addresses_with_equal_low_64_bits_differ.
Print Assumptions addresses_with_equal_high_64_bits_differ.
Print Assumptions of_two_bodies_under_one_address_the_first_is_returned_whole.
Print Assumptions enough_is_least_for_an_absent_address.
