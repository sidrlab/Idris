# W1 — machine PASS at target revision; independent acceptance pending

Frozen A1-r4: 8bb45d626aac07efe014a749483e55f020ecd716 (blob f549e4266778ed9e96235ba97fa9ad2c38f915f8).
Accepted W0: 7550847ab4341efd8b2a69c15acb567bc766a079.
Owner decision and baseline: cee6c71e565fa33e36da52aa8788d8b960092586 (DECISION §7–8, PROOF_PLAN §6).

## Verified target revision

Proof SHA: [71f52ad6d9126e11552a2a786dd4a2333cc5732c](https://github.com/sidrlab/Idris/commit/71f52ad6d9126e11552a2a786dd4a2333cc5732c).
[CI 46570774431](https://github.com/sidrlab/Idris/actions/runs/46570774431): successful pinned Rocq build of 29 modules, W0 frozen file integrity test, 20 W0 final closed-context outputs, 8 W1 closed-context outputs, successful kernel check. Logs inspected by the mechanizing agent. First boundary-only successful build: [46569643197](https://github.com/sidrlab/Idris/actions/runs/46569643197).

| Goal | Artifact | Machine status at 71f52ad |
|---|---|---|
| L4.1 | BoundaryRefl.L4_1 | PASS |
| L3.8 | BoundaryRefl.L3_8 | PASS |
| L5.1 | PolicyRefl.L5_1 | PASS |
| L5.2 | PolicyRefl.L5_2 | PASS |
| L5.3 | PolicyRefl.L5_3 | PASS |
| L5.4 | PolicyRefl.L5_4 | PASS |
| L5.6 | PolicyRefl.L5_6 | PASS |
| L5.7 | PolicyRefl.L5_7 | PASS |

Subsequent auxiliary candidate 7615c3456e73e53bcb187d1ffcc87cdd68602074 adds reflected §4.3 decisions and additional examples, without modifying the eight target theorem statements or proof bodies. Its [CI 46570978245](https://github.com/sidrlab/Idris/actions/runs/46570978245) failed in the auxiliary prefix proof because inversion/subst removed a hypothesis subsequently referenced by name. The candidate is being corrected; a successful build of an exact later SHA is required before presenting that revision for review.

## Representation and scientific limits

L4.1 applies to all natural indices; L3.8 preserves the text-domain premise, closed window, same revision, and excludes Some false without requiring Some true. No UAX correctness is inferred from a symbolic oracle. The bidi decision concerns §4.3 predicates, not conformance to UAX #9.

PolicyTypes extends the accepted W0 carriers without modifying Types.v. Closed Op enumeration, full decision reasons, all four revocation lists. No external policy freshness assumption is used for L5.1, L5.3, L5.4, L5.6 or L5.7. L5.2 uses precisely Fresh and the half-open time interval; it proves full decision equality, not merely persistence of Allow. Change-time enumerations may repeat times: membership reflection and minimum uniqueness justify the set semantics. ChgK is predicate-valued on AnchorId in the independent layer, list-valued only in the algorithm; L5.7 has the exact pointwise equivalence premise.

**Review focus:** Pat.OneOf is literally list nat in frozen §5.1; its elements receive the scalar numeric width in §2 and §15. Consequently an object-specific OneOf pattern cannot name a RevId above the scalar bound in a well-formed policy, although RevId itself has digest width. The representation follows the literal frozen carrier, does not truncate IDs, and does not change the specification. The reviewer must distinguish correspondence to the frozen text from a possible expressiveness defect in that text; no silent type change is permitted. Also check bounded auth fields: width and list-length checks are structural (§2), whereas semantic auth validation is excluded from WF_Policy (§5.4) and belongs to E0b.

## Development history

Initial extended CI 46570358002 did not start due to malformed YAML (string replacement interpreted a dollar sequence). It was repaired. Run 46570551753 reached PolicyRefl line 313 and failed in a witness proof; explicit splitting fixed the failure at 71f52ad. The failed auxiliary run above remains recorded. Large nat literal and Node checkout deprecation warnings are non-blocking at the successful target revision. No local Rocq/Docker or direct Git network is available in this chat; the pinned GitHub workflow is the actual verification environment.

No accepted W0 proof source, W0 workflow, frozen specification or owner decision was edited. The project file is extended with W1 modules, and a separate W1 workflow guards the accepted W0 sources and frozen blob. Independent Sol XHigh review, corrections, control acceptance and owner decision remain required; no W2, P1, E0b, merge or release authorized.
