# W1 — in progress; not accepted

Frozen A1-r4: 8bb45d626aac07efe014a749483e55f020ecd716 (blob f549e4266778ed9e96235ba97fa9ad2c38f915f8).
Accepted W0: 7550847ab4341efd8b2a69c15acb567bc766a079.
Owner decision and baseline: cee6c71e565fa33e36da52aa8788d8b960092586 (DECISION §7–8, PROOF_PLAN §6).

| Goal | Artifact | Machine status |
|---|---|---|
| L4.1 | BoundaryRefl.L4_1 | PASS at 6e98ce4a6f2362d91b4dbee59c32d78ff8c96d18 |
| L3.8 | BoundaryRefl.L3_8 | PASS at same SHA |
| L5.1 | PolicyRefl.L5_1 | candidate |
| L5.2 | PolicyRefl.L5_2 | candidate |
| L5.3 | PolicyRefl.L5_3 | candidate |
| L5.4 | PolicyRefl.L5_4 | candidate |
| L5.6 | PolicyRefl.L5_6 | candidate |
| L5.7 | PolicyRefl.L5_7 | candidate |

Boundary CI run 46569643197: W0 and frozen blob unchanged; 23 modules compiled, two new closed-context outputs, successful kernel check. L4.1 applies to all indices; L3.8 preserves the text-domain premise, closed window, same revision, and excludes Some false without requiring Some true.

PolicyTypes extends the accepted W0 carriers without modifying Types.v. Closed Op enumeration, independent Prop semantics, complete decision reasons, all four revocation lists. Change-time enumerations may contain duplicates; membership reflection and minimum uniqueness are the basis of lease proofs. The auth list is checked for representation widths only, not semantic validity; this follows the general bounded(v) definition (§2) and §5.4 exclusion of semantic auth validation. Pat.OneOf uses the literal list nat carrier and numeric width in §2; object pattern width deserves explicit independent review against §5.1. No digest truncation is performed by the evaluator. No E0b review logic is implemented.

Machine verification of policy candidates pending; L5.2 candidate establishes equality of the complete decision, freshness and lease, without WF_Policy or permission premises. Earlier policy CI did not start because of malformed YAML; the workflow has been repaired, no machine result was claimed. Independent Sol XHigh review and owner acceptance are required separately. No W2, P1, E0b, merge or frozen-spec edits.
