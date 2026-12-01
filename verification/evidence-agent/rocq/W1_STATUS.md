# W1 — in progress; not accepted

Normative frozen A1-r4: 8bb45d626aac07efe014a749483e55f020ecd716.
Accepted W0 proof revision: 7550847ab4341efd8b2a69c15acb567bc766a079.
Owner decision and working baseline: cee6c71e565fa33e36da52aa8788d8b960092586, DECISION §7–8; PROOF_PLAN §6.

## Candidate batch 1 — boundary semantics

| Goal | Artifact | Status |
|---|---|---|
| L4.1 | BoundaryRefl.L4_1 | proof candidate, awaiting Rocq |
| L3.8 | BoundaryRefl.L3_8 | proof candidate, awaiting Rocq |
| L5.1–L5.4, L5.6, L5.7 | Policy modules | open |

L4.1 is quantified over all natural indices; L3.8 has the exact range condition i <= length(txt), same revision, and closed window membership. The latter excludes Some false; it does not promise Some true. No Unicode correctness hypothesis is added. Oracle answers have priority over att. The declarative bidi definitions are informational; UAX conformance is external, not claimed here.

No accepted W0 proof source, W0 workflow, frozen specification or owner decision is edited. New CI extends the pinned W0 build to the W1 boundary modules, checks assumptions and kernel checks. No local Rocq/Docker executable or direct git network is available to this session. CI evidence must be inspected before reporting PASS; independent Sol XHigh review and owner acceptance remain separate gates. W2/P1/E0b/merge are not authorized.
