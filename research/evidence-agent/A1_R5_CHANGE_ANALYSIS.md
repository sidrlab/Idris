# A1-r5 — анализ кандидатной ревизии
Status: PROPOSED, not frozen. Frozen A1-r4 remains normative until independent acceptance and explicit owner decision. Source SHA 8bb45d626aac07efe014a749483e55f020ecd716; blob f549e4266778ed9e96235ba97fa9ad2c38f915f8. Review PR 12, report 8531ea9f2e62acc519ae2b8212b1d6434f206546.

## Mathematical assessment
S1-01 is a model expressiveness defect, not invalidity of the eight r4 proofs. For n,k >= 2^64, n != k, and n,k < 2^256, Any matches both and every bounded r4 OneOf excludes both. Without object revocation all rule flags and evaluator outcomes coincide for otherwise equal requests. RevO is global to the revision, not operation-specific, so cannot replace a targeted rule. Typed singleton OneOf([x]) has length 1 and its sole element has the declared digest width; it selects x and excludes every distinct y. This proof works for every scheme and pair of encodable RevId, not merely small examples. The candidate additionally tests a single-rule policy that permits x and yields Unknown for y. No assumption of computationally materialized giant unary naturals.

S1-02 is valid: L5.1 tests only Allow and L5.2 tests stability of the outcome, not its correct name. A uniform mutation RuleDenied -> Revoked can preserve both. The new independent EvalResult separates object revocation, active deny, live allow, revoked allow, and absence in the exact frozen priority order. L5.8 proves iff for arbitrary result; four corollaries specialize it. No change to eval's normative algorithm or existing theorem premises. This is not a proof of all gate refusal codes.

S1-03 is valid as engineering limitation, not a logical error. See W1_REMEDIATION.md for representation decision. No accepted W0 carrier is changed.

## Exact change matrix
| Location | r4 | r5 proposed | Impact |
|---|---|---|---|
| §5.1 | Pat = Any or OneOf(list nat) | Pat<T>, typed fields | change carrier; same equality semantics for old typed inputs |
| §5.1 m/mo | nat membership, optional provider | typed membership, optional provider | no implicit conversion, Any accepts None, OneOf excludes None |
| §2 / §5.4 bounded | numeric pattern elements u64 | typed widths, obj digest, others u64, list lengths u64 | L5.4 re-proved for changed carrier |
| §5.3a | no full declarative outcome | EvalResult and L5.8 | strengthens independent audit, no extra hypotheses |
| §14.1 auth.tl | Pat | Pat<Lang> | structural typing only; semantic E0b not implemented |
| §15 | generic sum/list encoding | typed field widths, tag and list encoding | schema version bump required on acceptance; C1–C5 not proved here |
| §13.5, §20 | previous ledger | L5.8 and sync obligation | no changes to current freeze record |

Compatibility: map each r4 pattern element n to mkId of the field's tag; Any and list order are preserved. This injective map preserves matching because mkId is injective. Every r4 bounded pattern remains bounded for scalar fields; for obj this statement additionally requires the scheme digest width >=64 (or each old pattern element already digest-bounded). For narrower schemes r5 intentionally rejects out-of-domain object pattern values; no silent truncation. Matching, active/revocations, eval and Chg are otherwise unchanged. This is a mathematical argument, not a machine-verified cross-version migration or codec proof.

## W2–W8 dependency ledger (not implemented)
| Stage | Affected contract | Required follow-up after r5 approval |
|---|---|---|
| W2 | Page/RevA, PEP RecPol, gate, QS5/TS8 | use typed patterns and full outcome mapping; adapt signatures, no new premise |
| W3 | independent AdmissibleA, T4, N-Q/N-T | use Permitted/typed matches and independent Spec; maintain no Alg path |
| W4 | T1', policy bounds and exact admission | retain revocation and full-width object identity |
| W5 | T5, projection/refinement of release | preserve original proofs' intended scope and reason mapping where relevant |
| W6 | STAB_a, T7, T1'(f) | re-use L5.2/5.3/5.7 on typed policy, no weakening |
| W7 | NV witnesses | typed Any/OneOf; add witness for object-specific policy, not a replacement for NV |
| W8 | audit | audit all target statements, new L5.8, dependency graph, no global assumptions |

W0 and boundaries independent of changed policy. E0b auth semantics deferred. W11 codec proof and system migration outside scope. Before freeze, synchronize only by proposed documents; do not change accepted DECISION/PROOF_PLAN.
