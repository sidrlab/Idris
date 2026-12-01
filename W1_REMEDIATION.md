# W1 remediation — candidate MACHINE PASS; control review pending
Baseline c02d4b50f0240673d6e7958985689a06732eca62; review PR 12 at 8531ea9f2e62acc519ae2b8212b1d6434f206546. Reviewer CI 46583807916 was inspected: 30 modules, 24 examples, 3 symbolic results, 44 closed context outputs, two expected mutants. The reviewer correctly distinguishes machine truth from model adequacy.

| ID | Candidate treatment | Status on verified candidate |
|---|---|---|
| W1-S1-01 | Typed Pat, width-specific checks, symbolic selection, candidate spec | RESOLVED in candidate; specification freeze and control acceptance pending |
| W1-S1-02 | EvalResult, full iff and four corollaries, proof-level reason mutant | RESOLVED in candidate; control acceptance pending |
| W1-S1-03 | Document numerical representation/refinement; no migration | RESOLVED as scoped documentation, performance work deferred |

## Representation engineering (S1-03)
Rocq nat is an inductive Peano representation; its symbolic theorems are valid even at 256-bit mathematical values, but naïve unary evaluation requires magnitude-proportional constructors. Binary N uses N0/Npos positive, and positive is a binary representation of strictly positive integers (zero requires a separate constructor); value size is logarithmic in magnitude. A binary representation is preferable for computational extraction of arbitrary-width values; fixed-length big-endian bytes are preferable at the Rust/codec boundary (e.g. [u8;32] for a SHA-256 schema), with lexicographic unsigned-byte order matching numeric order at equal lengths. Use a schema-dependent width for the general model; no hard-coded 32-byte assumption in mathematical W1. Scalar counters and times may use checked u64 only at the implementation boundary. No benchmarks are claimed. No conversion of a concrete 2^64 unary nat is attempted; symbolic proofs avoid it.

Future refinement obligations: define encode/decode relations between nat, N and byte vectors on precisely bounded carriers; prove round-trip both directions, injectivity, equality/order reflection, width and overflow checks (including sum iss+ttl), canonical fixed-width encoding, correct rejection of malformed/noncanonical bytes, constructor disjointness for each ID type, no cross-domain coercion, membership and filter correspondence for patterns, preservation of Rev*, matches, eval full reason, Fresh, Chg, lease/leaseQ and WF; model resource exhaustion and allocation/checked arithmetic independently of mathematical totality. Rust typed wrappers should prevent mixing RevId/ProvId/Lang etc. Verify against actual Rust using refinement or explicitly label differential tests as tests only. Benchmark production-size digests in a separate spike. Do not change W0 nat or claim extraction/refinement success now.

## Reproduction
Use pinned image rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba with checkout of exact candidate SHA. Run:
```bash
docker run --rm -v "$PWD:/source:ro" --entrypoint bash rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba -c 'eval "$(opam env)"; bash /source/verification/evidence-agent/reviews/w1-remediation/reproduce.sh /source'
```
Original IndependentW1.v is archived byte-identically under reviews/w1-r4, and 24 scenarios adapted to typed contract under reviews/w1-remediation. New symbolic theorems replace (not erase) the old r4 blindness conclusions. CI guard checks frozen blob and accepted W0 .v files. Candidate results below. No W2/P1/E0b, no merge, no owner approval or freeze.

## Verified candidate and final actual results
- Exact proof/config/specification candidate SHA: **728d45831f35dae51e6232565ab7f8a16fd1baa3**.
- [GitHub Actions 46587538204](https://github.com/sidrlab/Idris/actions/runs/46587538204), job 142436989071: SUCCESS. Actual logs read; selected verbatim lines preserved in [W1_REMEDIATION_CI.log](verification/evidence-agent/reviews/w1-remediation/W1_REMEDIATION_CI.log).
- 29 project modules plus 1 adapted independent regression module (30 total), all 8 original W1 target statements re-established without extra premises, two original boundary auxiliary reflections, new eval_result_ref and four outcome corollaries, three new symbolic typed-revision results. 50 actual closed-context outputs including repeated W0 audits. Kernel check succeeded. The 31 existing W1 examples were retained (one typing-only adaptation), 26 examples in the adapted review module (24 prior scenarios + 2 width boundaries), plus an expected cross-tag type-check failure. No claim that these adapted tests constitute another independent review.
- The universally quantified typed_revision_policy proves existence of a WF policy constructed for arbitrary distinct digest-bounded RevId x,y: evaluates Allow for x and Unknown for y, including both outside u64. No materialization of enormous unary naturals or extra freshness/well-formedness assumption on the constructed policy. It uses scheme-relative digest widths. Original r4 review counterexamples are preserved verbatim, blob 90573a03d8f03c573a4229e3f5dafb2cb8fe0a8d, and remain valid against r4.
- Both isolated mutations were actually executed. RuleDenied -> Revoked: PolicyAlg compiled, PolicyRefl failed at line 423 within eval_result_ref (starts at line 412); the new proof, not merely an example, rejects the wrong reason. Removing object-revocation times: PolicyAlg compiled; PolicyRefl failed at chg_times_ref line 132. Script verifies failure locations. These are proof-script mutation experiments, not proof that arbitrary mutants are caught.
- Independent Git-tree comparison from accepted W0 confirmed 18/18 .v blob SHA identical; frozen original blob f549e4266778ed9e96235ba97fa9ad2c38f915f8 identical. Main and reviewer branches not edited. Candidate spec is a separate file. No local Rocq was used; verification ran in the pinned GitHub Actions Docker environment.
- First attempt 46587046031 failed in the symbolic test proof due to reduction of the witness before rewrite; proof script repaired with explicit conversion and intermediate selected_eval. This was not a failure of the original eight theorems or new full reflection. Later successful exact SHA above supersedes earlier failed attempts; historical logs retained.

## Review and acceptance
All three issues are RESOLVED within the scope of the candidate work, not formally closed by the owner. S1-01 requires independent review and an explicit decision to freeze A1-r5; A1-r4 remains normative until then. S1-02 is a new local outcome-reflection obligation, not whole-gate refusal correctness. S1-03 is resolved by engineering analysis/obligation ledger; actual binary representation benchmarks, codec correctness and Rust refinement remain future work and are not claimed. No W2, E0b, P1 or merge. Independent control review must check the exact proof SHA, proposed changes to §§5/14/15, typed carrier widths, all theorem signatures and proof mutation, schema-version migration obligation, and W0 integrity.


## S2 — точечные уточнения по независимой контрольной экспертизе

[PR №14](https://github.com/sidrlab/Idris/pull/14), отчет 08710f56e59c9df813d0ea57a18fccd1a04b716a; независимый CI 46590155391 (31 модуль, 53 фактических закрытых аудита, kernel check, три отвергнутых мутанта). Все S1 закрыты рецензентом в области кандидата; вердикты READY WITH NON-BLOCKING REMARKS и PASS WITH NON-BLOCKING REMARKS для прежнего текста A1-r5 с фиксированной положительной схемой.

S2-01: уточнены §2, §8, §15, §16.2 — одно вычисление, одна схема, исторические H/O/RevId/PolicyId не смешиваются между версиями. Проверка версии и связывания до фиксации; невалидный T не отменяет Q. Системный миграционный контракт и codec deferred. RESOLVED in candidate scope, targeted review pending.

S2-02: §13.5 явно ограничивает NV_a положительной шириной ℓ_H ≥ 1, с контрпримером при 0 и проверкой ширин существующих свидетелей. Сохранены N_max ≥ 2, NV-GB/NV-DEC, дополнительная NV-FR для (iii), NV_sat; исправлено пояснение, ошибочно включавшее опровергнутую NV_b. W0/W1 и все safety/STAB без новых посылок. RESOLVED in candidate scope, targeted review pending.

S2-03: подготовлен [пакет для freeze](research/evidence-agent/A1_R5_FREEZE_PROPOSAL.md). PARTIALLY RESOLVED: текст и план синхронизации готовы, действующие DECISION/PROOF_PLAN и статусы владельца не изменены до независимой проверки и явного утверждения. No W2 authorization.

Исходный proof/config SHA остается 728d45831f35dae51e6232565ab7f8a16fd1baa3; прежний CI проверял именно тот кандидат. В S2 изменяются только кандидатная спецификация и документация; новый точный SHA текста будет указан в handoff после проверки. Не выдавать результаты прежнего CI за приемку нового текста. Frozen A1-r4 сохранена.
