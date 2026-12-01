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


## Уточнения после контрольной экспертизы PR №14 (W1-S2-01–03)

Предыдущий проверенный кандидат: 728d45831f35dae51e6232565ab7f8a16fd1baa3; документация: 84114f852b3552f5b9065a5f8ff09e237688f94a. [Контрольная экспертиза](https://github.com/sidrlab/Idris/pull/14) @ 08710f56e59c9df813d0ea57a18fccd1a04b716a: A1-r5 READY WITH NON-BLOCKING REMARKS (фиксированная положительная схема), W1 PASS WITH NON-BLOCKING REMARKS. Независимый [CI 46590155391](https://github.com/sidrlab/Idris/actions/runs/46590155391) @ 5519bdf4da1654f1a6c6a016253ad6b416ef7273. Прочитан фактический лог. Состояние этого CI относится к прежней редакции, а не к новому тексту.

| ID | Точная локализация | Минимальное исправление | Граница |
|---|---|---|---|
| S2-01 | §2, §8, §15, §16.2, §20 | фиксированная схема σ; односхемные H/O и адреса; аутентифицированная версия до фиксации, запрет fallback/переинтерпретации; T с неподтвержденной историей не получает доверенной записи | RecBind/RecPol/gate_a не меняются; R2/Q сохраняются; миграция, codec, refinement остаются отдельными задачами |
| S2-02 | §2, §13.5, §20 | явно ℓ_H ≥ 1 для NV_a(i–iv), условная кодируемость свидетелей, корректное следствие NV_sat для E0a | N_max ≥ 2, NV-GB/NV-DEC и NV-FR только для (iii) сохранены; NV_sat остается символической; W0/W1 и safety/STAB не сужаются; историческая NV_b не утверждается |
| S2-03 | §20, A1_R5_FREEZE_PROPOSAL.md | подготовлен точный пакет синхронизации DECISION/PROOF_PLAN и контрактов | статусы владельца не меняются; синхронизация действующего freeze после контрольной проверки и отдельного решения |

S2-01: разные версии могут иметь разные адреса одинаковых payload, поскольку schema входит в obj; совпадение числового ID не удостоверяет тождество. Внутри фиксированной σ сравнение и все чистые формулы прежние. Системный отказ до фиксации не является новым Reason; невалидная история T не отменяет корректный Q. Не требуется доказательство mixed-schema RecPol, которое в настоящем E0a не специфицировано.

S2-02: при нулевой ширине bounded-дайджесты образуют одноэлементный домен; в NV_a(iv) два разных AnchorId несовместимы с K1. При положительной целочисленной длине 8·ℓ_H ≥ 8; все конкретные дайджестные значения E0a-свидетелей §4.5 (EvId 1/3/4, RevId 10/11/12, ObjId 20/21/22, OriginId 30/31/32, FacId 40, AnchorId 1/2, PolicyId 1, RecId 9, reqd 0, kid₀ 0) помещаются в ширину. Это достаточность по ширинам, не доказательство gate/NV. Добавлена посылка именно к NV_a, не к NV_sat. Не утверждается достаточность одно-байтовой длины для криптографической безопасности.

**Эффект на зависимости:** W2 использует только односхемную H/O, неизменные чистые формулы, L5.8; W3–W6 и W8 сохраняют все цели и области доказательств; W7 получает точную область NV_a (∀ фиксированная σ с положительной шириной), сохраняет NV_sat и все свидетели. W11/системный TCB получают обязательство разделения схем, не реализуются здесь. Никаких изменений .v, _CoqProject, CI-конфигурации, frozen r4, действующих DECISION/PROOF_PLAN или веток рецензентов. S2-01/02 — candidate resolved, pending targeted review; S2-03 — prepared, pending owner freeze.

## Приемка владельцем (2026-12-01)
[DECISION §9](../../docs/architecture-v0.2/DECISION.md) и [PROOF_PLAN §6.3](../../verification/evidence-agent/PROOF_PLAN.md) устанавливают freeze [A1-r5 @ 474ea4e340b28c14b8a61ce51185461ad15be751](https://github.com/sidrlab/Idris/blob/474ea4e340b28c14b8a61ce51185461ad15be751/research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md) и приемку W1 @ 728d45831f35dae51e6232565ab7f8a16fd1baa3. Исторические статусы выше сохранены для трассировки. [Заключительная экспертиза](https://github.com/sidrlab/Idris/blob/13901b3e029685b8e2034542de0a5affe1c2164a/A1_R5_FINAL_REVIEW.md) READY FOR FREEZE / PASS. S1-01–03, S2-01–03, FINAL-NB-01/02 закрыты в установленном объеме. W2 разрешена, не начата; миграция/кодек/refinement и остальные этапы открыты.
