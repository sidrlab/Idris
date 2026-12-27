# Реестр архитектурных решений

Статус v0.2: ADR-0003…0010 приняты владельцем 2026-11-30 ([решение](../architecture-v0.2/DECISION.md)); ADR-0001 accepted 2026-12-12 по отчёту spike PDF/RTL/FFI (DECISION §36); ADR-0011…0013 accepted 2026-12-12 (DECISION §38, §40); ADR-0014 и ADR-0015 accepted 2026-12-13 (DECISION §45, §46); ADR-0016 accepted 2026-12-14 (DECISION §48); ADR-0017 accepted 2026-12-24 (DECISION §63); ADR-0002 superseded by ADR-0005. Исследовательская цель R6 и визуальная концепция одобрены ранее.

| ADR | Содержание | Статус |
|---|---|---|
| [0001](0001-architecture.md) | Rust/Tauri и модульный монолит | accepted 2026-12-12 по spike PDF/RTL/FFI (D02, DECISION §36) |
| [0002](0002-evidence-gate.md) | Исходная постановка независимого ядра | superseded by 0005, 2026-11-30 |
| [0003](0003-domain-identity.md) | Идентичность источника | accepted 2026-11-30 |
| [0004](0004-provenance-frames.md) | Два происхождения, рамки | accepted 2026-11-30 |
| [0005](0005-release-core.md) | Ядро и обязательный шлюз | accepted 2026-11-30 |
| [0006](0006-epistemic-state.md) | Состояния и допуск | accepted 2026-11-30 |
| [0007](0007-typed-answer.md) | Типизированный ответ | accepted 2026-11-30 |
| [0008](0008-snapshots-rights.md) | Снимки, discovery, права | accepted 2026-11-30 |
| [0009](0009-formal-refinement.md) | Rocq и refinement Rust | accepted 2026-11-30 |
| [0010](0010-defer-complexity.md) | Отложенные технологии | accepted 2026-11-30 |
| [0011](0011-local-acquisition.md) | Локальное получение источников | accepted 2026-12-12 (DECISION §40) |
| [0012](0012-open-core-web.md) | Открытое ядро evidence-core и веб | accepted 2026-12-12 (DECISION §40) |
| [0013](0013-device-signing.md) | Подпись выпуска на устройстве | accepted 2026-12-12 |
| [0014](0014-local-pep.md) | Локальная PEP и делегирование политики на устройство | accepted 2026-12-13 (DECISION §45) |
| [0015](0015-core-storage.md) | Хранилище ядра: SQLite, сериализация переходов, AuditLog | accepted 2026-12-13 (DECISION §46) |
| [0016](0016-pdf-process.md) | Разбор PDF в отдельном процессе | accepted 2026-12-14 (DECISION §48) |
| [0017](0017-review-registry.md) | Реестр рецензий и адресные события (E0b) | accepted 2026-12-24 (DECISION §63) |

Принятие происходит отдельным решением и коммитом с изменением статусов; запрещено считать исследование доказательством или реализацией. Принятие ADR не означает реализации, механизированного доказательства или закрытия P0. Матрица F3: [согласование](../architecture-v0.2/ACCEPTANCE.md).
