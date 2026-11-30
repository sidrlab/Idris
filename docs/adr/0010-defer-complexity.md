# ADR-0010: Отложенные технологии

Статус: **accepted**, 2026-11-30 ([решение владельца](../architecture-v0.2/DECISION.md)); предложено 2026-11-30.

## Контекст
Исследовательский ADR-P8, F3-06/07; [аудит](../../research/foundations/ARCHITECTURE_AUDIT.md), [рецензия III](../../research/reviews/FOUNDATIONS_III_REVIEW.md).

## Решение
Не вводить графовую БД, OWL inference, RDF storage, OpenSearch/pgvector, микросервисы, сложные CRDT, клиентские Merkle proofs, специализированные калькуляторы или обучение собственной модели без доказанной потребности. PostgreSQL typed relations, BM25 baseline, простые журналы и подписанный manifest. При необходимости экспорт в стандартизованные форматы.

## Альтернативы
Введение полного стека заранее.

## Последствия и проверка
Измерить bottleneck и пользу; отдельный ADR на каждое расширение. Ранний PDF/RTL/FFI spike остается обязательным.
