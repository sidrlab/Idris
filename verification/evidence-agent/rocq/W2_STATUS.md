# W2 — ACCEPTED / PASS WITH NON-BLOCKING REMARKS

Решение владельца от 2026-12-02: [DECISION §10](../../../docs/architecture-v0.2/DECISION.md), [PROOF_PLAN §6.4](../PROOF_PLAN.md). Принятый исходный SHA `5d7f13cd73c1db1ba99dd4f59d2b6066358fd704`; [CI точного SHA](https://github.com/sidrlab/Idris/actions/runs/46741245797). Замечания о представимости auth и локальности конфликта страниц закрыты нормативными errata без изменения frozen формул. [Архитектурная экспертиза](../reviews/w2-architecture/W2_ARCHITECTURE_REVIEW.md) @ `990fecc62ef9d842bf38377a14ba5b6a9038d5b4`; [заключительная](../reviews/w2-final/W2_FINAL_REVIEW.md) @ `ded9826044af35fc68988645fb564795ac16face`. Изменений принятых .v не потребовалось. W3 отдельно разрешена, не начата. W8 обязан сохранить независимые регрессионные проверки.

Ниже — исторический машинный отчёт разработчика по первоначальному machine-pass SHA; не подменяет точную приёмку указанного выше SHA.

## Исторический machine-pass W2

| Основание | Ревизия |
|---|---|
| Начало ветки `formal/a2-e0a-w2` | `bf9bb8d1023534f1ba5d4c5e69c5a78a4bc1ac8a` |
| Frozen A1-r5 | `474ea4e340b28c14b8a61ce51185461ad15be751`, blob `ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5` |
| Принятый W0 | `7550847ab4341efd8b2a69c15acb567bc766a079` |
| Принятые доказательства W1 | `728d45831f35dae51e6232565ab7f8a16fd1baa3` |
| Проверенная ревизия W2 | `3c9c1904c26e510aca01e6c71b98eb10a25b1d4e` |

## Машинный результат

**MACHINE PASS** на Rocq 9.1.1 в закреплённом образе. Оба запуска GitHub Actions завершились `success` на указанной ревизии. Скомпилировались 47 модулей проекта и `IndependentW1R5.v`, прошли 59 примеров W2. Вывод содержит 18 закрытых результатов `AuditW2` и 68 строк `Closed under the global context` всего, включая повторные аудиты W0/W1. `rocq check -silent` завершился с кодом 0. Подмена `sort_uniq` на `sort` отвергнута в доказательстве `used_ref`. Сверка frozen A1-r5 и принятых исходников прошла побайтно. [CI по push](https://github.com/sidrlab/Idris/actions/runs/46740043414) · [CI по PR](https://github.com/sidrlab/Idris/actions/runs/46740177687) · [Строки из журналов](../reviews/w2/W2_CI.log).

Локально на Rocq 9.1.1 со Stdlib 9.1.0 завершились тот же сценарий W2 и принятый сценарий W1 remediation. Последний повторно проверил два изолированных мутанта W1. Подмену причины отказа отвергло доказательство `eval_result_ref`, исключение времени отзыва объекта — `chg_times_ref`.

## Объём и проверка

- `W2Types.v`, `Page*`, `Input*`, `Pep*`, `Seg*`, `LookupRefl.v` и `GateA*` реализуют математический слой W2. [Реестр обязательств и матрица](../reviews/w2/OBLIGATIONS.md).
- `ExamplesA.v` вычисляет полный `UnitOk` с Q, T и SX и проверяет синтетические входы, включая P-12, конфликт страниц и отзыв, B-20, Π-14…17 и символический C-09. Примеры с одновременными нарушениями проверяют порядок причин. Q сравнивается целиком при изменении payload, O и H.
- `AuditW2.v` запрашивает `Print Assumptions` для всех целей W2 и вспомогательных результатов. Сценарий проверки сверяет frozen-blob, 18 исходников W0, 30 исходников W1 с независимым регрессионным модулем и префикс `_CoqProject`. Затем строит граф, компилирует весь проект, вызывает `rocq check` и проверяет, что подмена `sort_uniq` на `sort` отвергается в доказательстве `used_ref`. [Сценарий](../reviews/w2/reproduce.sh).

## Воспроизведение

```bash
docker run --rm -v "$PWD:/source:ro" --entrypoint bash \
  rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba \
  -c 'eval "$(opam env)"; git config --global --add safe.directory /source; bash /source/verification/evidence-agent/reviews/w2/reproduce.sh /source'
```

На машине с установленными Rocq 9.1.1 и Stdlib доступен тот же сценарий `bash verification/evidence-agent/reviews/w2/reproduce.sh .`.

## Семантическая экспертиза

На момент исторической записи вердикт по соответствию frozen A1-r5 ожидал независимой экспертизы и решения владельца. Это ожидание закрыто DECISION §10. PR сравнивает `formal/a2-e0a-w2` с `formal/a2-w1-remediation` на принятой базе. Для экспертной проверки выделены интервалы нулевой длины и дубликаты Anchor в L10.2, порядки отказов QS/TS, кратность истории, оба права выпуска, срок при TextOnly и связь TS7 с G7. [PR №15](https://github.com/sidrlab/Idris/pull/15) · [Неоднозначность формулировки об auth и контрпример](../reviews/w2/OBLIGATIONS.md#заметка-к-frozen-формулировке-51).

Машинные проверки относятся к чистой односхемной модели. Проверка аутентичности входов H/O, codec, миграция и refinement остаются системными обязательствами. Независимый AdmissibleA и T4 относятся к W3 после рецензии и решения владельца.
