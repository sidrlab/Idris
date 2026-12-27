# Разбор рецензии на формулировку T4r

На [шаге T4r.1](../../../verification/evidence-agent/SESSIONS.md#t4r-первый-отказ) независимый рецензент с чистым контекстом (`gpt-6.3-astra / xhigh`) проверил [проект теоремы](../T4R.md#формула-и-область-наблюдения). [Ответ рецензента](FINDINGS.md) сохранён дословно. Владельцу предложены формула из `f2a22e54f3bda6df878f4c7d63aed42b68da1e9d` без изменений и номер **W13** по [DECISION §50](../../../docs/architecture-v0.2/DECISION.md#50-2026-12-19--приоритет-математической-модели-e0).

## Решение по T4r-01

Учесть при подборе примеров в T4r.2. Для фактически выпущенной Q по [AQ6 и AQ7](../../../verification/evidence-agent/rocq/AdmissibleA.v) право цитирования выдано на ту же ревизию, которая участвует в TS8. [Permitted](../../../verification/evidence-agent/rocq/PolicySpec.v) исключает отзыв объекта на момент выпуска. Если объект отозван и QS1–QS4 пройдены, цитата получит `permission_revoked` на QS5, а зависимый ST остановится на TS1 с `missing_basis`.

Для `permission_revoked` на TS8 подходит отзыв основания отдельного правила. В [ExamplesA.v](../../../verification/evidence-agent/rocq/ExamplesA.v) пример `revoked_display_basis_preserves_Q` сохраняет цитату и право перевода, затем отказывает на TS8b. Условие `¬RevO` выводится для фактической основы через T4. Добавлять его к посылкам T4r или исключать отзыв объекта из общей таблицы прав не требуется.

## Проверка исполнителя

На чистой копии указанного SHA в `/tmp` воспроизведены [контроли F-002](../a1-r5-review/counterexamples/F-002/CHECK.md#воспроизведение-из-корня). Для исходников Rocq и `CheckF002.v` использован один и тот же SHA. В Rocq 9.1.1 со Stdlib 9.1.0 успешно выполнены команды

```bash
rocq makefile -f _CoqProject -o Makefile
make -j3 ExamplesA.vo GateASound.vo AdmissibleAUnique.vo ViewSpec.vo
rocq compile -Q . Idris CheckF002.v
rocq check -Q . Idris Idris.CheckF002
```

Все семь `Print Assumptions` дали `Closed under the global context`. В журнале `rocq check` есть также `assembled_exact_output`, `translation_first_when_both_rights_fail`, `provider_denial_and_missing_derived_display` и `revoked_display_basis_preserves_Q`. Эти проверки подтверждают результаты на синтетических входах. Универсальная T4r пока не механизирована.
