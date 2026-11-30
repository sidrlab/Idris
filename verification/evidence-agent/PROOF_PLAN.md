# План механизации E0 в Rocq (proposed)

Не proof artifact. Код Rocq не создавался, компиляция не запускалась. Начинать после утверждения A1 и разрешения на механизацию. Ссылка: [формальная модель](../../research/evidence-agent/FORMAL_MODEL.md).

## 1. Объем и зависимости
Воспроизводимая Rocq 9.x + совместимый stdlib, закрепить точную версию и способ установки, записать команды и логи. Проверка на синтетических данных не требует P0-source. Не добавлять заглушки или аксиому soundness checker. Планируемая структура файлов (не существующие): Types.v, Snapshot.v, Policy.v, Slice.v, Gate.v, Properties.v, Assumptions.v. Не использовать внешние библиотеки без обоснования.

| Задача | Вспомогательные леммы / стратегия | Критерий |
|---|---|---|
| W0 | finite map/list NoDup, lookup sound/complete/unique, boolean wf reflection, scalar validity | Валидация входа связана с предикатом |
| W1 | bounds, skip/take length, scalar preservation, exact span, base_offset фрагмента, locator binding, Anchor из манифеста с покрытием, boundary_ok | T1′ из gate, включая основу T, не только slice |
| W2 | policy validity и allow/deny/unknown, explicit time/lease, свежесть t − issued_at ≤ Δ, reject invalid context, запись egress для T; положительная характеристика допуска (Allowed ⇒ все условия) | T4 как ее следствие для missing/duplicate/malformed/range/permission/stale и unsupported kind |
| W3 | закрытые конструкторы E0; Q/T/Withheld; T source ref, разбиение диапазона Q сегментами, reviewed only bound report; проекция view | T5 и T-основание, включая view |
| W4 | projection hi_Q, selection skeleton, fixed inputs, case analysis release; отсутствие влияния T payload на Q, отказ T не блокирует Q | T7 для произвольного T payload при равном skeleton; нарушения wf_unit — T4 |
| W5 | traceability proof→contract, Print Assumptions, проверка отсутствия Admitted в dependencies | Отчет о фактическом результате |

Для report bindings можно сначала использовать структурное равенство записи, не моделировать криптографию как доказанную. Разделить доказанные свойства символической модели и внешние assumptions. Не включать I/F/N, граф D и все будущие теоремы в минимальный E0; T2/T3 и расширения формализуются по отдельным задачам. Модель T3 требует наблюдаемых событий и module boundary; не следует из синтаксиса Item.

Спецификационный TCB (по [рецензии](../../docs/architecture-v0.2/ARCHITECTURE_REVIEW.md), AV-12): доверенными являются определения Types/Snapshot/Policy/Slice/Gate, предикаты wf, hi_Q, view и формулировки теорем — доказательство неверной формулировки ничего не гарантирует. До механизации формулировки фиксируются (freeze) и проходят независимую рецензию на соответствие контракту и [FORMAL_MODEL §8](../../research/evidence-agent/FORMAL_MODEL.md#8-решения-a1-обязательные-до-механизации); изменение формулировки — отдельный коммит с обоснованием. Внешние функции (digest, sig_valid, authorized, boundary_ok по таблице Unicode) вводятся как Section Variable или параметры модуля с явными гипотезами, не глобальные Axiom/Parameter; ожидаемый вывод Print Assumptions для теорем E0 — «Closed under the global context» либо заранее перечисленный допустимый список.

## 2. Отрицательные примеры, обязательные до приемки
Дубликат EvId/ClaimId; invalid scalar/surrogate; пустой/overrun span; nonmatching manifest; wrong text revision; page label collision; невалидный anchor; запрет citation/translation/external model; unknown/expiry/revocation; смена locale/role/context/span/report/Π; unsupported kind; T не может стать Q; разный T payload при фиксированном selection; неоднозначность нормализации; Anchor вне манифеста или с частичным покрытием диапазона; цитата через границу страниц; срез, разрезающий графемный кластер (буква + харакат); неуравновешенные bidi-controls; фрагментная Entry с неверным base_offset; сегменты T с пропуском, пересечением или выходом за Q; T без записи egress или с несовпадающим дайджестом ответа; объект, переданный signer вне границы gate; повторное использование рецензии после смены связанного K/A/D/Π; Π с истекшим пределом Δ; отказ T при сохранении его Q-основы. Примеры не заменяют доказательства.

## 3. Приемка
Для каждой теоремы зафиксировать точную формулировку, proved/open, файл и dependency closure, предпосылки, вывод Print Assumptions, фактический лог компиляции. Не допускать Admitted, скрытых аксиом или «доказательств» о пустом выпуске: хотя бы синтетический разрешенный Q должен быть достижим (пример non-vacuity), запрет должен давать Withheld. Обязательные negative tests для контракта. Не заявлять математическую достоверность перевода/источника, безопасность deployment или Rust refinement по факту proof модели.

## 4. Связь с продуктом
После механизации — пилот Charon/Aeneas для lookup/bounds/slice в безопасном подмножестве Rust. Закрепить версии и заранее критерий: трансляция без ручной подмены semantics, доказанное refinement для функций либо честно зафиксированный failure. Возможны extraction/Lean/иной verifier по отдельному ADR. При пути Lean нормативная модель остается одна: либо E0 переносится в Lean, либо соответствие формулировок Rocq и Lean явно рецензируется; две несвязанные спецификации не допускаются. Неуспех пилота не блокирует P3, но тогда связь называется тестовым соответствием, не верификацией (ADR-0009). Дифференциальные тесты — не proof. Подписи, canonical encoding, clocks, import, UI, API, isolation, TCB review — самостоятельные контракты и испытания. P3 не выпускает факты до приемки E0. 
