# Проверка качества v0.2 (proposed)

Unit: scalar/offset, range, lookup, policy, canonical encoding, state. Contract: адаптеры, API, permissions, versioning. Property: immutable originals, idempotence, duplicate IDs, closure. Integration: source → evidence → gate → reader; E2E Android/Linux и другие платформы; PDF/RTL/accessibility, security/red-team, privacy. Отдельно экспертная разметка арабского текста, переводов, голосов, условий и ответа целиком.

Негативные случаи: несуществующий/дублированный ID, пустой/невалидный диапазон, неверный Unicode, другая ревизия, ложный Anchor, смешение матна/сноски, отозванная политика, подмена любого поля отчета, сертификат для другого заключения, отсутствующий/ложный квалификатор, сырые токены через stream/debug/cache/export, ложная предпосылка, prompt injection. Для E0 обязательны T1′/T4/T5/T7 в модели, отчет о реализации/связи и приемочные тесты до P3. Никакого статуса «верифицировано» без фактического proof artifact.

Benchmark фиксирует K, права, семейства Works, авторов, производные редакции, языки, положительные/отрицательные вопросы, adjudication, disagreement. Метрики Q/A/S, risk–coverage в общем достижимом диапазоне, точность цитаты/страницы отдельно, ответ целиком, голос/условия, полезность, стоимость/latency, доступность. B23 против B4 — сильный контроль, абляции. Нулевой выпуск не является успехом и условный риск неопределен. Предрегистрация и пороги до данных; интервалы с учетом кластеризации. [Протокол](../../research/evidence-agent/EVALUATION.md).

CI P1: cargo fmt/clippy/test, flutter analyze/test, schema/migration validation, dependency and fixture audit. Rocq compile/check, Print Assumptions, отсутствие Admitted в заявленных теоремах; проверка предпосылок. Ни одна проверка не пройдена по факту до запуска. 
