# Проверка качества
Уровни: unit (core, Unicode, rights); contract (адаптеры, API); integration (источник → page → translation); property (immutable originals, offsets, idempotence); E2E (Android/Linux + остальные платформы); security; экспертная оценка арабского корпуса.
Golden set: вопрос, школа, допустимые труды/издания, подтвержденные цитаты и page labels; отрицательные примеры; независимая разметка и adjudication. Разделить training/validation/test по произведениям, версии корпуса фиксировать.
Метрики: recall@k/MRR, precision verified citations/pages, false attribution, coverage/abstention, translation adequacy/terminology, p95, offline conflicts. Публиковать знаменатель, версию, разброс по языкам/школам. Ноль обнаруженных нарушений инвариантов в приемочных тестах, без обещания абсолютной безошибочности.
CI на P1: cargo fmt/clippy/test, flutter analyze/test, проверка схем/миграций, dependency audit, fixtures license audit. Не считать проверки пройденными до запуска.

## Проверка доказательного агента R6
Раздельно измерять точность цитат/локаторов, семантическую поддержку, правильность атрибуции, перевода, отказов и полезность. Отчет по риску среди выпущенных утверждений обязательно сопровождается coverage и долей ответов на разрешимые вопросы; отказ от всех ответов не считается успехом. Сравнение при одинаковом корпусе, модели и бюджете поиска; отдельная оценка качества источника. Протокол: [research/evidence-agent/EVALUATION.md](../../research/evidence-agent/EVALUATION.md).
