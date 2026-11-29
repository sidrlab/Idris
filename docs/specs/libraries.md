# Библиотечный шлюз v0.2 (proposed)

Три разных режима: discovery (поиск/метаданные), read-through (разрешенный удаленный просмотр), evidence acquisition (фиксация разрешенного минимального артефакта). Не требовать копирования всех книг для первых двух; не считать результат провайдера доказательным снимком.

Порты: capabilities(), discover(query,filters,cursor), get_work(id), get_manifestation(id), resolve_item(id), read_text(locator), read_page(locator), acquire_evidence(locator,operation), request_download(id). Каждая capability описывает формат, версию, auth, лимит, права, локаторы, происхождение; DTO с явными unknown. Ошибки Unsupported/Forbidden/RateLimited/NotFound/Unavailable/Ambiguous/IntegrityMismatch. Cursor непрозрачный, bounded retries, timeout/circuit breaker; сбой одного источника не скрывает остальные.

Правовая матрица на уровне объекта/операции: discovery, remote view, citation, import/storage, index, OCR, external model, translation, offline download, export, redistribution. Unknown/expired/revoked → запрет соответствующей операции. Политика не означает корректность текста. Условия сайта и права издания раздельны.

Состояния candidate → terms_verified → contract_tested → enabled для разрешенных capabilities, не всего сайта без исключений. Отзыв и изменение условий могут отключить capability. Документировать контракт и тесты пагинации, ошибок, лимитов, версий, подмены и ревокации. Адаптеры не подписывают выпуск R6.

Реестр кандидатов и ограничения: [LIBRARY_REGISTRY](../../research/foundations/LIBRARY_REGISTRY.md), [API_AND_LICENSING](../../research/foundations/API_AND_LICENSING.md). Shamela, официальный MCP, Turath, OpenITI, Qaf (посредник), ACO, Waqfeya и другие не считаются автоматически лицензированными. Ни одна интеграция или правовая пара пока не прошла допуск. P0-source требует конкретное разрешенное издание/факсимиле, а не весь корпус.
