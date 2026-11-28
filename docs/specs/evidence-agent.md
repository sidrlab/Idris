# Спецификация R6: доказательный агент (draft)

## Компоненты
Planner и Retriever (недоверенные кандидаты); EvidenceRegistry (версионированные идентификаторы, права, локаторы); ClaimBuilder (атомарные типизированные утверждения); StructuralChecker (точное совпадение и происхождение); SemanticReviewer (эвристики, модель или эксперт; результат не доказательство); CertificateChecker (только формализованные правила); ReleaseGate (единственный авторизованный выход); Renderer (цитаты непосредственно из evidence, метки типов и проверок).

## Предварительные контракты
EvidenceSnapshot {id, corpus_version, policy_version, entries[]}
ClaimCandidate {id, type, content, context, evidence_ids[], dependencies[]}
ValidationReport {claim_id, snapshot_id, structural_checks, semantic_status, reviewer, certificate_ref?, policy_version, reasons[]}
ReleaseDecision {claim_id, snapshot_id, status, allowed_representation, report_ref}
Типы: quote, attribution, fact, translation, formal_inference, interpretation. Статусы: verified_structural, supported_reviewed, uncertain, unsupported, conflicting, unknown. Различать reviewed и доказано. Не использовать одно численное confidence как разрешение публикации. Дополнительные факты внутри интерпретации также проверять.

## Политика
Фактическое утверждение выпускается только при наличии проверяемого provenance и соответствующего типа подтверждения; если семантическая поддержка не установлена, не выпускать как факт. Quote — детерминированное извлечение, не перефразировка; Translation — маркировка, оригинал и сегменты; FormalInference — сертификат и посылки; Interpretation — явная область применимости, альтернативы и неопределенность. При conflicting показать разногласие с источниками либо отказ. Unknown/unsupported — запрос уточнения, частичный ответ либо воздержание. Ни один маршрут API/stream не обходит gate. Логировать решения без утечки личных данных. Не повышать статус по самооценке генератора.

## Границы
Целостность и точность цитаты условны относительно доверенного корпуса, проверенного валидатора и реализации. Поддержка семантики и качество переводов оцениваются экспериментально. Никакой гарантии абсолютной истинности. См. формальную модель и экспериментальный протокол R6.
