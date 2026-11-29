# API — контракт-кандидат v1 (архитектура v0.2)

JSON/HTTPS, opaque IDs, versioned schema; structured errors {code,message,retryable,request_id}. OpenAPI после P0-design. Ниже логические маршруты, не существующие endpoints.

| Route | Ответ |
|---|---|
| POST /v1/search | candidates, provider provenance, capability/access, warnings, cursor; не проверенные факты |
| GET /v1/works/{id}, /expressions/{id}, /manifestations/{id}, /items/{id} | каталожные метаданные с происхождением и состоянием |
| GET /v1/passages/{id}, /facsimiles/{id}/pages/{index} | разрешенный source view, revision/locator, anchor status; не самостоятельный AI-ответ |
| POST /v1/answers | запрос с context/source revision; typed signed ReleaseUnit либо Withheld |
| POST /v1/translations | только T proposal через gate, ответ из разрешенных ReleaseUnits |
| POST /v1/dialogue | тот же gate, E0 только Q/T/Withheld; N/F/I после включения уровня |
| GET /v1/downloads/{object_id} | policy-approved временный URL или отказ |
| POST /v1/annotations/ops; GET /v1/annotations/changes | accepted/conflicts/cursor, приватная sync opt-in |
| GET /v1/graph?node=... | отношения/рамки со статусом и provenance; не факт без gate |

ReleaseUnit содержит schema_version, request_id, unit_id, ordered typed items, claim digests, evidence manifest binding, K/A/D/Π, validity time, admission/reasons, review/certificate refs, signature. Подпись над полным каноническим содержимым, а не произвольным текстом. Клиент проверяет формат, подпись/доверенный key и область допустимости до отображения. Квалификаторы и известные конфликты не разделяются на independently releasable chunks. Streaming только завершенные подписанные единицы; отмена не может скрыть квалификатор уже выпущенного атома. Служебный статус job не публикует содержание предложения. Ошибка/unknown/revoked → отказ, а не raw model fallback.

Authorization per user/object/operation; write idempotency по payload/revision, rate limits, no secrets. Офлайн replay проверяет срок/известный отзыв; устаревшая запись не обозначается действующей. Публичное чтение без аккаунта при разрешении; локальные заметки не требуют аккаунта. [Контракт выпуска](evidence-agent.md).
