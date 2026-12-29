# API — контракт-кандидат v1 (архитектура v0.2)

JSON/HTTPS, opaque IDs, versioned schema; structured errors {code,message,retryable,request_id}. OpenAPI после P0-design. Ниже логические маршруты, не существующие endpoints.

| Route | Ответ |
|---|---|
| POST /v1/search | candidates, provider provenance, capability/access, warnings, cursor; не проверенные факты |
| GET /v1/works/{id}, /expressions/{id}, /manifestations/{id}, /items/{id} | каталожные метаданные с происхождением и состоянием |
| GET /v1/passages/{id}, /facsimiles/{id}/pages/{index} | разрешенный source view, revision/locator, anchor status; не самостоятельный AI-ответ |
| POST /v1/answers | запрос с context/source revision; typed signed ReleaseUnit либо Withheld |
| POST /v1/translations | только TranslationProposal через gate, ответ из разрешенных ReleaseUnits |
| POST /v1/dialogue | тот же gate, E0 только Q/T/Withheld; N/F/I после включения уровня |
| GET /v1/downloads/{object_id} | policy-approved временный URL или отказ |
| POST /v1/annotations/ops; GET /v1/annotations/changes | accepted/conflicts/cursor, приватная sync opt-in |
| GET /v1/graph?node=... | отношения/рамки со статусом и provenance; не факт без gate |

ReleaseUnit содержит schema_version, request_id, unit_id, ordered typed items, claim digests, evidence manifest binding, K/A/D/Π, validity time, admission/reasons, review/certificate refs, signature. Подпись над полным каноническим содержимым, а не произвольным текстом. Клиент проверяет формат, подпись/доверенный key и область допустимости до отображения. Квалификаторы и известные конфликты не разделяются на independently releasable chunks. Streaming только завершенные подписанные единицы; отмена не может скрыть квалификатор уже выпущенного атома. Служебный статус job не публикует содержание предложения. Ошибка/unknown/revoked → отказ, а не raw model fallback.

Authorization per user/object/operation; write idempotency по payload/revision, rate limits, no secrets. Офлайн replay проверяет срок/известный отзыв; устаревшая запись не обозначается действующей. Публичное чтение без аккаунта при разрешении; локальные заметки не требуют аккаунта. [Контракт выпуска](evidence-agent.md).

## Уточнение E0a — подписанный конверт и запрос

Действующий нормативный контракт E0a: [frozen A1-r5](https://github.com/sidrlab/Idris/blob/474ea4e340b28c14b8a61ce51185461ad15be751/research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md) и [DECISION §9](../architecture-v0.2/DECISION.md). Для E0a при расхождении с прежними общими проектными описаниями применяется точная спецификация A1-r5; последующие уровни и E0b не утверждены этим freeze. Ниже требования, не результаты реализации.

В E0a точные структуры §16.2 имеют приоритет: Meta = ⟨issuer_namespace, schema, rqid, c, t_s, ppid, kid⟩; SU = ⟨Meta,U,dsk,dpay,dreq,dO,dH,dRv,dX,key_id⟩ для UnitOk/UnitW по точной схеме, dreq связывает весь ReqAPI (namespace, schema, route, rqid, c, canonical_request_fields; поля локального маршрута `quote` в P1 задаёт [контракт signer](signer.md#типы-и-байты)), dsk/dpay — точные входы, dO/dH/dX — обязательства проекции; E0b поля по §16.2 не означают ее приемку. Аутентифицировать версию и все обязательства, не смешивать схемы. rqid резервируется атомарно в (namespace,subject), повтор лишь канонически того же запроса и без обхода V1; конфликт отклонять. Внешняя ссылка Q — проверенное пространство высокоцелостного выпуска R3, не голая пара uid/pid. Проверять формат, подпись, ключ, контекст, запрос, время, известную актуальную Π и авторизованную проекцию V4; отказ без сырого текста. После фиксации авария — транспортный отказ, не выдуманный подписанный Reason. Офлайн E0 закрыт до принятого делегирования.
