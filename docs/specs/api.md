# API — предварительный контракт v1
JSON/HTTPS, opaque IDs, structured errors {code,message,retryable,request_id}. Схема OpenAPI после P0.
- POST /v1/search {query,locale,filters,cursor} → candidates[], warnings[], next_cursor.
- GET /v1/works/{id}, /editions/{id}, /passages/{id}, /manifestations/{id}/pages/{index} → metadata, evidence, access state.
- POST /v1/translations {passage_revision,target_locale,mode} → job/stream segments with evidence.
- POST /v1/dialogue {passage_revision,question,locale} → stream with evidence refs.
- GET /v1/downloads/{manifestation_id} → policy-approved short-lived URL or refusal.
- POST /v1/annotations/ops {operations,device_id} → accepted/conflicts/cursor; GET /v1/annotations/changes?cursor=...
- GET /v1/graph?node=... → typed edges with status.
Authorization per user/object; streaming cancellation; request limits; idempotency for writes; versioned schemas; no provider secrets in responses. Public reads may work without registration subject to provider policy; local annotations do not require account.