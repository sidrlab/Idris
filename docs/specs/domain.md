# Доменная модель
Work: id, canonical_title_ar, aliases, authors, disciplines, school_assertions[] (с evidence/status).
Edition: id, work_id, publisher, editor, year, volumes, catalog_refs. Не объединять автоматически при несовпадениях.
Manifestation: id, edition_id, provider_id, external_id, format, version, hash, access_policy_id. PDF, скан, HTML или электронный текст.
Page: manifestation_id, index (0-based), printed_label (строка), volume, image_uri; index не равен печатной странице.
Passage: id, manifestation_id, raw_text, offsets (Unicode code points), context_hash, locator, extraction_method, review_status. Нормализованный индекс отдельно, с обратной картой смещений.
Anchor: passage_id, page_id, polygon/rect в нормализованных координатах оригинала, confidence, alignment_method, state=verified|candidate|unavailable.
Evidence: provider, external_id, edition, locator, retrieval_time, hash, exact_excerpt, access_policy; immutable revision.
Translation: id, passage_revision, source_lang, target_lang, segments, model_version, glossary_version, status.
Annotation: uuid, owner, anchor, kind, content, revision, timestamps, tombstone; независимо от файла.
Relation: subject, predicate, object, evidence[], reviewer, status.
Идентификаторы стабильны внутри версии; изменения содержимого создают новую ревизию. Межизданческие соответствия — гипотезы до проверки. Состояния доступности: scan_verified, text_only, candidate, unavailable. 