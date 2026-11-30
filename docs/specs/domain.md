# Доменная модель v0.2 (proposed)

Нормативные типы-кандидаты; конкретная схема БД после ADR-0003. Все идентификаторы opaque, стабильны в пределах указанной ревизии; никакого автоматического слияния по заглавию.

| Тип | Смысл / обязательная связь |
|---|---|
| Work | Интеллектуальный труд, арабское название, варианты; атрибуция и школа как утверждения с provenance |
| TextExpression | Текстовое выражение Work; ответственные лица, язык, метод, происхождение |
| EditorialExpression | Редакторское выражение с собственным аппаратом; specialization TextExpression |
| TextRevision | Неизменяемая ревизия Expression: exact bytes, encoding, scalar sequence, hash, source mapping |
| Manifestation | Издательский выпуск, печатный/цифровой формат; embodies Expression; publisher/year/volume/edition statement |
| Item | Конкретный экземпляр Manifestation: holding, shelfmark, экземплярный аппарат; физический или цифровой экземпляр с явным kind |
| DigitalObjectRevision | Неизменяемый цифровой артефакт (PDF/image/text container), format, bytes/hash, provider/version; не тождествен Item |
| FacsimileRevision | Воспроизведение конкретного Item, связь с DigitalObjectRevision и происхождением съемки |
| Page | FacsimileRevision + volume/file index (0-based), printed_label, folio/side, dimensions, Canvas при наличии; label не уникальный ключ |
| Passage | TextRevision + half-open Unicode scalar span [start,end), context locator; текст — срез, не редактируемый дубликат. Каноническое кодирование диапазона — (offset, length) в скалярах, [start,end) — производное обозначение (A1 §2, proposed, AV-15) |
| Anchor | Passage ↔ Page/Zone, polygon в исходной системе координат, метод, статус verified/candidate/unavailable, provenance и reviewer; many-to-many; для доказательного выпуска — только verified Anchor из манифеста, покрывающий диапазон цитаты |
| EvidenceEntry | EvId внутри манифеста выпуска, TextRevision, base_offset при фрагменте, locator, exact range, manifest binding, origin; права проверяются отдельно |
| Frame | Утверждение с путем голосов, содержанием, modality, stance, conditions, context, anchor и ревизией разметки |
| Annotation | UUID, owner, селекторы точных ревизий, kind/content, base revision/tombstone; не часть оригинала |
| Translation | Исходный диапазон и digest, target language, segments, provider/version/glossary, review state; отдельный слой |

Witness — роль экземпляра/выражения в текстологическом аргументе. Кодекс может включать несколько Works, область листов и слоев. Для OCR создается TextRevision/Expression с документированным происхождением; скан не считается доказательством правильности OCR. Репринт может сохранять Expression, но изменять Manifestation и Page. Правило идентичности Expression документируется и проверяется, не вычисляется только по смене ответственного.

Независимые поля: rights decision по операции, доступность артефакта (remote/local/missing), статус alignment. Не подменять их единым scan_verified. Оригинальные байты сохраняются при разрешении; нормализованный индекс отдельно, с картой к исходным scalar offsets; UTF-8 bytes и Unicode scalars не смешиваются. Доменный слой не делает сетевых вызовов. См. [evidence-agent](evidence-agent.md).
