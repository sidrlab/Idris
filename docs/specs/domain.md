# Доменная модель v0.2

Статус: утверждена владельцем 2026-12-12 ([DECISION §40](../architecture-v0.2/DECISION.md#40-2026-12-12--p0-design-закрыт)); строки AuditLog и Provenance — 2026-12-13 ([DECISION §46](../architecture-v0.2/DECISION.md#46-2026-12-13--adr-0015-утверждён)).

Нормативные типы; конкретная схема БД — при реализации (ADR-0003). Смысл терминов — [GLOSSARY](../../GLOSSARY.md); здесь поля, обязательные связи и правила идентичности. Все идентификаторы opaque, стабильны в пределах указанной ревизии; никакого автоматического слияния по заглавию.

| Тип | Поля и обязательные связи |
|---|---|
| Work | Арабское название, варианты; атрибуция и школа — утверждения с provenance |
| TextExpression | Work; ответственные лица, язык, метод, происхождение |
| EditorialExpression | Specialization TextExpression; редакторский аппарат |
| TextRevision | TextExpression; exact bytes, encoding, scalar sequence, hash, source mapping |
| Manifestation | Embodies TextExpression; печатный/цифровой формат; publisher/year/volume/edition statement |
| Item | Конкретный экземпляр Manifestation: holding, shelfmark, экземплярный аппарат; физический или цифровой экземпляр с явным kind |
| DigitalObjectRevision | Вид контейнера (PDF/image/text), format, bytes/hash, provider/version; не тождествен Item |
| Facsimile | Конкретный Item; способ: съемка физического Item или постраничный цифровой Item (born-digital); происхождение |
| FacsimileRevision | Facsimile; DigitalObjectRevision |
| Page | FacsimileRevision + volume/file index (0-based), printed_label, folio/side, dimensions, Canvas при наличии; label не уникальный ключ |
| Passage | TextRevision + half-open Unicode scalar span [start,end), context locator; текст — срез, не редактируемый дубликат. Каноническое кодирование диапазона — (offset, length) в скалярах, [start,end) — производное обозначение (A1-r5 §2, AV-15) |
| Anchor | Passage ↔ Page/Zone, polygon в исходной системе координат, метод, статус verified/candidate/unavailable, provenance и reviewer; many-to-many; для доказательного выпуска — только verified Anchor из манифеста, покрывающий диапазон цитаты |
| Entry | EvId внутри Manifest, TextRevision, base_offset при фрагменте, locator, exact range, manifest binding, origin; права проверяются отдельно |
| Frame | Утверждение с путем голосов, содержанием, modality, stance, conditions, context, anchor и ревизией разметки |
| Annotation | UUID, owner, селекторы точных ревизий, kind/content, base revision/tombstone; не часть оригинала |
| Translation | Исходный диапазон и digest, target language, segments, provider/version/glossary, review state; отдельный слой |
| AuditLog | Запись: номер, монотонный в пределах базы; время t; вид события из закрытого перечня; Op; для решения — результат (Allow, Deny(rule), Deny(revoked), Unknown) и lease; ppid; субъект, территория и назначение контекста c; объект и дайджест показанного — RevId, EvId, AnchorId, дайджест ReleaseUnit; ⟨offset, len⟩ или страница; для исполнения — номер его решения; для [очистки](book-package.md#очистка) — удалённая ревизия, результат для storage (не Allow), ppid и контекст, без Op и lease; для [очистки одних единиц](quote-path.md#хранение), `units_cleanup`, — то же, но результат для cache; для выпуска — rqid, key_id и номер Reason, если удержана вся единица, без дайджеста единицы. Только целые числа и байтовые значения фиксированной длины, без текста; только дописывается ([ADR-0015](../adr/0015-core-storage.md)) |
| Provenance | Наблюдаемое ядром: объект (дайджест) и вид — TextRevision, FacsimileRevision, Anchor, Entry; источник — дайджест книжного пакета или исходного объекта; способ — импорт пакета или acquisition; версия ядра; время t. Запись без объекта адресуется как OriginId (Entry.orig, Anchor.basis.prov): у acquisition — с номером её записи исполнения в AuditLog, у Anchor из пакета — только вид, способ и факсимиле, без пакета, версии и t ([DECISION §80](../architecture-v0.2/DECISION.md#80-2026-12-30--адреса-anchor-и-textrevision-f-014-f-016)). Заявленное происхождение — байты пакета рядом, ядро его не толкует (I11); только дописывается ([ADR-0015](../adr/0015-core-storage.md)) |

Кодекс может включать несколько Works, область листов и слоев. Для OCR создается TextRevision/TextExpression с документированным происхождением; скан не считается доказательством правильности OCR. Репринт может сохранять TextExpression, но изменять Manifestation и Page. Правило идентичности TextExpression документируется и проверяется, не вычисляется только по смене ответственного.

Независимые поля: rights decision по операции, доступность артефакта (remote/local/missing), статус alignment. Не подменять их единым scan_verified. Оригинальные байты сохраняются при разрешении; нормализованный индекс отдельно, с картой к исходным scalar offsets; UTF-8 bytes и Unicode scalars не смешиваются. Доменный слой не делает сетевых вызовов. См. [evidence-agent](evidence-agent.md).

## Уточнение E0a — типы, идентичность и диапазоны

Действующий нормативный контракт E0a: [frozen A1-r5](https://github.com/sidrlab/Idris/blob/474ea4e340b28c14b8a61ce51185461ad15be751/research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md) и [DECISION §9](../architecture-v0.2/DECISION.md). Для E0a при расхождении с прежними общими проектными описаниями применяется точная спецификация A1-r5; последующие уровни и E0b не утверждены этим freeze. Ниже требования, не результаты реализации.

Типы ID не взаимозаменяемы: скаляры u64, дайджесты/контентные адреса фиксированной ширины 8·ℓ_H, без усечения (§2, §15). RevId, ObjId, FacId, EvId, AnchorId, PolicyId, RecId и другие адреса типизированы; PageIdx, Lang, ProvId и другие скаляры имеют собственные типы. Схема закреплена на вычисление; числовое совпадение разных схем не удостоверяет идентичность. Pat<T> = Any | OneOf(list T), obj : Pat<RevId>, остальные поля Rule типизированы своими ID. Anchor.label — Text, не идентификатор страницы. Ревизия источника отлична от отдельной записи acquisition: новая запись получает новый EvId, исторические записи неизменны; атомарная проверка S5/S11 и монотонные отзывы S9 применяются по §16.1. Диапазоны кодируются (offset,length) в скалярах, [start,end) производен.

Формат книжного пакета, адреса его объектов и импорт — в [book-package](book-package.md).
