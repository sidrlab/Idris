# W2 — матрица семантического соответствия

Норматив: frozen A1-r5 @ 474ea4e340b28c14b8a61ce51185461ad15be751. Код @ 5d7f13cd73c1db1ba99dd4f59d2b6066358fd704. Локализации ниже — имена определений и теорем в verification/evidence-agent/rocq, а не номера строк изменяемой ветки.

## 1. Носители и декларативный слой

| Норматив | Код | Независимый вывод |
|---|---|---|
| §2, §6–9: ID, Text, Bytes, контекст, skeleton, PEP, env, выход | W2Types.v | Phantom-tag ID, Text=list nat; Byte из W0; отдельные проверки ширины. Context, PageRequest, SItem, Payload, TP, PepRecord, Env, GateParams, PageStatus, Quote, Translation, Decision/Item/Unit соответствуют. SX хранит входное тело; выход только причина unsupported. TStA только Unreviewed. Reason не расширен. |
| §2 и §8: одна схема | Scheme, Env, GateParams | Общий фиксированный носитель и ширина. Не моделируется динамическая миграция версии; H/O формируются доверенно. Не предъявлять универсальную межсхемную корректность. |
| §3.3: Live, PageAt, Covered, PgCoh | PageSpec.v | Принадлежность M, verified, не RevA, тот же rev/fac, полуоткрытый интервал; полная позиционная квантификация, включая пустой диапазон. |
| §3.3: UsedSet, PagesRel | PageSpec.v | Существование общего p, а не только нестрогое пересечение границ; множество aid без кратности. PagesRel — свидетельствующий список длины n, nth_error на каждой позиции, compress. Не использует cover/used/choose. |
| §6–7: WF_c, WF_unit | InputSpec.v | Четыре u64 контекстных поля плюс opt RevId ширины схемы. NoDup pid, bound count, представимость uid и полей, EarlierQ по существованию индекса j<i. Пустой skeleton не запрещен дополнительно. |
| §8: RecBind, RecPol, RecOK | PepSpec.v | Определения с равенствами op, subject, territory, purpose, rev, абсолютного диапазона, top≤t; уникальная по ppid историческая политика, WF, Fresh и Permitted на top, запрос external_model с Some prov. Язык отдельно в TS5. |
| §10.3: Partition | SegSpec.v | SegAt через nth_error и полуоткрытый интервал; unique index в каждой позиции, положительная длина, end≤n, строгий рост соседних starts, непустота. Не определена через part. |
| §5.8: отображение исходов политики | GateARefl.ReleaseResult | Матч результата с независимым EvalResult, не с eval. Вспомогательный мост внутри модуля, который импортирует Alg; не импортировать этот модуль в AdmissibleA. |

## 2. Леммы и существенные вспомогательные доказательства

| Обязательство | Код | Анализ области и доказательства |
|---|---|---|
| L3.3 | PageRefl.L3_3 | Равенство двух позиционных свидетельств при PgCoh; равные длины и элементы → равные списки → равные compress. Нет K1/WF. |
| L6.1 | InputRefl.L6_1 | Эквивалентность bool/Prop, разбор опционального rev и отражения ширин/конъюнкций. |
| L7.1 | InputRefl.L7_1 | NoDup, сравнение nmax, field bounds. EarlierQ_ref доказывает эквивалентность strict prefix и j<i через firstn/nth_error, seq. Не ослабляет earlier до anywhere. |
| L8.1 | PepRefl.L8_1_bind, L8_1_pol, match | Bind — точное отражение всех равенств и времени. historical_policy_check использует L5.4/6/1; pol использует singleton и соответствие кратности, не просто наличие подходящей политики. |
| L10.1 | SegRefl.chain_sound/chain_complete, L10_1 | Индукция с обобщенным стартом и концом. Покрытие первой позиции фиксирует старт головы; уникальность покрытия и строгий порядок исключают перекрытие; хвост сдвигает старт к концу головы. Никакой положительности n в предпосылке; [] и n=0 корректно не образуют Partition. |
| L10.2 Some | PageRefl.intersecting_ref, used_ref, pages_at_ref, choose_page_ref, choose_pages_sound/complete, selected_pages_sound/complete, L10_2_some | max(start,s)<min(end,s+n) эквивалентно существованию общей позиции; проверка всех страниц относительно первой дает существование и единственность. Индукция n, затем L3.3 и LG2 для обеих компонент. CanonSet через LG1 и membership, а не equality с сортировкой. |
| L10.2 None | PageRefl.L10_2_none | Отсутствие результата iff не Covered∧PgCoh; обе стороны следуют из soundness/completeness. Конструктивно, без excluded middle, WF или K1. |
| L10.3 | LookupRefl.L10_3 | find дает membership и совпадение ключа; K1 гарантирует уникальность, converse из существования. |
| L10.4 | InputRefl.select_key_in/count/single, L10_4_payload, L10_4_record | Фильтр сохраняет точную кратность count_occ; два одинаковых элемента не считаются одним; singleton iff ровно один подходящий элемент. |
| Локальная связь сегментов | GateARefl.segment_ref, segments_ref | BYes ↔ BoundaryOK через W1; valid, nonempty, ¬BidiCtrl; Partition через L10.1. Промежуточный результат с lookup, для независимого AT заменить через L10.3. |
| Связь QR и записи | GateARefl.admitted_quote_has_entry, qr_basis_has_entry | Успешная Q конструктивно содержит eid найденной записи; QR строится из Q; повторный lookup в TS7 не может отсутствовать у достижимого успешного Q. EarlierQ/уникальность использовать в W3/W5. |
| Полная причина политики | GateARefl.release_result_ref | Все четыре исхода L5.8 отражены в None/permission_revoked/permission_denied/permission_unknown; остальные Reason невозможны здесь. |
| Тотальность | GateARefl.gate_a_total | ∀ p e u, exists! result, gate_a p e u = result. Тотальная вычислимая Gallina-функция, конструктивное свидетельство; не T4. |

Нет новой глобальной аксиомы или скрытой предпосылки в заявленном замыкании. Фактический CI, закрытые assumptions и отдельно проверенный граф приложены. Общая compress и числовые сравнения — разрешенный §11 TCB; их общность не является циклическим определением покрытия.

## 3. G1–G9

| Стадия | GateA.v | Семантика и приоритет |
|---|---|---|
| G1 | gate_a | dec_sk только sb; malformed_unit прежде остальных стадий. |
| G2 | preflight | wf_K; invalid_snapshot. |
| G3 | preflight | wf_policy; invalid_policy, включает представимость auth (см. отдельный erratum). |
| G4 | preflight | fresh текущей политики на t; stale_policy. |
| G5 | preflight | wf_c; invalid_context. |
| G6 | preflight | wf_unit; invalid_unit. |
| G7 | plan_item, qr_row | map Q-кандидатов, QR содержит решения только Q; T хранит ссылку, не вычисляет допуск Q. |
| G8 | release_item, find_basis | Сохраняются порядок, pid, kind. SQ использует готовое решение; ST ищет соответствующий DQ, раньше расположенный в силу G6; SX дает unsupported_type. |
| G9 | gate_a | Header uid/kid/ppid/c/t; UnitOk со всеми элементами, не с отфильтрованным списком. |

Приоритеты — последовательные if/match; никакой независимой перестановки ранних причин. Не выводить из этого временную изоляцию или фактический порядок выполнения вне чистой модели.

## 4. QS1–QS7

| Стадия | Код | Проверка |
|---|---|---|
| QS1 | admitQ | lookup, missing_entry, затем RevE/entry_revoked до диапазона. |
| QS2 | admitQ | len=0 либо off+len>length → invalid_range. Nat не переполняется; Rust требует отдельной арифметики. |
| QS3 | boundary_failure, admitQ | Две границы; BNo выше BUnk с обеих сторон. BYes при oracle true либо att при oracle None согласно W1. |
| QS4 | admitQ | None sel не ограничивает; Some требует точного совпадения rev. |
| QS5 | release_req, permission_reason | citation None, текущая политика/время, L5.8: deny/unknown/revoked различаются. |
| QS6 | page_claim | None preq → NoClaim. Some cover → Verified; None cover и fallback → TextOnly; без fallback → unverified_page. |
| QS7 | admitQ, quote_lease_anchors | slice(firstn/skipn), точные поля записи и контекста, aoff=base+off, kid/ppid. leaseQ получает used даже при TextOnly, [] только при NoClaim. |

TextOnly не освобождает от lease Anchor: конфликт может разрешиться после будущего отзыва; старое Q перестает быть стабильным в этот момент. Отзыв при t уже исключает anchor. При конфликте на одном aid проверка страниц происходит до дедупликации ids, значит конфликт не маскируется.

## 5. TS1–TS9

| Стадия | Код | Проверка |
|---|---|---|
| TS1 | find_basis, admitT | Только DQ по qref; иначе missing_basis прежде чтения payload. |
| TS2 | admitT, select_key | Ровно один payload по pid; ноль/несколько — соответствующие причины. |
| TS3 | admitT | dec_tp выбранных bytes, отказ декодирования локален T. |
| TS4 | admitT, select_key | Ровно одна запись PEP по rid; никакого first-match при дубликатах. |
| TS5 | finishT, rec_bindb, rec_matchb, rec_polb | Привязка и язык раньше политики; history ppid ровно одна, WF/Fresh/Permitted на top. Нет проверки текущего external_model вместо исторического. |
| TS6 | finishT | parseT именно r.resp. |
| TS7 | segmentsb, segmentb | part, BYes для левых границ исходных сегментов, непустой валидный target без запрещенных bidi controls. Правые границы следуют из цепочки и правой границы Q. Повторный lookup обеспечен для достижимого Q; иначе fail-closed в пределах helper. |
| TS8 | finishT | translation None затем derived_display Some r.prov по текущему pi,t; первая ошибка имеет приоритет. Отсутствующее право не считается Allow. |
| TS9 | finishT | Источник из Q, segs из parseT r.resp, provenance и язык из PEP, Unreviewed, vu=min(lease translation,lease display,q.vu). |

Все три release запросов используют полное различение L5.8. Ошибки H/O/payload не меняют Q при фиксированных M,Π,c,t,sk: это архитектурное наблюдение, не уже доказанный T7. Req digest/X и действительность реального PEP — внешние обязательства; сохранен C09 (символически широкий provider с Any), не добавлять незаконно bounded O в чистую функцию.

## 6. Краевые случаи L10.2 и собственные тесты

- n=0: Covered и PgCoh вакуумны, PagesRel требует [], UsedSet пуст; результат Some([],[]) даже при конфликтующих Anchor. QS2 не выпускает такую Q.
- Положительный диапазон с пробелом или конфликтом: None; отсутствие K1 допускается локальной леммой, но не gate после G2.
- Дубликат Anchor с одинаковым id/page: canonical ids содержит его один раз; разные page на том же id → None; несмежный повтор page 0,1,0 сохраняется.
- Пустой anchor и касание полуоткрытых границ не создают пересечения; другие rev/fac, непроверенные и отозванные записи не участвуют.
- Независимая Rocq проверка nonzero base/off и TextOnly→Verified на t=11, сокращение lease Q/T, отказ derived_display, обе auth-границы, семантически невалидный bounded auth, дубликаты H и сегментов, нулевая длина при конфликте. Два целевых мутанта отвергнуты.
- Финитная модель: 50 773 случаев, 0 несовпадений, 12 обнаруженных мутаций; результаты и код в соседних файлах. Не переносить конечное перечисление на универсальный результат без доказательства.

## 7. Независимость W3

Spec-модули не импортируют Alg/GateA транзитивно. AdmissibleA следует определить отдельно, использовать независимые отношения, а GateARefl только на стороне доказательств. Нельзя подменять AdmQ условиями gate_a/admitQ либо использовать lookup как определение декларативной уникальности. Рекомендуются отдельные леммы о QR, позиционном отображении и переносе lookup. W3 не выполнялся.
