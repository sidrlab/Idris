# Независимая реконструкция и сверка семантики W3

Контроль: 7872a909ecc2bc48386e81fa8ad9e794e0c9c472; frozen blob ac7cbdbecb2ff2bf871a76edd3e95ea0c8abbec5. Ссылки на строки frozen — файл research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md. Все ссылки на Rocq — verification/evidence-agent/rocq/ в контрольном дереве.

## 1. Нормативный язык, границы и носители

A1 §2: скаляры Unicode, а не байты/UTF-16; натуралы в модели без переполнения; идентификаторы типизированы тегами и имеют ширины только при проверке кодируемости. Types.v: различные теги, Byte с конструктивным сертификатом <256, Bytes=list Byte. TextSpec.v: scalar n<1114112 и исключение суррогатов 55296..57343; valid=Forall scalar эквивалентен индексному квантору конечного списка; utf8len — сумма u8; bounded_digest = n<2^(8*hash_bytes). Не вводится условие hash_bytes>0 в T4. GateParams содержит произвольные функции декодирования, разбора, oracle gbw и kid; они параметры, а не глобальные аксиомы. W2Types определяет только E0a-конструкторы, Unreviewed единственный TStA, нет N/F/I и Reviewed. Семантика §11 параметрическая, не утверждение о корректности реализации декодеров.

## 2. Матрица независимой сверки frozen §11, строки 583–633

| Формула frozen | Проверка тела и силы |
|---|---|
| AdmUnit | Ровно пять конъюнктов WF_K, WF_Policy, Fresh, WF_c, WF_unit. Никаких wf_*b или вызова preflight. |
| AQ1 | In e M.E, eid=ev, универсальная идентичность всех совпадающих записей и отсутствие RevE. Это не count=1: в изолированном AdmQ точные дубли равных значений допустимы согласно формуле; при UnitOk K1 исключает даже такие дубли. |
| AQ2 | 1≤len, off+len≤length(txt); не просто bound off. |
| AQ3 | Свидетели y,z, равенство полного списка с q_txt посередине, |y|=off, |q_txt|=len; не equality длины, не slice как определение. |
| AQ4 | Два относительных скалярных смещения off и off+len, не q.aoff. |
| AQ5 | c.sel=None либо Some erev e. |
| AQ6 | Субъект, ревизия (не ObjId), citation, территория, назначение, provider=None, t. |
| AQ7 | Все 10 равенств: pid,ev,off,len,rev,obj,orig,aoff=base+off,kid=gp_kid M,ppid. Остальные поля q фиксируют AQ3/8/9. |
| AQ8 | PageOK именно на erev e и q.aoff; AQ7 связывает координату с входом. |
| AQ9 | LeaseQOK с тем же запросом и ev; QuoteAnchorSet зависит от preq, а не статуса PageSt. Some включает UsedSet и при TextOnly, None — пустой предикат. |
| AdmQ | ∃ e, все девять конъюнктов; False вне SQ. |
| PageOK(None) | Только NoClaim, ни Verified, ни TextOnly. |
| PageOK(Some) | Verified f ps ids с C=Covered∧PgCoh, PagesRel и CanonSet AnchorLt; либо TextOnly f, fallback=true, ¬C. Альтернативы несовместимы; fb=true не разрешает произвольный TextOnly при C. |
| AT1 | j<i и точное nth_error items j=Some(mkItem qr KQ (DQ q)); не произвольное In, не поздняя Q, не DW. |
| AT2 | Точная кратность ключа pid =1, membership пары (id,b), dec_tp=Some tp. |
| AT3 | Точная кратность rec_id=tp_proc=1, membership r, id совпадает. |
| AT4 | RecOK и точное равенство языка; RecOK раскрывается в RecBind и RecPol. |
| AT5 | parseT(r.resp)=Some tr.segs, не просто успешный разбор. |
| AT6 | Partition выходных сегментов на q.len; ∃ src, In src M.E, eid src=q.ev; для каждого g граница q.off+g.off, tgt≠[], valid, ¬bidi_ctrl. Не подменяет относительную координату абсолютной. Изолированный AdmT не требует AdmQ для q — ровно frozen; T4 связывает реальный DQ. |
| AT7 | Два разных запроса к текущей политике: translation с None и derived_display с Some(rec_prov); каждому нужны Permitted и LeaseOK. |
| AT8 | Полное равенство с mkTrans: pid,qref,q.rev,q.aoff,q.len,r.tlang,tr.segs,Unreviewed,r.id,r.prov,r.mver,r.gl,min(vT,vD,q.vu). Самоссылка на tr.segs не свобода: AT5 фиксирует его. |
| AdmT_a | Восемь свидетелей j,q,b,tp,r,src,vT,vD, все восемь AT; False вне ST. |
| Admissible_a | ∀h items, U=UnitOk h items → ∃sk с точным декодером, AdmUnit, точным заголовком, равенством упорядоченных карт (pid,kind), индексными импликациями DQ/DT и точным DW unsupported_type для SX. |

Для последней строки два nth_error вместо ограничения i<|items| эквивалентны на условии map equality: из равенства списков отображений следует равенство длин, значит при каждом существующем items[i] существует sk.items[i] на том же i. Поскольку map сохраняет порядок, нельзя скрыть потерю, перестановку или подмену kind. В частности KT включает qref, KX включает tag. DW для SQ/ST нормативно не ограничивается причиной.

## 3. Содержательная независимость и общие примитивы

Статически извлечён граф локальных Require Import из всех 14 модулей замыкания. Корень AdmissibleA → Types, PolicyTypes, W2Types, TextSpec, ManifestSpec, BoundarySpec, PolicySpec, GenericSpec, PageSpec, InputSpec, PepSpec, SegSpec; PageSpec → OrderInstances дополнительно. Остальные дуги идут только к элементам того же списка. Ноль путей к Alg/Refl/GateA. Фактический rocq dep в авторском CI подтвердил guard. Использование Refl в AdmissibleAUnique, GateASound, GateANegative — доказательный слой, не определение Adm*. GateAt относится к proof-layer, не часть нормативного предиката. ReleaseResult и segments_ref не протекают в декларативный слой.

Содержательная проверка общего TCB:
- GenericSpec: compress удаляет только смежные повторы; реализация сохраняет последний представитель серии, но при равенстве PageIdx это тот же идентификатор. Несмежные повторения должны сохраниться. StrictlySorted требует строгое отношение соседей, CanonSet сочетает это с точным iff membership; AnchorLt — строгий порядок натуральной проекции инъективного Id. Не требуется вычислимый компаратор в L11.2-Q. OrderInstances содержит конструктивные свойства Nat.compare. Старые LG.2 и W0 intrinsic Byte сохранены.
- InputSpec: pid/kind исчерпывающе по конструкторам, key_count=count_occ id_eq_dec (map key xs) x, точные дубликаты считаются, не dedup; EarlierQ индексная, не просто наличие qref. WF_unit включает NoDup, nmax, кодируемость и EarlierQ. WF_c содержит именно четыре u64 и optional RevId digest.
- ManifestSpec: win=cl++txt++cr, lo=base−|cl|, hi=base+|txt|+|cr|. Условие K3 исключает усечение вычитания в релевантной области. sot/eot и их булевы формы совпадают с определениями. K1 уникальность EvId и AnchorId; K2 valid всех текстов; K3 предел и контекст; K4 равенство ObjId, согласие длин и перекрывающихся окон; K5 положительная длина Anchor, ревизия и известная граница; K6=True по erratum/локальности; K7 att в диапазоне и отсутствие опровержений/расхождения известных ответов; K8 representability. L3.4, L3.8 приняты W1, сохранены. BoundarySpec: oracle win на |cl|+i; Some true или None∧att(base+i). Some false не преодолевается att. Не заявляется корректность gbw.
- PageSpec: Live включает membership, verified, отсутствие RevA при t, rev и fac; InSpan полуоткрытый; Covered квантифицирует все позиции, PgCoh не все anchors глобально; UsedSet точно пересечение непустой позиции; PagesRel длина n, nth_error на каждой позиции, compress серии. Для n=0 пустая последовательность, не фиктивный Anchor; AdmQ отдельно требует n≥1. Конфликт в другой fac/rev или вне диапазона не влияет на C. K6 не блокирует единицу из-за конфликтов.
- PolicySpec: m/ mo различают Any и OneOf, None provider допускается только Any; matches включает все шесть полей с точной op; active=[from,until); RevB/RevO/RevE/RevA наступают при θ≤t. LiveAllow требует отсутствие RevB; LiveDeny не отменяется RevB. Permitted = ¬RevO ∧ ∃LiveAllow ∧ ¬∃LiveDeny. Fresh=[iss,iss+ttl). Chg включает from/until всех совпадающих правил, RevB их basis, RevO объекта; не только live allow. MinOK: v≤cap, не больше любого будущего события и v=cap либо v — будущее событие. Это точный минимум, а не произвольный консервативный срок. ChgK учитывает RevE и релевантные RevA. Две стадии LeaseQOK. Полный bounded_policy включает auth: ширины reviewer,key,proto,Pat Lang, from/until, optional revoked, длину списка; семантические полномочия E0b не проверяются, точно DECISION §10.1.
- PepSpec: RecBind проверяет op=external_model, subj/ter/pur, rev и пару aoff,len, top≤t. RecPol выбирает ровно одну историческую политику по PolicyId, требует WF_Policy, Fresh при top, Permitted запроса external_model с Some provider при top. Текущая политика не подменяет историческую и не отменяет задним числом разрешённую обработку. Вход доверен в рамках одной схемы; фактический Exec вне чистого E0a. 
- SegSpec: каждый g имеет len≥1 и off+len≤n; ∀p<n ∃! k (SegAt через nth_error) — уникальность по индексу, включая одинаковые сегменты; последовательные элементы строго упорядочены и список непуст. Равенство с цепочкой contiguous offsets конструктивно подтверждено в малой модели, L10.1 принято W2. bidi_ctrl соответствует A1 списку directional embeddings/overrides 8234–8238 и isolates 8294–8297; не утверждает отсутствие всех Unicode spoofing.

## 4. Функциональность

L11_2_Q: без WF_K. Из AQ1 обоих свидетелей запись e=f по универсальному равенству. AQ3 фиксирует каждый индекс текста при длине len; list_index_ext → равенство. AQ7 фиксирует 10 полей. PageOK_unique: отсутствие preq однозначно; при Some Verified/TextOnly несовместимы; два Verified имеют равные ps по L3.3 и ids по LG.2, требующему лишь иррефлексивность и транзитивность; WF_K не используется. AQ9 и MinOK_unique дают равенство lease, включая одинаковое P_Q по AQ7. Все поля QuoteOut покрыты.

L11_2_T: только NoDup(map item_pid items). Из AT1 членство обоих mkItem с одинаковым pid, nodup_map_unique → один q. AT2/3 точная кратность фиксирует b,tp,r; AT5 фиксирует segs; AT7 оба MinOK дают однозначные vT/vD; AT8 фиксирует все поля. Доказательство не требует корректности M, предварительного AdmQ, корректности декодеров, ширины или FV. NoDup следует из AdmUnit.WF_unit и map equality. Важное замечание к обоснованию необходимости NoDup во frozen: даже без него уникальная запись r через RecBind фиксирует rev,aoff,len, поэтому разные диапазоны не могут дать два допустимых T. Различие q.vu даёт настоящий контрпример полной функциональности. См. COUNTEREXAMPLES и дополнительную лемму.

## 5. T4: доказательство, а не сверка отчёта

GateASound.v:
1. preflight_sound разбирает ровно пять вычислительных предикатов; L3.5/L5.4/L5.6/L6.1/L7.1 в обратном направлении обеспечивают независимые AdmUnit конъюнкты. Никакая глобальная предпосылка не добавлена.
2. admitQ_sound: K1 выведена из AdmUnit, lookup+L10.3 идентифицируют запись; RevE_ref, арифметика span, L4.1 и opt_b_spec отражают QS1–4; release_result_ref даёт Permitted (через EvalResult), не равенство произвольному булеву разрешению; L2.2 даёт свидетелей текста; конструкция всех AQ7 полей; L10.2 обе ветви cover дают PageOK; used_ref+L5.7 дают точный lease. K1 — локальная лемма моста, не дополнительная гипотеза T4.
3. finishT_sound: L8.1 проверяет RecBind/Pol/язык; точное ветвление parseT, segments_ref, L10.3 превращают lookup в In+eid; оба permission_reason→Permitted и lease_sound; точный конструктор AT8. Дополнительная K1 снова локальна и доказана из preflight.
4. admitT_sound: L10.4 для payload/record возвращает точную кратность, In и key. Предпосылка BASIS нужна только для леммы, выводится earlier_basis_sound. find_basis_in и qr_row_sound гарантируют реальную QR-строку, которая происходит из SQ и admitQ= DQ. EarlierQ даёт индекс j<i, NoDup фиксирует именно выбранный SQ. Двойное nth_error_map восстанавливает точный mkItem с DQ в выходном списке. Двухфазная обработка не допускает использования поздней или withheld Q.
5. release_alignment индуктивно сохраняет упорядоченную пару pid/kind для каждого s.
6. T4 для произвольных p,e,u: если out=UnitOk, ветви декодера/preflight, возвращающие UnitW, невозможны; успешный путь строит точные sk,h,items. Для каждого i двойной nth_error_map+инъекция возвращают соответствующий release_item. SQ→DQ sound, SQ→DT невозможно; ST→DT sound, ST→DQ невозможно; SX→DW exact. UnitW допускается предикатом без дополнительных требований — это нормативная вакуозность, а не пропущенный случай.

Нет кругового доказательства: Adm* не зависят от GateA/Refl. Reflection используется для доказательства мостов от принятых алгоритмов к независимым формулам, а не для определения нормативного слоя. L11.2 не опирается на T4. T4 не опирается на N-*. Safety не означает обратной импликации, отсутствия ложных отказов или существования допуска (W7 отдельно).

## 6. N-*

GateAt фиксирует декодирование, реальный UnitOk, оба индекса и точное d. GateAt_semantics использует T4, равенство sk по функциональности декодера; не вводит новой предпосылки о корректности sk. N_U исключает UnitOk при отсутствии декодированного допустимого sk, N_U_invalid и N_U_decode покрывают соответствующие случаи. N_Q/N_T — контрапозиции реального DQ/DT к их полным AdmQ/AdmT, N_X — точный DW unsupported_type.

N_Q_missing/revoked/span/boundary/selection/permission/required_page используют AQ1–8 с нужным свидетелем источника. Предпосылка membership+eid в span/boundary/selection/permission не избыточная: без неё можно предъявить чужую плохую запись. N_Q_verified_facts даёт Covered, PgCoh, PagesRel, CanonSet UsedSet и связь fac с запросом, исключая все посторонние, revoked, candidate или непересекающиеся Anchor. Отзыв одного Allow не запрещает DQ, если другой LiveAllow сохраняется, нет Deny/RevO. LiveDeny не аннулируется RevB. Конфликт разрешает TextOnly только при fallback; Q lease включает даже конфликтующие релевантные Anchor; T наследует зависимость через AT1/AT8. T4 не доказывает полноту локальности (неизменность положительного допуска других элементов) — это свойство алгоритма и принятых регрессий W2, а не новая цель T4.

N_T_no_basis, payload_count/decode, record_count/bind/history/language/response, partition/segment, rights соответствуют AT1–7. Кванторы над всеми релевантными свидетелями необходимы для вывода отсутствия T, а не наличия какого-то плохого кандидата. N_T_partition и N_T_segment сформулированы для предложенного выходного tr. Чтобы получить непосредственно отказ от любого DT при ошибке parsed gs, подставить равенство AT5 в AT6. Дополнительные леммы в IndependentW3.v явно формулируют эту входо-ориентированную форму. Это не обратная полнота и не ослабление/изменение T4.

N-GR: реальные границы графем только при внешних FV-A4/A5/A17. При произвольном gbw=Some true нельзя исключить разрез кластера. Начала сегментов — AT6/TS7; концы следуют из Partition + следующего начала или правой границы Q (AQ4). Frozen N-GR ссылается на AT7 вместо AT6 — редакционное замечание, не дефект формулы или доказательства.

## 7. Машинные свидетельства и тесты

Сопоставлены все 78 объявлений Lemma/Theorem/Example W3 с 78 уникальными Print Assumptions и 78 строками регистра: нет пропущенных и лишних имён. Исходники не содержат новых запрещённых деклараций по статическому поиску. Фактический авторский CI, привязанный к faee6750, имеет 78/78 и 7/7 closed; чистые 54 модуля, четыре независимые регрессии W0–W2, rocq check, 13 targeted mutation rejects, обе независимые проверки coordinated compress. Изменение только документации от machine SHA сохраняет объект проверки. См. VERIFICATION.log.

ExamplesW3 проверяют False вне типов, конфликт через конкретные PageAt, fallback, строгий CanonSet, дубликаты payload/record, раннюю базу, второй Allow, lease, overlap, относительную координату, два права, точную декомпозицию и aoff. W3GateCases положительный вывод через T4 и вычислительный assembled_exact_output, не независимое построение всей положительной семантики; достаточно интеграционного smoke, не NV. Мутации доказательства могут выявлять изменения формы доказательств без независимой проверки, что новое утверждение ложно; для ряда условий дополнительно предъявлены явные конечные контрсвидетели. Тестовый корпус не является исчерпывающим перебором всех AQ/AT. Воспроизводимость усилена git archive точного SHA и отдельным CI, без изменения кандидата.

## 8. Финальный независимый машинный результат

CI 46775939994, job 143101307800, SHA 3252e94b0d0da47a3e79b355cf04714c55b4ed8d: completed/success. Чистая сборка из git archive кандидата, все 78 Print Assumptions W3 и 10/10 независимых закрыты; rocq check и независимые регрессии W0–W2 завершились. Утверждения о единственности диапазона без NoDup, контрмодель полной функциональности без NoDup, входные отрицательные следствия сегментации и остальные независимые тесты подтверждены. Общее число 88 — число проверенных деклараций W3 и новой рецензии, а не число различных глобальных предпосылок. Дополнительные конечные модели и исторические Gallina-мутации — разные виды свидетельств. Блокирующих математических дефектов в области W3 не установлено. PASS WITH NON-BLOCKING REMARKS.
