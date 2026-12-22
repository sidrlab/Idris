# W13 — первый отказ в E0a

[Задание](../../rocq/W13_STATUS.md#задание) связывает причины из [A1-r5 §9.2](../../../../research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md#9-выход-gate) с порядком [§10](../../../../research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md#10-функция-допуска-gate_a). [DECISION §54](../../../../docs/architecture-v0.2/DECISION.md#54-2026-12-20--формула-t4r-и-номер-w13) фиксирует [формулу и таблицы T4r](../../../../research/evidence-agent/T4R.md#формула-и-область-наблюдения) на `f2a22e54f3bda6df878f4c7d63aed42b68da1e9d`. [Точные типы и определения](STATEMENTS.txt) идут в порядке [AuditW13.v](../../rocq/AuditW13.v) и [LinkW13.v](LinkW13.v).

## Формула и посылки

В момент выпуска для любых параметров `p`, окружения `e = (M, Π, H, O, c, t)` и сырого входа `u` цель имеет вид `FirstFailureSpec.R p e u (gate_a p e u)`. В таблицах `G(sk)` означает успешное декодирование в sk вместе с AdmUnit. Обозначим `gate_a p e u = UnitOk h I` через OUT, `nth_error (sk_items sk) i = Some s` через S[i] = s, аналогично для I. Условие **позиции** объединяет G(sk), OUT и S[i] = s указанного вида. Все индексы начинаются с нуля.

<!-- rocq-names: goals -->
| Цель | Имя Rocq | Посылки и результат |
|---|---|---|
| T4r | `FirstFailure.T4r`, `FirstFailureSpec.R` | Без входных гипотез. Для любого ω равносильны UnitW ω и первый сбой общих проверок с кодом ω. Для каждого sk при G(sk) есть одна общая пара h, I с OUT, точным заголовком, выравниванием и всеми позиционными эквивалентностями. |
| Наблюдения | `FirstFailureSpec.UnitObservation`, `FirstFailureSpec.ItemObservation`, `FirstFailureSpec.ItemChain` | Первая часть наблюдает равенство всего V с UnitW, вторая — равенство решения с DW. В обоих случаях ω пробегает все 26 значений Reason. Цепочку определяет s. Только TS1 читает I и только через AT1 с j < i. |
| Позиция | `FirstFailure.T4r_item` | Из условия позиции следует существование x в I[i] с эквивалентностью для каждого ω. Тот же I используется при проверке основы ST. |
| Успех | `FirstFailure.observed_success`, `FirstFailure.T4r_unit_success`, `FirstFailure.T4r_item_success` | При определённости строк и эквивалентности наблюдения с First полный префикс равносилен отсутствию отказа для всех ω. Для единицы посылок нет. Для элемента нужны условие позиции и I[i] = x. |
<!-- /rocq-names -->

Коды определены для фактического [шлюза](../../rocq/GateA.v). Уточнения [DECISION §10.1](../../../../docs/architecture-v0.2/DECISION.md#101-erratum-e0a-auth-w2-s1-01-closed), [§10.2](../../../../docs/architecture-v0.2/DECISION.md#102-erratum-e0a-page-locality-w2-s2-02-closed) и [§49](../../../../docs/architecture-v0.2/DECISION.md#49-2026-12-19--нормативные-уточнения-пояснений-a1-r5) учитываются при разборе политик, страниц и границ T4c. Для фиксированной цепочки ItemObservation одинаково оценивает любые решения DQ и DT. Значения при допуске характеризуют [T4 и T4c](../w10/AUDIT.md#формулы-и-посылки). Замена ранней DQ способна изменить AT1 последующего перевода. Единственность всего V из одной R не следует. Повторный показ, E0b, соответствие Rust, корректность внешних декодеров и оракула в T4r не входят. См. [W13-D-01…04](../w13-review/FINDINGS-definitions.md#таблица-замечаний).

## Префикс и определённость строк

В [спецификации](../../rocq/FirstFailureSpec.v) `Prefix C k w` хранит данные после k успешных строк. Для каждого достигнутого k < n свойство `Determinate` требует либо Pass с единственными следующими данными и отсутствие всех Fail, либо Fail с единственным кодом и отсутствие всех Pass. Это свойство отношений на значениях. Доказательства и разрешающие правила могут различаться.

<!-- rocq-names: prefix -->
| Формула | Имя Rocq | Посылки и результат |
|---|---|---|
| Цепочка | `FirstFailureSpec.Chain`, `FirstFailureSpec.Row`, `FirstFailureSpec.PrefixData`, `FirstFailureSpec.no_row` | Заданы число строк n и строка для пары k, w. При неверной форме данных или индексе вне таблицы оба отношения ложны. |
| Шаг | `FirstFailureSpec.Pass`, `FirstFailureSpec.Fail`, `FirstFailureSpec.Prefix`, `FirstFailurePrefix.prefix_step` | При k = 0 требуется Start. При k < n из префикса длины k и Pass в v следует префикс длины k + 1 с v. Обратное разложение даёт определение Prefix. |
| Отказ и успех | `FirstFailureSpec.First`, `FirstFailurePrefix.first_at`, `FirstFailureSpec.Success` | При k < n свидетели Prefix и Fail дают First с тем же ω. Успех требует свидетеля Prefix длины n. |
| Единственность | `FirstFailurePrefix.prefix_unique`, `FirstFailurePrefix.fail_stops`, `FirstFailurePrefix.first_unique` | При Determinate два префикса одной длины имеют одинаковые данные. Сбой на достигнутой строке k исключает все префиксы большей длины. Два первых сбоя совпадают по коду. |
| Исчерпание | `FirstFailurePrefix.chain_outcome`, `FirstFailurePrefix.success_no_first` | При Determinate либо Success и ни одного First, либо нет Success и существует ровно один ω с First. |
| Строка с новыми данными | `FirstFailureRows.decode_cases` | Любое значение option. Some задаёт данные, None задаёт код. |
| Сохранение данных | `FirstFailureSpec.keep`, `FirstFailureSpec.require_row`, `FirstFailureSpec.exclude_row`, `FirstFailureRows.keep_cases`, `FirstFailureRows.require_cases`, `FirstFailureRows.exclude_cases` | Для keep нужны полнота и несовместимость условий. Для require достаточно отражения успеха булевым тестом, для exclude — разрешимости нарушения. |
| Область цепочек | `FirstFailureRows.G_rows`, `FirstFailureRows.QS_rows`, `FirstFailureRows.TS_rows`, `FirstFailureRows.SX_rows` | Для G и SX ограничений нет. Для QS нужна K1(M). Для TS нужны K1(M) и NoDup списка pid в I. |
| Переход к наблюдению | `FirstFailureQ.observation_of_trace` | При Determinate достаточно предъявить First с данным кодом для DW либо Success для DQ или DT. Единственность и исключение успеха дают обе стороны эквивалентности. |
<!-- /rocq-names -->

## Строки A1-r5 §10

### Единица и неизвестный вид

<!-- rocq-names: unit -->
| Строка и k | Имя Rocq | Посылки и соответствие |
|---|---|---|
| G1–G6, 0–5 | `FirstFailureSpec.G`, `FirstFailureSpec.G_ok`, `FirstFailureG.G_full_prefix`, `FirstFailureG.G_success` | Префикс длины 6 с данными w равносилен существованию sk с w = GSk sk и G(sk). Success равносилен существованию такого sk. |
| G1–G6 | `FirstFailureG.G_first_code`, `FirstFailureG.T4r_unit` | Из First следует UnitW с тем же кодом. Обратное направление исключает успешную ветвь через T4c_unit. Проверяются декодер, WF_K, WF_Π с auth, Fresh, WF_c, WF_unit через L3.5, L5.4, L5.6, L6.1 и L7.1. |
| G2 перед G3 | `FirstFailureG.G2_priority` | При успешном декодировании и нарушении WF_K получаем invalid_snapshot. First с invalid_policy исключён при любой политике. |
| G7–G9 | `FirstFailureG.G_output`, `FirstFailureG.item_outcome` | Из G(sk) получаем OUT, заголовок (uid, kid(M), pid политики, c, t), равенство списков (pid, kind), K1 из G2 и NoDup pid из G6 по выравниванию. При пустом S имеем I = []. Для каждой позиции получаем элемент, Determinate и исчерпание. |
| SX, 0 | `FirstFailureSpec.SXChain`, `FirstFailureQ.SX_first_iff`, `FirstFailureQ.T4r_X` | First равносилен ω = unsupported_type. Для позиции SX решение задаёт N_X независимо от тела и соседей. |
<!-- /rocq-names -->

### Цитата и общая таблица прав

<!-- rocq-names: quote -->
| Строка и k | Имя Rocq | Посылки и соответствие |
|---|---|---|
| QS1a, 0 | `FirstFailureSpec.EntryAt`, `FirstFailureRows.lookup_entry`, `FirstFailureRows.entry_cases` | При K1 поиск равносилен вхождению записи с нужным eid, найденная запись единственна. Отсутствие даёт missing_entry. |
| QS1b и QS2, 1–2 | `FirstFailureSpec.QS`, `FirstFailureQ.QS2_priority` | Отзыв записи даёт evidence_revoked. При K1 и найденной неотозванной записи нулевая длина либо выход за правую границу дают bad_span и исключают достижение QS5. |
| QS3a–b, 3–4 | `FirstFailureSpec.NoEndpoint`, `FirstFailureSpec.UnknownEndpoint`, `FirstFailureRows.endpoint_cases`, `FirstFailureQ.endpoint_pair` | Оба условия разрешимы. Существование на двух концах равносильно дизъюнкции для off и off + len. Для смещения a от начала txt аргумент gbw равен length(cl) + a, абсолютная позиция в att равна base + a. |
| Приоритет концов | `FirstFailureQ.bstat_no`, `FirstFailureQ.bstat_unknown`, `FirstFailureQ.QS3_codes` | Любой Some false даёт bad_span. При отсутствии No ответ None без подтверждения даёт unverified_boundary. Отсутствие обоих нарушений означает успех. |
| QS4–QS7, 5–7 и выдача | `FirstFailureQ.admitQ_observation`, `FirstFailureQ.T4r_Q` | При K1 получаем точное наблюдение для admitQ, включая context_mismatch при выбранной другой ревизии. Для позиции SQ связь с фактическим решением даёт L13.4.1. |
| QS5, TS8a, TS8b | `FirstFailureSpec.permission_row`, `FirstFailureRows.permission_cases`, `FirstFailureQ.permission_pass_ref`, `FirstFailureQ.permission_fail_ref` | Для любых Π и запроса EvalResult задаёт один исход. Allow сохраняет данные. Deny Revoked, Deny RuleDenied, Unknown дают соответственно permission_revoked, permission_denied, permission_unknown. Использованы eval_result_ref и release_result_ref. |
| QS5, 6 | `FirstFailureQ.QS5_priority` | K1, префикс длины 6 с записью и отказ в citation с None. Получаем тот же код в DW, префикс длины 7 исключён. |
| QS6, 7 | `FirstFailureSpec.PageRange`, `FirstFailureRows.page_cases` | Проверка Covered и PgCoh локальна для запрошенного факсимиле и диапазона с начала base + off. Нет заявки, есть покрытие с согласованностью или разрешён fallback — успех. В остальных случаях L10.2 даёт unverified_page. |
<!-- /rocq-names -->

### Перевод

<!-- rocq-names: translation -->
| Строка и k | Имя Rocq | Посылки и соответствие |
|---|---|---|
| TS1, 0 | `FirstFailureSpec.TS`, `FirstFailureRows.basis_cases`, `FirstFailureRows.basis_unique`, `FirstFailureRows.basis_row` | Наличие j, q с AT1 разрешимо на любом I. При NoDup pid две такие пары совпадают. Только DQ в более ранней KQ с pid = qref образует основу. |
| G8 и TS1 | `FirstFailureTStart.G8_TS1`, `FirstFailureTStart.TS1_withheld` | Для позиции ST восстановлены вызов admitT и связь поиска в QR с AT1 через T4c_basis. При DW на KQ с данным pid её индекс меньше i, ST получает missing_basis и нет префикса длины 1. |
| TS2 и TS4, 1 и 3 | `FirstFailureSpec.CountFailure`, `FirstFailureRows.count_cases`, `FirstFailureRows.one_row`, `FirstFailureRows.payload_cases`, `FirstFailureRows.record_cases` | Для Pass необходима кратность 1, при ней данные однозначны. Ноль даёт missing_payload или missing_record, от двух вхождений — ambiguous_payload или ambiguous_record. select_key_count и L10.4 учитывают точные копии. |
| TS2 перед TS3, 1–2 | `FirstFailureTStart.TS2_priority` | Для позиции ST при AT1 и нулевой кратности pay получаем missing_payload. Префикс длины 2 исключён. malformed_payload возможен только при единственной строке с неразбираемыми байтами. |
| TS1–TS5b, 0–5 | `FirstFailureTStart.T4r_T_prefix`, `FirstFailureTStart.TS_early_code` | Для позиции ST получаем либо достигнутый отказ с k < 6 и соответствующий DW, либо префикс длины 6 и решение finishT с теми же данными. Обратно, при k < 6, Prefix и Fail решение равно DW с данным кодом и нет следующего префикса. |
| TS5a–b, 4–5 | `FirstFailureSpec.Bind`, `FirstFailureTStart.TS5_priority`, `FirstFailureTStart.TS5_prefix` | Для позиции ST с префиксом длины 4 нарушение RecBind или несовпадение языка даёт record_mismatch. После Bind нарушение RecPol даёт invalid_record. В H нужна ровно одна политика с нужным pid, WF_Π с auth, свежесть и разрешение external_model с Some r.prov в r.top. По L8.1 проверены обе ветви. Префикс длины 6 с заданными j, q, b, tp, r равносилен AT1–AT4 на этих данных. |
| TS6–TS7, 6–7 | `FirstFailureSpec.SegOK`, `FirstFailureRows.segments_ok_ref` | При K1 тест segmentsb равносилен SegOK по L10.3 и segments_ref. Нужны Partition, запись с q.ev и для каждого сегмента граница в q.off + g.off, непустая допустимая цель без управляющих символов направления. |
| TS6–TS9 | `FirstFailureTFinish.finishT_trace`, `FirstFailureTFinish.T4r_T` | При K1 и префиксе длины 6 с записью разбор ответа может дать malformed_response, затем нарушение SegOK даёт bad_segmentation. После обоих разрешений полный префикс. Для позиции ST получаем эквивалентность для каждого кода. |
| TS8a–b, 8–9 | `FirstFailureTFinish.TS8_codes` | Для позиции ST с префиксом длины 8 префикс длины 9 равносилен Allow на translation с None и сохранению данных. DW ω равносилен отказу этого права с ω либо его успеху и отказу derived_display с Some r.prov и ω. Оба запроса к текущей Π в t. |
| Отзыв на TS8 | `FirstFailureTFinish.DQ_release_facts`, `FirstFailureTFinish.TS8_revoked` | Из OUT и фактической DQ через T4, AQ1, AQ6–AQ7 получаем наличие записи и отсутствие RevO. При OUT и AT1 для запроса на q.rev в t исход Deny Revoked равносилен наличию RevokedAllow при отсутствии LiveDeny и LiveAllow. Это следствие для фактической основы. Общая строка прав сохраняет случай RevO. |
<!-- /rocq-names -->

## Свидетели достижимости

[Примеры](../../rocq/ExamplesW13.v) сравнивают весь выход с ожидаемым через `vm_compute`. Свидетель префикса строится отдельно по определениям и отражениям локальных условий. Данные на входе сбоя зафиксированы в типе примера. Выводить их из T4r не требуется. Эти синтетические входы показывают достижимость строк и всех 26 кодов в области T4r. Условий NV из §13.5 у T4r нет. Для задач NV см. [W7](../../rocq/W7_STATUS.md).

<!-- rocq-names: examples -->
| Случай | Имя Rocq | Что проверяется |
|---|---|---|
| Свидетель | `ExamplesW13.Trace`, `ExamplesW13.trace_first`, `ExamplesW13.trace_success` | Для DW выставлены k < n, Prefix и Fail, откуда следует First. Для Allowed имеем k = n и Success. |
| Вся единица | `ExamplesW13.Whole`, `ExamplesW13.G1_before_G2` | UnitW и независимые k, Prefix, Fail. Непустой sb с неверным снимком даёт malformed_unit на G1. |
| G2/G3 | `ExamplesW13.broken`, `ExamplesW13.duplicate`, `ExamplesW13.ge`, `ExamplesW13.G2_before_G3` | Дубли якоря и правила дают invalid_snapshot. После исправления снимка получаем invalid_policy. |
| G4–G6 и пустой S | `ExamplesW13.selected`, `ExamplesW13.forward`, `ExamplesW13.G4_G5_G6`, `ExamplesW13.zero_limit` | Время 38 даёт stale_policy, ревизия 256 — invalid_context, ссылка вперёд — invalid_unit. При пределе 0 пустой S даёт полный G и UnitOk с пустым списком. |
| Одна SQ | `ExamplesW13.QTrace`, `ExamplesW13.Solo`, `ExamplesW13.te`, `ExamplesW13.qe`, `ExamplesW13.qp` | После полного G проверяется QS с off = 0. До поиска свидетель Start, после него QEntry. te содержит текущую политику, qe — пустой список правил, qp задаёт длину 0. |
| QS1 | `ExamplesW13.entry_revoked`, `ExamplesW13.QS1_refusals` | При длине 0 отсутствующая запись даёт missing_entry, отозванная — evidence_revoked. |
| QS2, QS4, QS5 | `ExamplesW13.QS2_before_QS5`, `ExamplesW13.QS4_before_QS5`, `ExamplesW13.QS5_deny` | При пустом списке правил замена длины 0 на 4 меняет bad_span на permission_unknown. Выбор ревизии 42 даёт context_mismatch. Явный запрет даёт permission_denied. |
| Смешанная единица | `ExamplesW13.triple`, `ExamplesW13.slots`, `ExamplesW13.Mixed`, `ExamplesW13.assembled_prefixes` | Вход assembled_exact_output из [ExamplesA.v](../../rocq/ExamplesA.v). Полные G, QS, TS, точные DQ и DT со сроками 28 и 14, отказ SX с пустым префиксом. Во всех Mixed проверяется SX с тегом 99. |
| QS3a–b и TS1 | `ExamplesW13.q_bad`, `ExamplesW13.with_oracle`, `ExamplesW13.no_at_zero`, `ExamplesW13.silent`, `ExamplesW13.no_before_unknown` | Для 0 и 4 проверены оба порядка No и Unk при пустом att. bad_span при k = 3 отличается от k = 2 на QS2. Два Unk дают unverified_boundary на k = 4. В каждом случае у ST missing_basis. |
| QS5 и QS6 | `ExamplesW13.conflict_env`, `ExamplesW13.fallback_req`, `ExamplesW13.QS5_before_QS6`, `ExamplesW13.blind_input` | С конфликтующим якорем без правил получаем permission_unknown, с одним cite — unverified_page. С исходными правами и fallback получаем TextOnly и DT. Отдельная SQ без fallback воспроизводит вход blind_differs. |
| Отзыв объекта | `ExamplesW13.live_env`, `ExamplesW13.revoked_object`, `ExamplesW13.object_before_basis` | При rvo = [(test_rev,10)] получаем permission_revoked на QS5, затем missing_basis на TS1. См. [T4r-01](../../../../research/evidence-agent/t4r-review/README.md#решение-по-t4r-01). |
| Данные TS | `ExamplesW13.basis_q`, `ExamplesW13.payload_tp`, `ExamplesW13.after_record`, `ExamplesW13.after_parse`, `ExamplesW13.t_bad` | Сохраняются основа в I[0], при успехе TS2 байты, затем разобранные tp, запись и сегменты. Во всех t_bad имеем DQ и полный префикс QS. |
| TS2–TS4 | `ExamplesW13.malformed_row`, `ExamplesW13.TS2_before_TS3`, `ExamplesW13.TS4_counts` | Пустой pay, две копии строки и одна строка с byte1 дают missing_payload, ambiguous_payload, malformed_payload. Для O проверены отсутствие и две копии record0 с кодами missing_record и ambiguous_record. |
| G3 и TS5 | `ExamplesW13.bad_auth`, `ExamplesW13.bad_history`, `ExamplesW13.wrong_lang`, `ExamplesW13.G3_TS5a_TS5b` | При ключе 256 в обеих политиках получаем invalid_policy на G3. При исправленной текущей политике язык 5 даёт record_mismatch, язык 4 открывает invalid_record из-за auth в H. |
| TS6–TS7 | `ExamplesW13.no_response`, `ExamplesW13.gap`, `ExamplesW13.TS6_TS7` | Пустой ответ даёт malformed_response с данными TRecord. Разобранные сегменты с разрывом дают bad_segmentation с данными TSegments. |
| Входы TS8 | `ExamplesW13.chosen_rules`, `ExamplesW13.revoked_basis`, `ExamplesW13.rights` | В матрице меняется только текущая политика. Для каждого права берётся Allow, отсутствие правила, явный Deny либо отзыв основания Allow в t = 10. Отзываются основания 2 и 3 раздельно или вместе. |
| Матрица 4 × 4 | `ExamplesW13.expected_T`, `ExamplesW13.depth_T`, `ExamplesW13.TS8_matrix`, `ExamplesW13.TS8a_stops` | Для всех 16 пар сверяются оба отдельных eval и полный Mixed. При отказе TS8a длина префикса равна 8, достижение 9 исключено для любых данных. При Allow и отказе TS8b длина равна 9 даже при коде, встречающемся на TS8a. При двух Allow длина равна 10 и выдан DT со сроком 14. |
<!-- /rocq-names -->

Для каждой строки отказа ExamplesW13 даёт хотя бы один вход. Варианты нарушения внутри строки перечислены там не все. QS2 показана при нулевой длине, TS7 — при разрыве разбиения. Выход за правую границу при ненулевой длине проверяет `zero_and_out_of_range_span` из [ExamplesA.v](../../rocq/ExamplesA.v). Там же `invalid_target_and_empty_target_and_bidi` и `internal_segment_cluster_split_preserves_quote` проверяют недопустимую цель и ответ No на внутренней границе сегмента. Эти примеры сверяют код отказа без данных префикса. В рецензии [IndependentW13Final.v](../w13-review/IndependentW13Final.v) даны полные выходы для трёх вариантов, для TS7 — рядом с успешным контролем на тех же смещениях. `ts7_flat` относит случай внутренней границы к строке TS7 через T4r.

## Подмены и границы проб

Для [F-002](../../../../research/evidence-agent/a1-r5-review/counterexamples/F-002/CHECK.md#контроль-на-фиксированных-входах) вход `raw` совпадает с `no_payload`. В пробах G, Q, P совпадают и тройки параметров, окружения и входа. [Сценарий](reproduce.sh) создаёт шесть отдельных копий GateA из проверенного blob. В седьмой пробе используется сама функция [blind](../w10-review/IndependentW10.v#L185). В [LinkW13.v](LinkW13.v) вычисления фиксируют целиком изменённый ответ. Для UnitOk на различающем входе сохраняются заголовок, последовательность (pid, kind) и все остальные решения.

<!-- rocq-names: mutants -->
| Проба | Опровержение в Rocq | Первый сбой, исключённая причина и область проверки |
|---|---|---|
| Общие леммы | `LinkW13.wrong_slot`, `LinkW13.wrong_T` | Полный G, позиция в обоих списках, First и несовпадение решения с требуемым DW исключают R. При подмене ST используется TS_reads_earlier из рецензии определений. Позиция 0 с DQ в обоих списках одинакова. |
| G, G3 перед G2 | `LinkW13.refute_G` | Для p0, ge, raw изменённая проверка возвращает invalid_policy вместо invalid_snapshot. При провале G позиций нет. |
| Q, QS5 перед QS2 | `LinkW13.refute_Q` | Для qp, qe, raw получаем permission_unknown вместо bad_span. В копии QS5 перенесён сразу после QS1b перед всем блоком QS2–QS4. Вход различает приоритет относительно QS2. |
| B, Unk перед No | `LinkW13.both_orders`, `LinkW13.refute_B` | Для обоих порядков концов проверены unverified_boundary вместо bad_span и нарушение R. Соседние ST и SX остаются удержанными со своими кодами. |
| P, замена кода TS2 | `LinkW13.refute_P` | Для p0, te, raw получаем malformed_payload вместо missing_payload. Изменена ветвь пустого списка. У TS3 здесь нет байтов для разбора. |
| T, TS8b перед TS8a | `LinkW13.refute_T`, `LinkW13.reversed_matrix` | Unknown для перевода и Deny RuleDenied для показа дают permission_denied вместо permission_unknown. На всей матрице результат перестановки соответствует транспонированной таблице. Различаются ровно шесть пар разных отказов. В остальных клетках порядок по выходу неразличим. |
| X, замена кода SX | `LinkW13.refute_X` | При p0, te, raw получаем missing_payload вместо unsupported_type. ST сохраняет missing_payload. Этот случай уже исключён по T4. |
| blind из W10-R-03 | `LinkW13.refute_blind` | На точном входе blind_differs единственный DW меняется с unverified_page на malformed_unit. Здесь видна область всех Reason. Для blind в IndependentW10 проверяются также T4 и T4c. |
| Остальные пары | `LinkW13.other_conflicts` | Три прямых опровержения R. При конфликте страниц исключён unverified_page вместо permission_unknown. При ошибке auth на G3 исключён UnitW invalid_record вместо UnitW invalid_policy. При неверном языке исключён DW invalid_record вместо DW record_mismatch. Для этих трёх ответов отдельных копий алгоритма нет. |
<!-- /rocq-names -->

Для каждой из семи проб G, Q, B, P, T, X и blind берётся [FirstFailure.v до конца T4r](../../rocq/FirstFailure.v#L23). В контрольной копии Rocq проверяет, что тип опровержения совпадает с отрицанием изменённой универсальной формулы, и компилирует исходную теорему. В следующей копии меняется только выражение результата в формулировке T4r. Первая ошибка должна попасть внутрь её доказательства. Во всех семи случаях это строка 25 исходника, применение `T4r_unit`. Даже для поэлементных замен там уже требуется отождествить два выражения шлюза. Ложность формулы устанавливает опровержение на конкретном входе. Само место ошибки не локализует нарушенную строку таблицы.

## Воспроизведение

Из корня рабочей ветки выполнить `bash verification/evidence-agent/reviews/w13/reproduce.sh`. Для [локального кандидата](../../README.md#локальный-кандидат) нужна чистая копия точного SHA. Сценарий расширяет в памяти [проверку W10](../w10/reproduce.sh) после сверки её blob. Сохраняются проверки [W8](../w8/AUDIT.md) и [W10](../w10/AUDIT.md), включая их мутантов и регрессии. Из исторической проверки пробелов исключён только дословный журнал W10 с пробелами вывода Rocq. Он входит в 96 файлов рецензий, сверяемых по blob с базой W13. От базы W13 проверка пробелов охватывает весь репозиторий. С принятым W10 сверяются 99 исходников Rocq, с коммитом рецензии определений — четыре файла этой рецензии.

В общий граф, сборку и `rocq check -o` включены [IndependentW10](../w10-review/IndependentW10.v), [IndependentW13](../w13-review/IndependentW13.v), копии GateA и LinkW13. Проверяются точное продолжение `_CoqProject` и замыкание из 15 модулей для FirstFailureSpec без `GateA*`, `*Alg`, `*Refl`. В IndependentW13 повторяется сравнение R с независимой записью формулы и плоскими таблицами. В приведённых выше таблицах сценарий сверяет 155 имён из AuditW13 и 12 из LinkW13 с объявлениями, печатью определений и типов, запросами Print Assumptions и их результатами. После испытаний сверяются исходные скомпилированные библиотеки.
