# W11 — каноническое кодирование E0a

[Задание](../../rocq/W11_STATUS.md#задание) требует доказать законы [схемы σ](../../../../research/evidence-agent/CODEC.md), утверждённой [DECISION §59](../../../../docs/architecture-v0.2/DECISION.md#59-2026-12-24--схема-кодирования-σ-утверждена), и кодируемость выхода `gate_a`. [Точные типы и определения](STATEMENTS.txt) идут в порядке [AuditW11.v](../../rocq/AuditW11.v) и [LinkW11.v](LinkW11.v). Посылки в таблицах — те, что стоят в самих теоремах. Если посылок нет, это сказано.

Обозначения: `ℓ = hash_bytes s`, `n` — номер схемы, `e = (M, Π, H, O, c, t)`, `u` — сырой вход.

## Законы

<!-- rocq-names: goals -->
| Закон | Имя Rocq | Посылки и результат |
|---|---|---|
| C1r, C1 | `TheoremsCodec.C1r_holds`, `TheoremsCodec.C1_holds`, `CodecSpec.C1r_codec`, `CodecSpec.C1_codec`, `CodecSpec.C1r`, `CodecSpec.C1` | Все 43 типа `Ty`. Кодировка значения из `Enc` читается обратно с любым остатком и как целая строка. Условие `2·ℓ + 18 < 2^64` входит через `Fits` и стоит только у `SItem` и `Sk`. |
| C2 | `TheoremsCodec.C2_holds`, `TheoremsCodec.C2r_holds`, `CodecSpec.C2_codec`, `CodecSpec.C2`, `CodecRefl.C2r` | Без посылок, для того же разбора, что и C1. Прочитанное лежит в `Enc`, прочитанные байты — его кодировка. |
| Единственность разбора | `TheoremsCodec.dec_iff`, `TheoremsCodec.dec_unique`, `TheoremsCodec.codec_unique` | Два разбора с C1 и C2 совпадают на всех строках. Поэтому алгоритм разбора в аудите не печатается. |
| C3 | `TheoremsCodec.C3_holds`, `CodecSpec.C3_codec`, `CodecSpec.C3`, `TheoremsCodec.c3_sitem`, `TheoremsCodec.c3_sk` | Без посылок. Для `SItem` и `Sk` доказана по строению кадра отдельно от C1r, для остальных типов следует из C1r (W11-D-06). |
| Следствия C3 | `TheoremsCodec.no_prefix`, `TheoremsCodec.Seq`, `TheoremsCodec.fSeq`, `TheoremsCodec.sequences_c3`, `TheoremsCodec.concat_injective` | Кодировка не бывает собственным префиксом другой. Конкатенация по заданной последовательности типов инъективна. |
| `Option`, `Pat`, списки | `TheoremsCodec.Lawful_over_holds`, `CodecSpec.Lawful_over`, `CodecSpec.Lawful`, `TheoremsCodec.search` | Для любого `T` с законами C1–C3, без других посылок. |
| Простые виды | `TheoremsCodec.primitives_lawful`, `TheoremsCodec.registry_sums` | Законы `u64`, `dig`, идентификаторов обоих видов, `Bytes`, `Text` и сумм реестра над ними (W11-D-04). |
| C4 | `TheoremsObj.C4_holds`, `CodecSpec.C4`, `CodecSpec.C4_for` | Без посылок на `ℓ` и `n`. Равенство объектов даёт равенство пар ⟨метка, значение⟩. |
| C4 для любых меток | `TheoremsObj.C4_any_holds`, `CodecSpec.C4_any`, `TheoremsObj.label_ds_inj`, `TheoremsObj.label_short` | Метки попарно различны, их длина меньше `2^64`, для типов есть C3. Без посылки о длине форма ложна, см. `C4_any_needs_length` в [IndependentW11.v](../w11-review/IndependentW11.v#L974). |
| Разбор `obj` | `TheoremsObj.Obj_holds`, `TheoremsObj.other_objects`, `CodecSpec.Obj_codec`, `CodecSpec.NumberOk` | C1 и C2 без посылок. Для отказа на чужой метке её длина должна быть меньше `2^64`, для отказа на другом номере оба номера меньше `2^64`. Все 21 метка первому условию удовлетворяет. Нужность посылок показывают `label_premise` и `number_premises` в [IndependentW11Defs2.v](../w11-review/IndependentW11Defs2.v#L447) (W11-D-02, W11-D-07). |
| `digest` | `TheoremsObj.Digest_holds`, `CodecSpec.Digest_codec`, `CodecSpec.HashOk` | Выход `Hash` имеет длину `ℓ`. Дайджест лежит в `Enc`, `BE_ℓ(d) = Hash(obj(m,v))`. |
| Адрес впереди | `TheoremsObj.address_first` | Без посылок. `enc(x) = BE_ℓ(f) ‖ enc(x∖f)` для `Entry`, `Anchor`, `Policy`, `Record`. |
| C5 | `TheoremsOrder.C5_holds`, `CodecSpec.C5_codec`, `CodecSpec.C5`, `TheoremsOrder.be_order`, `TheoremsOrder.width`, `TheoremsOrder.number` | Без посылок на `ℓ`. `u64`, `dig`, идентификаторы обоих видов и все пары из них. |
| C5 при `ℓ = 0` и для множеств | `TheoremsOrder.zero_width`, `TheoremsOrder.C5_sets`, `TheoremsOrder.anchors_by_enc` | При `ℓ = 0` дайджест один. Порядок `anchors` по числам и по байтам задаёт одни и те же списки. |
| ENC₃ | `TheoremsEncT.ENC3_holds`, `CodecSpec.R_ENC3` | Три посылки — ширина `kid(M)` для всех M, `utf8len < 2^64` у целей разобранных ответов, `Enc` записей из O. |
| ENC | `TheoremsEncT.ENC_holds`, `CodecSpec.R_ENC`, `CodecSpec.EncParams`, `TheoremsEnc.Premises`, `TheoremsEnc.Inputs`, `TheoremsEnc.premises_enc` | Посылки §15 без добавлений. WF, успех допуска, `ℓ ≥ 1` и условие на `ℓ` не нужны. |
| Чтение выхода | `TheoremsEncT.output_read` | При посылках §15 кодировка выхода читается обратно. |
| Параметры кодека | `TheoremsEncT.codec_gate`, `TheoremsEncT.codec_encparams`, `TheoremsEncT.codec_enc` | При `dec_sk := dec_Sk`, `dec_tp := dec_TP`, `kid := digest(manifest, ·)`, любой `Hash` с выходом в `ℓ` байтов и любом лимите размера, общем для обоих декодеров, EncParams равносильна условию на `parseT`. Два разных лимита допускает `from_bytes` из [IndependentW11Final.v](../w11-review/IndependentW11Final.v#L347). При том же условии на `parseT` и входах, полученных разбором байтов, посылки §15 выполнены, выход лежит в `Enc` и читается обратно (W11-R-04). |
<!-- /rocq-names -->

## Формат: строки CODEC.md и определения

[CodecSpec.v](../../rocq/CodecSpec.v) не импортирует `GateA*`, `*Alg`, `*Refl` ни прямо, ни транзитивно. С рецензированного `1528583` в нём изменён только комментарий. Каждую строку таблиц документа с `CodecSpec` сверяют два независимых сценария, см. [«Связь с документом»](#связь-с-документом).

<!-- rocq-names: definitions -->
| Раздел CODEC.md | Имя Rocq | Содержание |
|---|---|---|
| [Байты и область Enc](../../../../research/evidence-agent/CODEC.md#байты-и-область-enc) | `CodecSpec.byte`, `CodecSpec.be`, `CodecSpec.be_value`, `CodecSpec.LexLt` | `BE_k`, обратное чтение, `<_lex`. Вне `Enc` берутся младшие байты. |
| Виды | `CodecSpec.Format`, `CodecSpec.on`, `CodecSpec.u64`, `CodecSpec.sid`, `CodecSpec.dig`, `CodecSpec.did`, `CodecSpec.fBytes`, `CodecSpec.fText`, `CodecSpec.fList`, `CodecSpec.fPair` | Пара `enc` и `Enc` для каждого вида. `sid` и `did` — идентификаторы вида `u64` и `dig`. |
| UTF-8 | `CodecSpec.utf8_scalar`, `CodecSpec.utf8` | Четыре формы скаляра. |
| [Порядок множеств](../../../../research/evidence-agent/CODEC.md#порядок-множеств) | `CodecSpec.fSet`, `CodecSpec.by_enc` | Строгое возрастание соседей. В M.E и M.A по `enc`, в `anchors` по `AnchorLt`. |
| Записи и суммы | `CodecSpec.Fields`, `CodecSpec.field`, `CodecSpec.follow`, `CodecSpec.fRow`, `CodecSpec.Con`, `CodecSpec.con0`, `CodecSpec.fNoArgs`, `CodecSpec.fSum` | Поля по порядку, байт номера и аргументы. |
| [Элемент skeleton](../../../../research/evidence-agent/CODEC.md#элемент-skeleton) | `CodecSpec.fSItem`, `CodecSpec.fFrame`, `CodecSpec.fSQBody`, `CodecSpec.fSTBody`, `CodecSpec.tag_SQ`, `CodecSpec.tag_ST`, `CodecSpec.KnownTags` | Кадр ⟨тег, pid, тело⟩, `g ∉ KnownTags` у SX. |
| [Реестр типов](../../../../research/evidence-agent/CODEC.md#реестр-типов) | `CodecSpec.fEntry`, `CodecSpec.fBasis`, `CodecSpec.fAnchor`, `CodecSpec.fManifest`, `CodecSpec.fRule`, `CodecSpec.fAuthEntry`, `CodecSpec.fPolicy`, `CodecSpec.fContext`, `CodecSpec.fRawUnit`, `CodecSpec.fPageRequest`, `CodecSpec.fSk`, `CodecSpec.fTP`, `CodecSpec.fRecord`, `CodecSpec.fSeg`, `CodecSpec.fQuoteOut`, `CodecSpec.fTransOut`, `CodecSpec.fItem`, `CodecSpec.fHeader`, `CodecSpec.fPay` | 18 записей в порядке таблицы и список `u64 × Bytes` поля `pay`. |
| Записи без первого поля | `CodecSpec.EntryRest`, `CodecSpec.AnchorRest`, `CodecSpec.PolicyRest`, `CodecSpec.RecordRest`, `CodecSpec.entry_rest`, `CodecSpec.anchor_rest`, `CodecSpec.policy_rest`, `CodecSpec.record_rest` | `X∖f` для четырёх адресуемых типов. |
| [Номера конструкторов](../../../../research/evidence-agent/CODEC.md#номера-конструкторов) | `CodecSpec.fBool`, `CodecSpec.fOption`, `CodecSpec.fPat`, `CodecSpec.fAnchorStatus`, `CodecSpec.fEffect`, `CodecSpec.fOp`, `CodecSpec.fPageSt`, `CodecSpec.fTSt`, `CodecSpec.fKind`, `CodecSpec.fDecision`, `CodecSpec.fUnit`, `CodecSpec.fReason` | 12 сумм в порядке таблицы. |
| [Метки и адреса](../../../../research/evidence-agent/CODEC.md#метки-и-адреса) | `CodecSpec.Label`, `CodecSpec.label_ds`, `CodecSpec.LabelTy`, `CodecSpec.label_fmt`, `CodecSpec.fEmpty`, `CodecSpec.reserved_labels`, `TheoremsObj.all_labels`, `TheoremsObj.label_strings`, `TheoremsObj.labels_distinct` | 14 меток с типами, 7 занятых. Все 21 строка различны. |
| `obj`, `digest` | `CodecSpec.ascii_bytes`, `CodecSpec.fObj`, `CodecSpec.obj`, `CodecSpec.digest` | Метка как `Bytes`, номер схемы, значение. |
| Перечни | `CodecSpec.Ty`, `CodecSpec.den`, `CodecSpec.fmt`, `CodecSpec.Ordered`, `CodecSpec.ordered_ty`, `CodecSpec.ordered_by`, `CodecSpec.ordered_fmt` | Закрытый список типов для C1–C3 и видов для C5. |
| [Параметры](../../../../research/evidence-agent/CODEC.md#параметры) | `CodecSpec.FrameFits`, `CodecSpec.Fits` | Условие на `ℓ` и типы, которых оно касается. |
| Законы разборов | `CodecRefl.Laws`, `CodecTypesRefl.laws_all`, `CodecTypesRefl.laws_label`, `CodecTypesRefl.laws_sitem`, `CodecRefl.dec_c1`, `CodecRefl.dec_c2` | Для каждого типа C1r и C2 одного разбора с остатком, переход к целой строке. |
<!-- /rocq-names -->

## Область Enc и условия ширин

Посылок у эквивалентностей нет.

<!-- rocq-names: area -->
| Формула | Имя Rocq | Результат |
|---|---|---|
| `Enc(Π)` | `TheoremsArea.area_policy` | Равносильно `bounded_policy(Π)`. |
| `Enc(c)` | `TheoremsArea.area_context` | Равносильно `WF_c(c)`. |
| `Enc(M)` | `TheoremsArea.area_manifest`, `TheoremsArea.texts_valid` | Равносильно `K8(M)`, `valid` всех текстов и строгому порядку M.E и M.A по `enc`. |
| `Enc(sk)` | `TheoremsArea.area_sk`, `TheoremsArea.tag_kept` | Равносильно ширинам из `WF_unit(sk)` и `g ∉ KnownTags` у каждого SX. |
| Тексты | `TheoremsArea.area_text` | `Enc` текста равносильна `bounded_text` и `valid`. |
<!-- /rocq-names -->

## ENC по частям

Верхние границы в этой таблице доказаны для любого выпущенного `Unit` без посылок §15. Посылки нужны только `kid(M)` и полям T из записи и ответа.

<!-- rocq-names: output -->
| Часть | Имя Rocq | Посылки и результат |
|---|---|---|
| Весь Unit | `TheoremsEncT.unit_enc`, `TheoremsEnc.unit_reduced`, `TheoremsEncQ.unit_reduced_trans` | При выпуске `UnitOk` равносильно ширине `kid(M)` и `Carried` у каждого DT. |
| Сборка | `TheoremsEnc.enc_by_facts`, `TheoremsEnc.enc_without_facts`, `TheoremsEncQ.enc_by_trans`, `TheoremsEncQ.enc_without_trans` | Без DT достаточно ширины `kid(M)`. |
| Заголовок | `TheoremsEnc.header_widths`, `TheoremsEnc.header_time`, `TheoremsEnc.header_enc`, `TheoremsEnc.kid_needed` | Ширины из G3–G6. Для `t` это `t < iss + Δ` из G4 и граница `iss + Δ` из G3. `Enc` заголовка равносильна ширине `kid(M)`. |
| Список | `TheoremsEnc.FrameOk`, `TheoremsEnc.list_widths`, `TheoremsEnc.list_enc` | Длина и кадры — из G6 и выравнивания. |
| Q | `TheoremsEncQ.quote_text`, `TheoremsEncQ.quote_span`, `TheoremsEncQ.quote_time`, `TheoremsEncQ.quote_page`, `TheoremsEncQ.quote_enc`, `TheoremsEncQ.admitQ_aoff` | Текст — срез `txt(e)`, `aoff + len ≤ hi(e)` по K3, срок не позже `iss + Δ`, страниц не больше длины Q и числа якорей, якорей не больше чем в M.A. |
| T | `TheoremsEncT.HasTrans`, `TheoremsEncT.trans_segs`, `TheoremsEncT.trans_time`, `TheoremsEncT.trans_enc`, `TheoremsEncT.Carried` | Сегментов не больше длины Q, срок в `u64`. Остальное из записи и ответа — `tlang`, `rid`, `prov`, `mver`, `gl`, цели. |
| Точность границ списка и времени | `TheoremsEnc.widths_exact`, `TheoremsEnc.sk_of`, `TheoremsEnc.params_of`, `TheoremsEnc.env_of` | Под посылками §15 встречается любая длина меньше `2^64` и любое `t ≤ 2^64 − 2`, других нет. |
| Точность границ Q | `TheoremsExact.quote_exact`, `TheoremsExact.pages_exact`, `TheoremsExact.quote_extremes`, `TheoremsExact.pages_extreme`, `TheoremsExact.Occurs` | Полное описание размеров, смещений и сроков Q, числа страниц и якорей при выпуске под посылками §15. |
| Семейство входов для точности | `TheoremsExact.witness`, `TheoremsExact.w_entry`, `TheoremsExact.w_man`, `TheoremsExact.w_rule`, `TheoremsExact.w_policy`, `TheoremsExact.w_ctx`, `TheoremsExact.w_item`, `TheoremsExact.w_params`, `TheoremsExact.w_env`, `TheoremsExact.w_quote`, `TheoremsExact.page_anchor`, `TheoremsExact.page_anchors` | Одна SQ над одной Entry с заданными размерами. |
<!-- /rocq-names -->

## Отказы разбора

Все отказы следуют из C2. Первые строки доказаны для всех значений, остальные вычислены на конкретных байтах.

<!-- rocq-names: refusals -->
| Случай | Имя Rocq | Что проверяется |
|---|---|---|
| Обрыв и лишние байты | `TheoremsCodec.ends_refused`, `ExamplesW11.ends` | Для любого типа, любого значения из `Enc` и любого хвоста. |
| Повтор и перестановка | `TheoremsCodec.OneList`, `TheoremsCodec.sets_one_list`, `TheoremsCodec.manifest_refused`, `TheoremsCodec.page_refused`, `ExamplesW11.page_of`, `ExamplesW11.page_sets`, `ExamplesW11.entry`, `ExamplesW11.anchor`, `ExamplesW11.again`, `ExamplesW11.manifest_sets`, `ExamplesW11.swapped_entries`, `ExamplesW11.repeated_anchor` | M.E, M.A и `anchors`. У множества один список. |
| Повреждённые SQ и ST | `TheoremsCodec.Damaged`, `TheoremsCodec.damaged_item_refused`, `TheoremsCodec.damaged_skeleton_refused`, `ExamplesW11.frame`, `ExamplesW11.sq_body`, `ExamplesW11.known_tags`, `ExamplesW11.skeletons`, `ExamplesW11.damaged_items` | Элемент не становится SX, отклоняется весь skeleton. |
| Неизвестный тег | `ExamplesW11.other_tags` | SX с тегами 99 и 2 сохраняет тело. |
| Неизвестный номер | `ExamplesTypes.numbers_refused` | Номер после последнего у всех 12 сумм. |
| Формы UTF-8 | `ExamplesTypes.refused_texts`, `ExamplesTypes.texts_refused`, `ExamplesTypes.above_scalars` | Избыточные формы, суррогат U+D800, байты продолжения, обрыв, значение `0x110000`. |
| Чужой объект | `ExamplesW11.borders`, `ExamplesW11.read_O`, `ExamplesW11.objects` | Граница полей, другая метка, другой номер, занятая метка, хвост. |
<!-- /rocq-names -->

## Примеры и нетривиальность

Значения каждого типа вычислены при `ℓ = 2`, прогоны шлюза — при `ℓ = 1`, `sk₁` — при `ℓ = 32`.

При `ℓ = 0` в модулях этапа есть только следствия общих теорем, `zero_width` и `pages_0`. Вычисление добавила итоговая рецензия (W11-R-02). В `run_0` из [IndependentW11Final.v](../w11-review/IndependentW11Final.v#L445) шлюз с декодерами кодека выдаёт DQ, DT и DW, посылки §15 и `Enc` выхода выполнены, выход читается обратно.

<!-- rocq-names: examples -->
| Случай | Имя Rocq | Что проверяется |
|---|---|---|
| Значение каждого типа | `ExamplesTypes.sample`, `ExamplesTypes.samples_enc`, `ExamplesTypes.samples_read` | Для всех 43 типов значение лежит в `Enc` и читается обратно. Чтение вычислено, а не взято из C1. |
| Сами значения | `ExamplesTypes.v_entry`, `ExamplesTypes.v_entry0`, `ExamplesTypes.v_basis`, `ExamplesTypes.v_anchor`, `ExamplesTypes.v_anchor2`, `ExamplesTypes.v_manifest`, `ExamplesTypes.v_rule`, `ExamplesTypes.v_rule2`, `ExamplesTypes.v_auth`, `ExamplesTypes.v_auth2`, `ExamplesTypes.v_policy`, `ExamplesTypes.v_policy0`, `ExamplesTypes.v_context`, `ExamplesTypes.v_sk`, `ExamplesTypes.v_tp`, `ExamplesTypes.v_pay`, `ExamplesTypes.v_record`, `ExamplesTypes.v_seg`, `ExamplesTypes.v_page`, `ExamplesTypes.v_quote`, `ExamplesTypes.v_trans`, `ExamplesTypes.v_trans0`, `ExamplesTypes.v_header`, `ExamplesTypes.v_items` | Поля записи различаются между собой. Есть пустые и вложенные списки, `Any` и `OneOf` для `Pat` обеих ширин, все конструкторы сумм с аргументами. |
| Перечисления | `ExamplesTypes.enumerations_read` | Все значения `Bool`, `AnchorStatus`, `Effect`, `Op`, `TSt`, `Reason`. |
| Длина текста | `ExamplesTypes.scalars_of`, `ExamplesTypes.text_lengths` | Четыре скаляра, десять байтов, префикс считает байты. |
| Края UTF-8 | `ExamplesTypes.read_text`, `ExamplesTypes.edges`, `ExamplesTypes.edges_read`, `ExamplesTypes.greatest_scalar` | U+0000, U+FEFF, края четырёх форм, соседи суррогатов, U+10FFFF. |
| Листинг `sk₁` | `ExamplesTypes.s32`, `ExamplesTypes.sk1_listing` | 121 байт из CODEC.md. |
| Порядок | `ExamplesW11.s2`, `ExamplesW11.pair2`, `ExamplesW11.order_255_256`, `ExamplesW11.order_last_bytes`, `ExamplesW11.order_pairs`, `ExamplesW11.order_used`, `ExamplesW11.order_anchors` | 255 и 256 в `u64` и в `dig` при `ℓ = 2`, пары, множество якорей. |
| `digest` | `ExamplesW11.len_hash`, `ExamplesW11.digests` | Подстановка вместо `Hash` с выходом в один байт. |
| Общие обозначения | `ExamplesW11.s1`, `ExamplesW11.bs`, `ExamplesW11.n8`, `ExamplesW11.read` | Схема с `ℓ = 1`, байты числами. |
| Прогоны без Q и T | `ExamplesEnc.codec_p`, `ExamplesEnc.resp`, `ExamplesEnc.env_w`, `ExamplesEnc.unit_w`, `ExamplesEnc.unit_bad`, `ExamplesEnc.sk_empty`, `ExamplesEnc.sk_refused`, `ExamplesEnc.header_w`, `ExamplesEnc.list_w`, `ExamplesEnc.runs_out`, `ExamplesEnc.runs_enc`, `ExamplesEnc.runs_bytes` | Два UnitW, пустой список, три DW. На каждом проверены посылки §15 и `Enc` выхода. |
| Прогоны с Q | `ExamplesEncQ.e5`, `ExamplesEncQ.M_q`, `ExamplesEncQ.env_q`, `ExamplesEncQ.unit_q`, `ExamplesEncQ.ask_page`, `ExamplesEncQ.l_pages`, `ExamplesEncQ.l_texts`, `ExamplesEncQ.quote`, `ExamplesEncQ.both_pages`, `ExamplesEncQ.out_pages`, `ExamplesEncQ.out_texts`, `ExamplesEncQ.quotes_out`, `ExamplesEncQ.quotes_enc`, `ExamplesEncQ.quotes_read`, `ExamplesEncQ.quote_bytes` | Три состояния страницы, фрагмент с `aoff ≠ off`, скаляры от одного до трёх байтов. |
| Число якорей при малом `ℓ` | `ExamplesEncQ.pages_256`, `ExamplesEncQ.pages_0` | При `ℓ = 1` до 256 якорей и не 257, при `ℓ = 0` один. |
| NV-DEC | `ExamplesEncT.p_c`, `ExamplesEncT.p_c_params`, `ExamplesEncT.p_c_releases` | Параметры с декодерами кодека удовлетворяют EncParams, NV-GB, NV-FR и NV-DEC, поэтому к ним применимы NV_a (i)–(iv). |
| Прогоны с T | `ExamplesEncT.sk_mixed`, `ExamplesEncT.env_m2`, `ExamplesEncT.gs2`, `ExamplesEncT.e2`, `ExamplesEncT.r2`, `ExamplesEncT.env_2`, `ExamplesEncT.sk_2`, `ExamplesEncT.head_t`, `ExamplesEncT.quote_t`, `ExamplesEncT.trans_of`, `ExamplesEncT.trans_t`, `ExamplesEncT.item_t`, `ExamplesEncT.out_i`, `ExamplesEncT.out_mixed`, `ExamplesEncT.out_2`, `ExamplesEncT.runs_t`, `ExamplesEncT.runs_t_out`, `ExamplesEncT.runs_t_enc`, `ExamplesEncT.trans_bytes` | W7 (i) и (ii), перевод в двух сегментах, пустой список, UnitW. `Enc` выхода проверена по полям, а не через ENC. |
<!-- /rocq-names -->

## Снятие предпосылок

Для C1, C3, C4 и C5 область `Enc` заменяется более широкой без одного условия, байты остаются прежними. Остальные условия выполнены в каждом случае.

<!-- rocq-names: omissions -->
| Снятая предпосылка | Имя Rocq | Что доказано |
|---|---|---|
| Общие леммы | `OmissionsW11.over`, `OmissionsW11.same_bytes`, `OmissionsW11.outside` | Два значения с одной кодировкой исключают C1 для любого разбора и C3. Значение вне `Enc` не возвращает ни один разбор с C2. |
| `g ∉ KnownTags`, C1 | `OmissionsW11.any_tag`, `OmissionsW11.sq_one`, `OmissionsW11.sx_zero`, `OmissionsW11.known_tag_needed` | SX с тегом 0 и телом полей SQ читается как SQ. C1 нарушает любой разбор, C3 тоже ложна. |
| `2·ℓ + 18 < 2^64`, C1 для `Sk` | `OmissionsW11.with_page`, `OmissionsW11.sk_page`, `OmissionsW11.frame_needed`, `OmissionsW11.fits_needed` | При `2·ℓ + 18 = 2^64` разбор этапа отклоняет кодировку одного SQ с заявкой на страницу. Относится к разборам по длине кадра (W11-D-01). Для всех таких разборов `SItem` это `by_frame_needs_fits` в [IndependentW11Defs2.v](../w11-review/IndependentW11Defs2.v#L503). Без условия C1 удовлетворяет [другой разбор](../w11-review/IndependentW11.v#L781). |
| Ширина числа, C1 и C3 | `OmissionsW11.width_needed` | При `ℓ = 1` дайджесты 256 и 0 дают один байт `00`. |
| Ширина числа, C4 | `OmissionsW11.any_rev`, `OmissionsW11.width_needed_c4` | То же для `rev` в `pep-source`, при любом `n`. |
| `valid`, C1 | `OmissionsW11.valid_needed` | Скаляр `0xD800`. Любой разбор с C2 нарушает C1 без этого условия. |
| Порядок множества, C1 | `OmissionsW11.order_needed` | `anchors` ⟨1, 1⟩ и ⟨2, 1⟩, так же для любого разбора с C2. |
| Ширина числа, C5 | `OmissionsW11.width_needed_c5`, `ExamplesW11.order_width` | При `ℓ = 1` `255 < 256`, но `FF` не меньше `00`. |
| Ширина `kid(M)`, ENC | `ExamplesEnc.kid_width`, `ExamplesEnc.kid_width_empty` | `kid(M) = 256` при `ℓ = 1` на W7 (i) и на пустом списке. |
| Граница `utf8len` цели, ENC | `ExamplesEncT.p_t`, `ExamplesEncT.target_width`, `ExamplesEncT.target_needed` | Для цели из `k ≥ 1` скаляров U+0062 выход кодируем только при `k < 2^64`. Контрпример — `k = 2^64`. |
| `Enc(O)`, ENC | `ExamplesEncT.r_any`, `ExamplesEncT.env_any`, `ExamplesEncT.record_width`, `ExamplesEncT.prov_needed` | C-09. При правиле Any выход кодируем тогда и только тогда, когда ширины `prov`, `mver` и `gl` верны. Контрпример — `prov = 2^64`. |
<!-- /rocq-names -->

Остальные посылки ENC не нужны, это показывает ENC₃.

## Подмены

[Сценарий подмен](mutants/run.sh) создаёт отдельную копию для каждой строки. Меняется один модуль, следующие за ним пересобираются. Опровержение из [mutants](mutants/) должно собраться в копии без допущений и не собраться в исходной библиотеке. Для первых восьми строк оно отказывает там внутри своего доказательства, для `aoff` эта проверка ничего не показывает, контроль описан ниже. Затем целевой модуль должен отказать, первая ошибка — внутри доказательства названного утверждения.

<!-- rocq-names: mutants -->
| Подмена | Опровержение | Место отказа |
|---|---|---|
| `enc` теряет тело SX | [SX.v](mutants/SX.v), C1 для любого разбора, SX⟨1, 99, `07`⟩ и SX⟨1, 99, ⟨⟩⟩ | `CodecTypesRefl.laws_sitem`, часть C1 |
| `dec` не проверяет конец строки | [End.v](mutants/End.v), C2, `enc(5) ‖ 00` | `CodecRefl.dec_c2` |
| Избыточная UTF-8 | [Utf8.v](mutants/Utf8.v), C2, `C0 80` | `CodecTextRefl.pScalar_inv` |
| Нет проверки порядка множества | [Order.v](mutants/Order.v), C2, `anchors` ⟨2, 1⟩ | `CodecRefl.laws_set`, часть C2 |
| Повреждённый SQ становится SX | [Tag.v](mutants/Tag.v), C2, тег 0, `pid = 1`, тело `07` | `CodecTypesRefl.laws_sitem`, часть C2 |
| `Bytes` без длины | [Length.v](mutants/Length.v), C3, `07 ‖ ⟨⟩ = ⟨⟩ ‖ 07` | `CodecRefl.laws_bytes`, из неё C3 для `Bytes` |
| Одна строка для `input-O` и `input-H` | [Label.v](mutants/Label.v), C4, `⟨1, ⟨⟩⟩` под обеими метками | `TheoremsObj.labels_distinct`, из неё C4 |
| Младший байт первым | [Endian.v](mutants/Endian.v), C5, 255 и 256 | `TheoremsOrder.be_order` |
| `aoff` больше на `2^64` | [Aoff.v](mutants/Aoff.v), ENC, W7 (i) при всех посылках §15 | `TheoremsEncQ.admitQ_aoff`, последний шаг — оценка ширины |
<!-- /rocq-names -->

- В копиях для UTF-8 и порядка проверка остаётся в терме, но не действует. Поэтому доказательства C1 проходят и отказывает доказательство C2.
- Для порядка байтов обращены и запись, и чтение, а пять лемм о них [передоказаны](mutants/EndianLemmas.v). C1–C4 в этой копии собираются, отказывает только C5.
- Для `aoff` меняется только копия шлюза, модуль `GateShift`. В исходной библиотеке его нет, `Aoff.v` отказывает там уже на импорте, и строка журнала «the original one is not» для этой подмены ничего не доказывает (W11-R-01). Контролем служит `Control.v`. Доказательство `admitQ_aoff` берётся из модуля дословно, при сдвиге 0 оно проходит, при `2^64` отказывает.

Ложность изменённой формулы устанавливает опровержение. Место ошибки показывает, что её отвергает доказательство W11, а не более ранний модуль.

## Связь с документом

<!-- rocq-names: link -->
| Утверждение | Имя Rocq | Посылки и результат |
|---|---|---|
| `CodecSpec` и таблицы анализа | `LinkW11.Link`, `LinkW11.link_all`, `LinkW11.tab`, `LinkW11.tab_label`, `LinkW11.tab_empty` | Без посылок. Для всех значений всех 43 типов и любого `ℓ` совпадают `enc` и `Enc` из `CodecSpec` и [CodecTables.v](../../../../research/evidence-agent/codec-review/CodecTables.v). |
| `obj` | `LinkW11.link_obj` | То же для объектов под 14 метками при `n = 1`, `ℓ = 32`. |
<!-- /rocq-names -->

- [check_tables.py](../../../../research/evidence-agent/codec-review/check_tables.py) кодирует 17 эталонных строк прямо по таблицам CODEC.md и сравнивает их с CodecTables.v. Через `link_all` и `link_obj` сверка относится и к `CodecSpec`. Виды, UTF-8, кадр элемента и `obj` в этом сценарии записаны заново, а не прочитаны из документа.
- `TablesW11` строит [tables_to_rocq.py](../w11-review/tables_to_rocq.py) первой рецензии определений. Это 192 утверждения о `CodecSpec` для всех значений, по строкам реестра, номерам конструкторов и меткам.

## Что не доказано

Стойкость `Hash`, соответствие кодека на Rust, пределы памяти и SQL, подписи, E0b и типы семи занятых меток в W11 не входят. Условие на `parseT` в EncParams остаётся посылкой, потому что формат ответа задаётся вне схемы.

## Воспроизведение

`tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w11/reproduce.sh` на Rocq 9.3.1, нужен python3. [Сценарий](reproduce.sh) расширяет в памяти [проверку W0–W13 на 9.3.1](../rocq-9.3.1/reproduce.sh) после сверки её blob. Модули и аудиты W11, LinkW11, CodecTables, TablesW11 и регрессии трёх файлов рецензий входят в общий граф, сборку и `rocq check -o`. IndependentW11.v собирается в копии с поправками из [сценария второй рецензии](../w11-review/reproduce-independent-2.sh). [IndependentW11Final.v](../w11-review/IndependentW11Final.v) написан после кандидата и в сценарий не входит, его проверка — в [журнале рецензента](../w11-review/VERIFICATION.log).

Дополнительно проверяются:

- CODEC.md отличается от утверждённого `b1a1392` только третьей строкой, CODEC.md и файлы анализа совпадают с базой этапа;
- `CodecSpec.v` без комментариев совпадает с рецензированным `1528583`, его замыкание состоит из 15 декларативных модулей;
- имена в таблицах этого файла, команды [AuditW11.v](../../rocq/AuditW11.v) и LinkW11.v и объявления модулей совпадают, для всех лемм, теорем и примеров, включая перечисленные в [AuditW11Lemmas.v](../../rocq/AuditW11Lemmas.v), получен ответ `Closed under the global context`;
- [STATEMENTS.txt](STATEMENTS.txt) совпадает с печатью Rocq;
- девять подмен и [проверка таблиц](../../../../research/evidence-agent/codec-review/reproduce.sh), последняя вне замыкания `rocq check`.

Сверка имён находит объявления по ключевому слову в начале строки и не видит форм с `Local` и атрибутами. Лемм и определений в таких формах в модулях этапа нет (W11-R-05).
