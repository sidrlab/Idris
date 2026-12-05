# W5 — T5, разделение типов и отображение

**Статус: принят 2026-12-05** ([DECISION §17](../../../docs/architecture-v0.2/DECISION.md)), тег `e0a-w5-accepted`. Рецензии — [FINDINGS-definitions](../reviews/w5-review/FINDINGS-definitions.md), [FINDINGS](../reviews/w5-review/FINDINGS.md).

## Задание

**База.** Ветка `formal/a2-e0a-w5` от коммита разрешения в `formal/a2-w4-accepted`. Принятые исходники — теги `e0a-w0-accepted` … `e0a-w4-accepted`. Спецификация — `e0a-a1-r5-frozen`: §9 (типы выхода, `is_fact`), §12.2 (`view`), §13.3 (T5); уточнения DECISION §10.1–10.2; DECISION §15 (третий пункт T1′(f) переносится в W6). Объём — PROOF_PLAN §3 и §6.1, строки W5.

**Цель, часть 1 — определения §12.2.** В Rocq их ещё нет. Это новая часть спецификации: её правильность машина не проверяет, её сверяет рецензия. Записать дословно по §12.2: `Block` (QB, TB, WB, XB с перечисленными полями), `TLabel`, `Group`, `blk`, `QB`, `TB`, `lab`, `view`, `flat`, `view_t`. Решения, которые исполнитель обосновывает в итоге:
- `TLabel`: в E0a достижим только `MachineUnreviewed`, так как `TStA = {Unreviewed}`. Конструктор `ReviewedBy` требует типа `ProtoId`, которого в Rocq нет. Включать его или нет — решить и обосновать.
- Поле `inl : 𝔹 = inline_safe(q.txt)`. `inline_safe` в `BoundarySpec.v` — Prop; булева версия `inline_safeb` — в `BoundaryAlg.v`, с отражением `inline_safeb_ref` (W1). Выбрать так, чтобы определение не стало тавтологией относительно алгоритма (ср. W4-R-06).
- `hi_Q` (§12.1) в W5 не входит: она нужна для T7 (W6).

**Цель, часть 2 — теорема T5** (§13.3) для `U = gate_a p e u = UnitOk⟨h, items⟩`:
- (a) — проверка определений, не теорема. `Decision = DQ | DT | DW`, `Unit = UnitOk | UnitW`, `TStA = Unreviewed`, `DW` несёт только `Reason` — уже так в `W2Types.v`; рецензия сверяет с §9.
- (b) `is_fact(items[i].d) ⇒ items[i].d = DQ q` и T1′ для `q` — в объёме W4. Полная (b) — после W6 (DECISION §15).
- (c) для DT: `κ = KT τ.qref`; существует `j < i` с `items[j] = ⟨τ.qref, KQ, DQ q⟩`; `(τ.rev, τ.aoff, τ.len) = (q.rev, q.aoff, q.len)`; `τ.st = Unreviewed`; `τ.vu ≤ q.vu`.
- (d) сегменты: `Partition(τ.segs, τ.len)`; каждая граница сегмента — `BoundaryOK` относительно записи `q`; каждый `tgt` непуст, допустим, без управляющих символов направления.
- (e) наблюдаемое происхождение: существуют `b`, `tp`, `r` с условиями §13.3(e). Плюс разметка, какие поля `τ` взяты из `q`, из `r`, из skeleton, а какие зависят от Π, c, t (требование PROOF_PLAN §3).
- (f0) `flat(view U)` — перестановка `map blk items`; каждый элемент показан ровно одним блоком, образом своего решения.
- (f1)–(f6) — по §13.3: мультимножество pid, место TB в хвосте группы своего QB, метки и изоляция, `QB.txt = q.txt`, порядок голов, истечение в `view_t`.

Формулы брать дословно из §12.2 и §13.3. Не переформулировать, не ослаблять, не добавлять посылок. §13.3 прямо предупреждает: без (f0) пункты (f1)–(f5) выполнялись бы для `view`, который теряет или подменяет блоки (A1R-01). (f0) — главный пункт этапа.

**Контрольная точка — рецензия определений.** Записав определения части 1 и собрав их, до доказательств, запустить рецензию в режиме «определения» по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md) со списком: `Block`, `TLabel`, `Group`, `blk`, `QB`, `TB`, `lab`, `view`, `flat`, `view_t` и решения по `TLabel` и `inl`. Ответ — в `reviews/w5-review/FINDINGS-definitions.md`. BLOCKING-замечания исправить до доказательств.

**Из чего выводить.** T4 даёт `Admissible_a` для `gate_a`: `AdmUnit` (в нём `WF_unit`), совпадение пар (pid, kind) со skeleton, `AdmQ` для DQ и `AdmT_a` (AT1–AT8) для DT. Предварительное соответствие, проверенное по определениям при подготовке задания:

| T5 | Источник |
|---|---|
| (a) | `W2Types.v`: `Decision`, `Unit`, `TStA`, `Reason` — сверка с §9 |
| (b) | `is_fact` (`W2Types.v:78`) и `T1'` (`TheoremsA.v`, W4) |
| (c) `κ = KT τ.qref` | совпадение пар (pid, kind): элемент из `ST id qr` имеет kind `KT qr`; AT8 даёт `tr_qref = qr`, `tr_pid = id` |
| (c) `j < i`, `items[j] = ⟨qref, KQ, DQ q⟩` | AT1 дословно |
| (c) rev, aoff, len, st, vu | AT8: `τ = mkTrans id qr (q_rev q) (q_aoff q) (q_len q) … Unreviewed … (min (min vT vD) (q_vu q))` |
| (d) Partition, tgt | AT6 дословно |
| (d) BoundaryOK относительно записи `q` | AT6 даёт `BoundaryOK src (q_off q + seg_off g)` для `src ∈ M.E` с `eid src = q_ev q`; что `src` — та же запись, что в T1′, следует из единственности (T1′(a)). Проверить, что покрыты все границы: начала сегментов — AT6, конец диапазона — T1′(e), концы внутренних сегментов — начала следующих по `Partition` (при необходимости `L10_1`) |
| (e) | AT2 (`key_count` по payload = 1, `(pid, b) ∈ pay`, `dec_tp`), AT3 (`key_count` по O = 1, `r ∈ O`, `rec_id`), AT5 (`parseT`), AT8 (поля из `r`) |
| (f0) | `NoDup (map pid …)` и `EarlierQ` из `WF_unit` (`InputSpec.v:21–27`), перенесённые на `items` через совпадение пар (pid, kind). Каждый KT-элемент попадает ровно в один хвост — группы своего `qref`, а он указывает на более ранний KQ-элемент; ST не может ссылаться на SX, поэтому хвосты X-групп пусты |
| (f1), (f3), (f4) | следствия (f0) и определений |
| (f2) | (c): голова группы `τ.qref` — KQ-элемент с `DQ q`, то есть QB; TB бывает только у KT-элементов, а головы — только KQ и KX |
| (f5) | построение `view` |
| (f6) | определение `view_t` и (c): `τ.vu ≤ q.vu` |

Соответствие предварительное: исполнитель подтверждает его в Rocq. Если пункт не выводится, это блокер — зафиксировать, а не ослаблять формулу. Рекомендуемая структура, как в W4: доказать (f0)–(f6) для любого списка элементов с `NoDup` pid и ссылками KT на более ранние KQ, а (b)–(e) — для любого выхода, принятого `Admissible_a`; затем соединить с T4. Другие принятые леммы искать через `tools/lemma-index.sh | grep <слово>`.

**Результат:**
- новые модули в конце `_CoqProject`: определения §12.2 (например, `ViewSpec.v`) без зависимостей от `*Alg`, `*Refl`, `GateA*` (кроме обоснованного решения про `inl`); T5 в новом модуле — `TheoremsA.v` принят в W4 и не меняется; `ExamplesW5.v`; `AuditW5.v` с `Print Assumptions` для всех результатов;
- сценарий `reviews/w5/reproduce.sh` по образцу W4: сверка blob frozen и принятых W0–W4, включая `reviews/w4-review/*`; регрессии `IndependentW1R5`, `IndependentW2`, `RunAnchor`, `FinalCases`, `IndependentW3`, `IndependentW4`; guard независимости определений §12.2; мутанты; `rocq check`;
- рекомендуется сразу закрыть в новом сценарии W4-R-02 (ловить `Axiom`, `Parameter`, `Hypothesis`, `Variable`, `Conjecture` с атрибутами и `Local`/`Global`) и W4-R-04 (ненулевые ожидаемые числа в сверке blob; `if cmp …; then exit 1; fi`). Принятые сценарии не менять;
- итог внизу этого файла.

**Готово, когда:**
- доказаны T5(b)–(f6), (b) — в объёме T1′ из W4; `Print Assumptions` выдаёт `Closed under the global context`;
- определения §12.2 записаны дословно, решения по `TLabel` и `inl` обоснованы;
- принятые исходники неизменны, `rocq check` проходит;
- мутанты отвергаются внутри целевых доказательств, и каждая мутированная формулировка опровергнута примером (W3-I-04). Минимум: `view` теряет блок, дублирует блок, подменяет блок допущенного элемента на WB с тем же pid, ставит TB головой группы; `view_t` удаляет блок вместо XB; посылки (f0) без `NoDup` и без ссылок на более ранние KQ;
- примеры: позитивный — `UnitOk` с Q и T из `gate_a` вычислением, `view` и `view_t` на нём; отрицательный — T без Q-основы не появляется; конфликтный — DW для T при живом Q и истечение T раньше Q;
- `tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w5/reproduce.sh` проходит на точном SHA кандидата, после чего ставится тег `e0a-w5-candidate`;
- итоговая рецензия по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md) записана в `reviews/w5-review/FINDINGS.md`, BLOCKING-замечаний нет.

**Вне объёма:** `hi_Q`, T7 и третий пункт T1′(f) с полной T5(b) — W6; NV — W7; требования к отображению из §12.2, названные там тестами (FV-A10), — реализация; E0b, `ReviewedBy` по существу, Rust и любые изменения frozen.

**Известные замечания.** W4-R-01: лемма `independent_f_interval` (`reviews/w4-review/IndependentW4.v`) понадобится в W6. W4-R-02 и W4-R-04 — см. «Результат». W3-I-01…05 — неблокирующие.

## Итог

Заполняет исполнитель: SHA кандидата, команды и результаты проверок, решения по `TLabel` и `inl`, ограничения.

### Определения §12.2 (`ViewSpec.v`)

Записаны `Block`, `TLabel`, `Group`, `blk`, `QB`, `TB`, `lab`, `view`, `flat`, `view_t`. Модуль импортирует только `Types`, `PolicyTypes`, `W2Types`, `BoundarySpec`, `InputSpec`; путей в `*Alg`, `*Refl`, `GateA*` нет.

**`TLabel`: `ReviewedBy (list ProtoId)` включён.**
- §12.2 перечисляет оба конструктора. Тип `ProtoId` в Rocq есть: `PolicyTypes.v:12`, `Id ProtoTag`, принят в W1. Задание ошибочно считало, что его нет; новых типов не потребовалось.
- `lab` определена на `TStA` одной ветвью `Unreviewed ↦ MachineUnreviewed`. Ветвь `lab(Reviewed V) := ReviewedBy(map fst V)` относится к E0b: в E0a нет конструктора `Reviewed`.
- `ReviewedBy` в E0a недостижим, но это утверждение T5(f3), а не следствие типа: с одним конструктором часть (f3) о метке TB была бы истинна по типу, и мутант `lab` нельзя было бы выразить.
- E0b (W9) расширит `TSt` и `lab`, не меняя `Block`.

**`inl`: решение предиката §4.3, без алгоритмических модулей.**
- §12.2 задаёт `inl : 𝔹`, поэтому нужна булева функция. `inl = inl_of(q.txt)`, где `inl_of x := if inline_safe_dec x then true else false`, а `inline_safe_dec : {inline_safe x} + {¬ inline_safe x}` построен в `ViewSpec.v` по самому предикату `inline_safe` из `BoundarySpec.v`. Лемма `inl_of_spec`: `inl_of x = true ↔ inline_safe x`.
- `inline_safeb` из `BoundaryAlg.v` не взят: `ViewSpec` зависел бы от `*Alg`, guard W3 (Spec не достигает Alg) пришлось бы ослабить, а смысл поля держался бы на `inline_safeb_ref`.
- Тавтологии относительно алгоритма нет: `gate_a` поле `inl` не вычисляет, ни один пункт T5 об `inl` не говорит, а значение задано через сам §4.3. Совпадение с алгоритмом W1 (`inl_of = inline_safeb`) доказывается отдельной леммой в модуле теорем.

**Прочие решения записи.**
- В Rocq тип и значение не могут называться одинаково, поэтому значение `iso := Block` названо `IsoBlock`. Поля, фиксированные в §12.2 (`label := FoundFragment` у QB, `iso := Block` у QB и TB), имеют типы с одним значением: `QLabel`, `Iso`.
- Конструкторы `QB` и `TB` несут записи `QBlock` и `TBlock`; поля идут в порядке §12.2. Функции `QB(q)` и `TB(τ)` из §12.2 — это `QB (QB_of q)` и `TB (TB_of τ)`.
- `View := option Header × list Group`, как пара ⟨_, G⟩ в §12.2.
- `view` и `view_t` — один и тот же разбор `view_with` с разными функциями блока: `view = view_with blk`, `view_t U t_d = view_with (blk_t t_d) U`. Так `view_t` — это `view(U)`, в котором заменены блоки, и ничего больше. Замена считается по элементу, потому что XB⟨pid, κ⟩ берёт pid и κ своего элемента, а в QB поля κ нет. Истечение проверяется по полю `vu` самого блока QB или TB.
- `j.κ = KT i.pid` проверяется через `id_eq_dec` из `InputSpec.v`.

**Рецензия определений** (`dedda07`): PASS, BLOCKING и NON-BLOCKING нет ([FINDINGS-definitions](../reviews/w5-review/FINDINGS-definitions.md)). Рецензент согласился с обоими решениями и отдельно доказал `inl_of = inline_safeb`. Замечания NOTE учтены:
- W5-D-01: части (f3) о `label` и `iso` у QB и об `iso` у TB верны по типу; мутантов для них нет;
- W5-D-03: мутант «без ссылок» удаляет посылку целиком;
- W5-D-04: мутант удаления меняет саму `view_t`;
- W5-D-05: примеры вычисляются через `vm_compute`.

Регрессия рецензии `IndependentW5.v` (7 результатов) входит в сценарий W5.

### Кандидат

`798199e37966dcab75013a296ed066f0f2599f58`, тег `e0a-w5-candidate`. После кандидата меняются только этот файл и материалы итоговой рецензии в `reviews/w5-review/`.

### Модули

Новые модули в конце `_CoqProject`:

| Модуль | Содержание | Зависимости |
|---|---|---|
| `ViewSpec.v` | определения §12.2; решение `inline_safe` для `inl` | `Types`, `PolicyTypes`, `W2Types`, `TextSpec`, `ManifestSpec`, `BoundarySpec`, `InputSpec` |
| `T5View.v` | пункты (f0)–(f6) как определения `T5_f0` … `T5_f6`; доказательство для любого списка элементов | только `ViewSpec` и названные Spec-модули; без `AdmissibleA` и алгоритмов |
| `T5Admissible.v` | пункты (b)–(e) как `T5_b`, `T5_c`, `T5_d`, `T5_e`; `T5_admissible` для любого выхода, принятого `Admissible_a` | `AdmissibleA`, `T1Admissible` (W4), `SegRefl` (L10_1); без `GateA*` |
| `TheoremsT5.v` | `T5` для `gate_a` через T4; `inl_of_inline_safeb` | `GateASound` |
| `ExamplesW5.v` | примеры и опровержения мутированных формулировок | |
| `AuditW5.v` | `Print Assumptions` для каждого Lemma, Theorem, Example модулей W5 и для `inline_safe_dec`, `inl_of`, `blk`, `view`, `flat`, `view_t` | |

Структура как в W4:
- (f0)–(f6) доказаны для любого списка элементов с уникальными pid и ссылками KT на более ранние KQ (`T5_f_list`). Пункты о pid используют ещё `DecPids` (решение несёт pid своего элемента), (f2) и (f6) — `TBases` (основа T из (c)).
- (b)–(e) и все посылки (f) выводятся для любого выхода, принятого `Admissible_a` (`T5_admissible`, `admissible_view_premises`).
- `T5` = `T5_admissible` ∘ T4. У `T5` посылка одна: `gate_a p env u = UnitOk h items`.

### Соответствие §13.3

| §13.3 | Формулировка в Rocq | Откуда |
|---|---|---|
| (a) | — | Проверка определений, теоремы нет. `W2Types.v` совпадает с Опр. 9.1: `Decision` = DQ \| DT \| DW, `Unit` = UnitOk \| UnitW, `TStA` = Unreviewed, `DW` несёт только `Reason`; поля `QuoteOut`, `TransOut`, `Kind`, `Item`, `Header` — как в §9 |
| (b) | `T5_b`: is_fact(d) ⇒ d = DQ q и `T1'_holds` — заключение `T1'` из W4, то есть T1′(a)–(g). T1′(h) и (h′) для таких q дают теоремы W4 `T1'_h` и `T1'_h'` (W5-R-03) | `T1_admissible` (W4) |
| (c) | `T5_c`: κ = KT τ.qref; j < i и items[j] = ⟨τ.qref, KQ, DQ q⟩; (rev, aoff, len) у τ и q равны; τ.st = Unreviewed; τ.vu ≤ q.vu; ¬is_fact(DT τ) | `T5_c_of_AT`: пары (pid, kind), AT1, AT8 |
| (d) | `T5_d`: Partition(τ.segs, τ.len); для единственной записи e с e.id = q.ev — BoundaryOK на левом и правом конце каждого сегмента; каждый tgt непуст, допустим, без управляющих символов направления | `T5_d_of_AT`: левые концы — AT6; правый конец — левый конец следующего сегмента (`partition_ends` через L10_1) или правый конец q (T1′(e) основы). Запись из AT6 совпадает с записью T1′ по единственности T1′(a) |
| (e) | `T5_e`: b, tp, r с count(u.pay, pid) = 1, (pid, b) ∈ u.pay, dec_tp(b) = Some tp, count(O, tp.proc) = 1, r ∈ O, r.rid = tp.proc = τ.rid, parseT(r.resp) = Some τ.segs, (prov, mver, gl, tlang) из r. Разметка полей: sk.items[i] = ST pid τ.qref; LeaseOK для rqT и rqD; τ = mkTrans pid τ.qref q.rev q.aoff q.len r.tlang τ.segs Unreviewed r.rid r.prov r.mver r.gl (min (min vT vD) q.vu) | `T5_e_of_AT`: AT2, AT3, AT5, AT7, AT8 |
| (f0) | `T5_f0`: Permutation (flat V) (map blk items); образы DQ ↦ QB(q), DT ↦ TB(τ) с меткой lab(τ.st), DW ↦ WB⟨Some pid, Some κ, ω⟩; у каждого элемента ровно одна позиция в flat V с его pid, и там стоит blk(i) | `T5_f0_list` |
| (f1) | `T5_f1`: мультимножество pid блоков (`block_pid`) равно мультимножеству pid элементов | `T5_f1_list`, из (f0) |
| (f2) | `T5_f2`: TB не бывает головой; каждый TB стоит в хвосте группы; голова такой группы — blk элемента с pid τ.qref, это KQ-элемент с DQ q, а голова — QB(q) | `T5_f2_list` |
| (f3) | `T5_f3`: каждый QB — FoundFragment и Block; каждый TB — Block и MachineUnreviewed | `T5_f3_list` |
| (f4) | `T5_f4`: каждый QB в flat V — blk элемента с DQ q, и QB.txt = q.txt | `T5_f4_list` |
| (f5) | `T5_f5`: головы групп = map blk элементов KQ и KX в их порядке | `T5_f5_list` |
| (f6) | `T5_f6`: для всех t_d заголовок и форма групп (списки pid) у view_t и view совпадают; блок элемента i в view_t стоит на месте blk(i) в view и равен blk(i), если элемент удержан или t_d < vu, и XB⟨pid, κ⟩ иначе; T-блок не переживает свой Q-блок | `T5_f6_list` |

Предварительное соответствие из задания подтверждено. Уточнения:
- Формулировки (f0), (f2), (d), (e) сильнее дословного текста. В (f0) добавлено «ровно одна позиция на элемент». В (f2) голова — KQ-элемент. В (d) запись q названа через единственность. В (e) добавлена разметка полей.
- Посылка «более ранние» в `T5_f_list` сильнее нужной: хватило бы ссылки на любую голову (W5-D-03). Это посылка вспомогательной леммы; у `T5` посылок, кроме `gate_a … = UnitOk h items`, нет.
- Части (f3) о `label` и `iso` QB и об `iso` TB верны по типу (W5-D-01). Нетривиальна часть о метке TB.

### Примеры (`ExamplesW5.v`)

- **Позитивные.**
  - `positive_view`: прогон `gate_a` (W2) даёт U0 с Q (Verified), T и X; `view U0` вычислен — группа ⟨QB, [TB]⟩ (у QB `inl = true`) и группа X с WB.
  - `positive_view_t`: при t_d = 13 вид равен `view`; при 14 TB заменён на XB; при 28 заменены оба блока.
  - `positive_T5`, `positive_translation_facts`: T5 на этом прогоне; (c)–(e) для элемента T.
- **Отрицательные.**
  - `withheld_basis_run`: Q удержана (запись отозвана), T получает `missing_basis`; вид — WB во главе группы и WB в хвосте.
  - `translation_without_basis_never_released`: при отозванной записи ни для одного u нет DT.
  - `translation_block_only_under_quote`: в любом прогоне `gate_a` группа с TB имеет голову QB.
- **Конфликтные.**
  - `withheld_translation_under_live_quote`: DW `permission_denied` для T при выпущенной Q; вид ⟨QB, [WB]⟩.
  - `positive_view_t` при t_d = 14: T истекает раньше Q.
  - `translation_never_outlives_quote`: в любом прогоне и при любом t_d T-блок не переживает свой Q-блок.

### Проверки

Команда (локально, чистая копия точного SHA):

```bash
verification/evidence-agent/tools/reproduce-at.sh 798199e37966dcab75013a296ed066f0f2599f58 \
  verification/evidence-agent/reviews/w5/reproduce.sh
```

Rocq 9.1.1, OCaml 5.4.1. Время 611 с, код выхода 0, последняя строка `W5 MACHINE PASS (machine criteria only; semantic acceptance separate)`.

| Критерий | Результат |
|---|---|
| Frozen A1-r4 и A1-r5 | blob совпадают |
| Принятые `.v` на SHA W0, W1, W2, W3, W4 | 18, 31, 49, 59, 64 blob совпадают (ожидаемые числа проверяются, W4-R-04) |
| Все `.v` и материалы рецензий на базе W5 (`176dab2`), включая `reviews/w4-review/*` | 106 blob совпадают; префикс `_CoqProject` не изменён |
| `Axiom`, `Parameter`, `Conjecture` с атрибутами и `Local`/`Global`; `Variable`, `Hypothesis`, `Context` вне секций; `Admitted`, `admit`, `Classical` и т. п. | нет (W4-R-02) |
| Guard W3 (без изменений; покрывает и `ViewSpec`) | пройден |
| Guard W4 (без изменений) | пройден |
| Guard W5: `ViewSpec` достигает только названных Spec-модулей; `T5View` — только их и `ViewSpec`; `T5Admissible` не достигает `GateA*`, `AdmissibleAUnique`, `W3GateCases`, `TheoremsA`, `TheoremsT5`, примеров и аудитов | пройден |
| Сборка 64 модулей `_CoqProject` и регрессий IndependentW1R5, IndependentW2, RunAnchor, FinalCases, IndependentW3, IndependentW4, IndependentW5 | пройдена |
| Прежние аудиты и регрессии: Audit, AuditW1Boundary, AuditW1Policy, AuditW2, AuditW3, AuditW4; IndependentW1R5, IndependentW2, IndependentW3, IndependentW4, IndependentW5 | 20, 4, 11, 18, 78, 54; 3, 4, 10, 11, 7 закрытых |
| `AuditW5`: все Lemma, Theorem, Example модулей W5 и шесть функций §12.2, включая `T5`, `T5_admissible`, `T5_f0_list` … `T5_f6_list` | 73/73 `Closed under the global context` |
| `rocq check -o`, 21 корневой модуль | PASS; `Axioms`, type-in-type, unsafe fixpoints, assumed positivity — `<none>` |
| Мутанты | 14/14 отвергнуты ошибкой внутри целевой леммы |
| После мутантов | исходники восстановлены, модули W5 пересобраны, 73/73, `rocq check` PASS |

Мутанты (сценарий, раздел mutation tests). Для каждого в `ExamplesW5.v` есть опровержение мутированной формулировки.

| Пункт | Мутация | Отвергнут в | Опровержение |
|---|---|---|---|
| (f0), A1R-01 | `view` теряет блок: `is_head` без KX | `T5_f0_list` | `mutant_view_loses_block_refuted` |
| (f0) | `view` дублирует блок: голова и в своём хвосте | `T5_f0_list` | `mutant_view_duplicates_block_refuted` |
| (f0), A1R-01 | `view` показывает WB с тем же pid вместо TB допущенного T | `T5_f0_list` | `mutant_view_substitutes_block_refuted`; (f1) для такого view выполнена — `substituting_view_keeps_pids` |
| (f0), (f2) | TB — голова группы: `is_head` истинно для KT | `T5_f0_list` | `mutant_translation_head_refuted` |
| (f0) | посылка без NoDup pid | `T5_f0_list` | `mutant_f0_without_nodup_refuted` |
| (f0) | посылка без ссылок KT на более ранние KQ | `T5_f0_list` | `mutant_f0_without_basis_refuted` |
| (f3) | `lab(Unreviewed) := ReviewedBy ⟨⟩` | `T5_f3_list` | `mutant_reviewed_label_refuted` |
| (f4) | QB без текста элемента | `T5_f4_list` | `mutant_quote_text_refuted` |
| (f6) | `view_t` удаляет блок вместо XB | `T5_f6_list` | `mutant_view_t_deletes_refuted` |
| (f6) | TB истекает только при vu < t_d | `T5_f6_list` | `mutant_view_t_strict_refuted` |
| (c) | AT8: τ.vu без q.vu | `T5_c_of_AT` | `mutant_translation_outlives_quote_refuted` |
| (c) | AT1 без j < i | `T5_c_of_AT` | `mutant_basis_not_earlier_refuted` |
| (d) | AT6 без BoundaryOK левых концов сегментов | `T5_d_of_AT` | `mutant_inner_segment_boundary_refuted` |
| (e) | AT3 без единственности записи в O | `T5_e_of_AT` | `mutant_ambiguous_record_refuted` |

Самопроверка сценария выполнена до кандидата, на временном коммите `1d84d8b` с той же версией сценария без регрессии `IndependentW5`. Прогон `reproduce-at.sh`: PASS, 601 с. Сценарий падает до сборки на каждом из нарушений:
- `#[local] Axiom` в `ExamplesW5.v`;
- `Local Parameter` в `T5View.v`;
- `Hypothesis` вне секции;
- изменённый принятый `TheoremsA.v`;
- импорт `BoundaryAlg` в `ViewSpec` (guard W3);
- импорт `AdmissibleA` в `T5View`;
- импорт `GateA` в `T5Admissible`.

Во время работы модули собирались через `tools/build.sh`; эти пошаговые сборки не считаются проверкой этапа.

**CI.** [Run 47264860413](https://github.com/sidrlab/Idris/actions/runs/47264860413) (`rocq.yml`, запуск тегом `e0a-w5-candidate`, коммит `798199e37966dcab75013a296ed066f0f2599f58`): завершён 2026-12-04, success, около 6,7 минуты. Закреплённый образ: Rocq 9.1.1, OCaml 4.14.2. Результаты совпадают с локальным прогоном: те же числа сверенных blob, guard W3, W4, W5, ожидаемые числа прежних аудитов, 73/73 закрытых в `AuditW5`, `rocq check -o` без аксиом, 14/14 мутантов отвергнуты в тех же леммах, `W5 MACHINE PASS`.

### Ограничения

- Механизация относится к модели, не к реализации. Примеры синтетические и не заменяют NV (W7).
- T5(b) — только в объёме T1′ из W4. Третий пункт T1′(f) и полная (b) — после W6 (DECISION §15).
- Требования §12.2 к отображению (FV-A10) не моделируются: тип блока до содержания, bidi-блоки, локализованная метка WB. Это тесты реализации. Поле `inl` ни в одном пункте T5 не участвует: его смысл задан построением (`inl_of_spec`), совпадение с W1 — `inl_of_inline_safeb`.
- Мутанты охватывают не все пункты и не все способы ошибки.
  - Для (f1), (f2), (f5) отдельных мутантов нет. Мутант «TB — голова» нарушает и (f2), но отвергается раньше, в (f0). Мутант порядка голов (f5) оставил бы (f0) истинной; он не запускался.
  - Не мутировались (b) и правый конец q в (d). Источник (b) — T1′, его условия мутированы в W4. Источник правого конца — AQ4 через T1′(e); мутант AQ4 в `AdmissibleA` сломал бы `T1Admissible` раньше `T5Admissible`.
  - Части (f3), верные по типу, не мутируются (W5-D-01).
- Мутанты `AdmissibleA` отвергаются в `T5Admissible` после пересборки `T1Admissible`, которая от AT1–AT8 не зависит. Остальные зависимые модули не пересобираются: `T5Admissible` их не загружает.
- Набор мутантов W3 и W4 не перезапускался: исходники сверены побайтно.
- W4-R-02 и W4-R-04 закрыты только в новом сценарии; принятые сценарии не менялись.
- Локальный прогон и CI выполняются с разными OCaml (5.4.1 и 4.14.2) при одном Rocq 9.1.1.
- W3-I-01…05 W5 не затрагивает. W3-I-04 учтён: каждая мутированная формулировка опровергнута в `ExamplesW5.v`.

### Итоговая рецензия

[FINDINGS](../reviews/w5-review/FINDINGS.md): **PASS WITH NON-BLOCKING REMARKS**, BLOCKING нет. Исходники не менялись, второго кандидата нет. Модуль рецензента `IndependentW5Final.v` — 11/11 закрытых. Прогон рецензента `reproduce-at.sh` на `798199e`: PASS, 704 с.

| ID | Класс | Суть | Что сделано |
|---|---|---|---|
| W5-R-01 | NON-BLOCKING | У (f2) и (f5) нет своих мутантов, хотя из (f0) они не следуют. Рецензент построил виды, где (f0) верна, а (f2) или (f5) ложна | Не исправлялось: мутанты и опровержения — обязательство сценария W8, можно сослаться на `IndependentW5Final.v` |
| W5-R-02 | NOTE | Признак «первая ошибка внутри целевой леммы» не отличает ложную формулировку от сломанного скрипта | Смысл несут опровержения `mutant_*_refuted`; рецензент сверил все 14 |
| W5-R-03 | NOTE | `T5_b` содержит T1′(a)–(g), а T1′(h) — отдельные теоремы W4 | Уточнено в таблице выше |
| W5-R-04 | NOTE | grep ловит `Axiom` только в начале строки; `Axiom` после `.` ловит лишь `rocq check -o` в конце прогона | Для W8 |
| W5-R-05 | NOTE | Имя `IndependentW5.v` занято регрессией рецензии определений | Рецензент назвал свой модуль `IndependentW5Final.v` |

Вопросы владельцу:
- W5-R-01: оставить мутанты (f2) и (f5) за W8 или добавить их сейчас вторым кандидатом.
- W5-D-06: в задании W5 сказано, что `ProtoId` в Rocq нет; на деле он есть (`PolicyTypes.v:12`). Учесть в следующих заданиях.

**Следующий шаг:** решение владельца о приёмке W5.
