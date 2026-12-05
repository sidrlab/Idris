## Рецензия W6, режим «определения». Ревизия `e64257426929b6f2a1ad0de0cb6ff06681196653`

**Вердикт: PASS.** Замечаний BLOCKING и NON-BLOCKING нет. Есть 5 замечаний класса NOTE: что учесть в доказательствах, мутантах и итоге.

### Сверка с frozen A1-r5 по пунктам

**§12.1, Опр. 12.1.** Всё совпадает со спецификацией.
- **HiItem** (`HiQSpec.v:18`): три поля по порядку — `hi_pid : PropId`, `hi_kind : Kind`, `hi_dec : option Decision`. Это ⟨pid, κ, Option Decision⟩. Других полей нет (`independent_HiItem_eta`).
- **HiUnit** (`:19`): ровно два конструктора, `HW : Reason → HiUnit` и `HOk : Header → list HiItem → HiUnit` (`independent_HiUnit_cases`). В спецификации `HOk ⟨h, list⟩`; в Rocq те же аргументы записаны раздельно, как у принятого `UnitOk`.
- **hi_item** (`:24–29`), три ветви по `Kind`, функция тотальна:
  - KQ → `Some d`;
  - `KT qr` → `None`, при этом `qr` сохраняется;
  - `KX g` → `Some d`.

  Каждая ветвь сверена дословно (`independent_hi_literal`).
- **hiQ** (`:31–35`): `UnitW w ↦ HW w`, `UnitOk h items ↦ HOk h (map hi_item items)` (`independent_hiQ_literal`).
- **Что именно сохраняет hiQ — полная характеристика, лемма закрыта** (`independent_hiQ_eq_iff`, `IndependentW6.v:91`). `hiQ U₁ = hiQ U₂` выполнено тогда и только тогда, когда:
  - либо обе единицы — UnitW с одной причиной;
  - либо обе — UnitOk с одним заголовком и списками одной длины, у которых в каждой позиции совпадают pid и kind, а также решение каждого элемента, который не KT.

  Значит, стирается ровно решение T, как требует §12.1: «не входят решения T». Заголовок, порядок, решения Q с причинами и vu, решения X, позиции T и qref сохраняются. Тавтологии и вырождения нет. Примеры `ex_T_erased`, `ex_Q_vu_kept`, `ex_Q_reason_kept`, `ex_Q_admit_kept`, `ex_X_kept`, `ex_T_basis_kept`, `ex_order_kept`, `ex_header_kept`, `ex_unitW` закрыты.

**§13.4, shape.**
- **pid_of** (`:38–44`): берёт поле pid блока по §12.2 — `Some qb_pid`, `Some tb_pid`, pid блока WB как есть (`Option PropId`), `Some p` для XB. Без общего типа `Option PropId` не выразить pid головы WB⟨None,None,ω⟩ у UnitW, поэтому это необходимое и верное прочтение «pid головы».
- **shape** (`:46–47`): `map (fun g => (pid_of (head g), map pid_of (tail g))) (snd V)`. Это дословно ⟨(pid головы, map pid хвоста) | группа⟩, заголовок вида в shape не входит.
  - Сверено с буквальным рекурсивным прочтением §12.2 и §13.4 через `flat_map` (`independent_shape_literal`).
  - `head` и `tail` здесь — проекции `ViewSpec.Group`, а не `List.head`/`List.tail` (`independent_shape_projections`, проверено `reflexivity`).
  - Пример: при DT и при DW у T shape одинаков, `[(Some p1,[Some p2]); (Some p3,[])]`; для UnitW shape равен `[(None,[])]` (`ex_shape`).

**Независимость от алгоритмов.**
- Транзитивные импорты HiQSpec по `rocq dep`: Types, PolicyTypes, W2Types, ViewSpec, BoundarySpec, InputSpec, ManifestSpec, TextSpec.
- HiQSpec собирается в каталоге, где лежат только эти 8 модулей и он сам.
- В HiQSpec нет `Axiom`, `Admitted`, `Require Export`, `Local`, `Opaque`, `Notation`, `Coercion`.
- Обе функции — чистые проекции носителей. Поэтому будущая T7 не станет тавтологией относительно `gate_a`.

**Принятые исходники.** Относительно `origin/formal/a2-w5-accepted` изменились только `HiQSpec.v` (новый) и `_CoqProject` (+1 строка в конце). Ни один `.v` из `e0a-w5-accepted` не изменён.

### Решения исполнителя

- **Имя `hi_item` — согласен.** `ManifestSpec.hi` (`ManifestSpec.v:5`) — верхняя граница окна записи. Из всех имён `hi` видно только `Idris.ManifestSpec.hi`, и модули теорем W6 через GateA будут его загружать. Если оставить `hi`, исход зависел бы от порядка импортов. Новые имена (`hi_item`, `HiItem`, `HiUnit`, `HW`, `HOk`, `hi_pid`, `hi_kind`, `hi_dec`, `pid_of`) ни с чем не конфликтуют. `HW` и `HOk` можно использовать и как имена гипотез: `intros P HW` работает.
- **shape в Spec-модуле, а не `T5View.shape` — согласен.** Оба варианта корректны, и это доказано:
  - `pid_of b = block_pid b` выполняется по `reflexivity` (`independent_pid_of_block_pid`);
  - `T5View.shape V = map (fun p => fst p :: snd p) (HiQSpec.shape V)` (`independent_shape_T5View`);
  - `HiQSpec.shape V₁ = HiQSpec.shape V₂ ↔ T5View.shape V₁ = T5View.shape V₂` (`independent_shape_equiv`).

  Форма пары ближе к тексту §13.4, и Spec-слой не зависит от модуля теорем.
- **Независимость Spec-модуля — подтверждена** (см. выше).

### Замечания (все NOTE)

| ID | Класс | Суть | Доказательство | Рекомендация |
|---|---|---|---|---|
| W6-D-01 | NOTE | Имя `shape` есть и в `T5View` (`T5View.v:71`), и в `HiQSpec.v:46`, с разными типами. Какой из них означает неквалифицированный `shape`, решает порядок импортов, а `shape V1 = shape V2` проходит проверку типов в обоих случаях. Смысл не меняется (W6-D-02), но в формулировке T7-view буквально должна стоять функция по §13.4. | Пробные модули: при `Import … HiQSpec T5View` `shape` — это `T5View.shape` с типом `list (list (option PropId))`; при `… T5View HiQSpec` — `HiQSpec.shape`. | В T7-view писать `HiQSpec.shape` с квалификацией, а в AuditW6 добавить `About`/`Locate` для имени из формулировки. |
| W6-D-02 | NOTE | `pid_of` дублирует `T5View.block_pid` (`T5View.v:13–19`), а `HiQSpec.shape` по смыслу равносилен `T5View.shape`. В доказательстве T7-view понадобятся леммы W5 (`block_pid_blk`). | `independent_pid_of_block_pid`, `independent_shape_equiv` (`IndependentW6.v:158, 176`) | В модуле теорем, не в Spec, завести мост `pid_of = block_pid` (доказывается `reflexivity`) и опереться на `block_pid_blk`. |
| W6-D-03 | NOTE | shape берёт pid блока, то есть `tr_pid` у TB и pid элемента у WB. Поэтому равенство shape при DT в одном прогоне и DW в другом на той же позиции T не следует из определений. Нужно, чтобы решение несло pid своего элемента (DecPids). | `GateA.v:70, 112` (`mkQuote id …`, `mkTrans id qr …`); `T5Admissible.admissible_view_premises` даёт DecPids для каждого выхода, принятого Admissible_a. | Для части T7-view про shape брать DecPids из T4 и `admissible_view_premises`, а не рассчитывать на вычисление. |
| W6-D-04 | NOTE | shape хранит только pid. QB-голова и WB-голова с одним pid дают одинаковый shape (`ex_shape_pids_only`). Значит, содержимое Q в T7-view несёт только равенство голов как блоков. Форма пары отличает голову от хвоста там, где плоский список pid этого не делает (`ex_shape_pair_form`). | Примеры закрыты (`IndependentW6.v:263, 270`) | Мутант «хвост зависит от решения T» записывать так, чтобы менялся список pid хвоста, например фильтр хвоста по DT. Подмена TB на WB с тем же pid shape не нарушает, и такую мутацию опровергнуть нельзя. Головы в T7-view сравнивать как блоки. |
| W6-D-05 | NOTE | В комментарии `HiQSpec.v:5–6` указано «ManifestSpec.hi, §3.3». На самом деле `hi(e)` определён в Опр. 3.2 (Entry; frozen, строка 157), а Опр. 3.3 — это Anchor. Кроме того, обоснования по имени `hi` и по `shape` пока есть только в комментарии и в сообщении коммита. Задание требует изложить их в итоге. | Текст спецификации на `e0a-a1-r5-frozen`, строки 144–165 | Исправить ссылку в комментарии при следующем изменении исходников; изложить оба решения внизу `W6_STATUS.md`. |

Errata DECISION §10.1–10.2 эти определения не затрагивают.

### Что запускал

- `rocq c --print-version` → 9.1.1, OCaml 5.4.1.
- `tools/build.sh` в папке этапа → «Build OK», кэш актуален (0,5 с).
- Чистая сборка `git archive e642574` вне репозитория → 65 модулей, код выхода 0, 176 с. `HiQSpec.log` пуст.
- `rocq dep` и изолированная сборка HiQSpec только с 8 модулями его замыкания → код выхода 0.
- `IndependentW6.v` поверх чистой библиотеки → код выхода 0; 14 из 14 `Print Assumptions` дают «Closed under the global context».
- `rocq check -o -silent Idris.IndependentW6 Idris.HiQSpec` → код выхода 0, 39 с, «* Axioms: <none>».
- Пробы разрешения имён `shape`, `head`, `tail`, `hi`, `HW` во временных модулях (удалены).
- `reviews/w6-review/reproduce-independent.sh` целиком → код выхода 0, 197 с, «IndependentW6: 14/14 closed, rocq check PASS, no axioms».

**Не запускал:** `reviews/w6/reproduce.sh` и `tools/reproduce-at.sh` — это режим «определения», а `reviews/w6/reproduce.sh` на этой ревизии нет. Мутанты определений кандидата не собирал.

### Файлы рецензента

Не закоммичены. Исходники кандидата не изменены, в рабочей копии новая только папка `reviews/w6-review/`:
- `/home/ali/projects/Idris/Idris-w6/verification/evidence-agent/reviews/w6-review/IndependentW6.v` — 11 лемм и 13 примеров;
- `/home/ali/projects/Idris/Idris-w6/verification/evidence-agent/reviews/w6-review/reproduce-independent.sh` — воспроизведение от точного SHA;
- `/home/ali/projects/Idris/Idris-w6/verification/evidence-agent/reviews/w6-review/VERIFICATION-definitions.log` — команды и фактические результаты.
